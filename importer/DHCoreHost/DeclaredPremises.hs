{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Rederive unary constructor results from verified linked Core.
module DHCoreHost.DeclaredPremises (rederivePremises) where

import DHCore.Dep.Check (CheckRoles, checkIn, checkedRolesOf, wfSig)
import DHCore.Dep.Context (typeOfD)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as IC
import DHCore.Dep.Logical.DeclaredPremises
import DHCore.Dep.Sig (AlgDecl (AlgInd), Con (MkCon), Decl (MkDecl), Found (Found), Is (Is), LookupAlg (LookupAlg), Sig, lookupAlgInd, lookupAt, lookupVal)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Entry (ETerm), HasType (TyCase), KArgs (KArgsNil))
import DHCoreHost.DeclaredBinaryPremises (isBinaryArrow, rederiveBinary)
import DHCoreHost.Link (LinkedModule (..), LinkedOhs (..), bindingSlotWidth)
import DHCoreHost.OHS (OhsBinding (..), OhsStatus (..))
import qualified Data.IntMap.Strict as IntMap
import Data.Maybe (fromMaybe)
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Nat.Dependent.Properties (eqNatMaybe)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Rederiving linked unary premises]
   Run this pass after ordinary module verification. Each certificate has
   the same merged signature. The map contains only value slots for verified
   rows that give a proof. A transparent equation advances the slot count
   but cannot supply a value. Imports use the de Bruijn indices remapped by
   DHCoreHost.Link.

   A forwarding body uses the closed term from the referenced value
   certificate. Shift it under the argument binder and check the whole
   closed lambda again. An eta-reduced alias has the provider's closed
   term and keeps its premises. The resulting proofs concern these closed
   interpretations of the linked definitions.

   A finite premise covers inhabited enums. A programmatic premise uses
   ordinary typing. The result proof requires a nullary constructor even
   if its type has other constructors. GHC metadata is outside this pass.
   A call requires a proof for its resolved provider.
-}

-- | A closed term, its arrow, and the proof of its argument premises.
data UnaryCertificate sig where
    UnaryCertificate ::
        foreach (p :: Premises) (tm :: TermMode) (a :: Nat) (b :: Nat) (f :: Expr) ->
        Certificate sig p tm a b f ->
        UnaryCertificate sig

-- | Report independently checked first-order premises on each linked row.
rederivePremises :: LinkedOhs -> Either String (List String)
rederivePremises linked = case wfSig sig of
    Nothing -> Left "declared premises: invalid linked signature"
    Just ws -> Right (deriveRows sig (checkedRolesOf sig ws) 0 IntMap.empty rows)
  where
    sig = loSig linked
    rows = [(lmName m, b) | m <- loUpstreams linked ++ [loTarget linked], b <- lmBindings m]

-- | Derive in link order with the same slot width as ordinary replay.
deriveRows ::
    foreach (sig :: Sig) ->
    CheckRoles sig -> Int -> IntMap.IntMap (UnaryCertificate sig) -> List (Tuple2 String OhsBinding) -> List String
deriveRows _ _ _ _ [] = []
deriveRows sig roles level prior ((modName, row) : rest) =
    let status = ohbStatus row
        next = level + bindingSlotWidth status
        name = "UNARY " ++ modName ++ "." ++ ohbName row ++ ": "
        resolve :: Nat -> Maybe (UnaryCertificate sig)
        resolve i = IntMap.lookup (level - 1 - natToInt i) prior
        attempt = case (ohbType row, ohbBody row) of
            (Just ty, Just body)
                | status == OhsVerified || status == OhsTransparent ->
                    deriveUnary sig roles resolve ty body
            _ -> Nothing
        binaryReport ty =
            let result = case ohbBody row of
                    Just body
                        | status == OhsVerified || status == OhsTransparent ->
                            fromMaybe "unsupported" (rederiveBinary sig roles ty body)
                    _ -> "unsupported"
             in "BINARY " ++ modName ++ "." ++ ohbName row ++ ": " ++ result
     in case ohbType row of
            Just ty
                | isBinaryArrow ty ->
                    binaryReport ty : deriveRows sig roles next prior rest
            _ -> case attempt of
                Just proof@(UnaryCertificate policy mode _ _ _ _) ->
                    let result = case policy of
                            DeclaredPremises -> case mode of
                                ModeP -> "proved with programmatic input"
                                ModeL -> "proved with logical input"
                            AllFinitePremises -> "proved for finite input"
                     in (name ++ result) : deriveRows sig roles next (IntMap.insert level proof prior) rest
                Nothing -> (name ++ "unsupported") : deriveRows sig roles next prior rest

-- | Derive from the verified row's exact arrow and body.
deriveUnary ::
    foreach (sig :: Sig) ->
    CheckRoles sig -> (Nat -> Maybe (UnaryCertificate sig)) -> Ty -> Expr -> Maybe (UnaryCertificate sig)
deriveUnary _ _ resolve ty (EVar slot) = case resolve slot of
    Just proof@(UnaryCertificate _ tm a b _ _) | ty == unaryArrow tm a b -> Just proof
    _ -> Nothing
deriveUnary sig roles resolve ty (ELam tm TMultMany (TCon a) body) = case ty of
    TArr _ (TTm (EMatch Unmatchable)) TMultMany (TCon _) (TCon b)
        | ty == unaryArrow tm a b ->
            case deriveLambda sig roles resolve DeclaredPremises tm a b body of
                Just proof -> Just proof
                Nothing -> deriveLambda sig roles resolve AllFinitePremises tm a b body
    _ -> Nothing
deriveUnary _ _ _ _ _ = Nothing

-- | A saturated forwarding call uses the premises of the resolved callee.
deriveLambda ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    (Nat -> Maybe (UnaryCertificate sig)) ->
    foreach (p :: Premises) (tm :: TermMode) (a :: Nat) (b :: Nat) (body :: Expr) ->
    Maybe (UnaryCertificate sig)
deriveLambda sig _ _ policy tm a _ _
    | argumentMode policy tm == ModeL
    , not (enumType sig a) =
        Nothing
deriveLambda sig roles resolve policy tm a b (EApp (EVar (Succ slot)) arg) = case resolve slot of
    Just (UnaryCertificate calleePolicy calleeMode domain result f proof) -> case eqNatMaybe b result of
        Just Refl -> do
            operand <- deriveAtom sig (argumentMode policy tm) (argumentMode calleePolicy calleeMode) a domain arg
            checkedLambda sig roles policy tm a b (EApp (shiftE Zero f) arg) (Apply proof operand)
        Nothing -> Nothing
    Nothing -> Nothing
deriveLambda sig roles _ policy tm a b body = do
    bodyProof <- deriveLocalBody sig roles (argumentMode policy tm) a b body
    checkedLambda sig roles policy tm a b body bodyProof

-- | Check a locally closed body. Ordinary typing identifies the enum.
deriveLocalBody ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (premise :: TermMode) (a :: Nat) (b :: Nat) (body :: Expr) ->
    Maybe (Body sig premise a ModeL b body)
deriveLocalBody sig roles premise a b (ECase TMultMany scrutinee (TCon r) arms) = case eqNatMaybe b r of
    Nothing -> Nothing
    Just Refl -> case I.elaborateE (Succ Zero) (Succ Zero) (ECase TMultMany scrutinee (TCon b) arms) of
        Just (I.ImageE (Is expr) Refl) ->
            case checkIn sig roles (IC.Extend (IC.TermVar (I.TCon a)) IC.Empty) expr (I.TCon b) of
                Just ordinary@(TyCase _ scrutineeTy alg@(LookupAlg decl AlgInd) KArgsNil _ _) ->
                    case typeOfD sig [ETerm (TCon a)] scrutinee scrutineeTy of
                        Is domain -> case domain of
                            TCon d -> case lookupVal sig decl of
                                Is declaration -> case declaration of
                                    MkDecl [] cs -> do
                                        scrut <- deriveLocalBody sig roles premise a d scrutinee
                                        branches <- deriveEnumArms sig roles premise a b cs arms
                                        pure (EnumCase (Is sig) (Is a) (Is b) (Is scrutinee) (Is arms) alg ordinary scrut branches)
                _ -> Nothing
        Nothing -> Nothing
deriveLocalBody sig _ premise a b body = deriveAtom sig premise ModeL a b body

-- | Check one logical alternative for each nullary constructor.
deriveEnumArms ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (premise :: TermMode) (a :: Nat) (b :: Nat) (cs :: List Con) (arms :: List Expr) ->
    Maybe (EnumArms sig premise a b cs arms)
deriveEnumArms _ _ _ _ _ [] [] = Just EnumNil
deriveEnumArms sig roles premise a b (MkCon [] : cs) (arm : arms) = do
    branch <- deriveLocalBody sig roles premise a b arm
    rest <- deriveEnumArms sig roles premise a b cs arms
    pure (EnumCons branch rest)
deriveEnumArms _ _ _ _ _ _ _ = Nothing

-- | Recognize the argument binder and a nullary inductive constructor.
deriveAtom ::
    foreach (sig :: Sig) (premise :: TermMode) (need :: TermMode) (a :: Nat) (b :: Nat) (e :: Expr) ->
    Maybe (Body sig premise a need b e)
deriveAtom _ _ ModeP a b (EVar Zero) = case eqNatMaybe a b of
    Just Refl -> Just ParameterP
    Nothing -> Nothing
deriveAtom _ ModeL ModeL a b (EVar Zero) = case eqNatMaybe a b of
    Just Refl -> Just ParameterL
    Nothing -> Nothing
deriveAtom sig _ need _ b (ECon d j [] [] [] [] []) = case eqNatMaybe d b of
    Nothing -> Nothing
    Just Refl -> case lookupAt sig d of
        Just (Found (MkDecl [] cs) alg) -> case lookupAt cs j of
            Just (Found (MkCon []) con) -> case need of
                ModeL -> Just (Constructor (Is d) (Is j) (lookupAlgInd alg) con)
                ModeP -> Just (UseProgrammatically (Constructor (Is d) (Is j) (lookupAlgInd alg) con))
            _ -> Nothing
        _ -> Nothing
deriveAtom _ _ _ _ _ _ = Nothing

-- | An inhabited inductive data type with only nullary constructors.
enumType :: Sig -> Nat -> Bool
enumType sig d = case lookupAt sig d of
    Just (Found (MkDecl [] cs@(_ : _)) _) -> all nullary cs
    _ -> False
  where
    nullary (MkCon slots) = null slots

-- | The unrestricted ordinary arrow of the unary fragment.
unaryArrow :: TermMode -> Nat -> Nat -> Ty
unaryArrow tm a b = TArr tm (TTm (EMatch Unmatchable)) TMultMany (TCon a) (TCon b)

-- | Check the closed lambda at its exact arrow and construct its certificate.
checkedLambda ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (p :: Premises) (tm :: TermMode) (a :: Nat) (b :: Nat) (body :: Expr) ->
    Body sig (argumentMode p tm) a ModeL b body ->
    Maybe (UnaryCertificate sig)
checkedLambda sig roles policy tm a b body proof =
    let expr = ELam tm TMultMany (TCon a) body
        ty = TArr tm (TTm (EMatch Unmatchable)) TMultMany (TCon a) (TCon b)
     in case I.elaborateE Zero Zero expr of
            Nothing -> Nothing
            Just (I.ImageE (Is e) Refl) -> case I.elaborateTy Zero Zero ty of
                Nothing -> Nothing
                Just (I.ImageTy (Is t) Refl) -> case checkIn sig roles IC.Empty e t of
                    Nothing -> Nothing
                    Just ordinary -> Just (UnaryCertificate policy tm a b expr (certify tm a body ordinary proof))
