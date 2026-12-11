{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Rederive binary results from verified linked Core.
module DHCoreHost.DeclaredBinaryPremises (isBinaryArrow, rederiveBinary) where

import DHCore.Dep.Check (CheckRoles, checkIn)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as IC
import DHCore.Dep.Logical.DeclaredBinaryPremises
import DHCore.Dep.Logical.DeclaredPremises (Premises (..), argumentMode (..))
import DHCore.Dep.Sig (Con (MkCon), Decl (MkDecl), Found (Found), Is (Is), Sig, lookupAlgInd, lookupAt)
import DHCore.Dep.Syntax
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Dependent.Properties (eqNatMaybe)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Dispatch by the declared arity. Exclude arrows with further arguments.
isBinaryArrow :: Ty -> Bool
isBinaryArrow (TArr _ _ _ _ (TArr _ _ _ _ (TArr _ _ _ _ _))) = False
isBinaryArrow (TArr _ _ _ _ (TArr _ _ _ _ _)) = True
isBinaryArrow _ = False

-- | Report the policy established by the exact row body.
rederiveBinary :: foreach (sig :: Sig) -> CheckRoles sig -> Ty -> Expr -> Maybe String
rederiveBinary sig roles ty (ELam tm1 TMultMany (TCon a) (ELam tm2 TMultMany (TCon b) body))
    | TArr _ _ _ _ (TArr _ _ _ _ (TCon d)) <- ty
    , Is arrow <- binaryArrow tm1 tm2 a b d
    , ty == arrow =
        case deriveWith sig DeclaredPremises tm1 tm2 a b d body of
            Just proof -> checkedBinary sig roles DeclaredPremises tm1 tm2 a b d body proof
            Nothing -> do
                proof <- deriveWith sig AllFinitePremises tm1 tm2 a b d body
                checkedBinary sig roles AllFinitePremises tm1 tm2 a b d body proof
rederiveBinary _ _ _ _ = Nothing

-- | Check exact typing once a policy derives for the body's syntax.
checkedBinary ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (policy :: Premises) (tm1 :: TermMode) (tm2 :: TermMode) (a :: Nat) (b :: Nat) (d :: Nat) (body :: Expr) ->
    BinaryBody sig (argumentMode policy tm1) (argumentMode policy tm2) a b d body ->
    Maybe String
checkedBinary sig roles policy tm1 tm2 a b d body proof = do
    let expr = ELam tm1 TMultMany (TCon a) (ELam tm2 TMultMany (TCon b) body)
    I.ImageE (Is e) Refl <- I.elaborateE Zero Zero expr
    Is arrow <- pure (binaryArrow tm1 tm2 a b d)
    I.ImageTy (Is t) Refl <- I.elaborateTy Zero Zero arrow
    ordinary <- checkIn sig roles IC.Empty e t
    let certificate = certifyBinary policy tm1 tm2 a b body ordinary proof
    pure $ case binaryPremises certificate of
        DeclaredPremises -> "proved with " ++ modeName tm1 ++ " first input and " ++ modeName tm2 ++ " second input"
        AllFinitePremises -> "proved for two finite inputs"
  where
    modeName ModeP = "programmatic"
    modeName ModeL = "logical"

-- | Establish a body under one policy for both argument positions.
deriveWith ::
    foreach (sig :: Sig) (policy :: Premises) (tm1 :: TermMode) (tm2 :: TermMode) (a :: Nat) (b :: Nat) (d :: Nat) (body :: Expr) ->
    Maybe (BinaryBody sig (argumentMode policy tm1) (argumentMode policy tm2) a b d body)
deriveWith sig policy tm1 tm2 a b d body
    | needsEnum sig p a
    , needsEnum sig q b =
        deriveAt sig (argumentMode policy tm1) (argumentMode policy tm2) a b d body
  where
    p = argumentMode policy tm1
    q = argumentMode policy tm2
deriveWith _ _ _ _ _ _ _ _ = Nothing

-- | A finite premise has an inhabited ground enum domain.
needsEnum :: Sig -> TermMode -> Nat -> Bool
needsEnum _ ModeP _ = True
needsEnum sig ModeL n = case lookupAt sig n of
    Just (Found (MkDecl [] cs@(_ : _)) _) -> all (\(MkCon slots) -> null slots) cs
    _ -> False

-- | A result derivation with its ground type.
data InferredBody sig p q a b e where
    InferredBody :: foreach (d :: Nat) -> BinaryBody sig p q a b d e -> InferredBody sig p q a b e

-- | Check a result at an expected datatype index.
deriveAt ::
    foreach (sig :: Sig) (p :: TermMode) (q :: TermMode) (a :: Nat) (b :: Nat) (d :: Nat) (body :: Expr) ->
    Maybe (BinaryBody sig p q a b d body)
deriveAt sig p q a b d body = do
    InferredBody found proof <- deriveBody sig p q a b body
    Refl <- eqNatMaybe d found
    pure proof

-- | Recognize the local result fragment. Ordinary typing checks the whole lambda.
deriveBody ::
    foreach (sig :: Sig) (p :: TermMode) (q :: TermMode) (a :: Nat) (b :: Nat) (body :: Expr) ->
    Maybe (InferredBody sig p q a b body)
deriveBody _ ModeL _ a _ (EVar (Succ Zero)) = Just (InferredBody a FirstParameter)
deriveBody _ _ ModeL _ b (EVar Zero) = Just (InferredBody b SecondParameter)
deriveBody sig _ _ _ _ (ECon d j [] [] [] [] []) = case lookupAt sig d of
    Just (Found (MkDecl [] cs) alg) -> case lookupAt cs j of
        Just (Found (MkCon []) con) -> Just (InferredBody d (BinaryConstructor (lookupAlgInd alg) con))
        _ -> Nothing
    _ -> Nothing
deriveBody sig p q a b (ECase TMultMany scrutinee (TCon d) arms) = do
    InferredBody s scrut <- deriveBody sig p q a b scrutinee
    case lookupAt sig s of
        Just (Found (MkDecl [] cs) alg) -> do
            branches <- deriveArms sig p q a b d cs arms
            pure (InferredBody d (BinaryCase (lookupAlgInd alg) scrut branches))
        _ -> Nothing
deriveBody _ _ _ _ _ _ = Nothing

-- | Derive one branch per nullary constructor.
deriveArms ::
    foreach (sig :: Sig) (p :: TermMode) (q :: TermMode) (a :: Nat) (b :: Nat) (d :: Nat) (cs :: List Con) (arms :: List Expr) ->
    Maybe (BinaryArms sig p q a b d cs arms)
deriveArms _ _ _ _ _ _ [] [] = Just BinaryNil
deriveArms sig p q a b d (MkCon [] : cs) (arm : arms) = do
    branch <- deriveAt sig p q a b d arm
    rest <- deriveArms sig p q a b d cs arms
    pure (BinaryCons branch rest)
deriveArms _ _ _ _ _ _ _ _ = Nothing
