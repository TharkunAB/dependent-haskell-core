{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Replay the closed pointwise proof from checked artifact expressions.
module DHCoreHost.PointwiseReplay (
    RetainedArrow (..),
    retainedArrow,
    reachableSignature,
    checkPointwiseInput,
    sameDecl,
    traceLength,
    declSlot,
    entrySlot,
    toNat,
) where

import Control.Monad (unless)
import DHCore.Dep.Check (checkKind, checkedRolesOf)
import DHCore.Dep.Eq (eqKind, eqTy)
import DHCore.Dep.Force (derivSize)
import DHCore.Dep.FunExt.PointwiseNominal
import DHCore.Dep.Logical.Typing
import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import DHCore.Dep.Typing hiding (Sig)
import DHCoreHost.CheckedEnv
import DHCoreHost.Link
import DHCoreHost.OHS
import DHCoreHost.Traverse (declRefs, exprRefs, remapDecl, remapExpr, toNat)
import Data.Graph (SCC (..), stronglyConnComp)
import qualified Data.IntMap.Strict as Map
import qualified Data.IntSet as Set
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- | Keep the declarations reachable from the closed term. Put declarations
needed by kinds or fields before the declarations that use them.
-}
reachableSignature :: Sig -> Expr -> Either String (Tuple2 Sig Expr)
reachableSignature sig expr = do
    let allDecls = Map.fromList (zip [0 ..] sig)
        visit seen frontier = case Set.minView frontier of
            Nothing -> Right seen
            Just (i, pending) -> case Map.lookup i allDecls of
                Nothing -> Left "missing reachable declaration"
                Just decl ->
                    let seen' = Set.insert i seen
                     in visit seen' (Set.union pending (Set.difference (declRefs decl) seen'))
    seen <- visit Set.empty (exprRefs expr)
    let nodes = [((i, d), i, Set.toList (Set.delete i (declRefs d))) | (i, d) <- Map.toList allDecls, Set.member i seen]
    ordered <- traverse (\scc -> case scc of AcyclicSCC node -> Right node; _ -> Left "cycle between reachable declarations") (stronglyConnComp nodes)
    let mapping = Map.fromList [(i, n) | ((i, _), n) <- zip ordered [0 ..]]
    sig' <- traverse (remapDecl mapping . snd) ordered
    expr' <- remapExpr mapping expr
    pure (sig', expr')

-- | The components of a retained logical arrow with a datatype domain.
data RetainedArrow where
    RetainedArrow :: foreach (vis :: RetVis) (mp :: Ty) (b :: Nat) (body :: Ty) -> RetainedArrow

-- | Recognize the raw type before refining the checked derivation.
retainedArrow :: Ty -> Maybe RetainedArrow
retainedArrow (TPi ModeL vis mp (TCon b) body) = Just (RetainedArrow vis mp b body)
retainedArrow _ = Nothing

-- | Select the actual nominal slot and preserve the typed nullary arm.
checkPointwiseInput ::
    forall mp vis cs.
    foreach (sig :: Sig) (b :: Nat) (proof :: Expr) (body :: Ty) (arg :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig b (MkDecl [] cs) ->
    foreach (tag :: Nat) ->
    Lookup cs tag (MkCon []) ->
    LogicalHasType sig [] L0 proof (TPi ModeL vis mp (TCon b) body) ->
    LogicalHasType sig [] L0 arg (TCon b) ->
    IO Int
checkPointwiseInput sig b proof body arg wf domainDecl tag tagDecl typed input =
    case instTm body arg of
        TApp (TApp (TApp (TCon d) a) lhs) rhs -> case eqTy a (TCon b) of
            Just Refl -> case lookupAt sig d of
                Just (Found decl declLookup) ->
                    case sameDecl decl (MkDecl [KType, KTy (TVar Zero), KTy (TVar (Succ Zero))] [MkCon [SEq (MkEqn (TVar Zero) (TVar (Succ Zero)))]]) of
                        Just Refl -> case eqTy (instTm body arg) (tConApp d [TCon b, lhs, rhs]) of
                            Just result -> applyMatch sig b d proof arg lhs rhs wf domainDecl tag tagDecl declLookup typed input result
                            Nothing -> fail "pointwise result changed"
                        Nothing -> fail "unexpected equality slot declaration"
                Nothing -> fail "missing equality declaration"
            Nothing -> fail "pointwise result has the wrong index kind"
        _ -> fail "pointwise result is not indexed equality"

applyMatch ::
    forall mp vis body cs.
    foreach (sig :: Sig) (b :: Nat) (d :: Nat) (proof :: Expr) (arg :: Expr) (lhs :: Ty) (rhs :: Ty) ->
    LogicalWfSig sig ->
    Lookup sig b (MkDecl [] cs) ->
    foreach (tag :: Nat) ->
    Lookup cs tag (MkCon []) ->
    Lookup sig d NominalEqualityDecl ->
    LogicalHasType sig [] L0 proof (TPi ModeL vis mp (TCon b) body) ->
    LogicalHasType sig [] L0 arg (TCon b) ->
    instTm body arg :~: tConApp d [TCon b, lhs, rhs] ->
    IO Int
applyMatch sig b d proof arg lhs rhs wf domainDecl tag tagDecl eqDecl typed input Refl =
    let roles = checkedRolesOf sig (logicalToWfSig wf)
     in case (checkKind sig roles [] lhs (KTy (TCon b)), checkKind sig roles [] rhs (KTy (TCon b))) of
            (Just leftKind, Just rightKind) ->
                let arms = AltsCons (SlotMultsEq SlotMultsNil) (TyCoLam rightKind leftKind (KCon domainDecl) (TyCon (lookupAlgInd domainDecl) tagDecl KArgsNil SlotsNil)) AltsNil
                    typing = TyCase KMultMany (logicalToHasType sig (LTyAppR typed input)) (lookupAlgInd eqDecl) (KArgsCons (KCon domainDecl) (KArgsCons leftKind (KArgsCons rightKind KArgsNil))) (LiftedResult (KCon domainDecl)) arms
                 in case logicalPointwiseMatch sig d TMultMany proof arg (TCon b) (TCon b) lhs rhs (ECon b tag [] [] [] [] []) wf eqDecl typed input Refl typing of
                        PointwiseMatch _ _ trace typeAfter -> do
                            unless (derivSize typeAfter > 0 && traceLength trace >= 4) (fail "missing actual witness demand and typed arm")
                            pure (traceLength trace)
            _ -> fail "closed pointwise endpoint kinding failed"

-- | Count the primitive steps in the dependent reduction trace.
traceLength :: Star step a b -> Int
traceLength StarRefl = 0
traceLength (StarStep _ rest) = 1 + traceLength rest

-- | Compare the algebraic declaration forms used by these replays.
sameDecl :: foreach (a :: Decl) (b :: Decl) -> Maybe (a :~: b)
sameDecl a b = case a of
    MkDecl ks cs -> case b of
        MkDecl kt ct -> case sameList eqKind ks kt of
            Just Refl -> case sameList sameCon cs ct of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    _ -> Nothing

sameCon :: foreach (a :: Con) (b :: Con) -> Maybe (a :~: b)
sameCon a b = case a of
    MkCon xs -> case b of
        MkCon ys -> case sameList sameSlot xs ys of
            Just Refl -> Just Refl
            Nothing -> Nothing

sameSlot :: foreach (a :: Slot) (b :: Slot) -> Maybe (a :~: b)
sameSlot a b = case a of
    SEq u -> case b of
        SEq v -> case u of
            MkEqn ul ur -> case v of
                MkEqn vl vr -> case eqTy ul vl of
                    Just Refl -> case eqTy ur vr of
                        Just Refl -> Just Refl
                        Nothing -> Nothing
                    Nothing -> Nothing
        _ -> Nothing
    SField am at -> case b of
        SField bm bt -> case eqTy am bm of
            Just Refl -> case eqTy at bt of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    _ -> Nothing

sameList :: (foreach (a :: k) (b :: k) -> Maybe (a :~: b)) -> foreach (xs :: List k) (ys :: List k) -> Maybe (xs :~: ys)
sameList eq xs ys = case xs of
    [] -> case ys of
        [] -> Just Refl
        _ : _ -> Nothing
    x : rest -> case ys of
        [] -> Nothing
        y : tail' -> case eq x y of
            Just Refl -> case sameList eq rest tail' of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing

-- | Locate a linked value in the mixed value/equation telescope.
entrySlot :: CheckedEnv -> String -> IO Nat
entrySlot env name = findSlot 0 (reverse (checkedEnvEntries env))
  where
    findSlot _ [] = fail ("missing checked value " ++ name)
    findSlot n (entry : rest)
        | ceName entry == name =
            case ceStatus entry of
                OhsVerified -> pure (toNat n)
                OhsTransparent -> pure (toNat (n + 1))
                _ -> fail ("value lacks a checked body " ++ name)
        | otherwise = findSlot (n + bindingSlotWidth (ceStatus entry)) rest

-- | Find the named declaration in the relocated linked signature.
declSlot :: LinkedOhs -> String -> String -> IO Nat
declSlot linked modName occ =
    case [toNat i | (i, DKTyCon m t _) <- Map.toList (loDeclKeys linked), modName == m, occ == t] of
        [i] -> pure i
        _ -> fail ("expected one linked declaration for " ++ modName ++ "." ++ occ)
