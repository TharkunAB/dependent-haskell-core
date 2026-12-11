{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

module Main (main) where

import Control.Monad (unless)
import DHCore.Dep.Check (Checked (..), checkClosed, checkKind, checkedRolesOf)
import DHCore.Dep.Eq (eqKind, eqTy)
import Data.Graph (SCC (..), stronglyConnComp)
import qualified Data.IntMap.Strict as Map
import qualified Data.IntSet as Set
import Data.List (isInfixOf)
import Data.Maybe (isJust)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))

import DHCore.Dep.Force (derivSize)
import DHCore.Dep.Fresh (fTyTCon)

import DHCore.Dep.FunExt.PointwiseNominal
import DHCore.Dep.Hilbert.SystemTCompile (recognizeLogicalBinding)
import DHCore.Dep.Logical.Positivity (checkLogicalSig)
import DHCore.Dep.Logical.Typing

import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import DHCore.Dep.Typing hiding (Sig)

import DHCoreHost.CheckedEnv (CheckedEntry (..), checkedEnvEntries, checkedEnvSig, closeInCheckedEnv)
import DHCoreHost.Link (checkLinkedOhs, linkOhsModules)
import DHCoreHost.OHS
import DHCoreHost.Traverse (declRefs, exprRefs, remapDecl, remapExpr)
import GHC.List (List)
import GHC.Tuple (Tuple2, Unit)
import System.Environment (getArgs)

main :: IO Unit
main = do
    args <- getArgs
    case args of
        [indexPath, providerPath] -> do
            index <- readOhsFile indexPath >>= either fail pure
            provider <- readOhsFile providerPath >>= either fail pure
            (_, env) <- either fail pure (checkLinkedOhs True False True [index] provider)
            case reverse (checkedEnvEntries env) of
                CheckedEntry "BoolProvider.projectB" _ _ _ _ : _ -> do
                    closed <- maybe (fail "missing reachable closure") pure (closeInCheckedEnv env (EVar Zero))
                    let sig = checkedEnvSig env
                    putStrLn ("full signature strictly positive: " ++ show (isJust (checkLogicalSig sig)))
                    (reachable, remapped) <- either fail pure (reachableSignature sig closed)
                    putStrLn ("reachable declarations: " ++ show (length reachable) ++ "/" ++ show (length sig))
                    runClosedProvider reachable remapped
                    checkOpaqueDependency index provider
                _ -> fail "target provider is not the final value slot"
        _ -> fail "expected index and provider artifacts"

-- Keep the named definitions reachable from the already closed term. The
-- kernel will independently check the pruned signature, with earlier kinds first.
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
    ordered <- traverse (\scc -> case scc of AcyclicSCC node -> Right node; CyclicSCC _ -> Left "cycle between reachable declarations") (stronglyConnComp nodes)
    let mapping = Map.fromList [(i, n) | ((i, _), n) <- zip ordered [0 ..]]
    sig' <- traverse (remapDecl mapping . snd) ordered
    expr' <- remapExpr mapping expr
    pure (sig', expr')

-- Opaqueness removes the equation slot even when the value body is still present.
checkOpaqueDependency :: OhsModule -> OhsModule -> IO Unit
checkOpaqueDependency index provider = do
    let flipRows = [b{ohbStatus = OhsVerified, ohbEqAbiHash = Nothing} | b <- ohsBindings index, ohbName b == "flipB"]
    opaque <- either fail pure (stampOhsAbiHashes (index{ohsBindings = flipRows}))
    case linkOhsModules [opaque] provider of
        Left message
            | all (`isInfixOf` message) ["BoolIndexed", "flipB", "SlotEq"] ->
                putStrLn ("PASS opacity removes the imported slot: " ++ message)
            | otherwise -> fail ("unexpected opacity diagnostic: " ++ message)
        Right _ -> fail "provider unexpectedly linked without the defining equation"

runClosedProvider :: foreach (sig :: Sig) (closed :: Expr) -> IO Unit
runClosedProvider sig closed =
    case checkLogicalSig sig of
        Nothing -> fail "reachable signature is not strictly positive"
        Just positive -> case checkClosed sig closed of
            Nothing -> fail "ordinary typing rejects the whole closure"
            Just (Checked ws a d) -> case recognizeLogicalBinding sig (checkedRolesOf sig ws) [] closed a d of
                Nothing -> fail "logical recognition rejects the whole closure"
                Just logical -> case retainedBoolArrow a of
                    Just (RetainedBoolArrow vis mp b body) ->
                        case eqTy a (TPi ModeL vis mp (TCon b) body) of
                            Just Refl -> case lookupAt sig b of
                                Just (Found decl look) ->
                                    case sameDecl decl (MkDecl [] [MkCon [], MkCon []]) of
                                        Just Refl ->
                                            let wf = mkLogicalWfSig sig ws positive
                                             in do
                                                    putStrLn "PASS reconstructed actual closed provider LogicalHasType"
                                                    runBoolean sig b closed body Zero LHere wf look logical
                                                    runBoolean sig b closed body (Succ Zero) (LThere LHere) wf look logical
                                                    checkBottom sig b closed ws
                                        Nothing -> fail "unexpected Bool declaration"
                                Nothing -> fail "missing Bool declaration"
                            Nothing -> fail "retained signature changed"
                    Nothing -> fail ("provider is not a retained logical arrow: " ++ show a)

data RetainedBoolArrow where
    RetainedBoolArrow :: foreach (vis :: RetVis) (mp :: Ty) (b :: Nat) (body :: Ty) -> RetainedBoolArrow

retainedBoolArrow :: Ty -> Maybe RetainedBoolArrow
retainedBoolArrow (TPi ModeL vis mp (TCon b) body) = Just (RetainedBoolArrow vis mp b body)
retainedBoolArrow _ = Nothing

checkBottom :: foreach (sig :: Sig) (b :: Nat) (proof :: Expr) -> WfSig sig -> IO Unit
checkBottom sig b proof _ =
    case checkClosed sig (EApp proof (EFix (TCon b) (EVar Zero))) of
        Nothing -> fail "expected ordinary typing of the original proof at a looping Bool"
        Just (Checked ws a d) ->
            case recognizeLogicalBinding sig (checkedRolesOf sig ws) [] (EApp proof (EFix (TCon b) (EVar Zero))) a d of
                Nothing -> putStrLn "PASS logical witness rejects a selected ordinary looping Bool"
                Just _ -> fail "the loop received logical typing"

runBoolean ::
    forall mp vis.
    foreach (sig :: Sig) (b :: Nat) (proof :: Expr) (body :: Ty) (tag :: Nat) ->
    Lookup [MkCon [], MkCon []] tag (MkCon []) ->
    LogicalWfSig sig ->
    Lookup sig b (MkDecl [] [MkCon [], MkCon []]) ->
    LogicalHasType sig [] L0 proof (TPi ModeL vis mp (TCon b) body) ->
    IO Unit
runBoolean sig b proof body tag tagDecl wf boolDecl typed =
    runInput
        sig
        b
        proof
        body
        (EApp (ELam ModeL TMultMany (TCon b) (EVar Zero)) (ECon b tag [] [] [] [] []))
        wf
        boolDecl
        typed
        (LTyApp (LTyLam KMultMany boolKind (LTyVar EHere (LLiftedResult (LKConApp (Is b) (Is []) boolDecl LKArgsNil))) (fTyTCon b)) (LTyCon boolDecl tagDecl LKArgsNil LSlotsNil))
  where
    boolKind = LKConApp (Is b) (Is []) boolDecl LKArgsNil

runInput ::
    forall mp vis.
    foreach (sig :: Sig) (b :: Nat) (proof :: Expr) (body :: Ty) (arg :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig b (MkDecl [] [MkCon [], MkCon []]) ->
    LogicalHasType sig [] L0 proof (TPi ModeL vis mp (TCon b) body) ->
    LogicalHasType sig [] L0 arg (TCon b) ->
    IO Unit
runInput sig b proof body arg wf boolDecl typed input =
    case instTm body arg of
        TApp (TApp (TApp (TCon d) a) lhs) rhs -> case eqTy a (TCon b) of
            Just Refl -> case lookupAt sig d of
                Just (Found decl declLookup) ->
                    case sameDecl decl (MkDecl [KType, KTy (TVar Zero), KTy (TVar (Succ Zero))] [MkCon [SEq (MkEqn (TVar Zero) (TVar (Succ Zero)))]]) of
                        Just Refl -> case eqTy (instTm body arg) (tConApp d [TCon b, lhs, rhs]) of
                            Just result -> applyMatch sig b d proof arg lhs rhs wf boolDecl declLookup typed input result
                            Nothing -> fail "pointwise result changed"
                        Nothing -> fail "unexpected equality slot declaration"
                Nothing -> fail "missing equality declaration"
            Nothing -> fail "pointwise result has the wrong index kind"
        _ -> fail "pointwise result is not indexed equality"

applyMatch ::
    forall mp vis body.
    foreach (sig :: Sig) (b :: Nat) (d :: Nat) (proof :: Expr) (arg :: Expr) (lhs :: Ty) (rhs :: Ty) ->
    LogicalWfSig sig ->
    Lookup sig b (MkDecl [] [MkCon [], MkCon []]) ->
    Lookup sig d NominalEqualityDecl ->
    LogicalHasType sig [] L0 proof (TPi ModeL vis mp (TCon b) body) ->
    LogicalHasType sig [] L0 arg (TCon b) ->
    instTm body arg :~: tConApp d [TCon b, lhs, rhs] ->
    IO Unit
applyMatch sig b d proof arg lhs rhs wf boolDecl eqDecl typed input Refl =
    let roles = checkedRolesOf sig (logicalToWfSig wf)
     in case (checkKind sig roles [] lhs (KTy (TCon b)), checkKind sig roles [] rhs (KTy (TCon b))) of
            (Just leftKind, Just rightKind) ->
                let arms = AltsCons (SlotMultsEq SlotMultsNil) (TyCoLam rightKind leftKind (KCon boolDecl) (TyCon (lookupAlgInd boolDecl) (LThere LHere) KArgsNil SlotsNil)) AltsNil
                    typing = TyCase KMultMany (logicalToHasType sig (LTyAppR typed input)) (lookupAlgInd eqDecl) (KArgsCons (KCon boolDecl) (KArgsCons leftKind (KArgsCons rightKind KArgsNil))) (LiftedResult (KCon boolDecl)) arms
                 in case logicalPointwiseMatch sig d TMultMany proof arg (TCon b) (TCon b) lhs rhs (ECon b (Succ Zero) [] [] [] [] []) wf eqDecl typed input Refl typing of
                        PointwiseMatch _ _ trace typeAfter -> do
                            unless (derivSize typeAfter > 0 && traceLength trace >= 4) (fail "missing actual witness demand and typed arm")
                            putStrLn ("PASS matched the actual projectB application and entered its typed arm in " ++ show (traceLength trace) ++ " steps")
            _ -> fail "closed pointwise endpoint kinding failed"

traceLength :: Star step a b -> Int
traceLength StarRefl = 0
traceLength (StarStep _ rest) = 1 + traceLength rest

-- Compare the two declaration forms used by this probe.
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
