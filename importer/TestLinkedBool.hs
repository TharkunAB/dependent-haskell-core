{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

module TestLinkedBool (run) where

import Control.Monad (unless)
import DHCore.Dep.Check (Checked (..), checkClosed, checkKind, checkedRolesOf)
import DHCore.Dep.Context (coEnds)
import DHCore.Dep.Eq (eqKind, eqTy)
import DHCore.Dep.Erase (eraseE)
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Step (StepsTo, stepTarget)
import DHCore.Dep.Untyped (U (..))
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

import DHCoreHost.CheckedEnv (CheckedEntry (..), CheckedEnv, checkedEnvEntries, checkedEnvSig, closeInCheckedEnv)
import DHCoreHost.Link (LinkedOhs (..), bindingSlotWidth, checkLinkedOhs, linkOhsModules)
import DHCoreHost.OHS
import DHCoreHost.Traverse (declRefs, exprRefs, remapDecl, remapExpr)
import GHC.List (List)
import GHC.Tuple (Tuple2, Unit)

-- | Recheck the logical provider and the original source-hidden client.
run :: FilePath -> FilePath -> FilePath -> IO Unit
run indexPath providerPath transportPath = do
    index <- readOhsFile indexPath >>= either fail pure
    provider <- readOhsFile providerPath >>= either fail pure
    transport <- readOhsFile transportPath >>= either fail pure
    (_, env) <- either fail pure (checkLinkedOhs True False True [index] provider)
    case reverse (checkedEnvEntries env) of
        CheckedEntry "BoolProvider.projectB" _ _ _ _ : _ -> do
            closed <- maybe (fail "missing reachable closure") pure (closeInCheckedEnv env (EVar Zero))
            let sig = checkedEnvSig env
            (reachable, remapped) <- either fail pure (reachableSignature sig closed)
            putStrLn ("reachable declarations: " ++ show (length reachable) ++ "/" ++ show (length sig))
            runClosedProvider reachable remapped
            checkOpaqueDependency index provider
            checkTransport index provider transport
        _ -> fail "target provider is not the final value slot"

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
    let strip b
            | ohbName b == "flipB" = b{ohbStatus = OhsVerified, ohbEqAbiHash = Nothing}
            | otherwise = b
        flipRows = map strip (ohsBindings index)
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

-- | Close the original saturated call. The payload is the linked example value.
checkTransport :: OhsModule -> OhsModule -> OhsModule -> IO Unit
checkTransport index provider transport = do
    let imports = [(ogiKey row, ogiSlot row) | row <- ohsGlobalImports transport]
        providers = if (GKBinding "BoolProvider" "projectB", SlotVal) `elem` imports then [provider] else []
        deps = index : providers
    putStrLn ("transport imports: " ++ show imports)
    (linked, env) <- either fail pure (checkLinkedOhs True False True deps transport)
    transportSlot <- entrySlot env "BoolTransport.transport"
    payloadSlot <- entrySlot env "BoolIndexed.example"
    b <- declSlot linked "GHC.Internal.Types" "Bool"
    d <- declSlot linked "GHC.Internal.Data.Type.Equality" ":~:"
    p <- declSlot linked "BoolIndexed" "Pair"
    s <- declSlot linked "BoolIndexed" "SBool"
    let false = ECon b Zero [] [] [] [] []
        true = ECon b (Succ Zero) [] [] [] [] []
        app = EApp (EApp (EApp (EVar transportSlot) true) false) (EVar payloadSlot)
    closed <- maybe (fail "cannot close saturated transport and original payload") pure (closeInCheckedEnv env app)
    let sig = checkedEnvSig env
    case checkClosed sig closed of
        Nothing -> fail "cannot type the closed saturated transport"
        Just (Checked ws _ typed) ->
            case eval sig ws (nat 96) closed typed of
                OutOfFuel _ _ _ -> fail "transport exhausted the finite trace budget"
                Evaluated value steps _ final -> do
                    unless (derivSize final > 0) (fail "missing preserved result typing")
                    case eraseE value of
                        UCon pp Zero [UCon ss1 (Succ Zero) [_], UCon ss2 Zero [_]]
                            | pp == Succ p && ss1 == Succ s && ss2 == Succ s -> pure ()
                        other -> fail ("unexpected transported payload: " ++ show other)
                    evidence <- either fail pure (selectedIndices sig ws b d closed typed steps)
                    unless (evidence == [Succ Zero, Zero]) $
                        fail ("selected pointwise coercions have indices " ++ show evidence)
                    putStrLn ("PASS actual saturated Pair transport selected True then False in " ++ show (traceLength steps) ++ " typed steps")
    mutated <- either fail pure (swapTransportSlots transport)
    case checkLinkedOhs True False True deps mutated of
        Left message
            | "transport" `isInfixOf` message ->
                putStrLn ("PASS swapped pointwise coercion slots rejected: " ++ message)
        Left message -> fail ("unexpected swapped-slot diagnostic: " ++ message)
        Right _ -> fail "swapped pointwise coercion slots type-checked"

-- | Locate a linked value in the mixed value/equation telescope.
entrySlot :: CheckedEnv -> String -> IO Nat
entrySlot env name = findSlot 0 (reverse (checkedEnvEntries env))
  where
    findSlot _ [] = fail ("missing checked value " ++ name)
    findSlot n (entry : rest)
        | ceName entry == name =
            case ceStatus entry of
                OhsVerified -> pure (nat n)
                OhsTransparent -> pure (nat (n + 1))
                _ -> fail ("value lacks a checked body " ++ name)
        | otherwise = findSlot (n + bindingSlotWidth (ceStatus entry)) rest

-- | Find the named declaration in the relocated linked signature.
declSlot :: LinkedOhs -> String -> String -> IO Nat
declSlot linked modName occ =
    case [nat i | (i, DKTyCon m t _) <- Map.toList (loDeclKeys linked), modName == m, occ == t] of
        [i] -> pure i
        _ -> fail ("expected one linked declaration for " ++ modName ++ "." ++ occ)

-- | Turn a finite list position or fuel bound into a kernel natural.
nat :: Int -> Nat
nat n
    | n <= 0 = Zero
    | otherwise = Succ (nat (n - 1))

-- | Each Refl case selects a checked single nominal slot and applies it to its arm.
selectedIndices ::
    forall a end.
    foreach (sig :: Sig) ->
    WfSig sig ->
    Nat ->
    Nat ->
    foreach (e :: Expr) -> HasType sig [] e a -> StepsTo sig [] e end -> Either String (List Nat)
selectedIndices _ _ _ _ _ _ StarRefl = Right []
selectedIndices sig ws b d e typing (StarStep step rest) =
    case stepTarget sig [] e step of
        Is next ->
            let after = preserve sig ws e typing step
                continue = selectedIndices sig ws b d next after rest
             in case step of
                    SCase _ _ -> case selectedIndex sig b d e typing of
                        Nothing -> continue
                        Just result -> case rest of
                            StarStep SCoBeta _ -> (:) <$> result <*> continue
                            _ -> Left "pointwise Refl arm did not consume its equality slot"
                    _ -> continue

-- | Inspect the nominal slot of a typed Refl scrutinee at its original index.
selectedIndex :: foreach (sig :: Sig) -> Nat -> Nat -> foreach (e :: Expr) -> HasType sig [] e a -> Maybe (Either String Nat)
selectedIndex sig b d (ECase _ (ECon eq Zero [_kind, _left, right] [TagCo] [] [RANom co] []) _ _) typing
    | eq == d =
        Just $ case typing of
            TyCase _ (TyCon _ _ _ (SlotsEq evidence SlotsNil)) _ _ _ _ ->
                case coEnds sig [] co evidence of
                    Is2 source _
                        | source == right -> originalIndex b right
                    _ -> Left "selected nominal slot does not start at the expected IdB endpoint"
selectedIndex _ _ _ _ _ = Nothing

-- | Read the concrete input of the imported IdB endpoint without reducing it.
originalIndex :: Nat -> Ty -> Either String Nat
originalIndex b (TTm (EApp (ELam ModeL _ (TCon b') (EVar Zero)) (ECon b'' tag [] [] [] [] [])))
    | b == b' && b == b'' = Right tag
originalIndex b (TPro b' tag [] [])
    | b == b' = Right tag
originalIndex _ other = Left ("unexpected IdB endpoint: " ++ show other)

-- | Change only the use of the two bound pointwise equations in the actual body.
swapTransportSlots :: OhsModule -> Either String OhsModule
swapTransportSlots m = do
    rows <- traverse swapRow (ohsBindings m)
    stampOhsAbiHashes (m{ohsBindings = rows})
  where
    swapRow row | ohbName row /= "transport" = Right row
    swapRow row = case ohbBody row >>= swap of
        Just body -> Right (row{ohbBody = Just body})
        Nothing -> Left "could not find the two pointwise slots in transport"
    swap (ELamR mode1 v1 mp1 a1 (ELamR mode2 v2 mp2 a2 (ELam mode3 mp3 a3 e))) =
        (ELamR mode1 v1 mp1 a1 . ELamR mode2 v2 mp2 a2 . ELam mode3 mp3 a3) <$> swapCase e
    swap _ = Nothing
    swapCase
        ( ECase
                q1
                e1
                r1
                [ ECoLam
                        l1
                        h1
                        ( ECase
                                q2
                                e2
                                r2
                                [ ECoLam
                                        l2
                                        h2
                                        (ECastR payload (RCoSub (CoCon p [CoSym (CoVar (Succ Zero)), CoSym (CoVar Zero)])))
                                    ]
                            )
                    ]
            ) =
            Just
                ( ECase
                    q1
                    e1
                    r1
                    [ ECoLam
                        l1
                        h1
                        ( ECase
                            q2
                            e2
                            r2
                            [ ECoLam
                                l2
                                h2
                                (ECastR payload (RCoSub (CoCon p [CoSym (CoVar Zero), CoSym (CoVar (Succ Zero))])))
                            ]
                        )
                    ]
                )
    swapCase _ = Nothing
