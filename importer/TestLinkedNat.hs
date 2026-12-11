{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Replay the local induction in a signed source-hidden Nat provider.
module TestLinkedNat (run) where

import Control.Monad (unless)
import DHCore.Dep.Check (Checked (..), Synth (..), check, checkClosed, checkedRolesOf, synth)
import DHCore.Dep.Context (NoCoer (..))
import DHCore.Dep.Eq (eqTy)
import DHCore.Dep.FunExt.ClosedNat (logicalNatSettlement)
import DHCore.Dep.FunExt.GroundArrow (GroundSettlement (..), GroundValue (..))
import DHCore.Dep.FunExt.PointwiseNominal (NominalEqualityDecl)
import DHCore.Dep.FunExt.PointwiseOpen (OpenPointwiseMatch (..), openPointwiseMatch, retainedSub)
import DHCore.Dep.Hilbert.SystemTCompile (recognizeLogicalNatClosure)
import DHCore.Dep.Logical.FixNatSyntax (NatDecl)
import DHCore.Dep.Logical.NbE (SubList (..))
import DHCore.Dep.Logical.Open.Fundamental (fundamentalO)
import DHCore.Dep.Logical.Open.Relation (worldId)
import DHCore.Dep.Logical.Open.SemSub (SemSub (SSNil), semSubId)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..))
import DHCore.Dep.Logical.SubstIdList (IdFixes (..), idSL (..))
import DHCore.Dep.Logical.Positivity (checkLogicalSig)
import DHCore.Dep.Logical.Typing
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Typing (Entry (..), HasType)
import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import DHCoreHost.CheckedEnv
import DHCoreHost.Link (checkLinkedOhs)
import DHCoreHost.OHS
import DHCoreHost.OpenPairReplay (checkOpenBody)
import DHCoreHost.PointwiseReplay
import Data.Maybe (isNothing)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2, Unit)

-- | Verify the actual provider and its source-hidden two-index caller.
run :: FilePath -> FilePath -> FilePath -> IO Unit
run indexPath providerPath consumerPath = do
    index <- readOhsFile indexPath >>= either fail pure
    provider <- readOhsFile providerPath >>= either fail pure
    consumer <- readOhsFile consumerPath >>= either fail pure
    (_, env) <- either fail pure (checkLinkedOhs True False True [index, provider] consumer)
    checkBinding env "Provider.project"
    let hasLifted = any ((== "project_prove") . ohbName) (ohsBindings provider)
        importedProof = if hasLifted then "project_prove" else "project"
        imports = [(ogiKey row, ogiSlot row) | row <- ohsGlobalImports consumer]
    if hasLifted then checkBinding env "Provider.project_prove" else pure ()
    unless ((GKBinding "Provider" importedProof, SlotVal) `elem` imports) $
        fail ("missing actual client proof dependency: " ++ show imports)
    putStrLn ("PASS actual hidden client uses " ++ importedProof)
    checkObserver hasLifted env
    checkOpenClient env
    bad <- either fail pure (changeRecursiveCall importedProof provider)
    (_, envBad) <- either fail pure (checkLinkedOhs True False True [index] bad)
    (sigBad, closedBad) <- closeBinding envBad ("Provider." ++ importedProof)
    case checkClosed sigBad closedBad of
        Nothing -> fail "nondecreasing recursive proof should still have ordinary typing"
        Just (Checked ws a typed) -> do
            let roles = checkedRolesOf sigBad ws
            unless (isNothing (recognizeLogicalNatClosure sigBad roles [] closedBad a typed)) $
                fail "nondecreasing recursive proof received logical typing"
            case retainedArrow a of
                Just (RetainedArrow _ _ b _) ->
                    let g = [ERet (TCon b)]
                        badApp = EApp closedBad (EVar Zero)
                     in case synth sigBad roles g badApp of
                            Just (Synth ty ordinary) -> unless (isNothing (recognizeLogicalNatClosure sigBad roles g badApp ty ordinary)) $
                                fail "nondecreasing recursion received open logical typing"
                            Nothing -> fail "the changed recursive application should still have open ordinary typing"
                Nothing -> fail "the changed recursive proof lost its retained arrow"
    putStrLn "PASS recursion on the original scrutinee keeps open and closed ordinary typing and fails logical recognition"
    checkUnavailableSlots

-- | The signed arithmetic importer verifies the original observer and its worker.
checkObserver :: Bool -> CheckedEnv -> IO Unit
checkObserver hasLifted env = do
    let entries = checkedEnvEntries env
        expected = "Indexed.observe12" : ["Indexed.$wvalue" | hasLifted]
        observed = [(ceName row, ceStatus row) | row <- entries, ceName row `elem` expected]
        assumed = [(ceName row, ceReason row) | row <- entries, ceStatus row == OhsAssumed]
    unless (null assumed) (fail ("unexpected outside-subset bindings: " ++ show assumed))
    unless (all (\name -> any (\(binding, status) -> name == binding && status `elem` [OhsVerified, OhsTransparent]) observed) expected) $
        fail ("missing checked observer bindings: " ++ show observed)
    putStrLn ("PASS actual observer bindings: " ++ show observed)

-- | Close the original provider and restrict it to its declaration dependencies.
closeBinding :: CheckedEnv -> String -> IO (Tuple2 Sig Expr)
closeBinding env name = do
    slot <- entrySlot env name
    closed <- maybe (fail "cannot close actual Nat proof") pure (closeInCheckedEnv env (EVar slot))
    either fail pure (reachableSignature (checkedEnvSig env) closed)

-- | Recheck the actual two-index client in the reachable signature.
checkOpenClient :: CheckedEnv -> IO Unit
checkOpenClient env = do
    (sig, closure) <- closeBinding env "DynamicProvider.dynamicPair"
    let rows = zip (map toNat [0 ..]) sig
        nat = [b | (b, MkDecl [] [MkCon [], MkCon [SField _ (TCon predIndex)]]) <- rows, predIndex == b]
        eq = [d | (d, decl) <- rows, decl == MkDecl [KType, KTy (TVar Zero), KTy (TVar (Succ Zero))] [MkCon [SEq (MkEqn (TVar Zero) (TVar (Succ Zero)))]]]
    case (nat, eq) of
        ([b], [d]) -> checkOpenBody recognizeLogicalNatClosure sig b d closure
        _ -> fail "the relocated Nat client needs one Nat and one nominal equality declaration"

-- | Derive the pointwise proof at the canonical zero and a noncanonical successor.
checkBinding :: CheckedEnv -> String -> IO Unit
checkBinding env name = do
    (sig, closed) <- closeBinding env name
    putStrLn (name ++ " reachable declarations " ++ show (length sig) ++ "/" ++ show (length (checkedEnvSig env)))
    case (checkLogicalSig sig, checkClosed sig closed) of
        (Just positive, Just (Checked ws a typed)) ->
            case (retainedArrow a, recognizeLogicalNatClosure sig (checkedRolesOf sig ws) [] closed a typed) of
                (Just (RetainedArrow vis mp b body), Just logical) ->
                    case eqTy a (TPi ModeL vis mp (TCon b) body) of
                        Just Refl -> case lookupAt sig b of
                            Just (Found decl look) -> case natDeclField decl of
                                Just (NatDeclField m) -> case sameDecl decl (MkDecl [] [MkCon [], MkCon [SField m (TCon b)]]) of
                                    Just Refl -> do
                                        putStrLn ("successor field multiplicity: " ++ show m)
                                        let wf = mkLogicalWfSig sig ws positive
                                            zero = ECon b Zero [] [] [] [] []
                                            idNat = ELam ModeL TMultMany (TCon b) (EVar Zero)
                                            next = EApp idNat (ECon b (Succ Zero) [] [TagTm] [] [] [EApp idNat zero])
                                        checkInput sig b closed body zero Zero wf look logical
                                        checkInput sig b closed body next (Succ Zero) wf look logical
                                        checkOpenInput sig b closed (EVar Zero) 1 [zero, next] wf look
                                        checkOpenInput sig b closed (ECon b (Succ Zero) [] [TagTm] [] [] [EVar Zero]) 2 [EApp idNat zero] wf look
                                    Nothing -> fail "unexpected Nat declaration"
                                Nothing -> fail "unexpected Nat declaration shape"
                            Nothing -> fail "missing Nat declaration"
                        Nothing -> fail "retained signature changed"
                _ -> fail "linked provider has no reconstructed logical retained arrow"
        _ -> fail "kernel rejects the pruned signature or ordinary provider"

-- | Recover the actual multiplicity of the successor field.
data NatDeclField where
    NatDeclField :: foreach (m :: Ty) -> NatDeclField

-- | Match the ordinary declaration shape before refining the proof.
natDeclField :: Decl -> Maybe NatDeclField
natDeclField (MkDecl [] [MkCon [], MkCon [SField m _]]) = Just (NatDeclField m)
natDeclField _ = Nothing

-- | Apply the exact proof at its retained operand and enter the checked Refl arm.
checkInput ::
    forall mp vis m.
    foreach (sig :: Sig) (b :: Nat) (proof :: Expr) (body :: Ty) (input :: Expr) ->
    Nat ->
    LogicalWfSig sig ->
    Lookup sig b (NatDecl m b) ->
    LogicalHasType sig [] L0 proof (TPi ModeL vis mp (TCon b) body) ->
    IO Unit
checkInput sig b proof body input expected wf decl typed = case checkClosed sig input of
    Just (Checked ws a ordinary) -> case eqTy a (TCon b) of
        Just Refl -> case recognizeLogicalNatClosure sig (checkedRolesOf sig ws) [] input a ordinary of
            Just logical -> case logicalNatSettlement sig b input wf decl logical of
                GroundSettlement _ _ (NatValue k) left right -> do
                    unless (k == expected && (expected == Zero || traceLength left + traceLength right > 0)) $
                        fail "incorrect settlement of the original Nat input"
                    steps <- checkPointwiseInput sig b proof body input wf decl Zero LHere typed logical
                    putStrLn ("PASS logical Nat " ++ show expected ++ " and its exact project Refl arm in " ++ show steps ++ " steps")
            Nothing -> fail "closed Nat input lacks logical typing"
        Nothing -> fail "closed Nat input has the wrong type"
    Nothing -> fail "ordinary typing rejects the closed Nat input"

-- | Check the real application and its Refl case under one retained index.
checkOpenInput ::
    foreach (sig :: Sig) (b :: Nat) (proof :: Expr) (input :: Expr) ->
    Int -> List Expr -> LogicalWfSig sig -> Lookup sig b (NatDecl m b) -> IO Unit
checkOpenInput sig b proof input cases instances wf@(MkLogicalWfSig _ ws _ _) natDecl =
    let g = [ERet (TCon b)]
        witness = EApp proof input
        roles = checkedRolesOf sig ws
     in case synth sig roles g witness of
            Just (Synth ty@(TApp (TApp (TApp (TCon d) a) lhs) rhs) ordinary) ->
                case (eqTy a (TCon b), lookupAt sig d, recognizeLogicalNatClosure sig roles g witness ty ordinary) of
                    (Just Refl, Just (Found decl look), Just logical) -> case sameDecl decl (MkDecl [KType, KTy (TVar Zero), KTy (TVar (Succ Zero))] [MkCon [SEq (MkEqn (TVar Zero) (TVar (Succ Zero)))]]) of
                        Just Refl ->
                            let arm = ECon b Zero [] [] [] [] []
                             in case check sig roles g (ECase TMultMany witness (TCon b) [ECoLam rhs lhs arm]) (TCon b) of
                                    Just typed -> replayOpenNat sig b d witness lhs rhs arm cases instances wf natDecl look logical typed
                                    Nothing -> fail "the open Refl case lacks ordinary typing"
                        Nothing -> fail "the open witness uses a different equality declaration"
                    _ -> fail "the open witness lacks a reconstructed logical derivation"
            _ -> fail "the original Nat proof application does not synthesize indexed equality"

-- | Use identity and closing substitutions on the same checked term and arm.
replayOpenNat ::
    foreach (sig :: Sig) (b :: Nat) (d :: Nat) (proof :: Expr) (lhs :: Ty) (rhs :: Ty) (arm :: Expr) ->
    Int -> List Expr -> LogicalWfSig sig -> Lookup sig b (NatDecl m b) -> Lookup sig d NominalEqualityDecl ->
    LogicalHasType sig [ERet (TCon b)] L0 proof (tConApp d [TCon b, lhs, rhs]) ->
    HasType sig [ERet (TCon b)] (ECase TMultMany proof (TCon b) [ECoLam rhs lhs arm]) (TCon b) -> IO Unit
replayOpenNat sig b d proof lhs rhs arm cases instances (MkLogicalWfSig rt ws ls lr@(MkLeastRoles rsig _)) natDecl eqDecl logical typed = do
    let g = [ERet (TCon b)]
        ka = LKConApp (Is b) (Is []) natDecl LKArgsNil
        world = worldId (LWCRet ka LWCNil) (NTVRet NTVNil) (NCRet NCNil)
        identity = semSubId sig rt rsig g world (IFCons Refl IFNil)
    case openPointwiseMatch sig rt g g (idSL g) d TMultMany proof (TCon b) (TCon b) lhs rhs arm ws ls lr world identity eqDecl logical typed of
        OpenPointwiseNeutral residual _ trace _ -> do
            let path = natSuspension residual
                demandedCases = fmap (filter (`elem` ["case", "retained-case"])) path
            unless (demandedCases == Just (replicate cases "case" ++ ["retained-case"]) && traceLength trace > 0) $
                fail ("unexpected open Nat suspension: " ++ show path)
            putStrLn ("PASS open Nat suspends at its retained predecessor after " ++ show (traceLength trace) ++ " typed steps: " ++ show path)
        OpenPointwiseSelected _ _ _ _ -> fail "logical Nat witness selected a branch with a neutral predecessor"
    mapM_ close instances
  where
    close x = case check sig (checkedRolesOf sig ws) [] x (TCon b) of
        Nothing -> fail "the Nat substitution operand lacks ordinary typing"
        Just operand -> case recognizeLogicalNatClosure sig (checkedRolesOf sig ws) [] x (TCon b) operand of
            Nothing -> fail "the Nat substitution operand lacks logical typing"
            Just logicalOperand ->
                let closed = worldId LWCNil NTVNil NCNil
                    semantic = fundamentalO sig rt ws ls lr [] [] SLNil L0 x (TCon b) closed SSNil logicalOperand
                    ss = retainedSub sig rt b x (LKConApp (Is b) (Is []) natDecl LKArgsNil) operand semantic
                 in case openPointwiseMatch sig rt [] [ERet (TCon b)] (SLCons (RANom (CoRefl unitBody)) x SLNil) d TMultMany proof (TCon b) (TCon b) lhs rhs arm ws ls lr closed ss eqDecl logical typed of
                        OpenPointwiseSelected _ _ trace _ ->
                            putStrLn ("PASS closed Nat substitution selects the typed Refl arm after " ++ show (traceLength trace) ++ " steps")
                        OpenPointwiseNeutral _ _ _ _ -> fail "the closed Nat instance remained neutral"

-- | Follow the demanded position to the retained case on the free predecessor.
natSuspension :: Expr -> Maybe (List String)
natSuspension (ECase _ e _ _) = ("case" :) <$> natSuspension e
natSuspension (ECaseR _ _ e _ _ _) = ("retained-case" :) <$> natSuspension e
natSuspension (ECoApp e _) = ("coercion-app" :) <$> natSuspension e
natSuspension (ECoAppR e _) = ("representational-app" :) <$> natSuspension e
natSuspension (ECast e _) = ("nominal-cast" :) <$> natSuspension e
natSuspension (ECastR e _) = ("representational-cast" :) <$> natSuspension e
natSuspension (EVar Zero) = Just []
natSuspension _ = Nothing

-- | Replace only the successor body. Recurse on the original scrutinee.
changeRecursiveCall :: String -> OhsModule -> Either String OhsModule
changeRecursiveCall name m = do
    rows <- traverse change (ohsBindings m)
    stampOhsAbiHashes (m{ohsBindings = rows})
  where
    change row | ohbName row /= name = Right row
    change row = case ohbBody row >>= rewrite of
        Just expr -> Right (row{ohbBody = Just expr})
        Nothing -> Left "could not find the retained local Nat proof"
    rewrite (ELamR mode vis mp dom (ELet mult ty fix body)) =
        ELamR mode vis mp dom . (\rhs -> ELet mult ty rhs body) <$> loop fix
    rewrite fix = loop fix
    loop (EFix ty (ELamR mode vis mult dom (ECaseR q i scrut co result [zeroArm, ELamR fieldMode fieldVis fieldMult fieldTy (ECoLam lhs rhs _)]))) =
        let sameScrutinee = EApp (EVar (Succ (Succ (Succ Zero)))) (EVar (Succ (Succ Zero)))
            succArm = ELamR fieldMode fieldVis fieldMult fieldTy (ECoLam lhs rhs sameScrutinee)
         in Just (EFix ty (ELamR mode vis mult dom (ECaseR q i scrut co result [zeroArm, succArm])))
    loop _ = Nothing

-- | Exercise one unavailable value and its unavailable equation in compacted scope.
checkUnavailableSlots :: IO Unit
checkUnavailableSlots = do
    let sig = [MkDecl [] [MkCon [], MkCon []]]
        ty = TCon Zero
        value = ECon Zero (Succ Zero) [] [] [] [] []
        shift2 = Succ (Succ Zero)
    empty <- either fail pure (initCheckedEnv True False True sig)
    first <- requireChecked (checkAndExtendEnv empty "first" OhsVerified ty value)
    assumed <- requireChecked (extendAssumedRowInEnv first "opaque-pair" OhsTransparent ty "control")
    unless (checkedEnvDepth assumed == 3) (fail "missing assumed equation placeholder")
    after <- requireChecked (checkAndExtendEnv assumed "after" OhsVerified ty (EVar shift2))
    case closeInCheckedEnv after (EVar Zero) of
        Just closed | isNothing (checkClosed sig closed) -> fail "compacted expression does not type-check"
        Just _ -> pure ()
        Nothing -> fail "unavailable slots blocked an unrelated checked value"
    reachable <- requireChecked (checkAndExtendEnv after "reachable" OhsVerified ty (EVar shift2))
    unless (isNothing (closeInCheckedEnv reachable (EVar Zero))) (fail "transitive assumed value closed")
    unless (isNothing (closeInCheckedEnv after (ECoApp (EVar Zero) (CoVar (Succ Zero))))) $
        fail "unavailable equation closed"
    unless (isNothing (closeInCheckedEnv after (ELam ModeP TMultMany (TTm (EVar shift2)) (EVar Zero)))) $
        fail "unavailable value in a target annotation closed"
    rejected <- case checkAndExtendEnv first "rejected" OhsTransparent ty (ECon Zero shift2 [] [] [] [] []) of
        CheckFailed env _ -> pure env
        _ -> fail "expected an ordinarily rejected transparent row"
    unless (checkedEnvDepth rejected == 3 && isNothing (closeInCheckedEnv rejected (EVar Zero))) $
        fail "rejected transparent row did not reserve its unavailable equation slot"
    putStrLn "PASS compaction keeps both unavailable slots and rejects each when reachable"
  where
    requireChecked (CheckPassed env _ _) = pure env
    requireChecked (CheckFailed _ message) = fail message
    requireChecked (CheckScopeError message) = fail message
