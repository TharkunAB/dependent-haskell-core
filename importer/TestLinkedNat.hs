{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Replay the local induction in a signed source-hidden Nat provider.
module TestLinkedNat (run) where

import Control.Monad (unless)
import DHCore.Dep.Check (Checked (..), checkClosed, checkedRolesOf)
import DHCore.Dep.Eq (eqTy)
import DHCore.Dep.FunExt.ClosedNat (logicalNatSettlement)
import DHCore.Dep.FunExt.GroundArrow (GroundSettlement (..), GroundValue (..))
import DHCore.Dep.Hilbert.SystemTCompile (recognizeLogicalNatClosure)
import DHCore.Dep.Logical.FixNatSyntax (NatDecl)
import DHCore.Dep.Logical.Positivity (checkLogicalSig)
import DHCore.Dep.Logical.Typing
import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import DHCoreHost.CheckedEnv
import DHCoreHost.Link (checkLinkedOhs)
import DHCoreHost.OHS
import DHCoreHost.PointwiseReplay
import Data.Maybe (isNothing)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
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
    bad <- either fail pure (changeRecursiveCall importedProof provider)
    (_, envBad) <- either fail pure (checkLinkedOhs True False True [index] bad)
    (sigBad, closedBad) <- closeBinding envBad ("Provider." ++ importedProof)
    case checkClosed sigBad closedBad of
        Nothing -> fail "nondecreasing recursive proof should still have ordinary typing"
        Just (Checked ws a typed) ->
            unless (isNothing (recognizeLogicalNatClosure sigBad (checkedRolesOf sigBad ws) closedBad a typed)) $
                fail "nondecreasing recursive proof received logical typing"
    putStrLn "PASS changed recursive proof keeps ordinary typing and fails logical recognition"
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

-- | Derive the pointwise proof at the canonical zero and a noncanonical successor.
checkBinding :: CheckedEnv -> String -> IO Unit
checkBinding env name = do
    (sig, closed) <- closeBinding env name
    putStrLn (name ++ " reachable declarations " ++ show (length sig) ++ "/" ++ show (length (checkedEnvSig env)))
    case (checkLogicalSig sig, checkClosed sig closed) of
        (Just positive, Just (Checked ws a typed)) ->
            case (retainedArrow a, recognizeLogicalNatClosure sig (checkedRolesOf sig ws) closed a typed) of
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
        Just Refl -> case recognizeLogicalNatClosure sig (checkedRolesOf sig ws) input a ordinary of
            Just logical -> case logicalNatSettlement sig b input wf decl logical of
                GroundSettlement _ _ (NatValue k) left right -> do
                    unless (k == expected && (expected == Zero || traceLength left + traceLength right > 0)) $
                        fail "incorrect settlement of the original Nat input"
                    steps <- checkPointwiseInput sig b proof body input wf decl Zero LHere typed logical
                    putStrLn ("PASS logical Nat " ++ show expected ++ " and its exact project Refl arm in " ++ show steps ++ " steps")
            Nothing -> fail "closed Nat input lacks logical typing"
        Nothing -> fail "closed Nat input has the wrong type"
    Nothing -> fail "ordinary typing rejects the closed Nat input"

-- | Keep the actual local fix annotation and binder, but use an unchanged operand.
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
    loop (EFix ty (ELamR mode vis mult dom _)) =
        Just (EFix ty (ELamR mode vis mult dom (EApp (EVar (Succ Zero)) (EVar Zero))))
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
