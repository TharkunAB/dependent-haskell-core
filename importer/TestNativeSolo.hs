{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LambdaCase #-}

-- | Replay the wired singleton case using the actual local or upstream producer row.
module TestNativeSolo (main, run) where

import Control.Monad (unless, when)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Prim (PrimLit (LUnit), PrimTy (PUnit))
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Syntax (Expr (..), MatchFlag (Matchable), TermMode (..), Ty (..))
import DHCoreHost.CheckedEnv
import DHCoreHost.Link
import DHCoreHost.OHS
import DHCoreHost.PointwiseReplay (declSlot, entrySlot)
import Data.List (isInfixOf)
import Data.Nat.Dependent (Nat (..), natToInt)
import System.Environment (getArgs)

main :: IO ()
main = getArgs >>= run

-- | Check the selected artifact fixture.
run :: [String] -> IO ()
run = \case
    ["hidden", opt, producerPath, consumerPath] -> do
        provider <- loadAt opt producerPath
        consumer <- loadAt opt consumerPath
        testHidden provider consumer
    ["seq", opt, providerPath, targetPath] -> do
        provider <- loadAt opt providerPath
        target <- loadAt opt targetPath
        testSequence provider target
    ["linear", opt, path] -> loadAt opt path >>= testLinear
    ["unit-client", producerPath, consumerPath, clientPath] -> do
        producer <- loadAt "2" producerPath
        consumer <- loadAt "2" consumerPath
        client <- loadAt "2" clientPath
        testUnitClient producer consumer client
    _ -> fail "expected hidden OPT PRODUCER CONSUMER, seq OPT DEP MODULE, linear OPT MODULE, or unit-client PRODUCER CONSUMER CLIENT"

-- | Decode the current wire version and check the recorded optimization profile.
loadAt :: String -> FilePath -> IO OhsModule
loadAt opt path = do
    m <- readOhsFile path >>= either fail pure
    unless (ohsFileVersion m == ohsVersion && show (ohsOptLevel m) == opt) $
        fail ("wrong format or optimization provenance in " ++ path)
    pure m

-- | Require a kernel-checked row with a stored body.
checkedRow :: [CheckedEntry] -> String -> IO CheckedEntry
checkedRow rows name = case filter ((== name) . ceName) rows of
    [row] | ceStatus row `elem` [OhsVerified, OhsTransparent], Just _ <- ceBody row -> pure row
    other -> fail ("expected a checked row for " ++ name ++ ": " ++ show other)

-- | Return the value-slot index at the entry to a particular consumer body.
dependencySlot :: [CheckedEntry] -> String -> String -> IO Int
dependencySlot rows callee caller =
    case break ((== callee) . ceName) (takeWhile ((/= caller) . ceName) rows) of
        (_, producer : intervening)
            | ceStatus producer `elem` [OhsVerified, OhsTransparent] ->
                pure (bindingSlotWidth (ceStatus producer) - 1 + sum (map (bindingSlotWidth . ceStatus) intervening))
        _ -> fail ("missing checked value slot from " ++ callee ++ " to " ++ caller)

-- | Check exact slot identity under the consumer's lambda, let and cast wrappers.
checkCaseHead :: [CheckedEntry] -> String -> String -> Ty -> IO ()
checkCaseHead rows callee caller mult = do
    slot <- dependencySlot rows callee caller
    checked <- checkedRow rows caller
    unless (maybe False (go slot) (ceBody checked)) $
        fail ("wrong Solo# producer slot or arm multiplicity in " ++ caller)
  where
    go slot (ELam _ _ _ arm) = go (slot + 1) arm
    go slot (ELamR _ _ _ _ arm) = go (slot + 1) arm
    go slot (ELet _ _ _ arm) = go (slot + 1) arm
    go slot (ECastR expr _) = go slot expr
    go slot (ECast expr _) = go slot expr
    go slot (ECaseSolo producer (ELam ModeP actual _ _)) =
        actual == mult && callHead producer == Just slot
    go _ _ = False

    callHead (EApp f _) = callHead f
    callHead (ETApp f _) = callHead f
    callHead (EVar n) = Just (natToInt n)
    callHead _ = Nothing

-- | Check that the exported function returns a true native singleton.
requireSoloResult :: CheckedEntry -> IO ()
requireSoloResult row =
    unless (isSoloResult (ceType row)) $
        fail ("wrong producer result in " ++ ceName row ++ ": " ++ show (ceType row))
  where
    isSoloResult (TArr _ _ _ _ result) = isSoloResult result
    isSoloResult (TSolo _) = True
    isSoloResult _ = False

-- | Recover the actual provider ABI and force its checked terms only where selected.
testHidden :: OhsModule -> OhsModule -> IO ()
testHidden provider consumer = do
    (linked, env) <- either fail pure (checkLinkedOhs True False True [provider] consumer)
    let rows = checkedEnvEntries env
        value = "ExportedSolo.produce"
        readField = "SoloConsumer.readField"
        keepFlag = "SoloConsumer.keepFlag"
        ignored = "SoloConsumer.ignoreField"
        worker = "SoloConsumer.$wignoreField"
        imports = [(ogiKey row, ogiSlot row) | row <- ohsGlobalImports consumer]
    unless ((GKBinding "ExportedSolo" "produce", SlotVal) `elem` imports) $
        fail "the source-hidden Core has no typed producer import"
    checkedRow rows value >>= requireSoloResult
    checkCaseHead rows value readField TMultMany
    checkCaseHead rows value keepFlag TMultMany
    boolDecl <- declSlot linked "GHC.Internal.Types" "Bool"
    let good = ECon boolDecl (Succ Zero) [] [] [] [] []
        false = ECon boolDecl Zero [] [] [] [] []
        bottom = EFix (TCon boolDecl) (EVar Zero)
        call slot choose payload = EApp (EApp (EVar slot) choose) payload
    readSlot <- entrySlot env readField
    keepSlot <- entrySlot env keepFlag
    let keepCall choose payload flag = EApp (call keepSlot choose payload) flag
    observe env readField (call readSlot good good) (Just good)
    observe env keepFlag (keepCall good bottom false) (Just false)
    observe env keepFlag (keepCall bottom good good) Nothing
    observe env readField (call readSlot good bottom) Nothing
    _ <- checkedRow rows ignored
    ignoreSlot <- entrySlot env ignored
    observe env ignored (call ignoreSlot good bottom) (Just good)
    observe env ignored (call ignoreSlot bottom good) Nothing
    when (ohsOptLevel consumer == 2) $ do
        checkMarkedWorker rows value worker
        checkMarkedWrapper rows worker ignored boolDecl
        quiet <- either fail pure (stampOhsAbiHashes provider{ohsBindings = map (replaceBody "produce" (ESolo (EVar Zero))) (ohsBindings provider)})
        (quietLinked, quietEnv) <- either fail pure (checkLinkedOhs True False True [quiet] consumer)
        quietBool <- declSlot quietLinked "GHC.Internal.Types" "Bool"
        unless (quietBool == boolDecl) (fail "the quieter provider unexpectedly changed the Bool declaration slot")
        quietRead <- entrySlot quietEnv readField
        quietIgnore <- entrySlot quietEnv ignored
        quietWorker <- entrySlot quietEnv worker
        observe quietEnv "readField with an argument-ignoring producer" (call quietRead bottom good) (Just good)
        observe quietEnv "ignoreField with an argument-ignoring producer" (call quietIgnore bottom good) Nothing
        observe quietEnv "ignoreField with a lazy payload" (call quietIgnore good bottom) (Just good)
        observe quietEnv "unit worker entry with an argument-ignoring producer" (call quietWorker bottom good) Nothing
        observe quietEnv "unit worker entry with a lazy payload" (call quietWorker good bottom) (Just (ELit LUnit))
        putStrLn "PASS the original marked worker demand survives linking an argument-ignoring producer"
    let discard = "SoloConsumer.discardCall"
    _ <- checkedRow rows discard
    discardSlot <- entrySlot env discard
    observe env discard (call discardSlot bottom bottom) (Just good)
    let ignore = ELam ModeP TMultMany (TCon boolDecl) good
    observe env "discarded case" (EApp ignore (keepCall bottom good good)) (Just good)
    broken <- either fail pure (stampOhsAbiHashes provider{ohsBindings = map changeResult (ohsBindings provider)})
    case checkLinkedOhs True False True [broken] consumer of
        Left err | "ABI hash mismatch for imported global" `isInfixOf` err -> pure ()
        _ -> fail "the source-hidden client accepted the changed producer result ABI"
    wrongSlot <- either fail pure (stampOhsAbiHashes consumer{ohsGlobalImports = map changeSlot (ohsGlobalImports consumer)})
    case checkLinkedOhs True False True [provider] wrongSlot of
        Left err | "missing imported global" `isInfixOf` err && "SlotEq" `isInfixOf` err -> pure ()
        _ -> fail "the source-hidden client accepted an equation slot for the ordinary producer"
    putStrLn "PASS native Solo# producer and programmatic demand through the source-hidden SlotVal"
  where
    changeSlot row | ogiKey row == GKBinding "ExportedSolo" "produce" = row{ogiSlot = SlotEq}
    changeSlot row = row
    changeResult row | ohbName row == "produce" = row{ohbType = withoutSolo <$> ohbType row}
    changeResult row = row
    withoutSolo (TArr k flag mult domain result) = TArr k flag mult domain (withoutSolo result)
    withoutSolo (TSolo field) = field
    withoutSolo t = t

-- | Require the selected Bool branches to enter the original linked Solo producer.
checkMarkedWorker :: [CheckedEntry] -> String -> String -> IO ()
checkMarkedWorker rows producer worker = do
    slot <- dependencySlot rows producer worker
    row <- checkedRow rows worker
    case (ceType row, ceBody row) of
        ( TArr ModeP _ TMultMany _ (TArr ModeP _ TMultMany _ (TPrim PUnit))
            , Just (ELam ModeP TMultMany _ (ELam ModeP TMultMany _ (ECase TMultMany (EVar (Succ Zero)) (TPrim PUnit) arms)))
            )
                | length arms == 2 && all (callsProducer (slot + 2)) arms -> pure ()
        _ -> fail "the original fixed-unit worker lost its entry demand or producer slot"
  where
    callsProducer slot (EApp (ECaseSolo (EApp (EApp (EVar i) _) (EVar Zero)) _) (EMatch Matchable)) = natToInt i == slot
    callsProducer _ _ = False

-- | Verify both marked call arms use the worker slot and their evaluated Bool constructor.
checkMarkedWrapper :: [CheckedEntry] -> String -> String -> Nat -> IO ()
checkMarkedWrapper rows worker wrapper boolDecl = do
    slot <- dependencySlot rows worker wrapper
    row <- checkedRow rows wrapper
    case ceBody row of
        Just (ELam ModeP TMultMany _ (ELam ModeP TMultMany _ (ECaseLit (ECase TMultMany (EVar (Succ Zero)) (TPrim PUnit) [left, right]) _ [] [] _)))
            | callsWorker (slot + 2) Zero left && callsWorker (slot + 2) (Succ Zero) right -> pure ()
        _ -> fail "the marked wrapper lost the original unit slot or selected Bool"
  where
    callsWorker slot branch (EApp (EApp (EVar i) (ECon d j [] [] [] [] [])) (EVar Zero)) =
        natToInt i == slot && d == boolDecl && j == branch
    callsWorker _ _ _ = False

-- | Keep the function type and global identity while replacing its two-Bool body.
replaceBody :: String -> Expr -> OhsBinding -> OhsBinding
replaceBody name result row
    | ohbName row == name
    , Just (TArr ModeP _ TMultMany t@(TCon _) (TArr ModeP _ TMultMany a _)) <- ohbType row
    , t == a =
        row{ohbBody = Just (ELam ModeP TMultMany t (ELam ModeP TMultMany a result))}
replaceBody _ _ row = row

-- | Check exact demand with the independently linked and typed body.
observe :: CheckedEnv -> String -> Expr -> Maybe Expr -> IO ()
observe env name expr expected = do
    let sig = checkedEnvSig env
    closed <- maybe (fail ("cannot close actual " ++ name)) pure (closeInCheckedEnv env expr)
    case checkClosed sig closed of
        Just (Checked ws _ checked) -> case (eval sig ws (iterate Succ Zero !! 200) closed checked, expected) of
            (Evaluated v _ _ _, Just want) | v == want -> pure ()
            (OutOfFuel _ _ _, Nothing) -> pure ()
            _ -> fail ("unexpected typed evaluation of " ++ name)
        Nothing -> fail ("closed call is ill typed: " ++ name)

-- | Replay the optimized ordinary client's direct reference to the hidden worker.
testUnitClient :: OhsModule -> OhsModule -> OhsModule -> IO ()
testUnitClient producer consumer client = do
    let key = GKBinding "SoloConsumer" "$wignoreField"
        imports = [(ogiKey row, ogiSlot row) | row <- ohsGlobalImports client]
        clientEntry = "UnitHiddenClient.use"
    unless ((key, SlotVal) `elem` imports) $
        fail "the real O2 hidden client has no original fixed-unit SlotVal import"
    (_, original) <- either fail pure (checkLinkedOhs True False True [producer, consumer] client)
    _ <- checkedRow (checkedEnvEntries original) clientEntry
    quiet <- either fail pure (stampOhsAbiHashes consumer{ohsBindings = map (replaceBody "$wignoreField" (ELit LUnit)) (ohsBindings consumer)})
    (linked, env) <- either fail pure (checkLinkedOhs True False True [producer, quiet] client)
    b <- declSlot linked "GHC.Internal.Types" "Bool"
    slot <- entrySlot env clientEntry
    let good = ECon b (Succ Zero) [] [] [] [] []
        bad = ECon b Zero [] [] [] [] []
        bottom = EFix (TCon b) (EVar Zero)
        call x y flag = EApp (EApp (EApp (EVar slot) x) y) flag
    observe env "hidden unit worker call with a lazy payload" (call good bottom bad) (Just bad)
    observe env "hidden unit worker call with an argument-ignoring worker" (call bottom good good) Nothing
    let ignore = ELam ModeP TMultMany (TCon b) good
    observe env "discarded hidden unit worker call" (EApp ignore (call bottom good bad)) (Just good)
    putStrLn "PASS the optimized source-hidden client uses the original unit slot and preserves entry demand"

-- | Recognize the original recursive worker and its actual rebuilding caller.
testSequence :: OhsModule -> OhsModule -> IO ()
testSequence provider target = do
    (_, env) <- either fail pure (checkLinkedOhs True False True [provider] target)
    let rows = checkedEnvEntries env
        prefix = ohsModuleName target ++ "."
    _ <- checkedRow rows (prefix ++ "snocTree")
    _ <- checkedRow rows (prefix ++ "rebuildSequence")
    when (ohsOptLevel target == 2) $ do
        checkedRow rows (prefix ++ "$wbuild") >>= requireSoloResult
        checkCaseHead rows (prefix ++ "$wbuild") (prefix ++ "rebuildSequence") TMultOne
    let outside m = [(ohbName b, ohbStatus b, ohbReason b) | b <- ohsBindings m, ohbStatus b `elem` [OhsAssumed, OhsSkipped]]
        expectedProvider =
            if ohsOptLevel target == 0
                then [("reportSequence", OhsAssumed, "free or imported variable: tagToEnum#")]
                else [("$wuse", OhsSkipped, "value type requires a lifted representation: (# #)")]
    unless (null (outside target)) $
        fail ("unexpected outside row in Seq rebuild: " ++ show (outside target))
    unless (outside provider == expectedProvider) $
        fail ("the Seq setup provider changed its outside rows: " ++ show (outside provider))
    putStrLn "PASS Seq rebuild has no outside rows and its setup has the expected exclusions"
    when (ohsOptLevel target == 2) $
        putStrLn "PASS optimized Seq wrapper uses the checked native worker slot"

-- | Check the original linear arm and reject a mutation that ignores the field.
testLinear :: OhsModule -> IO ()
testLinear m = do
    (linked, final) <- either fail pure (checkLinkedOhs True False True [] m)
    row <- checkedRow (checkedEnvEntries final) "NativeSoloLinear.linearSelect"
    case ceBody row of
        Just e@(ELam ModeP TMultOne f (ELam ModeP TMultOne b (ECaseSolo producer (ELam ModeP TMultOne field _)))) -> do
            empty <- either fail pure (initCheckedEnv True False False (loSig linked))
            unless (checkLinearInCheckedEnv empty e (ceType row)) $
                fail "graded checking rejected the exact One arm"
            boolDecl <- declSlot linked "GHC.Internal.Types" "Bool"
            let good = ECon boolDecl (Succ Zero) [] [] [] [] []
                ignoring = ELam ModeP TMultOne f (ELam ModeP TMultOne b (ECaseSolo producer (ELam ModeP TMultOne field good)))
            unless (inferInCheckedEnv empty ignoring == Just (ceType row)) $
                fail "the zero-use control changed the ordinary type"
            when (checkLinearInCheckedEnv empty ignoring (ceType row)) $
                fail "graded checking accepted an unused One field"
            putStrLn "PASS exact One arm and rejection of an ordinary-typed zero-use arm"
        _ -> fail "the native linear arm lost a One binder"
