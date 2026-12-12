{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Check the Core of a @-XDependentTypes@ module with the second kernel.

Usage: dhcore-import-dep [--dep UPSTREAM.ohs ...] [--no-eval] [--check-linear] [--check-logical] [--show-assumptions] [--emit-ohs OUT.ohs] [-I DIR ...] [-i DIR ...] [-package-db PATH ...] [-package PKG ...] LIBDIR OUTDIR OPTLEVEL FILE [mutate|both|omit]

The program compiles FILE to Core with the GHC API (with Core Lint, and with
build products in OUTDIR), translates each top-level binding with
"DHCore.DepImport", checks it with the second kernel inside a 'CheckedEnv',
and compares the kernel type with the GHC type of the binder. It then evaluates
each closed binding of a datatype type with the kernel evaluator unless
@--no-eval@ is set. It exits with a failure when the kernel rejects a translated
binding or gives it another type.

With @mutate@, the program changes each binding before the check
('mutate'), and exits with a failure when the kernel accepts a changed
binding with the GHC type. This mode tests that the kernel finds errors in
real dependent Core.

With @omit@, the program drops failing (@patError@) alternatives before
translation to exercise omitted-alternative checking.

With @--check-logical@, the program also runs the recognizer of the logical
fragment ('recognizeLogicalBinding') on each checked binding. It marks the
binding @[logical fix]@ for 'LTyFixNat', 'LTyFixNatR' and 'LTyFixData'.
The other logical rules give @[logical term]@. A binding outside the logical
fragment has no mark.

With @--emit-ohs OUT.ohs@, the program also writes the verified 'CheckedEnv'
(signature, types, and checked bodies) to a binary @.ohs@ artifact.

With @--dep UPSTREAM.ohs@, the program links the upstream artifacts, verifies
their rows again, and binds them before the bindings of FILE, as
@dhcore-export --dep@ followed by @dhcore-check --dep@ does. The written
@.ohs@ pins each upstream artifact.
-}
module Main (main) where

import Control.Monad (foldM, unless, when)
import DHCore.DepImport (
    Binding (..),
    CheckImportResult (..),
    importBindsForCheckNamed,
    targetIntWidth,
    importBindsForCheckWithUpstreamNamed,
    importBindsForFamiliesNamed,
 )
import DHCoreHost.CheckedEnv (
    CheckOutcome (..),
    CheckedEnv,
    checkAndExtendEnv,
    checkLinearInCheckedEnv,
    checkLogicalInCheckedEnv,
    extendAssumedInEnv,
    extendAssumedRowInEnv,
    formatAssumptions,
    inferInCheckedEnv,
    initCheckedEnv,
 )
import DHCoreHost.GhcExport (CompiledCore (..), GhcCompileOpts (..), compileWithDepsWithOpts, omitBind, toUpstreamEnv)
import DHCoreHost.Link (LinkedUpstream (..), discoverOhsUpstreamRoots, linkUpstreamOhs, checkUpstreamTarget, packOhsModuleAtWidth, verifyUpstreamModules)
import DHCoreHost.Mutate (mutate, mutateLinear, prettyTy)
import DHCoreHost.OHS (GlobalKey, OhsBinding (..), OhsStatus (..), writeOhsFile, zeroFingerprint)
import Data.Maybe (isJust)
import qualified Data.Set as Set
import System.Environment (getArgs)
import System.Exit (exitFailure)

-- | The outcome of one binding.
data Outcome = Passed | Failed | Skipped
    deriving (Eq)

{- | Check the bindings as they are, check changed bindings, run both passes on
one compilation, or check the bindings with the failing alternatives dropped
('omitFailing').
-}
data Mode = Plain | Mutate | Both | Omit
    deriving (Eq)

data MainOpts = MainOpts
    { moIncDirs :: ![FilePath]
    , moPkgDbs :: ![FilePath]
    , moPkgs :: ![String]
    , moEval :: !Bool
    , moCheckLinear :: !Bool
    , moCheckLogical :: !Bool
    , moExplain :: !Bool
    , moEmitOhs :: !(Maybe FilePath)
    , moDeps :: ![FilePath]
    }

-- | Read importer options before the positional arguments.
parseFlags :: [String] -> (MainOpts, [String])
parseFlags = go (MainOpts [] [] [] True False False False Nothing [])
  where
    go o ("-I" : dir : rest) = go o{moIncDirs = dir : moIncDirs o} rest
    go o ("-i" : dir : rest) = go o{moIncDirs = dir : moIncDirs o} rest
    go o (('-' : 'I' : dir@(_ : _)) : rest) = go o{moIncDirs = dir : moIncDirs o} rest
    go o (('-' : 'i' : dir@(_ : _)) : rest) = go o{moIncDirs = dir : moIncDirs o} rest
    go o ("-package-db" : db : rest) = go o{moPkgDbs = db : moPkgDbs o} rest
    go o ("--package-db" : db : rest) = go o{moPkgDbs = db : moPkgDbs o} rest
    go o ("-package" : pkg : rest) = go o{moPkgs = pkg : moPkgs o} rest
    go o ("--package" : pkg : rest) = go o{moPkgs = pkg : moPkgs o} rest
    go o ("--dep" : path : rest) = go o{moDeps = path : moDeps o} rest
    go o ("--no-eval" : rest) = go o{moEval = False} rest
    go o ("--check-linear" : rest) = go o{moCheckLinear = True} rest
    go o ("--check-logical" : rest) = go o{moCheckLogical = True} rest
    go o ("--show-assumptions" : rest) = go o{moExplain = True} rest
    go o ("--emit-ohs" : path : rest) = go o{moEmitOhs = Just path} rest
    go o pos =
        ( o
            { moIncDirs = reverse (moIncDirs o)
            , moPkgDbs = reverse (moPkgDbs o)
            , moPkgs = reverse (moPkgs o)
            , moDeps = reverse (moDeps o)
            }
        , pos
        )

-- | Print the binding or mutation totals in the normal output format.
report :: Mode -> [Outcome] -> IO ()
report mode outcomes = do
    let count x = length (filter (== x) outcomes)
    putStrLn $ case mode of
        Mutate -> show (count Passed) ++ " changed bindings rejected, " ++ show (count Failed) ++ " accepted, " ++ show (count Skipped) ++ " not changed"
        _ -> show (count Passed) ++ " checked, " ++ show (count Failed) ++ " failed, " ++ show (count Skipped) ++ " outside the subset"
    unless (count Failed == 0) exitFailure

-- | Print linear mutation control totals when @--check-linear@ runs in mutate/both mode.
reportLinearMut :: [Outcome] -> IO ()
reportLinearMut outcomes = do
    let count x = length (filter (== x) outcomes)
    putStrLn (show (count Passed) ++ " linear mutations rejected, " ++ show (count Failed) ++ " accepted, " ++ show (count Skipped) ++ " not changed")
    unless (count Failed == 0) exitFailure

-- | Check a binding and any requested mutation against the current 'CheckedEnv'.
checkBinding ::
    Mode ->
    Bool ->
    Bool ->
    Bool ->
    Bool ->
    (CheckedEnv, [Outcome], [(Outcome, Maybe String)], [(Outcome, Maybe String)], [OhsBinding]) ->
    (GlobalKey, Binding) ->
    IO (CheckedEnv, [Outcome], [(Outcome, Maybe String)], [(Outcome, Maybe String)], [OhsBinding])
checkBinding mode checkLin checkLog explain keepOhs (env, outs, mutations, linMuts, ohsRev) (gKey, Binding name tyRes exprRes transparent) =
    case tyRes of
        Left err -> do
            when (mode /= Mutate) (putStrLn ("SKIP " ++ name ++ ": " ++ err))
            let ohsRev' = if keepOhs then mkOhs OhsSkipped Nothing Nothing err : ohsRev else ohsRev
            pure (env, Skipped : outs, skippedMutation, skippedLinMut, ohsRev')
        Right ty -> case exprRes of
            Left err -> case extendAssumedInEnv env name ty err of
                CheckScopeError scopeErr -> putStrLn ("FAIL " ++ scopeErr) >> exitFailure
                -- See Note [Assumed rows whose types do not kind-check] in "DHCoreHost.CheckedEnv".
                CheckFailed env' msg -> do
                    when (mode /= Mutate) (putStrLn ("FAIL " ++ msg))
                    let ohsRev' = if keepOhs then mkOhs OhsAssumed (Just ty) Nothing msg : ohsRev else ohsRev
                    pure (env', Failed : outs, skippedMutation, skippedLinMut, ohsRev')
                CheckPassed env' _ _ -> do
                    when (mode /= Mutate) (putStrLn ("SKIP " ++ name ++ " (assumed :: " ++ prettyTy ty ++ "): " ++ err))
                    let ohsRev' = if keepOhs then mkOhs OhsAssumed (Just ty) Nothing err : ohsRev else ohsRev
                    pure (env', Skipped : outs, skippedMutation, skippedLinMut, ohsRev')
            Right expr -> do
                let mutRes =
                        if mode == Both || mode == Mutate
                            then Just (checkMutation ty expr)
                            else Nothing
                    linMutRes =
                        if checkLin && (mode == Both || mode == Mutate)
                            then Just (checkLinearMutation ty expr)
                            else Nothing
                case mode of
                    Mutate ->
                        let next env' =
                                let m = maybe (Skipped, Nothing) id mutRes
                                    lm = maybe (Skipped, Nothing) id linMutRes
                                 in fst m `seq` fst lm `seq` pure (env', Skipped : outs, m : mutations, maybe linMuts (: linMuts) linMutRes, ohsRev)
                         in case extendAssumedRowInEnv env name status ty "" of
                                CheckScopeError scopeErr -> putStrLn ("FAIL " ++ scopeErr) >> exitFailure
                                CheckFailed env' _ -> next env'
                                CheckPassed env' _ _ -> next env'
                    _ -> case checkAndExtendEnv env name status ty expr of
                        CheckScopeError scopeErr -> putStrLn ("FAIL " ++ scopeErr) >> exitFailure
                        CheckFailed env' msg -> do
                            putStrLn ("FAIL " ++ msg)
                            let muts' = maybe mutations (: mutations) mutRes
                                linMuts' = maybe linMuts (: linMuts) linMutRes
                                ohsRev' = if keepOhs then mkOhs OhsAssumed (Just ty) Nothing msg : ohsRev else ohsRev
                            pure (env', Failed : outs, muts', linMuts', ohsRev')
                        CheckPassed env' mRoots mVal ->
                            if checkLin && not (checkLinearInCheckedEnv env expr ty)
                                then do
                                    let msg = name ++ ": linear usage check failed"
                                    putStrLn ("FAIL " ++ msg)
                                    let muts' = maybe mutations (: mutations) mutRes
                                        linMuts' = maybe linMuts (: linMuts) linMutRes
                                        ohsRev' = if keepOhs then mkOhs OhsAssumed (Just ty) Nothing msg : ohsRev else ohsRev
                                    pure (env', Failed : outs, muts', linMuts', ohsRev')
                                else do
                                    let assumpSuffix = case mRoots of
                                            Just roots | not (Set.null roots) -> " [assumes: " ++ formatAssumptions roots ++ "]"
                                            _ -> ""
                                        linSuffix = if checkLin then " [linear]" else ""
                                        logSuffix = case (checkLog, checkLogicalInCheckedEnv env expr) of
                                            (True, Just rule) -> " [logical " ++ rule ++ "]"
                                            _ -> ""
                                    putStrLn ("OK   " ++ name ++ " :: " ++ prettyTy ty ++ linSuffix ++ logSuffix ++ assumpSuffix)
                                    case mVal of
                                        Just valStr -> putStrLn ("     " ++ name ++ " = " ++ valStr)
                                        Nothing -> pure ()
                                    when explain $ case mRoots of
                                        Just roots -> roots `seq` putStrLn ("LOCAL ASSUMPTIONS " ++ name ++ ": " ++ formatAssumptions roots)
                                        Nothing -> pure ()
                                    let muts' = maybe mutations (: mutations) mutRes
                                        linMuts' = maybe linMuts (: linMuts) linMutRes
                                        ohsRev' = if keepOhs then mkOhs status (Just ty) (Just expr) "" : ohsRev else ohsRev
                                    pure (env', Passed : outs, muts', linMuts', ohsRev')
  where
    -- See Note [Transparent source-table rows] in "DHCore.DepImport".
    status = if transparent then OhsTransparent else OhsVerified
    mkOhs st mTy mBody reason = OhsBinding name gKey st mTy mBody reason zeroFingerprint Nothing
    skippedMutation = if mode == Both || mode == Mutate then (Skipped, Nothing) : mutations else mutations
    skippedLinMut = if checkLin && (mode == Both || mode == Mutate) then (Skipped, Nothing) : linMuts else linMuts
    checkMutation ty original = case mutate original of
        Just changed -> case inferInCheckedEnv env changed of
            Just a | a == ty -> (Failed, Just ("MISS " ++ name ++ ": the kernel accepts the changed binding"))
            _ -> (Passed, Just ("OK   " ++ name ++ ": the kernel rejects the changed binding"))
        Nothing -> (Skipped, Nothing)
    checkLinearMutation ty original = case mutateLinear original of
        Just changed ->
            if checkLinearInCheckedEnv env changed ty
                then (Failed, Just ("MISS " ++ name ++ ": linear usage checker accepts duplicated linear binder"))
                else
                    let tyNote = case inferInCheckedEnv env changed of
                            Just a | a == ty -> " (HasType preserved)"
                            _ -> ""
                     in (Passed, Just ("OK   " ++ name ++ ": linear usage checker rejects duplicated linear binder" ++ tyNote))
        Nothing -> (Skipped, Nothing)

main :: IO ()
main = do
    (opts, posArgs) <- parseFlags <$> getArgs
    (libdir, out, opt, file, mode) <- case posArgs of
        [l, d, o, f] -> pure (l, d, read o, f, Plain)
        [l, d, o, f, "mutate"] -> pure (l, d, read o, f, Mutate)
        [l, d, o, f, "both"] -> pure (l, d, read o, f, Both)
        [l, d, o, f, "omit"] -> pure (l, d, read o, f, Omit)
        _ -> putStrLn "usage: dhcore-import-dep [--dep UPSTREAM.ohs ...] [--no-eval] [--check-linear] [--check-logical] [--show-assumptions] [--emit-ohs OUT.ohs] [-I DIR ...] [-i DIR ...] [-package-db PATH ...] [-package PKG ...] LIBDIR OUTDIR OPTLEVEL FILE [mutate|both|omit]" >> exitFailure
    depMods <-
        discoverOhsUpstreamRoots (moIncDirs opts) (moDeps opts)
            >>= either (\err -> putStrLn ("failed to resolve upstream .ohs dependencies: " ++ err) >> exitFailure) pure
    linkedUp <-
        if null depMods
            then pure Nothing
            else either (\err -> putStrLn ("failed to link upstream .ohs dependencies: " ++ err) >> exitFailure) (pure . Just) (linkUpstreamOhs depMods)
    let ghcOpts = GhcCompileOpts (moPkgDbs opts) (moPkgs opts)
    cc <- compileWithDepsWithOpts ghcOpts depMods (moIncDirs opts) libdir out opt file >>= either (\errs -> mapM_ putStrLn errs >> exitFailure) pure
    when (moExplain opts) $ putStrLn ("GHC Safe Haskell mode: " ++ ccSafeMode cc)
    let width = targetIntWidth (ccPlatform cc)
    either (\err -> putStrLn ("failed to match .ohs target: " ++ err) >> exitFailure) pure $
        checkUpstreamTarget (ccModuleName cc) width linkedUp
    let binds = if mode == Omit then map (omitBind []) (ccBinds cc) else ccBinds cc
        keepOhs = isJust (moEmitOhs opts)
        imported
            | Just lu <- linkedUp =
                importBindsForCheckWithUpstreamNamed (Just (ccModuleName cc)) (ccPlatform cc) (ccFamilies cc) (ccExtEnv cc) (toUpstreamEnv lu) binds
            | moEval opts =
                importBindsForFamiliesNamed (Just (ccModuleName cc)) (ccPlatform cc) (ccFamilies cc) (ccExtEnv cc) binds
            | otherwise =
                importBindsForCheckNamed (Just (ccModuleName cc)) (ccPlatform cc) (ccFamilies cc) (ccExtEnv cc) binds
    res <- case imported of
        Left err -> putStrLn ("importer failed: " ++ err) >> exitFailure
        Right result -> pure result
    when (moExplain opts) $
        mapM_ (putStrLn . ("NATIVE FAMILY NORMALIZATION " ++)) (Set.toAscList (cirFamilyNormalizations res))
    let sig = cirSig res
        rows = cirBindings res
        trackAssump = mode /= Mutate
    -- The signature extends the linked upstream signature, and the rows
    -- refer to the upstream rows first.
    let initEnv = case linkedUp of
            Nothing -> initCheckedEnv (moEval opts) (moEval opts) trackAssump sig
            Just lu -> verifyUpstreamModules (moEval opts) (moEval opts) trackAssump sig (luModules lu)
    env0 <- case initEnv of
        Left err -> putStrLn ("importer bug: " ++ err) >> exitFailure
        Right e -> putStrLn ("signature: " ++ show (length sig) ++ " datatypes, well formed") >> pure e
    let checkRow _ (Left err) = putStrLn ("importer failed during replay: " ++ err) >> exitFailure
        checkRow st (Right row) = checkBinding mode (moCheckLinear opts) (moCheckLogical opts) (moExplain opts) keepOhs st row
    (_, plain, mutations, linMuts, ohsRev) <- foldM checkRow (env0, [], [], [], []) rows
    when (mode /= Mutate) (report mode plain)
    when (mode == Both || mode == Mutate) $ do
        let results = reverse mutations
        mapM_ (maybe (pure ()) putStrLn . snd) results
        report Mutate (map fst results)
        when (moCheckLinear opts) $ do
            let lresults = reverse linMuts
            mapM_ (maybe (pure ()) putStrLn . snd) lresults
            reportLinearMut (map fst lresults)
    case moEmitOhs opts of
        Nothing -> pure ()
        Just outPath -> do
            checkedOhs <-
                case packOhsModuleAtWidth (Just width) (ccModuleName cc) (fromIntegral opt) (ccSafeMode cc) (mode /= Mutate) linkedUp sig (cirDeclKeys res) (reverse ohsRev) of
                    Left err -> putStrLn ("failed to pack .ohs: " ++ err) >> exitFailure
                    Right m -> pure m
            writeOhsFile outPath checkedOhs
            putStrLn ("WROTE checked .ohs -> " ++ outPath)
