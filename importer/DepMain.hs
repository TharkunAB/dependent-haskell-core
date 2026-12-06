{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Check the Core of a @-XDependentTypes@ module with the second kernel.

Usage: dhcore-import-dep [--dep UPSTREAM.ohs ...] [--no-eval] [--show-assumptions] [--emit-ohs OUT.ohs] [-I DIR ...] [-i DIR ...] LIBDIR OUTDIR OPTLEVEL FILE [mutate|both|omit]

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
    importBindsForCheckWithUpstreamNamed,
    importBindsForFamiliesNamed,
 )
import DHCoreHost.CheckedEnv (
    CheckOutcome (..),
    CheckedEnv,
    checkAndExtendEnv,
    extendAssumedInEnv,
    extendAssumedRowInEnv,
    formatAssumptions,
    inferInCheckedEnv,
    initCheckedEnv,
 )
import DHCoreHost.GhcExport (CompiledCore (..), compileWithDeps, omitBind, toUpstreamEnv)
import DHCoreHost.Link (LinkedUpstream (..), discoverOhsUpstreamRoots, linkUpstreamOhs, packOhsModule, verifyUpstreamModules)
import DHCoreHost.Mutate (mutate, prettyTy)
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
    , moEval :: !Bool
    , moExplain :: !Bool
    , moEmitOhs :: !(Maybe FilePath)
    , moDeps :: ![FilePath]
    }

-- | Read importer options before the positional arguments.
parseFlags :: [String] -> (MainOpts, [String])
parseFlags = go (MainOpts [] True False Nothing [])
  where
    go o ("-I" : dir : rest) = go o{moIncDirs = dir : moIncDirs o} rest
    go o ("-i" : dir : rest) = go o{moIncDirs = dir : moIncDirs o} rest
    go o (('-' : 'I' : dir@(_ : _)) : rest) = go o{moIncDirs = dir : moIncDirs o} rest
    go o (('-' : 'i' : dir@(_ : _)) : rest) = go o{moIncDirs = dir : moIncDirs o} rest
    go o ("--dep" : path : rest) = go o{moDeps = path : moDeps o} rest
    go o ("--no-eval" : rest) = go o{moEval = False} rest
    go o ("--show-assumptions" : rest) = go o{moExplain = True} rest
    go o ("--emit-ohs" : path : rest) = go o{moEmitOhs = Just path} rest
    go o pos = (o{moIncDirs = reverse (moIncDirs o), moDeps = reverse (moDeps o)}, pos)

-- | Print the binding or mutation totals in the normal output format.
report :: Mode -> [Outcome] -> IO ()
report mode outcomes = do
    let count x = length (filter (== x) outcomes)
    putStrLn $ case mode of
        Mutate -> show (count Passed) ++ " changed bindings rejected, " ++ show (count Failed) ++ " accepted, " ++ show (count Skipped) ++ " not changed"
        _ -> show (count Passed) ++ " checked, " ++ show (count Failed) ++ " failed, " ++ show (count Skipped) ++ " outside the subset"
    unless (count Failed == 0) exitFailure

-- | Check a binding and any requested mutation against the current 'CheckedEnv'.
checkBinding ::
    Mode ->
    Bool ->
    Bool ->
    (CheckedEnv, [Outcome], [(Outcome, Maybe String)], [OhsBinding]) ->
    (GlobalKey, Binding) ->
    IO (CheckedEnv, [Outcome], [(Outcome, Maybe String)], [OhsBinding])
checkBinding mode explain keepOhs (env, outs, mutations, ohsRev) (gKey, Binding name tyRes exprRes transparent) =
    case tyRes of
        Left err -> do
            when (mode /= Mutate) (putStrLn ("SKIP " ++ name ++ ": " ++ err))
            let ohsRev' = if keepOhs then mkOhs OhsSkipped Nothing Nothing err : ohsRev else ohsRev
            pure (env, Skipped : outs, skippedMutation, ohsRev')
        Right ty -> case exprRes of
            Left err -> case extendAssumedInEnv env name ty err of
                CheckScopeError scopeErr -> putStrLn ("FAIL " ++ scopeErr) >> exitFailure
                -- See Note [Assumed rows whose types do not kind-check] in "DHCoreHost.CheckedEnv".
                CheckFailed env' msg -> do
                    when (mode /= Mutate) (putStrLn ("FAIL " ++ msg))
                    let ohsRev' = if keepOhs then mkOhs OhsAssumed (Just ty) Nothing msg : ohsRev else ohsRev
                    pure (env', Failed : outs, skippedMutation, ohsRev')
                CheckPassed env' _ _ -> do
                    when (mode /= Mutate) (putStrLn ("SKIP " ++ name ++ " (assumed :: " ++ prettyTy ty ++ "): " ++ err))
                    let ohsRev' = if keepOhs then mkOhs OhsAssumed (Just ty) Nothing err : ohsRev else ohsRev
                    pure (env', Skipped : outs, skippedMutation, ohsRev')
            Right expr -> do
                let mutRes =
                        if mode == Both || mode == Mutate
                            then Just (checkMutation ty expr)
                            else Nothing
                case mode of
                    Mutate ->
                        let next env' =
                                let m = maybe (Skipped, Nothing) id mutRes
                                 in fst m `seq` pure (env', Skipped : outs, m : mutations, ohsRev)
                         in case extendAssumedRowInEnv env name status ty "" of
                                CheckScopeError scopeErr -> putStrLn ("FAIL " ++ scopeErr) >> exitFailure
                                CheckFailed env' _ -> next env'
                                CheckPassed env' _ _ -> next env'
                    _ -> case checkAndExtendEnv env name status ty expr of
                        CheckScopeError scopeErr -> putStrLn ("FAIL " ++ scopeErr) >> exitFailure
                        CheckFailed env' msg -> do
                            putStrLn ("FAIL " ++ msg)
                            let muts' = maybe mutations (: mutations) mutRes
                                ohsRev' = if keepOhs then mkOhs OhsAssumed (Just ty) Nothing msg : ohsRev else ohsRev
                            pure (env', Failed : outs, muts', ohsRev')
                        CheckPassed env' mRoots mVal -> do
                            let assumpSuffix = case mRoots of
                                    Just roots | not (Set.null roots) -> " [assumes: " ++ formatAssumptions roots ++ "]"
                                    _ -> ""
                            putStrLn ("OK   " ++ name ++ " :: " ++ prettyTy ty ++ assumpSuffix)
                            case mVal of
                                Just valStr -> putStrLn ("     " ++ name ++ " = " ++ valStr)
                                Nothing -> pure ()
                            when explain $ case mRoots of
                                Just roots -> roots `seq` putStrLn ("LOCAL ASSUMPTIONS " ++ name ++ ": " ++ formatAssumptions roots)
                                Nothing -> pure ()
                            let muts' = maybe mutations (: mutations) mutRes
                                ohsRev' = if keepOhs then mkOhs status (Just ty) (Just expr) "" : ohsRev else ohsRev
                            pure (env', Passed : outs, muts', ohsRev')
  where
    -- See Note [Transparent source-table rows] in "DHCore.DepImport".
    status = if transparent then OhsTransparent else OhsVerified
    mkOhs st mTy mBody reason = OhsBinding name gKey st mTy mBody reason zeroFingerprint Nothing
    skippedMutation = if mode == Both || mode == Mutate then (Skipped, Nothing) : mutations else mutations
    checkMutation ty original = case mutate original of
        Just changed -> case inferInCheckedEnv env changed of
            Just a | a == ty -> (Failed, Just ("MISS " ++ name ++ ": the kernel accepts the changed binding"))
            _ -> (Passed, Just ("OK   " ++ name ++ ": the kernel rejects the changed binding"))
        Nothing -> (Skipped, Nothing)

main :: IO ()
main = do
    (opts, posArgs) <- parseFlags <$> getArgs
    (libdir, out, opt, file, mode) <- case posArgs of
        [l, d, o, f] -> pure (l, d, read o, f, Plain)
        [l, d, o, f, "mutate"] -> pure (l, d, read o, f, Mutate)
        [l, d, o, f, "both"] -> pure (l, d, read o, f, Both)
        [l, d, o, f, "omit"] -> pure (l, d, read o, f, Omit)
        _ -> putStrLn "usage: dhcore-import-dep [--dep UPSTREAM.ohs ...] [--no-eval] [--show-assumptions] [--emit-ohs OUT.ohs] [-I DIR ...] [-i DIR ...] LIBDIR OUTDIR OPTLEVEL FILE [mutate|both|omit]" >> exitFailure
    depMods <-
        discoverOhsUpstreamRoots (moIncDirs opts) (moDeps opts)
            >>= either (\err -> putStrLn ("failed to resolve upstream .ohs dependencies: " ++ err) >> exitFailure) pure
    linkedUp <-
        if null depMods
            then pure Nothing
            else either (\err -> putStrLn ("failed to link upstream .ohs dependencies: " ++ err) >> exitFailure) (pure . Just) (linkUpstreamOhs depMods)
    cc <- compileWithDeps depMods (moIncDirs opts) libdir out opt file >>= either (\errs -> mapM_ putStrLn errs >> exitFailure) pure
    when (moExplain opts) $ putStrLn ("GHC Safe Haskell mode: " ++ ccSafeMode cc)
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
        checkRow st (Right row) = checkBinding mode (moExplain opts) keepOhs st row
    (_, plain, mutations, ohsRev) <- foldM checkRow (env0, [], [], []) rows
    when (mode /= Mutate) (report mode plain)
    when (mode == Both || mode == Mutate) $ do
        let results = reverse mutations
        mapM_ (maybe (pure ()) putStrLn . snd) results
        report Mutate (map fst results)
    case moEmitOhs opts of
        Nothing -> pure ()
        Just outPath -> do
            checkedOhs <-
                case packOhsModule (ccModuleName cc) (fromIntegral opt) (ccSafeMode cc) (mode /= Mutate) linkedUp sig (cirDeclKeys res) (reverse ohsRev) of
                    Left err -> putStrLn ("failed to pack .ohs: " ++ err) >> exitFailure
                    Right m -> pure m
            writeOhsFile outPath checkedOhs
            putStrLn ("WROTE checked .ohs -> " ++ outPath)
