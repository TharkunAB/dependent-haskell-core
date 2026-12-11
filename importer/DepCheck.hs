{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Standalone kernel verifier for binary @.ohs@ module artifacts.

Usage: @dhcore-check [--dep UPSTREAM.ohs ...] [-I DIR ...] [-i DIR ...] [--no-eval] [--check-linear] [--check-declared-premises] [--show-assumptions] [--inspect] [--write-checked OUT.ohs] [--bundle OUT.ohs] [--entry NAME ...] FILE.ohs [plain|mutate|both]@

This executable links only the verified kernel ("DHCore.Dep.*") and the
GHC-free host modules ("DHCoreHost.OHS", "DHCoreHost.CheckedEnv",
"DHCoreHost.Link", "DHCoreHost.DeclaredPremises", "DHCoreHost.Mutate").
It never links @-package ghc@ and
never trusts the advisory 'ohsKernelChecked' flag stored on disk.
-}
module Main (main) where

import Control.Monad (foldM, unless, when)
import DHCoreHost.CheckedEnv (
    CheckOutcome (..),
    CheckedEnv,
    checkAndExtendEnv,
    checkLinearInCheckedEnv,
    extendAssumedInEnv,
    extendAssumedRowInEnv,
    formatAssumptions,
    inferInCheckedEnv,
 )
import DHCoreHost.DeclaredPremises (rederivePremises)
import DHCoreHost.Link (
    LinkedModule (..),
    LinkedOhs (..),
    bundleLinkedOhs,
    discoverOhsDeps,
    linkOhsModules,
    verifyLinkedUpstreams,
 )
import DHCoreHost.Mutate (mutate, mutateLinear, prettyTy)
import DHCoreHost.OHS (
    OhsBinding (..),
    OhsModule (..),
    OhsStats (..),
    OhsStatus (..),
    inspectOhsBytes,
    readOhsFile,
    writeOhsFile,
 )
import qualified Data.ByteString.Lazy as LBS
import Data.List (intercalate)
import Data.Maybe (isJust)
import qualified Data.Set as Set
import System.Environment (getArgs)
import System.Exit (exitFailure)

data Outcome = Passed | Failed | Skipped
    deriving (Eq)

data Mode = Plain | Mutate | Both
    deriving (Eq)

data CheckOpts = CheckOpts
    { optDeps :: ![FilePath]
    , optIncDirs :: ![FilePath]
    , optEval :: !Bool
    , optCheckLinear :: !Bool
    , optCheckPremises :: !Bool
    , optExplain :: !Bool
    , optInspect :: !Bool
    , optWriteChecked :: !(Maybe FilePath)
    , optBundle :: !(Maybe FilePath)
    , optEntries :: ![String]
    }

usage :: String
usage =
    "usage: dhcore-check [--dep UPSTREAM.ohs ...] [-I DIR ...] [-i DIR ...] [--no-eval] [--check-linear] [--check-declared-premises] [--show-assumptions] [--inspect] [--write-checked OUT.ohs] [--bundle OUT.ohs] [--entry NAME ...] FILE.ohs [plain|mutate|both]"

parseFlags :: [String] -> Either String (CheckOpts, [String])
parseFlags = go (CheckOpts [] [] True False False False False Nothing Nothing []) []
  where
    go o posRev [] =
        Right
            ( o
                { optDeps = reverse (optDeps o)
                , optIncDirs = reverse (optIncDirs o)
                , optEntries = reverse (optEntries o)
                }
            , reverse posRev
            )
    go o posRev ("--dep" : path : rest) = go o{optDeps = path : optDeps o} posRev rest
    go _ _ ["--dep"] = Left "missing argument for --dep"
    go o posRev ("-I" : dir : rest) = go o{optIncDirs = dir : optIncDirs o} posRev rest
    go _ _ ["-I"] = Left "missing argument for -I"
    go o posRev ("-i" : dir : rest) = go o{optIncDirs = dir : optIncDirs o} posRev rest
    go _ _ ["-i"] = Left "missing argument for -i"
    go o posRev (('-' : 'I' : dir@(_ : _)) : rest) = go o{optIncDirs = dir : optIncDirs o} posRev rest
    go o posRev (('-' : 'i' : dir@(_ : _)) : rest) = go o{optIncDirs = dir : optIncDirs o} posRev rest
    go o posRev ("--no-eval" : rest) = go o{optEval = False} posRev rest
    go o posRev ("--check-linear" : rest) = go o{optCheckLinear = True} posRev rest
    go o posRev ("--check-declared-premises" : rest) = go o{optCheckPremises = True} posRev rest
    go o posRev ("--show-assumptions" : rest) = go o{optExplain = True} posRev rest
    go o posRev ("--inspect" : rest) = go o{optInspect = True} posRev rest
    go o posRev ("--write-checked" : path : rest) = go o{optWriteChecked = Just path} posRev rest
    go _ _ ["--write-checked"] = Left "missing argument for --write-checked"
    go o posRev ("--bundle" : path : rest) = go o{optBundle = Just path} posRev rest
    go _ _ ["--bundle"] = Left "missing argument for --bundle"
    go o posRev ("--entry" : name : rest) = go o{optEntries = name : optEntries o} posRev rest
    go _ _ ["--entry"] = Left "missing argument for --entry"
    go _ _ (flag@('-' : _) : _) = Left ("unknown option: " ++ flag)
    go o posRev (arg : rest) = go o (arg : posRev) rest

report :: Mode -> [Outcome] -> IO ()
report mode outcomes = do
    let count x = length (filter (== x) outcomes)
    putStrLn $ case mode of
        Mutate -> show (count Passed) ++ " changed bindings rejected, " ++ show (count Failed) ++ " accepted, " ++ show (count Skipped) ++ " not changed"
        _ -> show (count Passed) ++ " checked, " ++ show (count Failed) ++ " failed, " ++ show (count Skipped) ++ " outside the subset"
    unless (count Failed == 0) exitFailure

reportLinearMut :: [Outcome] -> IO ()
reportLinearMut outcomes = do
    let count x = length (filter (== x) outcomes)
    putStrLn (show (count Passed) ++ " linear mutations rejected, " ++ show (count Failed) ++ " accepted, " ++ show (count Skipped) ++ " not changed")
    unless (count Failed == 0) exitFailure

checkRow ::
    Mode ->
    Bool ->
    Bool ->
    (CheckedEnv, [Outcome], [(Outcome, Maybe String)], [(Outcome, Maybe String)]) ->
    OhsBinding ->
    IO (CheckedEnv, [Outcome], [(Outcome, Maybe String)], [(Outcome, Maybe String)])
checkRow mode checkLin explain (env, outs, muts, linMuts) b = case ohbStatus b of
    OhsSkipped -> do
        when (mode /= Mutate) (putStrLn ("SKIP " ++ ohbName b ++ ": " ++ ohbReason b))
        pure (env, Skipped : outs, skipMut, skipLinMut)
    OhsAssumed -> case ohbType b of
        Nothing -> putStrLn ("FAIL " ++ ohbName b ++ ": assumed binding missing type in .ohs") >> exitFailure
        Just ty -> case extendAssumedInEnv env (ohbName b) ty (ohbReason b) of
            CheckScopeError err -> putStrLn ("FAIL " ++ err) >> exitFailure
            -- See Note [Assumed rows whose types do not kind-check] in "DHCoreHost.CheckedEnv".
            CheckFailed env' msg -> do
                when (mode /= Mutate) (putStrLn ("FAIL " ++ msg))
                pure (env', Failed : outs, skipMut, skipLinMut)
            CheckPassed env' _ _ -> do
                when (mode /= Mutate) (putStrLn ("SKIP " ++ ohbName b ++ " (assumed :: " ++ prettyTy ty ++ "): " ++ ohbReason b))
                pure (env', Skipped : outs, skipMut, skipLinMut)
    st -> case (ohbType b, ohbBody b) of
        (Just ty, Just expr) -> do
            let mutRes =
                    if mode == Both || mode == Mutate
                        then Just (runMut ty expr)
                        else Nothing
                linMutRes =
                    if checkLin && (mode == Both || mode == Mutate)
                        then Just (runLinMut ty expr)
                        else Nothing
            case mode of
                Mutate ->
                    let next env' =
                            let m = maybe (Skipped, Nothing) id mutRes
                                lm = maybe (Skipped, Nothing) id linMutRes
                             in fst m `seq` fst lm `seq` pure (env', Skipped : outs, m : muts, maybe linMuts (: linMuts) linMutRes)
                     in case extendAssumedRowInEnv env (ohbName b) st ty "" of
                            CheckScopeError err -> putStrLn ("FAIL " ++ err) >> exitFailure
                            CheckFailed env' _ -> next env'
                            CheckPassed env' _ _ -> next env'
                _ -> case checkAndExtendEnv env (ohbName b) st ty expr of
                    CheckScopeError err -> putStrLn ("FAIL " ++ err) >> exitFailure
                    CheckFailed env' msg -> do
                        putStrLn ("FAIL " ++ msg)
                        let muts' = maybe muts (: muts) mutRes
                            linMuts' = maybe linMuts (: linMuts) linMutRes
                        pure (env', Failed : outs, muts', linMuts')
                    CheckPassed env' mRoots mVal ->
                        if checkLin && not (checkLinearInCheckedEnv env expr ty)
                            then do
                                putStrLn ("FAIL " ++ ohbName b ++ ": linear usage check failed")
                                let muts' = maybe muts (: muts) mutRes
                                    linMuts' = maybe linMuts (: linMuts) linMutRes
                                pure (env', Failed : outs, muts', linMuts')
                            else do
                                let assumpSuffix = case mRoots of
                                        Just roots | not (Set.null roots) -> " [assumes: " ++ formatAssumptions roots ++ "]"
                                        _ -> ""
                                    linSuffix = if checkLin then " [linear]" else ""
                                putStrLn ("OK   " ++ ohbName b ++ " :: " ++ prettyTy ty ++ linSuffix ++ assumpSuffix)
                                case mVal of
                                    Just valStr -> putStrLn ("     " ++ ohbName b ++ " = " ++ valStr)
                                    Nothing -> pure ()
                                when explain $ case mRoots of
                                    Just roots -> roots `seq` putStrLn ("LOCAL ASSUMPTIONS " ++ ohbName b ++ ": " ++ formatAssumptions roots)
                                    Nothing -> pure ()
                                let muts' = maybe muts (: muts) mutRes
                                    linMuts' = maybe linMuts (: linMuts) linMutRes
                                pure (env', Passed : outs, muts', linMuts')
        _ -> putStrLn ("FAIL " ++ ohbName b ++ ": verified binding missing type or body in .ohs") >> exitFailure
  where
    skipMut = if mode == Both || mode == Mutate then (Skipped, Nothing) : muts else muts
    skipLinMut = if checkLin && (mode == Both || mode == Mutate) then (Skipped, Nothing) : linMuts else linMuts
    runMut ty original = case mutate original of
        Just changed -> case inferInCheckedEnv env changed of
            Just a | a == ty -> (Failed, Just ("MISS " ++ ohbName b ++ ": the kernel accepts the changed binding"))
            _ -> (Passed, Just ("OK   " ++ ohbName b ++ ": the kernel rejects the changed binding"))
        Nothing -> (Skipped, Nothing)
    runLinMut ty original = case mutateLinear original of
        Just changed ->
            if checkLinearInCheckedEnv env changed ty
                then (Failed, Just ("MISS " ++ ohbName b ++ ": linear usage checker accepts duplicated linear binder"))
                else
                    let tyNote = case inferInCheckedEnv env changed of
                            Just a | a == ty -> " (HasType preserved)"
                            _ -> ""
                     in (Passed, Just ("OK   " ++ ohbName b ++ ": linear usage checker rejects duplicated linear binder" ++ tyNote))
        Nothing -> (Skipped, Nothing)

main :: IO ()
main = do
    (opts, posArgs) <- parseFlags <$> getArgs >>= either (\err -> putStrLn (err ++ "\n" ++ usage) >> exitFailure) pure
    (ohsPath, mode) <- case posArgs of
        [f] -> pure (f, Plain)
        [f, "plain"] -> pure (f, Plain)
        [f, "mutate"] -> pure (f, Mutate)
        [f, "both"] -> pure (f, Both)
        _ -> putStrLn usage >> exitFailure
    when (not (null (optEntries opts)) && not (isJust (optBundle opts))) $
        putStrLn "--entry requires --bundle OUT.ohs" >> exitFailure
    when (optInspect opts && isJust (optBundle opts)) $
        putStrLn "--bundle cannot be combined with --inspect" >> exitFailure
    when (isJust (optBundle opts) && mode == Mutate) $
        putStrLn "--bundle requires kernel verification (use plain or both mode, not mutate)" >> exitFailure
    when (optCheckPremises opts && (optInspect opts || mode == Mutate)) $
        putStrLn "--check-declared-premises requires ordinary kernel verification" >> exitFailure
    if optInspect opts
        then do
            bytes <- LBS.readFile ohsPath
            case inspectOhsBytes bytes of
                Left err -> putStrLn ("invalid .ohs: " ++ err) >> exitFailure
                Right st -> do
                    putStrLn ("module: " ++ stModuleName st ++ " (ohs v" ++ show (stVersion st) ++ ", -O" ++ show (stOptLevel st) ++ ", checked=" ++ show (stKernelChecked st) ++ ")")
                    putStrLn ("target width: " ++ maybe "portable" show (stTargetWidth st))
                    putStrLn ("safe mode: " ++ stSafeMode st)
                    unless (null (stImportModules st)) $
                        putStrLn ("imports: " ++ intercalate ", " (stImportModules st))
                    putStrLn
                        ( "size: "
                            ++ show (stBytes st)
                            ++ " bytes, "
                            ++ show (stNodeCount st)
                            ++ " DAG nodes, "
                            ++ show (stDeclImportCount st + stDeclDefCount st)
                            ++ " decls ("
                            ++ show (stDeclImportCount st)
                            ++ " imports, "
                            ++ show (stDeclDefCount st)
                            ++ " defs), "
                            ++ show (stGlobalImportCount st)
                            ++ " global imports"
                        )
                    putStrLn
                        ( "bindings: "
                            ++ show (stVerifiedCount st)
                            ++ " verified, "
                            ++ show (stTransparentCount st)
                            ++ " transparent, "
                            ++ show (stAssumedCount st)
                            ++ " assumed, "
                            ++ show (stSkippedCount st)
                            ++ " skipped"
                        )
        else do
            ohs <- readOhsFile ohsPath >>= either (\err -> putStrLn ("invalid .ohs: " ++ err) >> exitFailure) pure
            when (optExplain opts) $ putStrLn ("GHC Safe Haskell mode: " ++ ohsSafeMode ohs)
            let keepBodies = optEval opts
                trackAssump = mode /= Mutate
            depMods <-
                discoverOhsDeps (optIncDirs opts) (optDeps opts) ohs
                    >>= either (\err -> putStrLn ("linking failed: " ++ err) >> exitFailure) pure
            linked <- case linkOhsModules depMods ohs of
                Left err -> putStrLn ("linking failed: " ++ err) >> exitFailure
                Right l -> pure l
            env0 <- case verifyLinkedUpstreams keepBodies (optEval opts) trackAssump linked of
                Left err -> putStrLn ("upstream kernel check failed: " ++ err) >> exitFailure
                Right e -> pure e
            putStrLn ("signature: " ++ show (length (loSig linked)) ++ " datatypes, well formed")
            unless (null (loUpstreams linked)) $ do
                let nUpMods = length (loUpstreams linked)
                    nUpBinds = sum [length (lmBindings u) | u <- loUpstreams linked]
                putStrLn ("upstreams: " ++ show nUpMods ++ " modules verified (" ++ show nUpBinds ++ " bindings)")
            (_, plainRev, mutRev, linMutRev) <- foldM (checkRow mode (optCheckLinear opts) (optExplain opts)) (env0, [], [], []) (lmBindings (loTarget linked))
            when (mode /= Mutate) (report mode plainRev)
            when (optCheckPremises opts) $
                case rederivePremises linked of
                    Left err -> putStrLn err >> exitFailure
                    Right results -> mapM_ putStrLn results
            when (mode == Both || mode == Mutate) $ do
                let results = reverse mutRev
                mapM_ (maybe (pure ()) putStrLn . snd) results
                report Mutate (map fst results)
                when (optCheckLinear opts) $ do
                    let lresults = reverse linMutRev
                    mapM_ (maybe (pure ()) putStrLn . snd) lresults
                    reportLinearMut (map fst lresults)
            case optWriteChecked opts of
                Nothing -> pure ()
                Just outPath -> do
                    writeOhsFile outPath ohs{ohsKernelChecked = mode /= Mutate}
                    putStrLn ("WROTE checked .ohs -> " ++ outPath)
            case optBundle opts of
                Nothing -> pure ()
                Just outPath -> do
                    bundled <- case bundleLinkedOhs True (optEntries opts) linked of
                        Left err -> putStrLn ("bundling failed: " ++ err) >> exitFailure
                        Right b -> pure b
                    writeOhsFile outPath bundled
                    putStrLn
                        ( "BUNDLED "
                            ++ ohsModuleName bundled
                            ++ " -> "
                            ++ outPath
                            ++ " ("
                            ++ show (length (ohsDecls bundled))
                            ++ " decls, "
                            ++ show (length (ohsBindings bundled))
                            ++ " bindings)"
                        )
