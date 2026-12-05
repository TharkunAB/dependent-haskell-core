{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Standalone kernel verifier for binary @.ohs@ module artifacts.

Usage: @dhcore-check [--dep UPSTREAM.ohs ...] [--no-eval] [--show-assumptions] [--inspect] [--write-checked OUT.ohs] FILE.ohs [plain|mutate|both]@

This executable links only the verified kernel ("DHCore.Dep.*") and the
GHC-free host modules ("DHCoreHost.OHS", "DHCoreHost.CheckedEnv",
"DHCoreHost.Link", "DHCoreHost.Mutate"). It never links @-package ghc@ and
never trusts the advisory 'ohsKernelChecked' flag stored on disk.
-}
module Main (main) where

import Control.Monad (foldM, unless, when)
import DHCoreHost.CheckedEnv (
    CheckOutcome (..),
    CheckedEnv,
    checkAndExtendEnv,
    extendAssumedInEnv,
    extendAssumedRowInEnv,
    formatAssumptions,
    inferInCheckedEnv,
    initCheckedEnv,
    toCheckedOhs,
 )
import DHCoreHost.Link (
    LinkedModule (..),
    LinkedOhs (..),
    linkOhsModules,
    verifyLinkedUpstreams,
 )
import DHCoreHost.Mutate (mutate, prettyTy)
import DHCoreHost.OHS (
    OhsBinding (..),
    OhsImport (..),
    OhsModule (..),
    OhsStats (..),
    OhsStatus (..),
    inspectOhsBytes,
    ohsFingerprint,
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
    , optEval :: !Bool
    , optExplain :: !Bool
    , optInspect :: !Bool
    , optWriteChecked :: !(Maybe FilePath)
    }

parseFlags :: [String] -> (CheckOpts, [String])
parseFlags = go (CheckOpts [] True False False Nothing)
  where
    go o ("--dep" : path : rest) = go o{optDeps = path : optDeps o} rest
    go o ("--no-eval" : rest) = go o{optEval = False} rest
    go o ("--show-assumptions" : rest) = go o{optExplain = True} rest
    go o ("--inspect" : rest) = go o{optInspect = True} rest
    go o ("--write-checked" : path : rest) = go o{optWriteChecked = Just path} rest
    go o pos = (o{optDeps = reverse (optDeps o)}, pos)

report :: Mode -> [Outcome] -> IO ()
report mode outcomes = do
    let count x = length (filter (== x) outcomes)
    putStrLn $ case mode of
        Mutate -> show (count Passed) ++ " changed bindings rejected, " ++ show (count Failed) ++ " accepted, " ++ show (count Skipped) ++ " not changed"
        _ -> show (count Passed) ++ " checked, " ++ show (count Failed) ++ " failed, " ++ show (count Skipped) ++ " outside the subset"
    unless (count Failed == 0) exitFailure

checkRow ::
    Mode ->
    Bool ->
    (CheckedEnv, [Outcome], [(Outcome, Maybe String)], [OhsBinding]) ->
    OhsBinding ->
    IO (CheckedEnv, [Outcome], [(Outcome, Maybe String)], [OhsBinding])
checkRow mode explain (env, outs, muts, outBinds) b = case ohbStatus b of
    OhsSkipped -> do
        when (mode /= Mutate) (putStrLn ("SKIP " ++ ohbName b ++ ": " ++ ohbReason b))
        pure (env, Skipped : outs, skipMut, b : outBinds)
    OhsAssumed -> case ohbType b of
        Nothing -> putStrLn ("FAIL " ++ ohbName b ++ ": assumed binding missing type in .ohs") >> exitFailure
        Just ty -> case extendAssumedInEnv env (ohbName b) ty (ohbReason b) of
            CheckScopeError err -> putStrLn ("FAIL " ++ err) >> exitFailure
            -- See Note [Assumed rows whose types do not kind-check] in "DHCoreHost.CheckedEnv".
            CheckFailed env' msg -> do
                when (mode /= Mutate) (putStrLn ("FAIL " ++ msg))
                pure (env', Failed : outs, skipMut, b : outBinds)
            CheckPassed env' _ _ -> do
                when (mode /= Mutate) (putStrLn ("SKIP " ++ ohbName b ++ " (assumed :: " ++ prettyTy ty ++ "): " ++ ohbReason b))
                pure (env', Skipped : outs, skipMut, b : outBinds)
    st -> case (ohbType b, ohbBody b) of
        (Just ty, Just expr) -> do
            let mutRes =
                    if mode == Both || mode == Mutate
                        then Just (runMut ty expr)
                        else Nothing
            case mode of
                Mutate ->
                    let next env' =
                            let m = maybe (Skipped, Nothing) id mutRes
                             in fst m `seq` pure (env', Skipped : outs, m : muts, b : outBinds)
                     in case extendAssumedRowInEnv env (ohbName b) st ty "" of
                            CheckScopeError err -> putStrLn ("FAIL " ++ err) >> exitFailure
                            CheckFailed env' _ -> next env'
                            CheckPassed env' _ _ -> next env'
                _ -> case checkAndExtendEnv env (ohbName b) st ty expr of
                    CheckScopeError err -> putStrLn ("FAIL " ++ err) >> exitFailure
                    CheckFailed env' msg -> do
                        putStrLn ("FAIL " ++ msg)
                        let muts' = maybe muts (: muts) mutRes
                            failedBind = b{ohbStatus = OhsAssumed, ohbBody = Nothing, ohbReason = msg}
                        pure (env', Failed : outs, muts', failedBind : outBinds)
                    CheckPassed env' mRoots mVal -> do
                        let assumpSuffix = case mRoots of
                                Just roots | not (Set.null roots) -> " [assumes: " ++ formatAssumptions roots ++ "]"
                                _ -> ""
                        putStrLn ("OK   " ++ ohbName b ++ " :: " ++ prettyTy ty ++ assumpSuffix)
                        case mVal of
                            Just valStr -> putStrLn ("     " ++ ohbName b ++ " = " ++ valStr)
                            Nothing -> pure ()
                        when explain $ case mRoots of
                            Just roots -> roots `seq` putStrLn ("LOCAL ASSUMPTIONS " ++ ohbName b ++ ": " ++ formatAssumptions roots)
                            Nothing -> pure ()
                        let muts' = maybe muts (: muts) mutRes
                        pure (env', Passed : outs, muts', b : outBinds)
        _ -> putStrLn ("FAIL " ++ ohbName b ++ ": verified binding missing type or body in .ohs") >> exitFailure
  where
    skipMut = if mode == Both || mode == Mutate then (Skipped, Nothing) : muts else muts
    runMut ty original = case mutate original of
        Just changed -> case inferInCheckedEnv env changed of
            Just a | a == ty -> (Failed, Just ("MISS " ++ ohbName b ++ ": the kernel accepts the changed binding"))
            _ -> (Passed, Just ("OK   " ++ ohbName b ++ ": the kernel rejects the changed binding"))
        Nothing -> (Skipped, Nothing)

main :: IO ()
main = do
    (opts, posArgs) <- parseFlags <$> getArgs
    (ohsPath, mode) <- case posArgs of
        [f] -> pure (f, Plain)
        [f, "plain"] -> pure (f, Plain)
        [f, "mutate"] -> pure (f, Mutate)
        [f, "both"] -> pure (f, Both)
        _ ->
            putStrLn "usage: dhcore-check [--dep UPSTREAM.ohs ...] [--no-eval] [--show-assumptions] [--inspect] [--write-checked OUT.ohs] FILE.ohs [plain|mutate|both]"
                >> exitFailure
    if optInspect opts
        then do
            bytes <- LBS.readFile ohsPath
            case inspectOhsBytes bytes of
                Left err -> putStrLn ("invalid .ohs: " ++ err) >> exitFailure
                Right st -> do
                    putStrLn ("module: " ++ stModuleName st ++ " (ohs v" ++ show (stVersion st) ++ ", -O" ++ show (stOptLevel st) ++ ", checked=" ++ show (stKernelChecked st) ++ ")")
                    putStrLn ("safe mode: " ++ stSafeMode st)
                    unless (null (stImports st)) $
                        putStrLn ("imports: " ++ intercalate ", " [oiModule i ++ "@" ++ show (oiFingerprint i) | i <- stImports st])
                    putStrLn
                        ( "size: "
                            ++ show (stBytes st)
                            ++ " bytes, "
                            ++ show (stNodeCount st)
                            ++ " DAG nodes, "
                            ++ show (stDeclCount st)
                            ++ " decls"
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
            let keepBodies = optEval opts || isJust (optWriteChecked opts)
                trackAssump = mode /= Mutate
            (env0, targetBinds, outImports) <-
                if null (optDeps opts) && null (ohsImports ohs)
                    then case initCheckedEnv keepBodies (optEval opts) trackAssump (ohsSig ohs) of
                        Left err -> putStrLn ("kernel check failed: " ++ err) >> exitFailure
                        Right e -> do
                            putStrLn ("signature: " ++ show (length (ohsSig ohs)) ++ " datatypes, well formed")
                            pure (e, ohsBindings ohs, ohsImports ohs)
                    else do
                        depMods <-
                            mapM
                                (\p -> readOhsFile p >>= either (\err -> putStrLn ("invalid --dep .ohs (" ++ p ++ "): " ++ err) >> exitFailure) pure)
                                (optDeps opts)
                        linked <- case linkOhsModules depMods ohs of
                            Left err -> putStrLn ("linking failed: " ++ err) >> exitFailure
                            Right l -> pure l
                        envUp <- case verifyLinkedUpstreams keepBodies (optEval opts) trackAssump linked of
                            Left err -> putStrLn ("upstream kernel check failed: " ++ err) >> exitFailure
                            Right e -> pure e
                        let nUpMods = length (loUpstreams linked)
                            nUpBinds = sum [length (lmBindings u) | u <- loUpstreams linked]
                        putStrLn ("signature: " ++ show (length (loSig linked)) ++ " datatypes, well formed")
                        putStrLn ("upstreams: " ++ show nUpMods ++ " modules verified (" ++ show nUpBinds ++ " bindings)")
                        pure (envUp, lmBindings (loTarget linked), [OhsImport (ohsModuleName m) (ohsFingerprint m) | m <- depMods])
            (envFinal, plainRev, mutRev, outBindsRev) <- foldM (checkRow mode (optExplain opts)) (env0, [], [], []) targetBinds
            when (mode /= Mutate) (report mode plainRev)
            when (mode == Both || mode == Mutate) $ do
                let results = reverse mutRev
                mapM_ (maybe (pure ()) putStrLn . snd) results
                report Mutate (map fst results)
            case optWriteChecked opts of
                Nothing -> pure ()
                Just outPath -> do
                    let checkedOhs =
                            toCheckedOhs
                                envFinal
                                (ohsModuleName ohs)
                                (ohsOptLevel ohs)
                                (ohsSafeMode ohs)
                                outImports
                                (reverse outBindsRev)
                    writeOhsFile outPath checkedOhs
                    putStrLn ("WROTE checked .ohs -> " ++ outPath)
