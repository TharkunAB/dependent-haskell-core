{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE LambdaCase #-}

{- | Standalone GHC-free compiler and evaluator from verified @.ohs@ artifacts
to MicroHs combinators (@.comb@ @v8.4@ and Combinate JSON) and Chris Barker's
Iota calculus.

Usage:
  @dhcore-comb [--dep UPSTREAM.ohs ...] [--entry NAME] [--format comb|json|iota|sexp|eval] [--fuel N] [--list] [-o OUT] FILE.ohs@

This executable validates every @.ohs@ artifact (including any @--dep@ upstream
modules) from scratch using the GHC-free "DHCore.Dep.*" kernel,
"DHCoreHost.Link", and "DHCoreHost.CheckedEnv", ignoring the advisory
'ohsKernelChecked' flag on disk. It never links @-package ghc@.
-}
module Main (main) where

import Control.Monad (foldM, unless)
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (evalRTerm)
import DHCore.Dep.Sig (Sig)
import DHCoreHost.CheckedEnv (
    CheckOutcome (..),
    CheckedEntry (..),
    CheckedEnv,
    checkAndExtendEnv,
    checkedEnvEntries,
    checkedEnvSig,
    extendAssumedInEnv,
    initCheckedEnv,
 )
import DHCoreHost.Combinators (
    CombEvalResult (..),
    CombModule (..),
    compileCheckedEntry,
    emitCombV84,
    emitCombinateJson,
    evalComb,
    matchCombRTerm,
    readCombBool,
    readCombNat,
 )
import DHCoreHost.Iota (
    IotaEvalResult (..),
    IotaStats (..),
    combModuleToIota,
    encodeIotaBits,
    encodeIotaSexp,
    evalIota,
    iotaStats,
    matchIotaRTerm,
    readIotaBool,
    readIotaNat,
 )
import DHCoreHost.Link (checkLinkedOhs)
import DHCoreHost.OHS (
    OhsBinding (..),
    OhsModule (..),
    OhsStatus (..),
    readOhsFile,
 )
import Data.Nat.Dependent (Nat (..))
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)

data OutputFormat
    = FmtComb
    | FmtJson
    | FmtIota
    | FmtSexp
    | FmtEval
    deriving (Eq, Show)

data CombOpts = CombOpts
    { optDeps :: ![FilePath]
    , optEntry :: !(Maybe String)
    , optFormat :: !OutputFormat
    , optOutput :: !(Maybe FilePath)
    , optFuel :: !Int
    , optList :: !Bool
    , optInput :: !(Maybe FilePath)
    }

defaultOpts :: CombOpts
defaultOpts =
    CombOpts
        { optDeps = []
        , optEntry = Nothing
        , optFormat = FmtComb
        , optOutput = Nothing
        , optFuel = 2000000
        , optList = False
        , optInput = Nothing
        }

usage :: String
usage =
    "usage: dhcore-comb [--dep UPSTREAM.ohs ...] [--entry NAME] [--format comb|json|iota|sexp|eval] [--fuel N] [--list] [-o OUT] FILE.ohs"

parseArgs :: [String] -> Either String CombOpts
parseArgs = go defaultOpts
  where
    go o [] = Right o{optDeps = reverse (optDeps o)}
    go o ("--dep" : depPath : rest) = go o{optDeps = depPath : optDeps o} rest
    go o ("--entry" : name : rest) = go o{optEntry = Just name} rest
    go o ("--format" : fmt : rest) = case parseFmt fmt of
        Left err -> Left err
        Right f -> go o{optFormat = f} rest
    go o ("-o" : path : rest) = go o{optOutput = Just path} rest
    go o ("--output" : path : rest) = go o{optOutput = Just path} rest
    go o ("--fuel" : nStr : rest) = case reads nStr of
        [(n, "")] | n > 0 -> go o{optFuel = n} rest
        _ -> Left ("invalid --fuel value: " ++ nStr)
    go o ("--list" : rest) = go o{optList = True} rest
    go _ (flag@('-' : _) : _) = Left ("unknown option: " ++ flag)
    go o (path : rest) = case optInput o of
        Nothing -> go o{optInput = Just path} rest
        Just prev -> Left ("unexpected extra positional argument: " ++ path ++ " (already have " ++ prev ++ ")")

    parseFmt = \case
        "comb" -> Right FmtComb
        "json" -> Right FmtJson
        "iota" -> Right FmtIota
        "sexp" -> Right FmtSexp
        "eval" -> Right FmtEval
        other -> Left ("unsupported --format: " ++ other ++ " (expected comb|json|iota|sexp|eval)")

die :: String -> IO a
die msg = hPutStrLn stderr ("dhcore-comb: " ++ msg) >> exitFailure

intToNat :: Int -> Nat
intToNat = go Zero
  where
    go acc n
        | n <= 0 = acc
        | otherwise = go (Succ acc) (n - 1)

-- | Validate every binding of an 'OhsModule' from scratch via 'CheckedEnv'.
validateOhsModule :: OhsModule -> Either String CheckedEnv
validateOhsModule ohs = do
    env0 <- initCheckedEnv True False False (ohsSig ohs)
    foldM checkBinding env0 (ohsBindings ohs)
  where
    checkBinding env b = case ohbStatus b of
        OhsSkipped -> Right env
        OhsAssumed -> case ohbType b of
            Nothing -> Left (ohbName b ++ ": assumed binding missing type in .ohs")
            Just ty -> case extendAssumedInEnv env (ohbName b) ty (ohbReason b) of
                CheckPassed env' _ _ -> Right env'
                CheckFailed _ e -> Left e
                CheckScopeError e -> Left e
        st -> case (ohbType b, ohbBody b) of
            (Just ty, Just expr) -> case checkAndExtendEnv env (ohbName b) st ty expr of
                CheckScopeError err -> Left err
                CheckFailed _ msg -> Left msg
                CheckPassed env' _ _ -> Right env'
            _ -> Left (ohbName b ++ ": verified binding missing type or body in .ohs")

chooseEntry :: String -> Maybe String -> CheckedEnv -> Either String String
chooseEntry modName (Just name) env =
    let names = [ceName e | e <- checkedEnvEntries env]
        qual = modName ++ "." ++ name
     in if name `elem` names
            then Right name
            else
                if qual `elem` names
                    then Right qual
                    else Right name
chooseEntry modName Nothing env =
    let verifiedNames =
            [ ceName e
            | e <- checkedEnvEntries env
            , ceStatus e == OhsVerified || ceStatus e == OhsTransparent
            ]
        qualMain = modName ++ ".main"
     in if "main" `elem` verifiedNames
            then Right "main"
            else
                if qualMain `elem` verifiedNames
                    then Right qualMain
                    else case reverse verifiedNames of
                        (lastName : _) -> Right lastName
                        [] -> Left "no verified bindings found in .ohs artifact"

writeOutput :: Maybe FilePath -> String -> IO ()
writeOutput Nothing text = putStr text
writeOutput (Just outPath) text = writeFile outPath text

runEvalReport :: Int -> Sig -> String -> CombModule -> RTerm -> IO (Either String String)
runEvalReport fuel sig entryName combMod closedRTerm = do
    let rtermFuel = min 50000 fuel
        rtermRes = evalRTerm (intToNat rtermFuel) closedRTerm
    rtermVal <- case rtermRes of
        Nothing -> pure (Left ("evalRTerm ran out of fuel (" ++ show rtermFuel ++ " steps)"))
        Just v -> pure (Right v)
    case rtermVal of
        Left err -> pure (Left err)
        Right expected -> do
            let combEv = evalComb fuel combMod
                combMatch = matchCombRTerm fuel sig combMod expected
                combBool = readCombBool fuel combMod
                combNat = readCombNat fuel combMod
                iotaComp = combModuleToIota combMod
            case (combEv, combMatch) of
                (Left err, _) -> pure (Left ("evalComb failed: " ++ err))
                (_, Left err) -> pure (Left ("matchCombRTerm failed: " ++ err))
                (Right cev, Right (combOk, combMatchSteps)) -> do
                    let headerLines =
                            [ "entry:     " ++ entryName
                            , "defs:      " ++ show (length (cmDefs combMod))
                            , "evalRTerm: " ++ show expected
                            , "evalComb:  "
                                ++ show (cerValue cev)
                                ++ " ("
                                ++ show (cerSteps cev)
                                ++ " whnf steps, match="
                                ++ show combOk
                                ++ " in "
                                ++ show combMatchSteps
                                ++ " steps)"
                                ++ formatScottReadout combBool combNat
                            ]
                    case iotaComp of
                        Left iotaErr -> do
                            let report = unlines (headerLines ++ ["evalIota:  skipped (" ++ iotaErr ++ ")"])
                            if combOk
                                then pure (Right report)
                                else pure (Left ("mismatch between evalRTerm and evalComb\n" ++ report))
                        Right tree -> do
                            let st = iotaStats tree
                                iotaEv = evalIota fuel tree
                                iotaMatch = matchIotaRTerm fuel sig tree expected
                                iotaBool = readIotaBool fuel tree
                                iotaNat = readIotaNat fuel tree
                            case (iotaEv, iotaMatch) of
                                (Left err, _) -> pure (Left ("evalIota failed: " ++ err))
                                (_, Left err) -> pure (Left ("matchIotaRTerm failed: " ++ err))
                                (Right iev, Right (iotaOk, iotaMatchSteps)) -> do
                                    let iotaLines =
                                            [ "iotaTree:  "
                                                ++ show (isIotaLeaves st)
                                                ++ " ι leaves, "
                                                ++ show (isAppNodes st)
                                                ++ " apps, depth "
                                                ++ show (isDepth st)
                                            , "evalIota:  "
                                                ++ ierHead iev
                                                ++ " ("
                                                ++ show (ierSteps iev)
                                                ++ " whnf steps, match="
                                                ++ show iotaOk
                                                ++ " in "
                                                ++ show iotaMatchSteps
                                                ++ " steps)"
                                                ++ formatScottReadout iotaBool iotaNat
                                            , "status:    " ++ if combOk && iotaOk then "AGREE" else "MISMATCH"
                                            ]
                                        report = unlines (headerLines ++ iotaLines)
                                    if combOk && iotaOk
                                        then pure (Right report)
                                        else pure (Left ("differential check failed\n" ++ report))

formatScottReadout ::
    Either String (Maybe Bool, Int) ->
    Either String (Maybe Int, Int) ->
    String
formatScottReadout mBool mNat =
    let bPart = case mBool of
            Right (Just b, _) -> " [Scott Bool=" ++ show b ++ "]"
            _ -> ""
        nPart = case mNat of
            Right (Just n, _) -> " [Scott Nat=" ++ show n ++ "]"
            _ -> ""
     in bPart ++ nPart

main :: IO ()
main = do
    opts <- case parseArgs <$> getArgs of
        io -> io >>= either (\e -> die (e ++ "\n" ++ usage)) pure
    ohsPath <- case optInput opts of
        Nothing -> die ("missing FILE.ohs\n" ++ usage)
        Just p -> pure p
    ohs <- readOhsFile ohsPath >>= either (\e -> die ("invalid .ohs: " ++ e)) pure
    env <-
        if null (optDeps opts) && null (ohsImports ohs)
            then either (\e -> die ("kernel verification failed: " ++ e)) pure (validateOhsModule ohs)
            else do
                depMods <-
                    mapM
                        (\p -> readOhsFile p >>= either (\e -> die ("invalid --dep .ohs (" ++ p ++ "): " ++ e)) pure)
                        (optDeps opts)
                either (\e -> die ("linked kernel verification failed: " ++ e)) (pure . snd) (checkLinkedOhs True False False depMods ohs)
    if optList opts
        then do
            let rows =
                    [ ceName e ++ " (" ++ show (ceStatus e) ++ ")"
                    | e <- checkedEnvEntries env
                    ]
            writeOutput (optOutput opts) (unlines rows)
        else do
            entryName <- either die pure (chooseEntry (ohsModuleName ohs) (optEntry opts) env)
            (combMod, closedRTerm) <- either die pure (compileCheckedEntry env entryName)
            case optFormat opts of
                FmtComb -> do
                    out <- either die pure (emitCombV84 combMod)
                    writeOutput (optOutput opts) (out ++ "\n")
                FmtJson -> do
                    out <- either die pure (emitCombinateJson combMod)
                    writeOutput (optOutput opts) (out ++ "\n")
                FmtIota -> do
                    tree <- either die pure (combModuleToIota combMod)
                    writeOutput (optOutput opts) (encodeIotaBits tree ++ "\n")
                FmtSexp -> do
                    tree <- either die pure (combModuleToIota combMod)
                    writeOutput (optOutput opts) (encodeIotaSexp tree ++ "\n")
                FmtEval -> do
                    let sig = checkedEnvSig env
                    res <- runEvalReport (optFuel opts) sig entryName combMod closedRTerm
                    case res of
                        Left err -> die err
                        Right report -> do
                            unless (null report) (writeOutput (optOutput opts) report)
