{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Standalone GHC-free compiler and evaluator from verified @.ohs@ artifacts
to MicroHs combinators (@.comb@ @v8.4@, @eval.c@-printable @comb-print@, and
Combinate JSON) and Chris Barker's Iota calculus (raw, single-@ι@ halt-wrapped,
and total two-normal-form wrapped).

Usage:
  @dhcore-comb [--verified] [--superopt] [--cert iota|blc|blc-opt|zeta|kappa|rho|system-t|hilbert|lf|auto|auto-tier|auto-size] [--wrap raw|halt|total] [--dep UPSTREAM.ohs ...] [-I DIR ...] [-i DIR ...] [--entry NAME] [--format comb|comb-print|json|iota|blc|blc-opt|bin|sexp|eval] [--fuel N] [--list] [-o OUT] FILE.ohs@

This executable validates every @.ohs@ artifact (including any @--dep@ upstream
modules) from scratch using the GHC-free "DHCore.Dep.*" kernel,
"DHCoreHost.Link", and "DHCoreHost.CheckedEnv", ignoring the advisory
'ohsKernelChecked' flag on disk. With @--verified@, compilation runs directly
through the kernel-proved "DHCore.Dep.Comb" pipeline ('compileCheckedMhs',
'compileCheckedIota', 'compileCheckedIotaHalt', 'compileCheckedIotaTotal')
over an assumption-free 'CheckedDefs Complete' environment and the
'decidePureRTerm'-certified literal-free fragment. It never links @-package ghc@.
-}
module Main (main) where

import Control.Monad (unless)
import DHCore.Dep.Check (CheckRoles, checkedRolesOf, wfSig)
import DHCore.Dep.Comb (
    VerifiedIota (..),
    VerifiedIotaHalt (..),
    VerifiedIotaTotal (..),
    VerifiedMhs (..),
    compileCheckedIota,
    compileCheckedIotaHalt,
    compileCheckedIotaTotal,
    compileCheckedMhs,
    compileIota,
    compileIotaHalt,
    compileIotaTotal,
    compileMhs,
    decidePureRTerm,
 )
import qualified DHCore.Dep.Comb.Syntax as KComb
import DHCore.Dep.Env (
    CheckedDefs (..),
    CheckedExt (..),
    EnvMode (Complete),
    TransparentExt (..),
    extendCheckedIn,
    extendTransparentIn,
 )
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (eraseTerm (..), evalRTerm)
import DHCore.Dep.Force (derivSize, runtimeTypeSize, wfSigSize)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as IC
import DHCore.Dep.LocalContext (WfCtx (..))
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Syntax (Expr, Ty)
import DHCore.Dep.Typing (HasType)
import DHCoreHost.BLC (
    BLCEvalResult (..),
    BLCStats (..),
    BLCTerm,
    CertMode (..),
    SuperoptEntryResult (..),
    blcStats,
    certModeName,
    checkClosedBLC,
    compileAndVerifySystemTEntry,
    encodeBLCString,
    evalBLC,
    formatAutoModeReport,
    formatHilbertCertReport,
    formatSystemTReport,
    lowerToOnePointBits,
    matchBLCRTerm,
    packBitstream,
    parseCertMode,
    readBLCBool,
    readBLCNat,
    rtermToBLC,
    rtermToBLCOpt,
    superoptCheckedEntry,
    superoptHostRTerm,
 )
import DHCoreHost.CheckedEnv (
    CheckedEntry (..),
    CheckedEnv,
    checkedEnvEntries,
    checkedEnvSig,
    closeOpaqueCheckedEntry,
 )
import DHCoreHost.Combinators (
    CombEvalResult (..),
    CombModule (..),
    compileCheckedEntry,
    emitCombV84,
    emitCombV84Print,
    emitCombinateJson,
    evalComb,
    fromKernelCombTerm,
    matchCombRTerm,
    readCombBool,
    readCombNat,
 )
import DHCoreHost.Iota (
    Iota,
    IotaEvalResult (..),
    IotaStats (..),
    combModuleToIota,
    encodeIotaBits,
    encodeIotaSexp,
    evalIota,
    fromKernelIotaTerm,
    iotaStats,
    matchIotaRTerm,
    readIotaBool,
    readIotaNat,
    wrapIotaHalt,
    wrapIotaTotal,
 )
import DHCoreHost.LFDagExport (
    exportAndVerifyOhsEntry,
    exportAndVerifySuperoptOhsEntry,
    formatLFDagReport,
 )
import DHCoreHost.Link (checkLinkedOhs, discoverOhsDeps)
import DHCoreHost.OHS (
    OhsModule (..),
    OhsStatus (..),
    readOhsFile,
 )
import DHCoreHost.TierBatch (checkOpaqueTierBatch, formatTierBatch)
import qualified Data.ByteString as BS
import Data.Kind (Type)
import Data.List (stripPrefix)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr, stdout)

data OutputFormat
    = FmtComb
    | FmtCombPrint
    | FmtJson
    | FmtIota
    | FmtBLC
    | FmtBLCOpt
    | FmtBin
    | FmtSexp
    | FmtEval
    deriving (Eq, Show)

data IotaWrap
    = WrapRaw
    | WrapHalt
    | WrapTotal
    deriving (Eq, Show)

data CombOpts = CombOpts
    { optDeps :: ![FilePath]
    , optIncDirs :: ![FilePath]
    , optEntry :: !(Maybe String)
    , optFormat :: !OutputFormat
    , optFormatExplicit :: !Bool
    , optCert :: !CertMode
    , optWrap :: !IotaWrap
    , optVerified :: !Bool
    , optSuperopt :: !Bool
    , optOutput :: !(Maybe FilePath)
    , optFuel :: !Int
    , optList :: !Bool
    , optInput :: !(Maybe FilePath)
    }

defaultOpts :: CombOpts
defaultOpts =
    CombOpts
        { optDeps = []
        , optIncDirs = []
        , optEntry = Nothing
        , optFormat = FmtComb
        , optFormatExplicit = False
        , optCert = CertIota
        , optWrap = WrapRaw
        , optVerified = False
        , optSuperopt = False
        , optOutput = Nothing
        , optFuel = 2000000
        , optList = False
        , optInput = Nothing
        }

usage :: String
usage =
    "usage: dhcore-comb [--verified] [--superopt] [--cert iota|blc|blc-opt|zeta|kappa|rho|system-t|hilbert|lf|auto|auto-tier|auto-size] [--wrap raw|halt|total] [--dep UPSTREAM.ohs ...] [-I DIR ...] [-i DIR ...] [--entry NAME] [--format comb|comb-print|json|iota|blc|blc-opt|bin|sexp|eval] [--fuel N] [--list] [-o OUT] FILE.ohs"

parseArgs :: [String] -> Either String CombOpts
parseArgs = go defaultOpts
  where
    go o [] = Right o{optDeps = reverse (optDeps o), optIncDirs = reverse (optIncDirs o)}
    go o ("--verified" : rest) = go o{optVerified = True} rest
    go o ("--superopt" : rest) = go o{optSuperopt = True} rest
    go o ("--cert" : c : rest) = case parseCertMode c of
        Left err -> Left err
        Right cm -> go o{optCert = cm} rest
    go _ ["--cert"] = Left "missing argument for --cert"
    go o (arg : rest)
        | Just c <- stripPrefix "--cert=" arg = case parseCertMode c of
            Left err -> Left err
            Right cm -> go o{optCert = cm} rest
    go o ("--wrap" : w : rest) = case parseWrap w of
        Left err -> Left err
        Right wrapMode -> go o{optWrap = wrapMode} rest
    go o ("--dep" : depPath : rest) = go o{optDeps = depPath : optDeps o} rest
    go _ ["--dep"] = Left "missing argument for --dep"
    go o ("-I" : dir : rest) = go o{optIncDirs = dir : optIncDirs o} rest
    go _ ["-I"] = Left "missing argument for -I"
    go o ("-i" : dir : rest) = go o{optIncDirs = dir : optIncDirs o} rest
    go _ ["-i"] = Left "missing argument for -i"
    go o (('-' : 'I' : dir@(_ : _)) : rest) = go o{optIncDirs = dir : optIncDirs o} rest
    go o (('-' : 'i' : dir@(_ : _)) : rest) = go o{optIncDirs = dir : optIncDirs o} rest
    go o ("--entry" : name : rest) = go o{optEntry = Just name} rest
    go _ ["--entry"] = Left "missing argument for --entry"
    go o ("--format" : fmt : rest) = case parseFmt fmt of
        Left err -> Left err
        Right f -> go o{optFormat = f, optFormatExplicit = True} rest
    go _ ["--format"] = Left "missing argument for --format"
    go o ("-o" : path : rest) = go o{optOutput = Just path} rest
    go _ ["-o"] = Left "missing argument for -o"
    go o ("--output" : path : rest) = go o{optOutput = Just path} rest
    go _ ["--output"] = Left "missing argument for --output"
    go o ("--fuel" : nStr : rest) = case reads nStr of
        [(n, "")] | n > 0 -> go o{optFuel = n} rest
        _ -> Left ("invalid --fuel value: " ++ nStr)
    go _ ["--fuel"] = Left "missing argument for --fuel"
    go o ("--list" : rest) = go o{optList = True} rest
    go _ (flag@('-' : _) : _) = Left ("unknown option: " ++ flag)
    go o (path : rest) = case optInput o of
        Nothing -> go o{optInput = Just path} rest
        Just prev -> Left ("unexpected extra positional argument: " ++ path ++ " (already have " ++ prev ++ ")")

    parseFmt = \case
        "comb" -> Right FmtComb
        "comb-print" -> Right FmtCombPrint
        "json" -> Right FmtJson
        "iota" -> Right FmtIota
        "blc" -> Right FmtBLC
        "blc-opt" -> Right FmtBLCOpt
        "bin" -> Right FmtBin
        "sexp" -> Right FmtSexp
        "eval" -> Right FmtEval
        other -> Left ("unsupported --format: " ++ other ++ " (expected comb|comb-print|json|iota|blc|blc-opt|bin|sexp|eval)")

    parseWrap = \case
        "raw" -> Right WrapRaw
        "halt" -> Right WrapHalt
        "total" -> Right WrapTotal
        other -> Left ("unsupported --wrap: " ++ other ++ " (expected raw|halt|total)")

die :: String -> IO a
die msg = hPutStrLn stderr ("dhcore-comb: " ++ msg) >> exitFailure

intToNat :: Int -> Nat
intToNat = go Zero
  where
    go acc n
        | n <= 0 = acc
        | otherwise = go (Succ acc) (n - 1)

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

writeBinaryOutput :: Maybe FilePath -> BS.ByteString -> IO ()
writeBinaryOutput Nothing bs = BS.hPut stdout bs
writeBinaryOutput (Just outPath) bs = BS.writeFile outPath bs

-- ---------------------------------------------------------------------------
-- Verified kernel compilation bridge (CheckedDefs Complete -> DHCore.Dep.Comb)
-- ---------------------------------------------------------------------------

type VerifiedScope :: Sig -> Type
data VerifiedScope sig where
    VerifiedScope ::
        forall (sig :: Sig) (n :: Nat).
        Is n ->
        foreach (g :: IC.Context n) ->
        WfCtx sig (IC.forgetContext g) ->
        CheckedDefs Complete sig (IC.forgetContext g) ->
        VerifiedScope sig

data CompiledArtifacts = CompiledArtifacts
    { caPipeline :: !String
    , caCombMod :: !CombModule
    , caIotaRaw :: Either String Iota
    , caIotaHalt :: Either String Iota
    , caIotaTotal :: Either String Iota
    , caClosedRTerm :: !RTerm
    , caSuperoptBLC :: !(Maybe (BLCTerm, Int, Int, Int))
    , caTierBatch :: Maybe (Either String String)
    }

compileHostArtifacts :: CheckedEnv -> String -> Either String CompiledArtifacts
compileHostArtifacts env entryName = do
    (combMod, closedRTerm) <- compileCheckedEntry env entryName
    let rawTree = combModuleToIota combMod
    pure
        CompiledArtifacts
            { caPipeline = "host (DHCoreHost.Combinators)"
            , caCombMod = combMod
            , caIotaRaw = rawTree
            , caIotaHalt = wrapIotaHalt <$> rawTree
            , caIotaTotal = wrapIotaTotal <$> rawTree
            , caClosedRTerm = closedRTerm
            , caSuperoptBLC = Nothing
            , caTierBatch = Nothing
            }

compileSuperoptArtifacts :: Bool -> CheckedEnv -> String -> Either String CompiledArtifacts
compileSuperoptArtifacts isVerified env entryName = do
    ser <- superoptCheckedEntry env entryName
    let optRT = eraseTerm (serOptExpr ser)
    lowCombExpr <- fromKernelCombTerm (KComb.compileOpt (serLoweredLam ser))
    supCombExpr <- fromKernelCombTerm (KComb.compileOpt (serSuperoptLam ser))
    let lowCombMod = CombModule entryName [(entryName, lowCombExpr)]
        supCombMod = CombModule entryName [(entryName, supCombExpr)]
        lowRawTree = combModuleToIota lowCombMod
        supRawTree = combModuleToIota supCombMod
        (optCombMod, optRawTree) = case (lowRawTree, supRawTree) of
            (Right tL, Right tS)
                | length (encodeIotaBits tS) < length (encodeIotaBits tL) -> (supCombMod, supRawTree)
            (Left _, Right _) -> (supCombMod, supRawTree)
            _ -> (lowCombMod, lowRawTree)
    if isVerified
        then
            pure
                CompiledArtifacts
                    { caPipeline = "verified+superopt (DHCore.Dep.Superopt)"
                    , caCombMod = optCombMod
                    , caIotaRaw = optRawTree
                    , caIotaHalt = wrapIotaHalt <$> optRawTree
                    , caIotaTotal = wrapIotaTotal <$> optRawTree
                    , caClosedRTerm = optRT
                    , caTierBatch = Just (Left "superoptimization does not preserve this checked group boundary")
                    , caSuperoptBLC =
                        Just
                            ( serSuperoptBLC ser
                            , serBaseBLCBits ser
                            , serCoreLowerBLCBits ser
                            , serHoistCount ser
                            )
                    }
        else do
            (hostComb, hostRT) <- compileCheckedEntry env entryName
            let sig = checkedEnvSig env
                hostSuper = superoptHostRTerm sig hostRT
                (chosenBLC, baseB, coreB, hoists) = case hostSuper of
                    Right (hostOptBLC, hostHoists)
                        | bsBits (blcStats hostOptBLC) < serSuperoptBLCBits ser ->
                            let hostBaseB = either (const (serBaseBLCBits ser)) (bsBits . blcStats) (rtermToBLCOpt sig hostRT)
                             in (hostOptBLC, hostBaseB, hostBaseB, hostHoists)
                    _ -> (serSuperoptBLC ser, serBaseBLCBits ser, serCoreLowerBLCBits ser, serHoistCount ser)
                hostRawTree = combModuleToIota hostComb
                useOptIota = case (optRawTree, hostRawTree) of
                    (Right tOpt, Right tHost) -> length (encodeIotaBits tOpt) <= length (encodeIotaBits tHost)
                    (Right _, Left _) -> True
                    _ -> False
                chosenComb = if useOptIota then optCombMod else hostComb
                chosenRaw = if useOptIota then optRawTree else hostRawTree
            pure
                CompiledArtifacts
                    { caPipeline = "host+superopt (DHCore.Dep.Superopt)"
                    , caCombMod = chosenComb
                    , caIotaRaw = chosenRaw
                    , caIotaHalt = wrapIotaHalt <$> chosenRaw
                    , caIotaTotal = wrapIotaTotal <$> chosenRaw
                    , caClosedRTerm = optRT
                    , caSuperoptBLC = Just (chosenBLC, baseB, coreB, hoists)
                    , caTierBatch = Just (Left "superoptimization does not preserve this checked group boundary")
                    }

compileVerifiedArtifacts :: CheckedEnv -> String -> Either String CompiledArtifacts
compileVerifiedArtifacts env targetName =
    compileVerifiedSig (checkedEnvEntries env) targetName (checkedEnvSig env)

compileVerifiedSig ::
    [CheckedEntry] ->
    String ->
    foreach (sig :: Sig) ->
    Either String CompiledArtifacts
compileVerifiedSig entries targetName sig = case wfSig sig of
    Just ws
        | wfSigSize ws > 0 ->
            let cr = checkedRolesOf sig ws
                initScope = VerifiedScope (Is Zero) IC.Empty EmptyCtx DefsEmpty
             in walkVerifiedEntries targetName sig cr initScope entries
    _ -> Left "kernel rejected signature during --verified replay"

walkVerifiedEntries ::
    String ->
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    VerifiedScope sig ->
    [CheckedEntry] ->
    Either String CompiledArtifacts
walkVerifiedEntries targetName _ _ _ [] = Left ("entry not found in verified bindings: " ++ targetName)
walkVerifiedEntries targetName sig cr scope (ce : rest) = case ceStatus ce of
    OhsSkipped -> walkVerifiedEntries targetName sig cr scope rest
    OhsAssumed ->
        Left ("--verified requires an assumption-free .ohs environment, but entry is assumed: " ++ ceName ce)
    OhsVerified -> case ceBody ce of
        Nothing -> Left ("verified binding missing body: " ++ ceName ce)
        Just body -> case scope of
            VerifiedScope (Is n) g wg defs -> case (I.elaborateTy n n (ceType ce), I.elaborateE n n body) of
                (Just (I.ImageTy (Is t) Refl), Just (I.ImageE (Is term) Refl)) ->
                    case extendCheckedIn sig cr g wg t term of
                        Just (CheckedExt wg' rt de)
                            | runtimeTypeSize rt > 0 && derivSize de > 0 ->
                                if ceName ce == targetName
                                    then finishVerifiedEntry targetName sig g defs (I.forgetE term) (I.forgetTy t) de
                                    else
                                        let defs' = DefChecked (Is (I.forgetTy t)) (Is (I.forgetE term)) rt de defs
                                            scope' = VerifiedScope (Is (Succ n)) (IC.Extend (IC.TermVar t) g) wg' defs'
                                         in walkVerifiedEntries targetName sig cr scope' rest
                        _ -> Left ("--verified kernel check failed on binding: " ++ ceName ce)
                _ -> Left ("--verified scope check failed on binding: " ++ ceName ce)
    OhsTransparent -> case ceBody ce of
        Nothing -> Left ("transparent binding missing body: " ++ ceName ce)
        Just body -> case scope of
            VerifiedScope (Is n) g wg defs -> case (I.elaborateTy n n (ceType ce), I.elaborateE n n body) of
                (Just (I.ImageTy (Is t) Refl), Just (I.ImageE (Is term) Refl)) ->
                    case extendTransparentIn sig cr g wg t term of
                        Just (TransparentExt (Is g2) eqCtx wg2 rt de) ->
                            if runtimeTypeSize rt > 0 && derivSize de > 0
                                then
                                    if ceName ce == targetName
                                        then finishVerifiedEntry targetName sig g defs (I.forgetE term) (I.forgetTy t) de
                                        else case eqCtx of
                                            Refl ->
                                                let defs' = DefTransparent (Is (I.forgetTy t)) (Is (I.forgetE term)) rt de defs
                                                    scope' = VerifiedScope (Is (Succ (Succ n))) g2 wg2 defs'
                                                 in walkVerifiedEntries targetName sig cr scope' rest
                                else Left ("--verified kernel check failed on transparent binding: " ++ ceName ce)
                        Nothing -> Left ("--verified kernel check failed on transparent binding: " ++ ceName ce)
                _ -> Left ("--verified scope check failed on transparent binding: " ++ ceName ce)

finishVerifiedEntry ::
    forall (n :: Nat).
    String ->
    foreach (sig :: Sig) (g :: IC.Context n) ->
    CheckedDefs Complete sig (IC.forgetContext g) ->
    foreach (body :: Expr) (ty :: Ty) ->
    HasType sig (IC.forgetContext g) body ty ->
    Either String CompiledArtifacts
finishVerifiedEntry targetName sig g defs body ty de =
    case compileCheckedMhs sig (IC.forgetContext g) defs body ty de of
        MkVerifiedMhs (Is closedE) _ _ _ ->
            case decidePureRTerm (eraseTerm closedE) of
                Nothing ->
                    Left
                        ( "--verified requires the literal-free PureRTerm fragment, but entry uses primitives or literals: "
                            ++ targetName
                        )
                Just _ -> do
                    combExpr <- fromKernelCombTerm (compileMhs sig closedE)
                    let combMod = CombModule targetName [(targetName, combExpr)]
                        iotaRaw = case compileCheckedIota sig (IC.forgetContext g) defs body ty de of
                            MkVerifiedIota (Is ce) _ _ _ -> fromKernelIotaTerm (compileIota sig ce)
                        iotaHalt = case compileCheckedIotaHalt sig (IC.forgetContext g) defs body ty de of
                            MkVerifiedIotaHalt (Is ce) _ _ _ -> fromKernelIotaTerm (compileIotaHalt sig ce)
                        iotaTotal = case compileCheckedIotaTotal sig (IC.forgetContext g) defs body ty de of
                            MkVerifiedIotaTotal (Is ce) _ _ _ -> fromKernelIotaTerm (compileIotaTotal sig ce)
                    pure
                        CompiledArtifacts
                            { caPipeline = "verified (DHCore.Dep.Comb)"
                            , caCombMod = combMod
                            , caIotaRaw = iotaRaw
                            , caIotaHalt = iotaHalt
                            , caIotaTotal = iotaTotal
                            , caClosedRTerm = eraseTerm closedE
                            , caSuperoptBLC = Nothing
                            , caTierBatch = Just $ do
                                wrapped <- closeOpaqueCheckedEntry defs body
                                formatTierBatch <$> checkOpaqueTierBatch sig wrapped (eraseTerm closedE)
                            }

selectIotaTree :: IotaWrap -> CompiledArtifacts -> Either String Iota
selectIotaTree WrapRaw = caIotaRaw
selectIotaTree WrapHalt = caIotaHalt
selectIotaTree WrapTotal = caIotaTotal

-- ---------------------------------------------------------------------------
-- Differential evaluation and wrapper reporting
-- ---------------------------------------------------------------------------

runEvalReport :: Int -> Sig -> String -> IotaWrap -> CompiledArtifacts -> IO (Either String String)
runEvalReport fuel sig entryName wrapMode arts = do
    let combMod = caCombMod arts
        closedRTerm = caClosedRTerm arts
        rtermFuel = min 50000 fuel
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
                iotaComp = caIotaRaw arts
            case (combEv, combMatch) of
                (Left err, _) -> pure (Left ("evalComb failed: " ++ err))
                (_, Left err) -> pure (Left ("matchCombRTerm failed: " ++ err))
                (Right cev, Right (combOk, combMatchSteps)) -> do
                    let headerLines =
                            [ "entry:     " ++ entryName
                            , "pipeline:  " ++ caPipeline arts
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
                                    let wrapCheck = checkWrapEval fuel wrapMode iotaBool arts
                                    case wrapCheck of
                                        Left err -> pure (Left err)
                                        Right wrapLines -> do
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
                                                    ]
                                                        ++ wrapLines
                                                        ++ ["status:    " ++ if combOk && iotaOk then "AGREE" else "MISMATCH"]
                                                report = unlines (headerLines ++ iotaLines)
                                            if combOk && iotaOk
                                                then pure (Right report)
                                                else pure (Left ("differential check failed\n" ++ report))

checkWrapEval ::
    Int ->
    IotaWrap ->
    Either String (Maybe Bool, Int) ->
    CompiledArtifacts ->
    Either String [String]
checkWrapEval _ WrapRaw _ _ = Right []
checkWrapEval fuel WrapHalt iotaBool arts = do
    wrapped <- caIotaHalt arts
    let stW = iotaStats wrapped
        probeFuel = min 50000 fuel
    case iotaBool of
        Right (Just True, _) -> case evalIota fuel wrapped of
            Left err -> Left ("wrap halt failed on True: " ++ err)
            Right wEv
                | ierHead wEv == "ι" ->
                    Right
                        [ "iotaWrap:  halt -> ι ("
                            ++ show (ierSteps wEv)
                            ++ " whnf steps, "
                            ++ show (isIotaLeaves stW)
                            ++ " ι leaves, verified True)"
                        ]
                | otherwise ->
                    Left ("wrap halt expected single leaf ι on True, got " ++ ierHead wEv)
        Right (Just False, _) -> case evalIota probeFuel wrapped of
            Left _ ->
                Right
                    [ "iotaWrap:  halt -> diverged as expected (exhausted "
                        ++ show probeFuel
                        ++ " step probe, "
                        ++ show (isIotaLeaves stW)
                        ++ " ι leaves, verified False)"
                    ]
            Right wEv ->
                Left ("wrap halt unexpectedly reached WHNF " ++ ierHead wEv ++ " on False")
        _ -> case evalIota probeFuel wrapped of
            Left _ ->
                Right
                    [ "iotaWrap:  halt -> exhausted "
                        ++ show probeFuel
                        ++ " step probe ("
                        ++ show (isIotaLeaves stW)
                        ++ " ι leaves)"
                    ]
            Right wEv ->
                Right
                    [ "iotaWrap:  halt -> "
                        ++ ierHead wEv
                        ++ " ("
                        ++ show (ierSteps wEv)
                        ++ " whnf steps, "
                        ++ show (isIotaLeaves stW)
                        ++ " ι leaves)"
                    ]
checkWrapEval fuel WrapTotal iotaBool arts = do
    wrapped <- caIotaTotal arts
    let stW = iotaStats wrapped
    wEv <- case evalIota fuel wrapped of
        Left err -> Left ("wrap total failed: " ++ err)
        Right r -> Right r
    case iotaBool of
        Right (Just True, _)
            | ierHead wEv == "ι" ->
                Right
                    [ "iotaWrap:  total -> ι ("
                        ++ show (ierSteps wEv)
                        ++ " whnf steps, "
                        ++ show (isIotaLeaves stW)
                        ++ " ι leaves, verified True)"
                    ]
            | otherwise ->
                Left ("wrap total expected ι on True, got " ++ ierHead wEv)
        Right (Just False, _)
            | ierHead wEv == "K" ->
                Right
                    [ "iotaWrap:  total -> K ("
                        ++ show (ierSteps wEv)
                        ++ " whnf steps, "
                        ++ show (isIotaLeaves stW)
                        ++ " ι leaves, verified False)"
                    ]
            | otherwise ->
                Left ("wrap total expected K on False, got " ++ ierHead wEv)
        _ ->
            Right
                [ "iotaWrap:  total -> "
                    ++ ierHead wEv
                    ++ " ("
                    ++ show (ierSteps wEv)
                    ++ " whnf steps, "
                    ++ show (isIotaLeaves stW)
                    ++ " ι leaves)"
                ]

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

runBLCEvalReport :: Int -> Sig -> String -> CertMode -> CompiledArtifacts -> IO (Either String String)
runBLCEvalReport fuel sig entryName certMode arts = do
    let closedRTerm = caClosedRTerm arts
        rtermFuel = min 50000 fuel
    case evalRTerm (intToNat rtermFuel) closedRTerm of
        Nothing -> pure (Left ("evalRTerm ran out of fuel (" ++ show rtermFuel ++ " steps)"))
        Just expected ->
            case (rtermToBLC sig closedRTerm, rtermToBLCOpt sig closedRTerm) of
                (Left err, _) -> pure (Left err)
                (_, Left err) -> pure (Left err)
                (Right rawT, Right optT) ->
                    let (chosen, superLines) = case caSuperoptBLC arts of
                            Just (soT, baseB, coreB, hoists) ->
                                let stSo = blcStats soT
                                 in ( if certMode == CertBLCOpt then soT else rawT
                                    ,
                                        [ "blcSuper:  "
                                            ++ show (bsBits stSo)
                                            ++ " bits (base="
                                            ++ show baseB
                                            ++ "b, core+lower="
                                            ++ show coreB
                                            ++ "b, hoists="
                                            ++ show hoists
                                            ++ ", "
                                            ++ show (bsLambdas stSo)
                                            ++ " lams, "
                                            ++ show (bsApps stSo)
                                            ++ " apps, depth "
                                            ++ show (bsDepth stSo)
                                            ++ ")"
                                        ]
                                    )
                            Nothing -> (if certMode == CertBLCOpt then optT else rawT, [])
                        stRaw = blcStats rawT
                        stOpt = blcStats optT
                     in case (evalBLC fuel chosen, matchBLCRTerm fuel sig chosen expected) of
                            (Left err, _) -> pure (Left ("evalBLC failed: " ++ err))
                            (_, Left err) -> pure (Left ("matchBLCRTerm failed: " ++ err))
                            (Right bev, Right (blcOk, blcMatchSteps)) ->
                                let bBool = readBLCBool fuel chosen
                                    bNat = readBLCNat fuel chosen
                                    report =
                                        unlines
                                            ( [ "entry:     " ++ entryName
                                              , "cert-mode: " ++ certModeName certMode
                                              , "pipeline:  " ++ caPipeline arts
                                              , "evalRTerm: " ++ show expected
                                              , "blcRaw:    "
                                                    ++ show (bsBits stRaw)
                                                    ++ " bits ("
                                                    ++ show (bsLambdas stRaw)
                                                    ++ " lams, "
                                                    ++ show (bsApps stRaw)
                                                    ++ " apps, depth "
                                                    ++ show (bsDepth stRaw)
                                                    ++ ")"
                                              , "blcOpt:    "
                                                    ++ show (bsBits stOpt)
                                                    ++ " bits ("
                                                    ++ show (bsLambdas stOpt)
                                                    ++ " lams, "
                                                    ++ show (bsApps stOpt)
                                                    ++ " apps, depth "
                                                    ++ show (bsDepth stOpt)
                                                    ++ ")"
                                              ]
                                                ++ superLines
                                                ++ [ "evalBLC:   "
                                                        ++ berHead bev
                                                        ++ " ("
                                                        ++ show (berSteps bev)
                                                        ++ " whnf steps, match="
                                                        ++ show blcOk
                                                        ++ " in "
                                                        ++ show blcMatchSteps
                                                        ++ " steps)"
                                                        ++ formatScottReadout bBool bNat
                                                   , "status:    " ++ if blcOk then "AGREE" else "MISMATCH"
                                                   ]
                                            )
                                 in if blcOk
                                        then pure (Right report)
                                        else pure (Left ("differential BLC check failed\n" ++ report))

main :: IO ()
main = do
    opts <- case parseArgs <$> getArgs of
        io -> io >>= either (\e -> die (e ++ "\n" ++ usage)) pure
    ohsPath <- case optInput opts of
        Nothing -> die ("missing FILE.ohs\n" ++ usage)
        Just p -> pure p
    ohs <- readOhsFile ohsPath >>= either (\e -> die ("invalid .ohs: " ++ e)) pure
    depMods <-
        discoverOhsDeps (optIncDirs opts) (optDeps opts) ohs
            >>= either (\e -> die ("dependency resolution failed: " ++ e)) pure
    env <- either (\e -> die ("kernel verification failed: " ++ e)) (pure . snd) (checkLinkedOhs True False False depMods ohs)
    if optList opts
        then do
            let rows =
                    [ ceName e ++ " (" ++ show (ceStatus e) ++ ")"
                    | e <- checkedEnvEntries env
                    ]
            writeOutput (optOutput opts) (unlines rows)
        else do
            entryName <- either die pure (chooseEntry (ohsModuleName ohs) (optEntry opts) env)
            let sig = checkedEnvSig env
                wrapValid =
                    optWrap opts == WrapRaw
                        || (optCert opts == CertIota && optFormat opts `elem` [FmtIota, FmtBin, FmtSexp, FmtEval])
            unless wrapValid (die "--wrap halt|total only applies to --cert iota with --format iota|bin|sexp|eval")
            let loadArts =
                    either
                        die
                        pure
                        ( if optSuperopt opts
                            then compileSuperoptArtifacts (optVerified opts) env entryName
                            else
                                if optVerified opts
                                    then compileVerifiedArtifacts env entryName
                                    else compileHostArtifacts env entryName
                        )
                chooseOptBLC arts = case caSuperoptBLC arts of
                    Just (soT, _, _, _) -> Right soT
                    Nothing -> rtermToBLCOpt sig (caClosedRTerm arts)
            case optCert opts of
                CertIota -> do
                    arts <- loadArts
                    case optFormat opts of
                        FmtComb -> do
                            out <- either die pure (emitCombV84 (caCombMod arts))
                            writeOutput (optOutput opts) (out ++ "\n")
                        FmtCombPrint -> do
                            out <- either die pure (emitCombV84Print (caCombMod arts))
                            writeOutput (optOutput opts) (out ++ "\n")
                        FmtJson -> do
                            out <- either die pure (emitCombinateJson (caCombMod arts))
                            writeOutput (optOutput opts) (out ++ "\n")
                        FmtIota -> do
                            tree <- either die pure (selectIotaTree (optWrap opts) arts)
                            writeOutput (optOutput opts) (encodeIotaBits tree ++ "\n")
                        FmtBLC -> do
                            bt <- either die pure (rtermToBLC sig (caClosedRTerm arts))
                            writeOutput (optOutput opts) (encodeBLCString bt ++ "\n")
                        FmtBLCOpt -> do
                            bt <- either die pure (chooseOptBLC arts)
                            writeOutput (optOutput opts) (encodeBLCString bt ++ "\n")
                        FmtBin -> do
                            tree <- either die pure (selectIotaTree (optWrap opts) arts)
                            packed <- either die pure (packBitstream CertIota (encodeIotaBits tree))
                            writeBinaryOutput (optOutput opts) packed
                        FmtSexp -> do
                            tree <- either die pure (selectIotaTree (optWrap opts) arts)
                            writeOutput (optOutput opts) (encodeIotaSexp tree ++ "\n")
                        FmtEval -> do
                            res <- runEvalReport (optFuel opts) sig entryName (optWrap opts) arts
                            case res of
                                Left err -> die err
                                Right report -> unless (null report) (writeOutput (optOutput opts) report)
                CertBLC -> do
                    arts <- loadArts
                    case optFormat opts of
                        FmtEval -> do
                            res <- runBLCEvalReport (optFuel opts) sig entryName CertBLC arts
                            case res of
                                Left err -> die err
                                Right report -> unless (null report) (writeOutput (optOutput opts) report)
                        FmtBin -> do
                            bt <- either die pure (rtermToBLC sig (caClosedRTerm arts))
                            packed <- either die pure (packBitstream CertBLC (encodeBLCString bt))
                            writeBinaryOutput (optOutput opts) packed
                        _ -> do
                            bt <- either die pure (rtermToBLC sig (caClosedRTerm arts))
                            writeOutput (optOutput opts) (encodeBLCString bt ++ "\n")
                CertBLCOpt -> do
                    arts <- loadArts
                    case optFormat opts of
                        FmtEval -> do
                            res <- runBLCEvalReport (optFuel opts) sig entryName CertBLCOpt arts
                            case res of
                                Left err -> die err
                                Right report -> unless (null report) (writeOutput (optOutput opts) report)
                        FmtBin -> do
                            bt <- either die pure (chooseOptBLC arts)
                            packed <- either die pure (packBitstream CertBLCOpt (encodeBLCString bt))
                            writeBinaryOutput (optOutput opts) packed
                        _ -> do
                            bt <- either die pure (chooseOptBLC arts)
                            writeOutput (optOutput opts) (encodeBLCString bt ++ "\n")
                CertZeta -> do
                    arts <- loadArts
                    bt <- either die pure (chooseOptBLC arts)
                    (bits, _) <- either die pure (lowerToOnePointBits CertZeta bt)
                    case optFormat opts of
                        FmtBin -> do
                            packed <- either die pure (packBitstream CertZeta bits)
                            writeBinaryOutput (optOutput opts) packed
                        _ -> writeOutput (optOutput opts) (bits ++ "\n")
                CertKappa -> do
                    arts <- loadArts
                    bt <- either die pure (chooseOptBLC arts)
                    (bits, _) <- either die pure (lowerToOnePointBits CertKappa bt)
                    case optFormat opts of
                        FmtBin -> do
                            packed <- either die pure (packBitstream CertKappa bits)
                            writeBinaryOutput (optOutput opts) packed
                        _ -> writeOutput (optOutput opts) (bits ++ "\n")
                CertRho -> do
                    arts <- loadArts
                    bt <- either die pure (chooseOptBLC arts)
                    (bits, _) <- either die pure (lowerToOnePointBits CertRho bt)
                    case optFormat opts of
                        FmtBin -> do
                            packed <- either die pure (packBitstream CertRho bits)
                            writeBinaryOutput (optOutput opts) packed
                        _ -> writeOutput (optOutput opts) (bits ++ "\n")
                CertSystemT -> do
                    unless (optFormat opts /= FmtBin) (die "--format bin only applies to --cert iota|rho|kappa|zeta|blc|blc-opt")
                    rep <- either die pure (compileAndVerifySystemTEntry env entryName)
                    writeOutput (optOutput opts) (formatSystemTReport rep)
                CertHilbert -> do
                    unless (optFormat opts /= FmtBin) (die "--format bin only applies to --cert iota|rho|kappa|zeta|blc|blc-opt")
                    arts <- loadArts
                    bt <- either die pure (chooseOptBLC arts)
                    writeOutput (optOutput opts) (formatHilbertCertReport entryName bt)
                CertLF -> do
                    unless (optFormat opts /= FmtBin) (die "--format bin only applies to --cert iota|rho|kappa|zeta|blc|blc-opt")
                    arts <- loadArts
                    rep <-
                        either
                            die
                            pure
                            ( if optSuperopt opts
                                then exportAndVerifySuperoptOhsEntry env entryName
                                else exportAndVerifyOhsEntry env entryName
                            )
                    ohsBytes <- BS.length <$> BS.readFile ohsPath
                    let mBlcOptBits = either (const Nothing) (Just . bsBits . blcStats) (chooseOptBLC arts)
                        mIotaBits = either (const Nothing) (Just . length . encodeIotaBits) (caIotaRaw arts)
                        superBanner =
                            if optSuperopt opts
                                then "superopt:  enabled (DHCore.Dep.Superopt Core + Lower + verified HoistPlan)\n"
                                else ""
                    writeOutput (optOutput opts) (superBanner ++ formatLFDagReport rep (Just ohsBytes) mBlcOptBits mIotaBits)
                CertAuto -> loadArts >>= \arts -> runAutoMode CertAuto sig env entryName arts (optFormat opts) (optOutput opts)
                CertAutoTier -> loadArts >>= \arts -> runAutoMode CertAutoTier sig env entryName arts (optFormat opts) (optOutput opts)
                CertAutoSize -> loadArts >>= \arts -> runAutoMode CertAutoSize sig env entryName arts (optFormat opts) (optOutput opts)

runAutoMode :: CertMode -> Sig -> CheckedEnv -> String -> CompiledArtifacts -> OutputFormat -> Maybe FilePath -> IO ()
runAutoMode mode sig env entryName arts fmt outPath = do
    unless (fmt /= FmtBin) (die "--format bin only applies to --cert iota|rho|kappa|zeta|blc|blc-opt")
    bt <- either die pure $ case caSuperoptBLC arts of
        Just (soT, _, _, _) -> Right soT
        Nothing -> rtermToBLC sig (caClosedRTerm arts)
    either die pure (checkClosedBLC bt)
    let mIotaBits = either (const Nothing) (Just . length . encodeIotaBits) (caIotaRaw arts)
    batch <- case (mode, caTierBatch arts) of
        (CertAutoTier, Just (Right report)) -> pure report
        (CertAutoTier, Just (Left why)) -> hPutStrLn stderr ("checked tier batch unavailable: " ++ why) >> pure ""
        _ -> pure ""
    writeOutput outPath (formatAutoModeReport mode env entryName mIotaBits bt ++ batch)
