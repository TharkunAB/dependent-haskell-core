{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Differential test suite for the @RTerm -> MicroHs combinators -> Iota@
pipeline.

This executable verifies:
  1. All 20 MicroHs basis combinator laws under both 'evalComb' and 'evalIota'.
  2. Barker's canonical Iota bit-code and s-expression serialization round-trips.
  3. Differential equivalence between 'evalRTerm', 'evalComb', and the minimal
     1-rule 'evalIota' evaluator across booleans, Peano naturals, lists,
     retained matches ('RCaseR'), erased markers ('RBox'/'RUnbox',
     'RCoLam'/'RCoApp'), 'RLet', 'RFix', existential slots, strict primitive
     fields ('TagPrim'), 'RCaseLit', and unencodable-literal rejection.
  4. Proof-to-Iota smoke test: a closed mini Core type-checker verified by
     'DHCore.Dep.Force.accepts', lowered to a literal Iota tree and reduced
     to Scott @True@ / @False@ by the 1-rule evaluator.
  5. Optional @--ohs FILE.ohs ENTRY@ end-to-end checks on real exported @.ohs@
     artifacts.
-}
module Main (main) where

import Control.Monad (unless, when)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Comb (compileIota, compileIotaHalt, compileIotaTotal, compileMhs)
import DHCore.Dep.Comb.BLCSyntax (compileBLC, compileBLCOpt)
import qualified DHCore.Dep.Comb.Lambda as KLambda
import qualified DHCore.Dep.Comb.Syntax as KCombSyntax
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (eraseTerm, evalRTerm)
import qualified DHCore.Dep.Force as DepForce
import DHCore.Dep.Hilbert.BetaSyntax (CertTier (..))
import qualified DHCore.Dep.Hilbert.BetaSyntax as KBeta
import DHCore.Dep.Hilbert.LF (sigHilbertLF)
import DHCore.Dep.Hilbert.LFDag (dagHilbertExample, dagHilbertExampleTy)
import DHCore.Dep.Hilbert.LFDagSyntax (checkLFDag, decodeLFDagBits, encodeLFDagBits)
import DHCore.Dep.Hilbert.LFReflect (
    CoreJudgment (..),
    coreDagIdExample,
    coreDagIdJudgment,
    coreDagIdSig,
    coreSig,
    encodeJudgment,
 )
import DHCore.Dep.Hilbert.LFSyntax (LFFam (..), LFSig (..))
import DHCore.Dep.Hilbert.Syntax (HTerm (..))
import DHCore.Dep.Prim (PrimTy (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Sig, Slot (..))
import DHCore.Dep.Syntax (
    Expr (..),
    Kind (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    unmatchableTy,
 )
import DHCoreHost.BLC (
    BLCEvalResult (..),
    BLCStats (..),
    BLCTerm (..),
    CertMode (..),
    SuperoptEntryResult (..),
    SystemTReport (..),
    abstractToHTerm,
    bitsToString,
    blcStats,
    certModeIdentityPrefix,
    classifyBLCTier,
    compileAndVerifyChecked,
    compileAndVerifySystemTEntry,
    encodeBLCString,
    evalBLC,
    formatAutoModeReport,
    formatHilbertCertReport,
    formatLFCertReport,
    formatSystemTReport,
    lowerAutoBLCBits,
    lowerToOnePointBits,
    matchBLCRTerm,
    packBitstream,
    parseBLCString,
    parseCertMode,
    readBLCBool,
    readBLCNat,
    rtermToBLC,
    rtermToBLCOpt,
    superoptCheckedEntry,
    unpackBitstream,
    yTrompBLC,
 )
import DHCoreHost.CheckedEnv (
    CheckedEntry (..),
    checkedEnvEntries,
    checkedEnvSig,
 )
import DHCoreHost.Combinators (
    CombExpr (..),
    CombModule (..),
    CombOp (..),
    compileCheckedEntry,
    compileRTerm,
    emitCombV84,
    emitCombV84Expr,
    emitCombV84Print,
    emitCombV84PrintExpr,
    emitCombinateJson,
    evalComb,
    fromKernelCombTerm,
    matchCombRTerm,
    readCombBool,
    readCombNat,
 )
import DHCoreHost.Iota (
    Iota (..),
    IotaEvalResult (..),
    IotaStats (..),
    combModuleToIota,
    combToIota,
    encodeIotaBits,
    encodeIotaSexp,
    evalIota,
    fromKernelIotaTerm,
    iotaI,
    iotaK,
    iotaOmega,
    iotaS,
    iotaStats,
    matchIotaRTerm,
    parseIotaBits,
    parseIotaSexp,
    readIotaBool,
    readIotaNat,
    wrapIotaHalt,
    wrapIotaTotal,
 )
import DHCoreHost.LFDagExport (
    LFDagReport (..),
    applyCheckLFDagCombPre,
    encodeBitsBLC,
    encodeLFDagBLC,
    encodeLFFamBLC,
    encodeLFSigBLC,
    exportAndVerifyOhsEntry,
    exportAndVerifySuperoptOhsEntry,
    exportHasTypeToLFDag,
    formatLFDagReport,
    precompileLFSigComb,
    tamperLFDagDropLast,
    tamperLFDagMutateFirstRule,
    tamperLFDagMutateRule,
    unpackCheckLFDagBLC,
 )
import DHCoreHost.Link (checkLinkedOhs)
import DHCoreHost.OHS (OhsModule (..), readOhsFile)
import DHCoreHost.Prim (bigNatLit, charLit, doubleBits, floatBits, intLit, wordLit)
import qualified Data.ByteString as BS
import Data.List (isInfixOf, isPrefixOf)
import Data.Nat.Dependent (Nat (..))
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import TestTierBatch (testTierBatch)

nat :: Int -> Nat
nat = go Zero
  where
    go acc n
        | n <= 0 = acc
        | otherwise = go (Succ acc) (n - 1)

assert :: String -> Bool -> IO ()
assert label cond =
    unless cond $ do
        hPutStrLn stderr ("FAIL: " ++ label)
        exitFailure

assertRight :: String -> Either String a -> IO a
assertRight label = \case
    Left err -> do
        hPutStrLn stderr ("FAIL (" ++ label ++ "): " ++ err)
        exitFailure
    Right a -> pure a

-- ---------------------------------------------------------------------------
-- Test signature for unit and differential RTerm tests
-- ---------------------------------------------------------------------------

-- Declarations (0-based in Sig, shifted by +1 in RCon):
--   0: Bool      = False | True
--   1: Nat       = Z | S Nat
--   2: ListBool  = Nil | Cons Bool ListBool
--   3: Tag       = MkTag Bool
--   4: ExBox     = MkExBox (forall a. (a ~ a) => Bool -> ExBox)
--   5: IBox      = MkIBox Int#
testSig :: Sig
testSig =
    [ MkDecl [] [MkCon [], MkCon []]
    , MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (nat 1))]]
    , MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (nat 0)), SField TMultMany (TCon (nat 2))]]
    , MkDecl [KTy (TCon (nat 1))] [MkCon [SField TMultMany (TCon (nat 0))]]
    , MkDecl [] [MkCon [SEx KType, SField TMultMany (TCon (nat 0))]]
    , MkDecl [] [MkCon [SPrimField PInt]]
    ]

rFalse, rTrue :: RTerm
rFalse = RCon (nat 1) (nat 0) [] []
rTrue = RCon (nat 1) (nat 1) [] []

rZ :: RTerm
rZ = RCon (nat 2) (nat 0) [] []

rS :: RTerm -> RTerm
rS n = RCon (nat 2) (nat 1) [TagTm] [n]

rNat :: Int -> RTerm
rNat 0 = rZ
rNat k = rS (rNat (k - 1))

rNil :: RTerm
rNil = RCon (nat 3) (nat 0) [] []

rCons :: RTerm -> RTerm -> RTerm
rCons h t = RCon (nat 3) (nat 1) [TagTm, TagTm] [h, t]

rMkTag :: RTerm -> RTerm
rMkTag b = RCon (nat 4) (nat 0) [TagTm] [b]

rMkExBox :: RTerm -> RTerm
rMkExBox b = RCon (nat 5) (nat 0) [TagTy, TagCo, TagTm] [b]

rMkIBox :: RTerm -> RTerm
rMkIBox n = RCon (nat 6) (nat 0) [TagPrim] [n]

rNot :: RTerm
rNot = RLam (RCase (RVar (nat 0)) [rTrue, rFalse])

rAnd :: RTerm
rAnd = RLam (RLam (RCase (RVar (nat 1)) [rFalse, RVar (nat 0)]))

rPlus :: RTerm
rPlus =
    RFix
        $ RLam
        $ RLam
        $ RCase
            (RVar (nat 1))
            [ RVar (nat 0)
            , RLam (rS (RApp (RApp (RVar (nat 3)) (RVar (nat 0))) (RVar (nat 1))))
            ]

rDouble :: RTerm
rDouble =
    RFix
        $ RLam
        $ RCase
            (RVar (nat 0))
            [ rZ
            , RLam (rS (rS (RApp (RVar (nat 2)) (RVar (nat 0)))))
            ]

rLength :: RTerm
rLength =
    RFix
        $ RLam
        $ RCase
            (RVar (nat 0))
            [ rZ
            , RLam (RLam (rS (RApp (RVar (nat 3)) (RVar (nat 0)))))
            ]

rAppend :: RTerm
rAppend =
    RFix
        $ RLam
        $ RLam
        $ RCase
            (RVar (nat 1))
            [ RVar (nat 0)
            , RLam (RLam (rCons (RVar (nat 1)) (RApp (RApp (RVar (nat 4)) (RVar (nat 0))) (RVar (nat 2)))))
            ]

-- | Retained-match function matching DepTag.tag (uses RCaseR + RCoLam).
rTag :: RTerm
rTag =
    RLam $
        RCaseR
            (RVar (nat 0))
            [ RCoLam (rMkTag rTrue)
            , RLam (RCoLam (rMkTag rFalse))
            ]

-- | Recursive retained match matching DepTag.deep.
rDeep :: RTerm
rDeep =
    RFix
        $ RLam
        $ RCaseR
            (RVar (nat 0))
            [ RCoLam (rMkTag rTrue)
            , RLam
                $ RCoLam
                $ RCase
                    (RApp (RVar (nat 3)) (RVar (nat 1)))
                    [RLam (rMkTag (RVar (nat 0)))]
            ]

-- ---------------------------------------------------------------------------
-- Differential check helper
-- ---------------------------------------------------------------------------

checkDiffRTerm :: String -> Sig -> RTerm -> Maybe Bool -> Maybe Int -> IO ()
checkDiffRTerm label sig term expectedBool expectedNat = do
    let fuel = 500000
    rVal <- case evalRTerm (nat 20000) term of
        Nothing -> do
            hPutStrLn stderr ("FAIL (" ++ label ++ "): evalRTerm out of fuel")
            exitFailure
        Just v -> pure v
    comb <- assertRight (label ++ ": compileRTerm") (compileRTerm sig term)
    let cm = CombModule "main" [("main", comb)]
    combText <- assertRight (label ++ ": emitCombV84") (emitCombV84 cm)
    assert (label ++ ": v8.4 header") ("v8.4\n" `isPrefixOf` combText)
    jsonText <- assertRight (label ++ ": emitCombinateJson") (emitCombinateJson cm)
    assert (label ++ ": json status") ("{\"status\":\"ok\",\"root\":\"main\",\"defs\":[" `isPrefixOf` jsonText)
    (combOk, combSteps) <- assertRight (label ++ ": matchCombRTerm") (matchCombRTerm fuel sig cm rVal)
    assert (label ++ ": evalComb matches evalRTerm") combOk
    tree <- assertRight (label ++ ": combModuleToIota") (combModuleToIota cm)
    let bits = encodeIotaBits tree
        sexp = encodeIotaSexp tree
    bitsRT <- assertRight (label ++ ": parseIotaBits") (parseIotaBits bits)
    assert (label ++ ": bit-code round-trip") (bitsRT == tree)
    sexpRT <- assertRight (label ++ ": parseIotaSexp") (parseIotaSexp sexp)
    assert (label ++ ": sexp round-trip") (sexpRT == tree)
    (iotaOk, iotaSteps) <- assertRight (label ++ ": matchIotaRTerm") (matchIotaRTerm fuel sig bitsRT rVal)
    assert (label ++ ": evalIota matches evalRTerm") iotaOk
    case expectedBool of
        Nothing -> pure ()
        Just eb -> do
            (cb, _) <- assertRight (label ++ ": readCombBool") (readCombBool fuel cm)
            (ib, _) <- assertRight (label ++ ": readIotaBool") (readIotaBool fuel bitsRT)
            assert (label ++ ": readCombBool") (cb == Just eb)
            assert (label ++ ": readIotaBool") (ib == Just eb)
    case expectedNat of
        Nothing -> pure ()
        Just en -> do
            (cn, _) <- assertRight (label ++ ": readCombNat") (readCombNat fuel cm)
            (in_, _) <- assertRight (label ++ ": readIotaNat") (readIotaNat fuel bitsRT)
            assert (label ++ ": readCombNat") (cn == Just en)
            assert (label ++ ": readIotaNat") (in_ == Just en)
    let st = iotaStats tree
    putStrLn
        ( "PASS "
            ++ label
            ++ " | "
            ++ show (isIotaLeaves st)
            ++ " ι, depth "
            ++ show (isDepth st)
            ++ ", comb="
            ++ show combSteps
            ++ " steps, iota="
            ++ show iotaSteps
            ++ " steps"
        )

-- ---------------------------------------------------------------------------
-- Unit tests: canonical Iota encodings & all 20 basis combinator laws
-- ---------------------------------------------------------------------------

testCanonicalIota :: IO ()
testCanonicalIota = do
    assert "encode Iota" (encodeIotaBits Iota == "1")
    assert "encode I" (encodeIotaBits iotaI == "011")
    assert "encode K" (encodeIotaBits iotaK == "0101011")
    assert "encode S" (encodeIotaBits iotaS == "010101011")
    assert "sexp I" (encodeIotaSexp iotaI == "(1 1)")
    assert "sexp K" (encodeIotaSexp iotaK == "(1 (1 (1 1)))")
    assert "sexp S" (encodeIotaSexp iotaS == "(1 (1 (1 (1 1))))")
    assert "parse invalid bit" (case parseIotaBits "012" of Left _ -> True; Right _ -> False)
    assert "parse truncated bit" (case parseIotaBits "01" of Left _ -> True; Right _ -> False)
    assert "parse trailing bit" (case parseIotaBits "11" of Left _ -> True; Right _ -> False)
    assert "parse invalid sexp" (case parseIotaSexp "(1 1" of Left _ -> True; Right _ -> False)
    assert "iotaOmega has 18 ι leaves" (isIotaLeaves (iotaStats iotaOmega) == 18)
    -- Verify host halt/total wrappers and 1-to-1 kernel converters agree on True and False.
    kMhsT <- assertRight "fromKernelCombTerm True" (fromKernelCombTerm (compileMhs miniSig eTrue))
    kMhsF <- assertRight "fromKernelCombTerm False" (fromKernelCombTerm (compileMhs miniSig eFalse))
    assert "kernel compileMhs True == A" (kMhsT == CComb CA)
    assert "kernel compileMhs False == K" (kMhsF == CComb CK)
    v84T <- assertRight "emitCombV84Expr True" (emitCombV84Expr "t" kMhsT)
    v84PrintT <- assertRight "emitCombV84PrintExpr True" (emitCombV84PrintExpr "t" kMhsT)
    assert "emitCombV84Expr header" ("v8.4\n" `isPrefixOf` v84T)
    assert "emitCombV84PrintExpr IO.print" ("IO.print " `isInfixOf` v84PrintT)
    kIotaT <- assertRight "fromKernelIotaTerm True" (fromKernelIotaTerm (compileIota miniSig eTrue))
    kIotaF <- assertRight "fromKernelIotaTerm False" (fromKernelIotaTerm (compileIota miniSig eFalse))
    kHaltT <- assertRight "fromKernelIotaTerm halt True" (fromKernelIotaTerm (compileIotaHalt miniSig eTrue))
    kHaltF <- assertRight "fromKernelIotaTerm halt False" (fromKernelIotaTerm (compileIotaHalt miniSig eFalse))
    kTotT <- assertRight "fromKernelIotaTerm total True" (fromKernelIotaTerm (compileIotaTotal miniSig eTrue))
    kTotF <- assertRight "fromKernelIotaTerm total False" (fromKernelIotaTerm (compileIotaTotal miniSig eFalse))
    assert "wrapIotaHalt matches kernel compileIotaHalt" (wrapIotaHalt kIotaT == kHaltT && wrapIotaHalt kIotaF == kHaltF)
    assert "wrapIotaTotal matches kernel compileIotaTotal" (wrapIotaTotal kIotaT == kTotT && wrapIotaTotal kIotaF == kTotF)
    evHaltT <- assertRight "evalIota halt True" (evalIota 50000 kHaltT)
    assert "halt True reduces to single leaf ι" (ierHead evHaltT == "ι")
    assert "halt False diverges" (case evalIota 10000 kHaltF of Left _ -> True; Right _ -> False)
    evTotT <- assertRight "evalIota total True" (evalIota 50000 kTotT)
    evTotF <- assertRight "evalIota total False" (evalIota 50000 kTotF)
    assert "total True reduces to ι" (ierHead evTotT == "ι")
    assert "total False reduces to K" (ierHead evTotF == "K")
    putStrLn "PASS canonical Iota bit-code, sexp, halt/total wrappers, and kernel converters"

testBasisCombinators :: IO ()
testBasisCombinators = do
    let bF = CComb CK
        bT = CComb CA
        -- Check key basis combinator identities on Scott booleans under both evalComb and evalIota.
        checks :: [(String, CombExpr, Bool)]
        checks =
            [ ("I True", CApp (CComb CI) bT, True)
            , ("K False True", CApp (CApp (CComb CK) bF) bT, False)
            , ("A False True", CApp (CApp (CComb CA) bF) bT, True)
            , ("U True I", CApp (CApp (CComb CU) bT) (CComb CI), True)
            , ("B I I True", CApp (CApp (CApp (CComb CB) (CComb CI)) (CComb CI)) bT, True)
            , ("C K False True", CApp (CApp (CApp (CComb CC) (CComb CK)) bF) bT, True)
            , ("Z I True False", CApp (CApp (CApp (CComb CZ) (CComb CI)) bT) bF, True)
            , ("P True False K", CApp (CApp (CApp (CComb CP) bT) bF) (CComb CK), True)
            , ("R False K True", CApp (CApp (CApp (CComb CR) bF) (CComb CK)) bT, True)
            , ("J True False I", CApp (CApp (CApp (CComb CJ) bT) bF) (CComb CI), True)
            , ("O True False False A", CApp (CApp (CApp (CApp (CComb CO) bT) bF) bF) (CComb CA), False)
            , ("S' K I A True", CApp (CApp (CApp (CApp (CComb CS') (CComb CK)) (CComb CI)) (CComb CA)) bT, True)
            , ("B' A False I True", CApp (CApp (CApp (CApp (CComb CB') (CComb CA)) bF) (CComb CI)) bT, True)
            , ("C' K I False True", CApp (CApp (CApp (CApp (CComb CC') (CComb CK)) (CComb CI)) bF) bT, True)
            , ("C'B K I True False", CApp (CApp (CApp (CApp (CComb CC'B) (CComb CK)) (CComb CI)) bT) bF, True)
            , ("K2 True False False", CApp (CApp (CApp (CComb CK2) bT) bF) bF, True)
            , ("K3 True False False False", CApp (CApp (CApp (CApp (CComb CK3) bT) bF) bF) bF, True)
            , ("K4 True False False False False", CApp (CApp (CApp (CApp (CApp (CComb CK4) bT) bF) bF) bF) bF, True)
            , ("Y (K True)", CApp (CComb CY) (CApp (CComb CK) bT), True)
            ]
    mapM_
        ( \(name, expr, want) -> do
            let cm = CombModule "main" [("main", expr)]
            (cb, _) <- assertRight (name ++ " comb") (readCombBool 50000 cm)
            assert (name ++ " comb value") (cb == Just want)
            tree <- assertRight (name ++ " toIota") (combToIota expr)
            (ib, _) <- assertRight (name ++ " iota") (readIotaBool 200000 tree)
            assert (name ++ " iota value") (ib == Just want)
        )
        checks
    -- Verify Scott constructors compile to the exact MicroHs basis combinators.
    assert "False == K" (compileRTerm testSig rFalse == Right (CComb CK))
    assert "True == A" (compileRTerm testSig rTrue == Right (CComb CA))
    assert "Z == K" (compileRTerm testSig rZ == Right (CComb CK))
    assert "S Z == J K" (compileRTerm testSig (rS rZ) == Right (CApp (CComb CJ) (CComb CK)))
    assert "Nil == K" (compileRTerm testSig rNil == Right (CComb CK))
    assert "Cons True Nil == O A K" (compileRTerm testSig (rCons rTrue rNil) == Right (CApp (CApp (CComb CO) (CComb CA)) (CComb CK)))
    assert "MkTag True == U A" (compileRTerm testSig (rMkTag rTrue) == Right (CApp (CComb CU) (CComb CA)))
    putStrLn ("PASS all " ++ show (length checks) ++ " MicroHs basis combinator laws + Scott constructor forms")

testUnencodableLiterals :: IO ()
testUnencodableLiterals = do
    let badTerms =
            [ ("Float", RLit (floatBits 0x3f800000))
            , ("Double", RLit (doubleBits 0x3ff0000000000000))
            , ("BigNat", RLit (bigNatLit 1234567890123456789012345))
            , ("Negative Int", RLit (intLit (-7)))
            ]
    mapM_
        ( \(name, rt) -> do
            comb <- assertRight ("compile " ++ name) (compileRTerm testSig rt)
            case combToIota comb of
                Left _ -> pure ()
                Right _ -> do
                    hPutStrLn stderr ("FAIL: expected pure Iota rejection for " ++ name)
                    exitFailure
        )
        badTerms
    putStrLn "PASS clean Left rejection for unencodable Float, Double, BigNat, and negative Int"

-- ---------------------------------------------------------------------------
-- Bonus proof-to-Iota smoke test: kernel-checked mini Core type checker
-- ---------------------------------------------------------------------------

-- Signature for the self-contained mini Core checker:
--   0: Bool    = False | True
--   1: Nat     = Z | S Nat
--   2: Ty      = TBool | TArr Ty Ty
--   3: MaybeTy = Nothing | Just Ty
--   4: Ctx     = CNil | CCons Ty Ctx
--   5: Exp     = EBool | EVar Nat | ELam Ty Exp | EApp Exp Exp
miniSig :: Sig
miniSig =
    [ MkDecl [] [MkCon [], MkCon []]
    , MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (nat 1))]]
    , MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (nat 2)), SField TMultMany (TCon (nat 2))]]
    , MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (nat 2))]]
    , MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (nat 2)), SField TMultMany (TCon (nat 4))]]
    , MkDecl
        []
        [ MkCon []
        , MkCon [SField TMultMany (TCon (nat 1))]
        , MkCon [SField TMultMany (TCon (nat 2)), SField TMultMany (TCon (nat 5))]
        , MkCon [SField TMultMany (TCon (nat 5)), SField TMultMany (TCon (nat 5))]
        ]
    ]

arrTy :: Ty -> Ty -> Ty
arrTy = TArr ModeP unmatchableTy TMultMany

conE :: Int -> Int -> [Expr] -> Expr
conE d i es = ECon (nat d) (nat i) [] (map (const TagTm) es) [] [] es

tBool, tNat, tTy, tMaybeTy, tCtx, tExp :: Ty
tBool = TCon (nat 0)
tNat = TCon (nat 1)
tTy = TCon (nat 2)
tMaybeTy = TCon (nat 3)
tCtx = TCon (nat 4)
tExp = TCon (nat 5)

eFalse, eTrue, eZ, eTBool, eNothing, eCNil, eEBool :: Expr
eFalse = conE 0 0 []
eTrue = conE 0 1 []
eZ = conE 1 0 []
eTBool = conE 2 0 []
eNothing = conE 3 0 []
eCNil = conE 4 0 []
eEBool = conE 5 0 []

eJust :: Expr -> Expr
eJust x = conE 3 1 [x]

eTArr :: Expr -> Expr -> Expr
eTArr a b = conE 2 1 [a, b]

eCCons :: Expr -> Expr -> Expr
eCCons t g = conE 4 1 [t, g]

eEVar :: Expr -> Expr
eEVar n = conE 5 1 [n]

eELam :: Expr -> Expr -> Expr
eELam a b = conE 5 2 [a, b]

eEApp :: Expr -> Expr -> Expr
eEApp f a = conE 5 3 [f, a]

-- | Closed kernel-typed program: @accepts prog@ where @accepts@ type-checks STLC.
miniAcceptsExpr :: Expr -> Expr
miniAcceptsExpr prog =
    ELet TMultMany eqTyType eqTyDef
        $ ELet TMultMany lookupType lookupDef
        $ ELet TMultMany synthType synthDef
        $ ELet TMultMany acceptsType acceptsDef
        $ EApp (EVar (nat 0)) prog
  where
    eqTyType = arrTy tTy (arrTy tTy tBool)
    eqTyDef =
        EFix eqTyType
            $ ELam ModeP TMultMany tTy
            $ ELam ModeP TMultMany tTy
            $
            -- 0 = b, 1 = a, 2 = eqTy
            ECase
                TMultMany
                (EVar (nat 1))
                tBool
                [ ECase TMultMany (EVar (nat 0)) tBool [eTrue, ELam ModeP TMultMany tTy (ELam ModeP TMultMany tTy eFalse)]
                , ELam ModeP TMultMany tTy
                    $ ELam ModeP TMultMany tTy
                    $
                    -- 0 = a2, 1 = a1, 2 = b, 3 = a, 4 = eqTy
                    ECase
                        TMultMany
                        (EVar (nat 2))
                        tBool
                        [ eFalse
                        , ELam ModeP TMultMany tTy
                            $ ELam ModeP TMultMany tTy
                            $
                            -- 0 = b2, 1 = b1, 2 = a2, 3 = a1, 4 = b, 5 = a, 6 = eqTy
                            ECase
                                TMultMany
                                (EApp (EApp (EVar (nat 6)) (EVar (nat 3))) (EVar (nat 1)))
                                tBool
                                [ eFalse
                                , EApp (EApp (EVar (nat 6)) (EVar (nat 2))) (EVar (nat 0))
                                ]
                        ]
                ]

    lookupType = arrTy tCtx (arrTy tNat tMaybeTy)
    lookupDef =
        EFix lookupType
            $ ELam ModeP TMultMany tCtx
            $ ELam ModeP TMultMany tNat
            $
            -- 0 = n, 1 = g, 2 = lk, 3 = eqTy
            ECase
                TMultMany
                (EVar (nat 1))
                tMaybeTy
                [ eNothing
                , ELam ModeP TMultMany tTy
                    $ ELam ModeP TMultMany tCtx
                    $
                    -- 0 = rest, 1 = t, 2 = n, 3 = g, 4 = lk
                    ECase
                        TMultMany
                        (EVar (nat 2))
                        tMaybeTy
                        [ eJust (EVar (nat 1))
                        , ELam ModeP TMultMany tNat (EApp (EApp (EVar (nat 5)) (EVar (nat 1))) (EVar (nat 0)))
                        ]
                ]

    synthType = arrTy tCtx (arrTy tExp tMaybeTy)
    synthDef =
        EFix synthType
            $ ELam ModeP TMultMany tCtx
            $ ELam ModeP TMultMany tExp
            $
            -- 0 = e, 1 = g, 2 = synth, 3 = lk, 4 = eqTy
            ECase
                TMultMany
                (EVar (nat 0))
                tMaybeTy
                [ eJust eTBool
                , ELam ModeP TMultMany tNat (EApp (EApp (EVar (nat 4)) (EVar (nat 2))) (EVar (nat 0)))
                , ELam ModeP TMultMany tTy
                    $ ELam ModeP TMultMany tExp
                    $
                    -- 0 = body, 1 = a, 2 = e, 3 = g, 4 = synth
                    ECase
                        TMultMany
                        (EApp (EApp (EVar (nat 4)) (eCCons (EVar (nat 1)) (EVar (nat 3)))) (EVar (nat 0)))
                        tMaybeTy
                        [ eNothing
                        , ELam ModeP TMultMany tTy (eJust (eTArr (EVar (nat 2)) (EVar (nat 0))))
                        ]
                , ELam ModeP TMultMany tExp
                    $ ELam ModeP TMultMany tExp
                    $
                    -- 0 = arg, 1 = f, 2 = e, 3 = g, 4 = synth, 5 = lk, 6 = eqTy
                    ECase
                        TMultMany
                        (EApp (EApp (EVar (nat 4)) (EVar (nat 3))) (EVar (nat 1)))
                        tMaybeTy
                        [ eNothing
                        , ELam ModeP TMultMany tTy $
                            -- 0 = tf, 1 = arg, 2 = f, 3 = e, 4 = g, 5 = synth, 6 = lk, 7 = eqTy
                            ECase
                                TMultMany
                                (EVar (nat 0))
                                tMaybeTy
                                [ eNothing
                                , ELam ModeP TMultMany tTy
                                    $ ELam ModeP TMultMany tTy
                                    $
                                    -- 0 = b, 1 = a, 2 = tf, 3 = arg, 4 = f, 5 = e, 6 = g, 7 = synth, 8 = lk, 9 = eqTy
                                    ECase
                                        TMultMany
                                        (EApp (EApp (EVar (nat 7)) (EVar (nat 6))) (EVar (nat 3)))
                                        tMaybeTy
                                        [ eNothing
                                        , ELam ModeP TMultMany tTy $
                                            -- 0 = ta, 1 = b, 2 = a, ..., 10 = eqTy
                                            ECase
                                                TMultMany
                                                (EApp (EApp (EVar (nat 10)) (EVar (nat 2))) (EVar (nat 0)))
                                                tMaybeTy
                                                [ eNothing
                                                , eJust (EVar (nat 1))
                                                ]
                                        ]
                                ]
                        ]
                ]

    acceptsType = arrTy tExp tBool
    acceptsDef =
        -- 0 = synth, 1 = lk, 2 = eqTy
        ELam ModeP TMultMany tExp $
            ECase
                TMultMany
                (EApp (EApp (EVar (nat 1)) eCNil) (EVar (nat 0)))
                tBool
                [ eFalse
                , ELam ModeP TMultMany tTy eTrue
                ]

testProofToIota :: IO ()
testProofToIota = do
    let wellTypedProg = eEApp (eELam eTBool (eEVar eZ)) eEBool
        illTypedProg = eEApp eEBool eEBool
        okExpr = miniAcceptsExpr wellTypedProg
        badExpr = miniAcceptsExpr illTypedProg
    -- Certify both closed terms in the dependent Core kernel first.
    assert "DHCore.Dep.Force.accepts certifies mini checker (True case)" (DepForce.accepts miniSig okExpr)
    assert "DHCore.Dep.Force.accepts certifies mini checker (False case)" (DepForce.accepts miniSig badExpr)
    checkDiffRTerm "proof-to-iota: accepts ((\\x:Bool. x) True)" miniSig (eraseTerm okExpr) (Just True) Nothing
    checkDiffRTerm "proof-to-iota: accepts (True True)" miniSig (eraseTerm badExpr) (Just False) Nothing
    -- Differential Tromp BLC & BLC-opt check + bit-size comparison on proof-to-iota!
    let checkProofBLC label e expectedBool = do
            let kRaw = bitsToString (compileBLC miniSig e)
                kOpt = bitsToString (compileBLCOpt miniSig e)
            rawT <- assertRight (label ++ " rtermToBLC") (rtermToBLC miniSig (eraseTerm e))
            optT <- assertRight (label ++ " rtermToBLCOpt") (rtermToBLCOpt miniSig (eraseTerm e))
            assert (label ++ " BLC matches kernel compileBLC") (encodeBLCString rawT == kRaw)
            assert (label ++ " BLC-opt matches kernel compileBLCOpt") (encodeBLCString optT == kOpt)
            rawRT <- assertRight (label ++ " parseBLC raw") (parseBLCString kRaw)
            optRT <- assertRight (label ++ " parseBLC opt") (parseBLCString kOpt)
            assert (label ++ " BLC raw round-trip") (rawRT == rawT)
            assert (label ++ " BLC opt round-trip") (optRT == optT)
            (mbRaw, stepsRaw) <- assertRight (label ++ " readBLCBool raw") (readBLCBool 2000000 rawRT)
            (mbOpt, stepsOpt) <- assertRight (label ++ " readBLCBool opt") (readBLCBool 2000000 optRT)
            assert (label ++ " BLC raw == expectedBool") (mbRaw == Just expectedBool)
            assert (label ++ " BLC opt == expectedBool") (mbOpt == Just expectedBool)
            putStrLn
                ( "PASS BLC "
                    ++ label
                    ++ " | raw="
                    ++ show (bsBits (blcStats rawT))
                    ++ "b ("
                    ++ show stepsRaw
                    ++ " steps), opt="
                    ++ show (bsBits (blcStats optT))
                    ++ "b ("
                    ++ show stepsOpt
                    ++ " steps)"
                )
    checkProofBLC "proof-to-blc: accepts ((\\x:Bool. x) True)" okExpr True
    checkProofBLC "proof-to-blc: accepts (True True)" badExpr False

testBLCAndCertificates :: IO ()
testBLCAndCertificates = do
    -- 25-bit Y_Tromp encoding and round-trip
    let yBits = encodeBLCString yTrompBLC
    assert "Y_Tromp is 25 bits" (length yBits == 25 && yBits == "0001000110100001110011010")
    yRT <- assertRight "parseBLCString yTromp" (parseBLCString yBits)
    assert "Y_Tromp round-trip" (yRT == yTrompBLC)
    -- Differential evalBLC across Bool, Peano Nat (EFix), List, and RLet
    let checkBLCRTerm label rt mBool mNat = do
            rawT <- assertRight (label ++ " rtermToBLC") (rtermToBLC testSig rt)
            optT <- assertRight (label ++ " rtermToBLCOpt") (rtermToBLCOpt testSig rt)
            rVal <- case evalRTerm (nat 50000) rt of
                Nothing -> do
                    hPutStrLn stderr ("FAIL (BLC " ++ label ++ "): evalRTerm out of fuel")
                    exitFailure
                Just v -> pure v
            _ <- assertRight (label ++ " evalBLC raw") (evalBLC 500000 rawT)
            _ <- assertRight (label ++ " evalBLC opt") (evalBLC 500000 optT)
            (okRaw, _) <- assertRight (label ++ " matchBLCRTerm raw") (matchBLCRTerm 500000 testSig rawT rVal)
            (okOpt, _) <- assertRight (label ++ " matchBLCRTerm opt") (matchBLCRTerm 500000 testSig optT rVal)
            assert (label ++ " BLC raw == evalRTerm") okRaw
            assert (label ++ " BLC opt == evalRTerm") okOpt
            case mBool of
                Nothing -> pure ()
                Just eb -> do
                    (gb, _) <- assertRight (label ++ " readBLCBool") (readBLCBool 500000 optT)
                    assert (label ++ " BLC Bool readout") (gb == Just eb)
            case mNat of
                Nothing -> pure ()
                Just en -> do
                    (gn, _) <- assertRight (label ++ " readBLCNat") (readBLCNat 500000 optT)
                    assert (label ++ " BLC Nat readout") (gn == Just en)
    checkBLCRTerm "not True" (RApp rNot rTrue) (Just False) Nothing
    checkBLCRTerm "not False" (RApp rNot rFalse) (Just True) Nothing
    checkBLCRTerm "plus 2 3" (RApp (RApp rPlus (rNat 2)) (rNat 3)) Nothing (Just 5)
    let list1 = rCons rTrue (rCons rFalse (rCons rTrue rNil))
    checkBLCRTerm "length [T,F,T]" (RApp rLength list1) Nothing (Just 3)
    checkBLCRTerm "RLet sharing" (RLet (RApp rNot rFalse) (RApp (RApp rAnd (RVar (nat 0))) (RVar (nat 0)))) (Just True) Nothing
    -- Selectable --cert modes (canonical names + substructural synonyms) and tier classification
    assert "parseCertMode iota" (parseCertMode "iota" == Right CertIota)
    assert "parseCertMode bciwk synonym" (parseCertMode "bciwk" == Right CertIota)
    assert "parseCertMode sk synonym" (parseCertMode "sk" == Right CertIota)
    assert "parseCertMode blc-opt" (parseCertMode "blc-opt" == Right CertBLCOpt)
    assert "parseCertMode zeta" (parseCertMode "zeta" == Right CertZeta)
    assert "parseCertMode bci synonym" (parseCertMode "bci" == Right CertZeta)
    assert "parseCertMode kappa" (parseCertMode "kappa" == Right CertKappa)
    assert "parseCertMode bck synonym" (parseCertMode "bck" == Right CertKappa)
    assert "parseCertMode rho" (parseCertMode "rho" == Right CertRho)
    assert "parseCertMode rosser synonym" (parseCertMode "rosser" == Right CertRho)
    assert "parseCertMode bciw synonym" (parseCertMode "bciw" == Right CertRho)
    assert "parseCertMode ij synonym" (parseCertMode "ij" == Right CertRho)
    assert "parseCertMode system-t" (parseCertMode "system-t" == Right CertSystemT)
    assert "parseCertMode hilbert" (parseCertMode "hilbert" == Right CertHilbert)
    assert "parseCertMode lf" (parseCertMode "lf" == Right CertLF)
    assert "parseCertMode auto" (parseCertMode "auto" == Right CertAuto)
    assert "parseCertMode auto-tier" (parseCertMode "auto-tier" == Right CertAutoTier)
    assert "parseCertMode resource synonym" (parseCertMode "resource" == Right CertAutoTier)
    assert "parseCertMode auto-size" (parseCertMode "auto-size" == Right CertAutoSize)
    assert "parseCertMode smallest synonym" (parseCertMode "smallest" == Right CertAutoSize)
    -- WHNF-preserving bracket abstraction: \f x. f x and \x. Omega x never eta-contract!
    let etaWrap = BLLam (BLLam (BLApp (BLVar 1) (BLVar 0)))
        omegaBLC = BLApp (BLLam (BLApp (BLVar 0) (BLVar 0))) (BLLam (BLApp (BLVar 0) (BLVar 0)))
        etaOmega = BLLam (BLApp omegaBLC (BLVar 0))
    etaWrapH <- assertRight "abstractToHTerm etaWrap" (abstractToHTerm CTierBCI etaWrap)
    assert "etaWrap compiles without eta-collapse (C (B B I) I, not HI)" (etaWrapH == HApp (HApp HC (HApp (HApp HB HB) HI)) HI)
    etaOmegaH <- assertRight "abstractToHTerm etaOmega" (abstractToHTerm CTierBCIW etaOmega)
    assert
        "etaOmega compiles to WHNF-preserving B Omega I"
        ( case etaOmegaH of
            HApp (HApp HB _) HI -> True
            _ -> False
        )
    let idTerm = BLLam (BLVar 0)
        kTerm = BLLam (BLLam (BLVar 1))
        wTerm = BLLam (BLLam (BLApp (BLApp (BLVar 1) (BLVar 0)) (BLVar 0)))
    assert "classify id == CTierBCI" (classifyBLCTier idTerm == CTierBCI)
    assert "classify K == CTierBCK" (classifyBLCTier kTerm == CTierBCK)
    assert "classify W == CTierBCIW" (classifyBLCTier wTerm == CTierBCIW)
    -- Tromp's Y_Tromp uses f once and each x twice (zero K weakening): genuine lambda-I / Rosser rho!
    assert "classify Y_Tromp == CTierBCIW (Rosser rho)" (classifyBLCTier yTrompBLC == CTierBCIW)
    (zetaBits, nZeta) <- assertRight "lower id to zeta" (lowerToOnePointBits CertZeta idTerm)
    (kappaBits, nKappa) <- assertRight "lower K to kappa" (lowerToOnePointBits CertKappa kTerm)
    (rhoWBits, nRhoW) <- assertRight "lower W to Rosser rho" (lowerToOnePointBits CertRho wTerm)
    (rhoYBits, nRhoY) <- assertRight "lower Y_Tromp to Rosser rho" (lowerToOnePointBits CertRho yTrompBLC)
    assert "one-point basis bit lengths > 0" (nZeta > 0 && nKappa > 0 && nRhoW > 0 && nRhoY > 0)
    parsedFree <- assertRight "open syntax is parsed" (parseBLCString "10")
    let badScopes =
            [ ("index -1 at depth 1", BLLam (BLVar (-1)))
            , ("index 0 at depth 0", parsedFree)
            , ("index 1 at depth 1", BLLam (BLVar 1))
            ]
        rejectsScope why = either (why `isInfixOf`) (const False)
        testBadScope (why, term) =
            assert
                ("all one-point emitters reject " ++ why)
                ( all (\mode -> rejectsScope why (lowerToOnePointBits mode term)) [CertZeta, CertKappa, CertRho]
                    && rejectsScope why (lowerAutoBLCBits term)
                )
        openWorker = BLApp (BLVar 0) idTerm
        closedWorker = BLLam openWorker
    mapM_ testBadScope badScopes
    openWorkerH <- assertRight "abstract the open worker" (abstractToHTerm CTierBCI openWorker)
    assert "abstraction retains the open worker dependency" (openWorkerH == HApp (HVar Zero) HI)
    (workerBits, workerLen) <- assertRight "emit the worker after abstracting its dependency" (lowerToOnePointBits CertZeta closedWorker)
    assert "auto emits the same closed worker" (lowerAutoBLCBits closedWorker == Right (CTierBCI, workerBits, workerLen))
    -- Identity-framed self-evaluating binary bitstream round-trips (.iota, .rho, .kappa, .zeta, .blc)
    let checkBinRoundTrip label mode expectedMode expectedPrefix asciiBits = do
            assert (label ++ " identity prefix matches") (certModeIdentityPrefix mode == Just expectedPrefix)
            packed <- assertRight (label ++ " packBitstream") (packBitstream mode asciiBits)
            let expectedLen = (length expectedPrefix + length asciiBits + 7) `div` 8
            assert (label ++ " packed byte length") (BS.length packed == expectedLen)
            (gotMode, gotBits) <- assertRight (label ++ " unpackBitstream") (unpackBitstream packed)
            assert (label ++ " unpacked mode") (gotMode == expectedMode)
            assert (label ++ " bit-for-bit equality") (gotBits == asciiBits)
    checkBinRoundTrip ".iota (S)" CertIota CertIota "0011" (encodeIotaBits iotaS)
    checkBinRoundTrip ".iota (1-bit leaf)" CertIota CertIota "0011" "1"
    checkBinRoundTrip ".iota (I itself)" CertIota CertIota "0011" (encodeIotaBits iotaI)
    checkBinRoundTrip ".rho (W)" CertRho CertRho "001010011011" rhoWBits
    checkBinRoundTrip ".rho (Y_Tromp)" CertRho CertRho "001010011011" rhoYBits
    checkBinRoundTrip ".kappa (K)" CertKappa CertKappa "00010111" kappaBits
    checkBinRoundTrip ".zeta (id)" CertZeta CertZeta "00100100110111" zetaBits
    checkBinRoundTrip ".blc (Y_Tromp)" CertBLC CertBLC "010010" yBits
    checkBinRoundTrip ".blc-opt (Y_Tromp)" CertBLCOpt CertBLC "010010" yBits
    -- Verify exact packed byte payloads (0011 + 1 -> 0x38; 0011 + 011 -> 0x36; 010010 + 0010 -> 0x48, 0x80)
    assert "packed .iota leaf byte == [0x38]" (packBitstream CertIota "1" == Right (BS.pack [0x38]))
    assert "packed .iota I byte == [0x36]" (packBitstream CertIota "011" == Right (BS.pack [0x36]))
    assert "packed .blc id bytes == [0x48, 0x80]" (packBitstream CertBLC "0010" == Right (BS.pack [0x48, 0x80]))
    assert "packed .kappa K prefix byte == 0x17" (fmap (BS.take 1) (packBitstream CertKappa kappaBits) == Right (BS.pack [0x17]))
    assert "packBitstream rejects CertAuto" (either (const True) (const False) (packBitstream CertAuto "1"))
    assert "packBitstream rejects CertAutoTier" (either (const True) (const False) (packBitstream CertAutoTier "1"))
    assert "packBitstream rejects CertAutoSize" (either (const True) (const False) (packBitstream CertAutoSize "1"))
    assert "packBitstream rejects CertLF" (either (const True) (const False) (packBitstream CertLF "1"))
    assert "packBitstream rejects incomplete combinator tree" (either (const True) (const False) (packBitstream CertIota "01"))
    assert "packBitstream rejects trailing combinator bits" (either (const True) (const False) (packBitstream CertIota "0111"))
    assert "packBitstream rejects truncated BLC term" (either (const True) (const False) (packBitstream CertBLC "001"))
    assert "unpackBitstream rejects empty bytestring" (either (const True) (const False) (unpackBitstream BS.empty))
    assert "unpackBitstream rejects unknown prefix" (either (const True) (const False) (unpackBitstream (BS.pack [0xFF])))
    assert "unpackBitstream rejects truncated tree" (either (const True) (const False) (unpackBitstream (BS.pack [0x30])))
    assert "unpackBitstream rejects non-zero trailing pad" (either (const True) (const False) (unpackBitstream (BS.pack [0x39])))
    assert "unpackBitstream rejects extra trailing zero byte" (either (const True) (const False) (unpackBitstream (BS.pack [0x38, 0x00])))
    assert "K rejected by zeta" (either (const True) (const False) (lowerToOnePointBits CertZeta kTerm))
    assert "K rejected by rho" (either (const True) (const False) (lowerToOnePointBits CertRho kTerm))
    assert "W rejected by kappa" (either (const True) (const False) (lowerToOnePointBits CertKappa wTerm))
    assert "Y_Tromp rejected by strongly-normalizing zeta" (either (const True) (const False) (lowerToOnePointBits CertZeta yTrompBLC))
    assert "Y_Tromp rejected by strongly-normalizing kappa" (either (const True) (const False) (lowerToOnePointBits CertKappa yTrompBLC))
    -- Omega contains zero Y_Tromp yet is cleanly rejected by verified kernel zeta/kappa (no containsYTromp heuristic)
    assert "classify Omega == CTierBCIW" (classifyBLCTier omegaBLC == CTierBCIW)
    assert "Omega rejected by zeta" (either (const True) (const False) (lowerToOnePointBits CertZeta omegaBLC))
    assert "Omega rejected by kappa" (either (const True) (const False) (lowerToOnePointBits CertKappa omegaBLC))
    -- Auto and explicit emission agree on each of the specialized bases.
    assert "lowerAutoBLCBits id matches zeta" (lowerAutoBLCBits idTerm == Right (CTierBCI, zetaBits, nZeta))
    assert "lowerAutoBLCBits K matches kappa" (lowerAutoBLCBits kTerm == Right (CTierBCK, kappaBits, nKappa))
    assert "lowerAutoBLCBits W matches rho" (lowerAutoBLCBits wTerm == Right (CTierBCIW, rhoWBits, nRhoW))
    assert "lowerAutoBLCBits Y_Tromp matches rho" (lowerAutoBLCBits yTrompBLC == Right (CTierBCIW, rhoYBits, nRhoY))
    let hilbReport = formatHilbertCertReport "id" idTerm
    assert "Hilbert cert report verifies all 3 certs" ("Just" `isInfixOf` hilbReport)
    assert "Hilbert cert report points Dependent Core proofs to --cert=lf" ("--cert=lf" `isInfixOf` hilbReport)
    assert "LF cert report verifies id and beta" ("= True" `isInfixOf` formatLFCertReport "id" idTerm)
    -- Verified kernel Gödel System T compiler (Layer 1 EFix-free, Layer 2 primrec Nat TRec, and fail-closed negatives)
    let eS x = conE 1 1 [x]
        notBoolE = ELam ModeP TMultMany tBool (ECase TMultMany (EVar Zero) tBool [eTrue, eFalse])
        notTrueE = EApp notBoolE eTrue
        plusNatE =
            EFix
                (arrTy tNat (arrTy tNat tNat))
                ( ELam
                    ModeP
                    TMultMany
                    tNat
                    ( ECase
                        TMultMany
                        (EVar Zero)
                        (arrTy tNat tNat)
                        [ ELam ModeP TMultMany tNat (EVar Zero)
                        , ELam ModeP TMultMany tNat (ELam ModeP TMultMany tNat (eS (EApp (EApp (EVar (nat 3)) (EVar (nat 1))) (EVar Zero))))
                        ]
                    )
                )
        plus23E = EApp (EApp plusNatE (eS (eS eZ))) (eS (eS (eS eZ)))
        fixLoopBoolE = EFix (arrTy tBool tBool) (ELam ModeP TMultMany tBool (EApp (EVar (nat 1)) (EVar Zero)))
        badGeneralRecE = miniAcceptsExpr (eEApp (eELam eTBool (eEVar eZ)) eEBool)
    case checkClosed miniSig notBoolE of
        Nothing -> do
            hPutStrLn stderr "FAIL: checkClosed miniSig notBoolE returned Nothing"
            exitFailure
        Just chk@(Checked _ notTy notDeriv) -> do
            sysNotRep <- assertRight "SystemT Layer 1 notBool" (compileAndVerifyChecked "notBool" miniSig notBoolE chk)
            assert "SystemT Layer 1 notBool mode" (strMode sysNotRep == "logical (EFix-free)")
            assert "SystemT Layer 1 notBool tty" (strTTy sysNotRep == KBeta.TArr KBeta.TNat KBeta.TNat)
            assert "SystemT Layer 1 notBool evalSysT == Nothing (function)" (strEvalNat sysNotRep == Nothing)
            assert "SystemT Layer 1 notBool sizes > 0" (strTTermNodes sysNotRep > 0 && strIotaBits sysNotRep > 0)
            let sysNotTxt = formatSystemTReport sysNotRep
            assert "SystemT Layer 1 report header & mode" ("DHCore.Dep.Hilbert.SystemTCompile" `isInfixOf` sysNotTxt && "logical (EFix-free)" `isInfixOf` sysNotTxt)
            -- Host LFDagExport round-trip, checkLFDag, live reflectLFDagHasType, and tamper controls on kernel-checked Bool id/not
            dag <- assertRight "exportHasTypeToLFDag notBool" (exportHasTypeToLFDag miniSig [] notBoolE notDeriv)
            let lfSig = coreSig miniSig
                targetJ = CJHasType [] notBoolE notTy
                targetFam = encodeJudgment targetJ
                bits = encodeLFDagBits dag
            assert "LFDagExport notBool bits round-trip" (decodeLFDagBits bits == Just dag)
            assert "LFDagExport notBool checkLFDag" (checkLFDag lfSig dag targetFam)
            assert "LFDagExport notBool tamper drop-last rejected" (not (checkLFDag lfSig (tamperLFDagDropLast dag) targetFam))
            assert "LFDagExport notBool tamper mutate-rule rejected" (not (checkLFDag lfSig (tamperLFDagMutateRule dag) targetFam))
            assert "LFDagExport notBool wrong judgment rejected" (not (checkLFDag lfSig dag (encodeJudgment (CJHasType [] eTrue tBool))))
            assert "LFDagExport notBool truncated bits rejected" (decodeLFDagBits (drop 1 bits) /= Just dag)
    case checkClosed miniSig notTrueE of
        Nothing -> do
            hPutStrLn stderr "FAIL: checkClosed miniSig notTrueE returned Nothing"
            exitFailure
        Just chk -> do
            rep <- assertRight "SystemT Layer 1 not True" (compileAndVerifyChecked "notTrue" miniSig notTrueE chk)
            assert "SystemT Layer 1 notTrue mode" (strMode rep == "logical (EFix-free)")
            assert "SystemT Layer 1 notTrue tty == TNat" (strTTy rep == KBeta.TNat)
            assert "SystemT Layer 1 notTrue evalSysT == Just 0" (strEvalNat rep == Just 0)
    case checkClosed miniSig plus23E of
        Nothing -> do
            hPutStrLn stderr "FAIL: checkClosed miniSig plus23E returned Nothing"
            exitFailure
        Just chk -> do
            rep <- assertRight "SystemT Layer 2 plus 2 3" (compileAndVerifyChecked "plus23" miniSig plus23E chk)
            assert "SystemT Layer 2 plus23 mode" (strMode rep == "primrec (Nat TRec)")
            assert "SystemT Layer 2 plus23 tty == TNat" (strTTy rep == KBeta.TNat)
            assert "SystemT Layer 2 plus23 evalSysT == Just 5" (strEvalNat rep == Just 5)
            assert "SystemT Layer 2 plus23 report mentions 5" ("evalSysT:  5" `isInfixOf` formatSystemTReport rep)
    case checkClosed miniSig fixLoopBoolE of
        Nothing -> do
            hPutStrLn stderr "FAIL: checkClosed miniSig fixLoopBoolE returned Nothing"
            exitFailure
        Just chk ->
            assert
                "SystemT fails closed on non-Nat EFix loop"
                (either (const True) (const False) (compileAndVerifyChecked "fixLoopBool" miniSig fixLoopBoolE chk))
    case checkClosed miniSig badGeneralRecE of
        Nothing -> do
            hPutStrLn stderr "FAIL: checkClosed miniSig badGeneralRecE returned Nothing"
            exitFailure
        Just chk ->
            assert
                "SystemT fails closed on general recursive miniAcceptsExpr"
                (either (const True) (const False) (compileAndVerifyChecked "miniAccepts" miniSig badGeneralRecE chk))
    putStrLn ("PASS BLC, one-point bases (zeta=" ++ show nZeta ++ "b, kappa=" ++ show nKappa ++ "b, rho(W)=" ++ show nRhoW ++ "b, rho(Y)=" ++ show nRhoY ++ "b), WHNF eta, SystemT, Hilbert, and LFDag checks")

-- ---------------------------------------------------------------------------
-- Optional .ohs end-to-end differential tests (--ohs FILE.ohs ENTRY)
-- ---------------------------------------------------------------------------

testOhsEntry :: FilePath -> String -> IO ()
testOhsEntry path entryName = do
    let fuel = 5000000
    ohs <- readOhsFile path >>= assertRight ("readOhsFile " ++ path)
    (_, env) <- assertRight ("checkLinkedOhs " ++ path) (checkLinkedOhs True False False [] ohs)
    let qualEntry = ohsModuleName ohs ++ "." ++ entryName
        targetEntry =
            if qualEntry `elem` [ceName e | e <- checkedEnvEntries env]
                then qualEntry
                else entryName
    (cm, closedRT) <- assertRight ("compileCheckedEntry " ++ targetEntry) (compileCheckedEntry env targetEntry)
    let sig = checkedEnvSig env
    rVal <- case evalRTerm (nat 50000) closedRT of
        Nothing -> do
            hPutStrLn stderr ("FAIL (" ++ entryName ++ "): evalRTerm out of fuel")
            exitFailure
        Just v -> pure v
    combV84 <- assertRight (entryName ++ " comb v8.4") (emitCombV84 cm)
    combPrint <- assertRight (entryName ++ " comb print") (emitCombV84Print cm)
    assert (entryName ++ " v8.4 header") ("v8.4\n" `isPrefixOf` combV84)
    assert (entryName ++ " print wrapper") ("IO.print " `isInfixOf` combPrint)
    jsonOut <- assertRight (entryName ++ " json") (emitCombinateJson cm)
    assert (entryName ++ " json root") (("\"root\":\"" ++ targetEntry ++ "\"") `isInfixOf` jsonOut)
    _ <- assertRight (entryName ++ " evalComb") (evalComb fuel cm)
    (combOk, combSteps) <- assertRight (entryName ++ " matchCombRTerm") (matchCombRTerm fuel sig cm rVal)
    assert (entryName ++ " evalComb == evalRTerm") combOk
    tree <- assertRight (entryName ++ " combModuleToIota") (combModuleToIota cm)
    let bits = encodeIotaBits tree
        st = iotaStats tree
    bitsRT <- assertRight (entryName ++ " parseIotaBits") (parseIotaBits bits)
    assert (entryName ++ " bits round-trip") (bitsRT == tree)
    _ <- assertRight (entryName ++ " evalIota") (evalIota fuel bitsRT)
    (iotaOk, iotaSteps) <- assertRight (entryName ++ " matchIotaRTerm") (matchIotaRTerm fuel sig bitsRT rVal)
    assert (entryName ++ " evalIota == evalRTerm") iotaOk
    -- Live flat DAG LF export, bijective-base-2 round-trip, checkLFDag, reflectLFDagHasType, and tamper controls
    lfRep <- assertRight (entryName ++ " exportAndVerifyOhsEntry") (exportAndVerifyOhsEntry env targetEntry)
    assert (entryName ++ " LFDag checkLFDag") (ldrCheckOk lfRep)
    assert (entryName ++ " LFDag bits round-trip") (ldrRoundTripOk lfRep)
    assert (entryName ++ " LFDag reflectLFDagHasType derivSize > 0") (ldrReflectedDerivSize lfRep > 0)
    let lfSig = coreSig sig
        lfTarget = encodeJudgment (CJHasType [] (ldrClosedExpr lfRep) (ldrClosedTy lfRep))
    assert (entryName ++ " LFDag tamper drop-last rejected") (not (checkLFDag lfSig (tamperLFDagDropLast (ldrDag lfRep)) lfTarget))
    assert (entryName ++ " LFDag tamper mutate-rule rejected") (not (checkLFDag lfSig (tamperLFDagMutateRule (ldrDag lfRep)) lfTarget))
    let lfTxt = formatLFDagReport lfRep Nothing Nothing (Just (length bits))
    assert (entryName ++ " LFDag report mentions reflected OK") ("reflected: OK" `isInfixOf` lfTxt && "checkLFDag: True" `isInfixOf` lfTxt)
    when (entryName == "deepTwo") $ do
        sysRep <- assertRight (entryName ++ " compileAndVerifySystemTEntry") (compileAndVerifySystemTEntry env targetEntry)
        assert (entryName ++ " SystemT mode == primrec (Nat TRec)") (strMode sysRep == "primrec (Nat TRec)")
        assert (entryName ++ " SystemT evalSysT == Just 1") (strEvalNat sysRep == Just 1)
        assert (entryName ++ " SystemT report mentions primrec") ("primrec (Nat TRec)" `isInfixOf` formatSystemTReport sysRep)
    -- Verify split --cert=auto-tier / --cert=auto-size / --cert=auto reports
    blcEntry <- assertRight (entryName ++ " rtermToBLC") (rtermToBLC sig closedRT)
    let tierRep = formatAutoModeReport CertAutoTier env targetEntry (Just (length bits)) blcEntry
        sizeRep = formatAutoModeReport CertAutoSize env targetEntry (Just (length bits)) blcEntry
        bothRep = formatAutoModeReport CertAuto env targetEntry (Just (length bits)) blcEntry
    assert (entryName ++ " auto-tier report") ("cert-mode: auto-tier" `isInfixOf` tierRep && "selected:" `isInfixOf` tierRep)
    assert (entryName ++ " auto-size report") ("cert-mode: auto-size" `isInfixOf` sizeRep && "selected:" `isInfixOf` sizeRep && "iota" `isInfixOf` sizeRep)
    assert (entryName ++ " auto report") ("selected-tier:" `isInfixOf` bothRep && "selected-size:" `isInfixOf` bothRep)
    -- Verify kernel-proved contextual superoptimization (--superopt) and --superopt --cert=lf reflection
    ser <- assertRight (entryName ++ " superoptCheckedEntry") (superoptCheckedEntry env targetEntry)
    assert (entryName ++ " superopt HasType derivSize > 0") (serOptDerivSize ser > 0)
    assert
        (entryName ++ " superopt BLC bits <= baseline")
        (serSuperoptBLCBits ser <= serBaseBLCBits ser)
    when (entryName == "deepTwo") $
        assert
            (entryName ++ " superopt BLC bits strictly smaller than baseline")
            (serSuperoptBLCBits ser < serBaseBLCBits ser)
    (supBlcOk, supBlcSteps) <-
        assertRight
            (entryName ++ " matchBLCRTerm superopt")
            (matchBLCRTerm fuel sig (serSuperoptBLC ser) rVal)
    assert (entryName ++ " evalBLC superopt == evalRTerm") supBlcOk
    lfSupRep <-
        assertRight
            (entryName ++ " exportAndVerifySuperoptOhsEntry")
            (exportAndVerifySuperoptOhsEntry env targetEntry)
    assert (entryName ++ " superopt LFDag checkLFDag") (ldrCheckOk lfSupRep)
    assert (entryName ++ " superopt LFDag bits round-trip") (ldrRoundTripOk lfSupRep)
    assert (entryName ++ " superopt LFDag reflected derivSize > 0") (ldrReflectedDerivSize lfSupRep > 0)
    putStrLn
        ( "PASS .ohs "
            ++ entryName
            ++ " | defs="
            ++ show (length (cmDefs cm))
            ++ ", "
            ++ show (isIotaLeaves st)
            ++ " ι, depth "
            ++ show (isDepth st)
            ++ ", comb="
            ++ show combSteps
            ++ " steps, iota="
            ++ show iotaSteps
            ++ " steps, superopt="
            ++ show (serSuperoptBLCBits ser)
            ++ "b/"
            ++ show (serBaseBLCBits ser)
            ++ "b (blc="
            ++ show supBlcSteps
            ++ " steps), lfdag="
            ++ show (ldrDagNodes lfRep)
            ++ " nodes ("
            ++ show (ldrDagBits lfRep)
            ++ "b, derivSize="
            ++ show (ldrReflectedDerivSize lfRep)
            ++ ", "
            ++ ldrAxiomsTag lfRep
            ++ ")"
        )

data BootSpec = BootSpec
    { bsCheckBlc :: !FilePath
    , bsCheckBitsBlc :: !FilePath
    , bsCheckBundle :: !FilePath
    , bsTargetOhs :: !FilePath
    , bsTargetEntry :: !String
    , bsEmitCombDir :: !(Maybe FilePath)
    }

testLFDagBoot :: Bool -> BootSpec -> IO ()
testLFDagBoot fastBoot bs = do
    let fuel = 50000000
    checkBlcBytes <- BS.readFile (bsCheckBlc bs)
    checkBitsBlcBytes <- BS.readFile (bsCheckBitsBlc bs)
    checkBlcTerm <- assertRight ("unpackCheckLFDagBLC " ++ bsCheckBlc bs) (unpackCheckLFDagBLC checkBlcBytes)
    checkBitsBlcTerm <- assertRight ("unpackCheckLFDagBLC " ++ bsCheckBitsBlc bs) (unpackCheckLFDagBLC checkBitsBlcBytes)
    checkOhs <- readOhsFile (bsCheckBundle bs) >>= assertRight ("readOhsFile " ++ bsCheckBundle bs)
    (_, checkEnv) <- assertRight ("checkLinkedOhs " ++ bsCheckBundle bs) (checkLinkedOhs True False False [] checkOhs)
    let qualCheck = ohsModuleName checkOhs ++ ".checkLFDag"
        checkEntryName =
            if qualCheck `elem` [ceName e | e <- checkedEnvEntries checkEnv]
                then qualCheck
                else "checkLFDag"
    (_, checkRTerm) <- assertRight ("compileCheckedEntry " ++ checkEntryName) (compileCheckedEntry checkEnv checkEntryName)
    checkCombExpr <-
        assertRight
            ("verified compileMhs " ++ checkEntryName)
            (fromKernelCombTerm (KCombSyntax.compileOpt (KLambda.rtermToLam (checkedEnvSig checkEnv) checkRTerm)))
    let runBlcCase label sigBlc dag target want = do
            let term = BLApp (BLApp (BLApp checkBlcTerm sigBlc) (encodeLFDagBLC dag)) (encodeLFFamBLC target)
            (got, steps) <- assertRight (label ++ " checkLFDag.blc") (readBLCBool fuel term)
            assert (label ++ " checkLFDag.blc == " ++ show want ++ " (got " ++ show got ++ ")") (got == Just want)
            pure steps
        runBitsCase label sigBlc bits target want = do
            let term = BLApp (BLApp (BLApp checkBitsBlcTerm sigBlc) (encodeBitsBLC bits)) (encodeLFFamBLC target)
            (got, steps) <- assertRight (label ++ " checkLFDagBits.blc") (readBLCBool fuel term)
            assert (label ++ " checkLFDagBits.blc == " ++ show want ++ " (got " ++ show got ++ ")") (got == Just want)
            pure steps
        emitCombOnly label sigC dag target mOutFile = do
            applied <- assertRight (label ++ " applyCheckLFDagCombPre") (applyCheckLFDagCombPre checkCombExpr sigC dag target)
            case (bsEmitCombDir bs, mOutFile) of
                (Just dir, Just fname) -> do
                    combPrint <- assertRight (label ++ " emitCombV84PrintExpr") (emitCombV84PrintExpr "main" applied)
                    writeFile (dir ++ "/" ++ fname) (combPrint ++ "\n")
                _ -> pure ()
            pure applied
        runCombCase label sigC dag target want mOutFile = do
            applied <- emitCombOnly label sigC dag target mOutFile
            let cm = CombModule "main" [("main", applied)]
            (got, steps) <- assertRight (label ++ " readCombBool") (readCombBool fuel cm)
            assert (label ++ " checkLFDag.comb == " ++ show want ++ " (got " ++ show got ++ ")") (got == Just want)
            pure steps
    -- 1. Hilbert LF example (2 nodes)
    let sigHilbAtom = case sigHilbertLF of
            MkLFSig fk ods eqs -> MkLFSig fk (ods ++ [LFCon Zero]) eqs
        sigHilbBlc = encodeLFSigBLC sigHilbAtom
        hilbBits = encodeLFDagBits dagHilbertExample
    sigHilbComb <- assertRight "precompileLFSigComb Hilbert" (precompileLFSigComb sigHilbAtom)
    sH1 <- runBlcCase "Hilbert valid" sigHilbBlc dagHilbertExample dagHilbertExampleTy True
    sHB1 <- runBitsCase "Hilbert bits valid" sigHilbBlc hilbBits dagHilbertExampleTy True
    _ <- runBlcCase "Hilbert tamper-rule" sigHilbBlc (tamperLFDagMutateRule dagHilbertExample) dagHilbertExampleTy False
    _ <- runBlcCase "Hilbert tamper-trunc" sigHilbBlc (tamperLFDagDropLast dagHilbertExample) dagHilbertExampleTy False
    _ <- runBlcCase "Hilbert wrong-target" sigHilbBlc dagHilbertExample (LFCon Zero) False
    _ <- runBitsCase "Hilbert tamper-bits" sigHilbBlc (drop 1 hilbBits) dagHilbertExampleTy False
    sHC1 <- runCombCase "Hilbert valid comb" sigHilbComb dagHilbertExample dagHilbertExampleTy True (Just "boot_hilbert_ok.comb")
    _ <- runCombCase "Hilbert tamper comb" sigHilbComb (tamperLFDagMutateRule dagHilbertExample) dagHilbertExampleTy False (Just "boot_hilbert_tamper.comb")
    putStrLn
        ( "PASS boot Hilbert (2 nodes) | checkLFDag.blc="
            ++ show sH1
            ++ " steps, checkLFDagBits.blc="
            ++ show sHB1
            ++ " steps, checkLFDag.comb="
            ++ show sHC1
            ++ " steps + 4 tamper controls False"
        )
    -- 2. Dependent Core id :: Bool -> Bool (35 nodes, 946 bits, full 470-rule coreSig!)
    let idSig = coreSig coreDagIdSig
        idSigBlc = encodeLFSigBLC idSig
        idTarget = encodeJudgment coreDagIdJudgment
        idWrongTarget = encodeJudgment (CJHasType [] (ECon Zero Zero [] [] [] [] []) (TCon Zero))
        idBits = encodeLFDagBits coreDagIdExample
    idSigComb <- assertRight "precompileLFSigComb Core id" (precompileLFSigComb idSig)
    sI1 <- runBlcCase "Core id valid" idSigBlc coreDagIdExample idTarget True
    sIB1 <- runBitsCase "Core id bits valid (946b)" idSigBlc idBits idTarget True
    _ <- runBlcCase "Core id tamper-rule" idSigBlc (tamperLFDagMutateRule coreDagIdExample) idTarget False
    _ <- runBlcCase "Core id tamper-trunc" idSigBlc (tamperLFDagDropLast coreDagIdExample) idTarget False
    _ <- runBlcCase "Core id wrong-target" idSigBlc coreDagIdExample idWrongTarget False
    _ <- runBitsCase "Core id tamper-bits" idSigBlc (drop 1 idBits) idTarget False
    sIC1 <- runCombCase "Core id valid comb" idSigComb coreDagIdExample idTarget True (Just "boot_core_id_ok.comb")
    _ <- runCombCase "Core id tamper comb" idSigComb (tamperLFDagMutateRule coreDagIdExample) idTarget False (Just "boot_core_id_tamper.comb")
    putStrLn
        ( "PASS boot Core id (35 nodes, "
            ++ show (length idBits)
            ++ "b) | checkLFDag.blc="
            ++ show sI1
            ++ " steps, checkLFDagBits.blc="
            ++ show sIB1
            ++ " steps, checkLFDag.comb="
            ++ show sIC1
            ++ " steps + 4 tamper controls False"
        )
    -- 3. Real exported .ohs entry (e.g. DepTag.isZero, full coreSig + live reflectLFDagHasType!)
    targetOhs <- readOhsFile (bsTargetOhs bs) >>= assertRight ("readOhsFile " ++ bsTargetOhs bs)
    (_, targetEnv) <- assertRight ("checkLinkedOhs " ++ bsTargetOhs bs) (checkLinkedOhs True False False [] targetOhs)
    let qualTarget = ohsModuleName targetOhs ++ "." ++ bsTargetEntry bs
        targetName =
            if qualTarget `elem` [ceName e | e <- checkedEnvEntries targetEnv]
                then qualTarget
                else bsTargetEntry bs
    lfRep <- assertRight ("exportAndVerifyOhsEntry " ++ targetName) (exportAndVerifyOhsEntry targetEnv targetName)
    assert (targetName ++ " live reflectLFDagHasType derivSize > 0") (ldrCheckOk lfRep && ldrRoundTripOk lfRep && ldrReflectedDerivSize lfRep > 0)
    let depSig = coreSig (checkedEnvSig targetEnv)
        depSigBlc = encodeLFSigBLC depSig
        depDag = ldrDag lfRep
        depTarget = encodeJudgment (CJHasType [] (ldrClosedExpr lfRep) (ldrClosedTy lfRep))
        depWrongTarget = encodeJudgment (CJHasType [] (ECon Zero Zero [] [] [] [] []) (TCon Zero))
        depBits = encodeLFDagBits depDag
    depSigComb <- assertRight ("precompileLFSigComb " ++ targetName) (precompileLFSigComb depSig)
    _ <- emitCombOnly (targetName ++ " tamper comb") depSigComb (tamperLFDagMutateRule depDag) depTarget (Just "boot_deptag_tamper.comb")
    if fastBoot
        then do
            _ <- emitCombOnly (targetName ++ " valid comb") depSigComb depDag depTarget (Just "boot_deptag_ok.comb")
            _ <- runBlcCase (targetName ++ " tamper-rule-0") depSigBlc (tamperLFDagMutateFirstRule depDag) depTarget False
            _ <- runBlcCase (targetName ++ " tamper-trunc-1") depSigBlc (take 1 depDag) depTarget False
            _ <- runBitsCase (targetName ++ " tamper-bits") depSigBlc (drop 1 depBits) depTarget False
            putStrLn
                ( "PASS boot "
                    ++ targetName
                    ++ " ("
                    ++ show (ldrDagNodes lfRep)
                    ++ " nodes, "
                    ++ show (ldrDagBits lfRep)
                    ++ "b, reflected derivSize="
                    ++ show (ldrReflectedDerivSize lfRep)
                    ++ ") | fast-boot emitted .comb + 3 tamper controls False"
                )
        else do
            sD1 <- runBlcCase (targetName ++ " valid") depSigBlc depDag depTarget True
            sDB1 <- runBitsCase (targetName ++ " bits valid") depSigBlc depBits depTarget True
            _ <- runBlcCase (targetName ++ " tamper-rule") depSigBlc (tamperLFDagMutateRule depDag) depTarget False
            _ <- runBlcCase (targetName ++ " tamper-trunc") depSigBlc (tamperLFDagDropLast depDag) depTarget False
            _ <- runBlcCase (targetName ++ " wrong-target") depSigBlc depDag depWrongTarget False
            _ <- runBitsCase (targetName ++ " tamper-bits") depSigBlc (drop 1 depBits) depTarget False
            sDC1 <- runCombCase (targetName ++ " valid comb") depSigComb depDag depTarget True (Just "boot_deptag_ok.comb")
            putStrLn
                ( "PASS boot "
                    ++ targetName
                    ++ " ("
                    ++ show (ldrDagNodes lfRep)
                    ++ " nodes, "
                    ++ show (ldrDagBits lfRep)
                    ++ "b, reflected derivSize="
                    ++ show (ldrReflectedDerivSize lfRep)
                    ++ ") | checkLFDag.blc="
                    ++ show sD1
                    ++ " steps, checkLFDagBits.blc="
                    ++ show sDB1
                    ++ " steps, checkLFDag.comb="
                    ++ show sDC1
                    ++ " steps + 4 tamper controls False"
                )

data TestArgs = TestArgs
    { taOhsCases :: ![(FilePath, String)]
    , taBootCases :: ![BootSpec]
    , taOnlyBoot :: !Bool
    , taFastBoot :: !Bool
    }

parseTestArgs :: [String] -> IO TestArgs
parseTestArgs = go (TestArgs [] [] False False)
  where
    go acc [] = pure acc{taOhsCases = reverse (taOhsCases acc), taBootCases = reverse (taBootCases acc)}
    go acc ("--ohs" : path : entry : rest) =
        go acc{taOhsCases = (path, entry) : taOhsCases acc} rest
    go acc ("--only-boot" : rest) =
        go acc{taOnlyBoot = True} rest
    go acc ("--fast-boot" : rest) =
        go acc{taFastBoot = True} rest
    go acc ("--lfdag-boot" : checkBlc : checkBitsBlc : checkBundle : targetOhs : targetEntry : rest) =
        let (mDir, rest') = case rest of
                ("--emit-boot-comb" : dir : r) -> (Just dir, r)
                _ -> (Nothing, rest)
            spec = BootSpec checkBlc checkBitsBlc checkBundle targetOhs targetEntry mDir
         in go acc{taBootCases = spec : taBootCases acc} rest'
    go _ bad = do
        hPutStrLn stderr ("unexpected arguments: " ++ unwords bad)
        exitFailure

main :: IO ()
main = do
    targs <- getArgs >>= parseTestArgs
    let ohsCases = taOhsCases targs
    unless (taOnlyBoot targs) $ do
        testCanonicalIota
        testBasisCombinators
        testUnencodableLiterals

        -- Booleans and MatchFlag
        checkDiffRTerm "not True" testSig (RApp rNot rTrue) (Just False) Nothing
        checkDiffRTerm "not False" testSig (RApp rNot rFalse) (Just True) Nothing
        checkDiffRTerm "and True False" testSig (RApp (RApp rAnd rTrue) rFalse) (Just False) Nothing
        checkDiffRTerm "and True True" testSig (RApp (RApp rAnd rTrue) rTrue) (Just True) Nothing
        checkDiffRTerm "MatchFlag case" testSig (RCase (RCon Zero (nat 1) [] []) [rFalse, rTrue]) (Just True) Nothing

        -- Peano Nat (RFix + recursion)
        checkDiffRTerm "double 2" testSig (RApp rDouble (rNat 2)) Nothing (Just 4)
        checkDiffRTerm "plus 2 3" testSig (RApp (RApp rPlus (rNat 2)) (rNat 3)) Nothing (Just 5)

        -- List (O / K encoding, length, append)
        let list1 = rCons rTrue (rCons rFalse (rCons rTrue rNil))
            list2 = rCons rFalse rNil
            list3 = rCons rTrue (rCons rFalse rNil)
        checkDiffRTerm "length [T,F,T]" testSig (RApp rLength list1) Nothing (Just 3)
        checkDiffRTerm "length (append [F] [T,F])" testSig (RApp rLength (RApp (RApp rAppend list2) list3)) Nothing (Just 3)
        checkDiffRTerm "append [F] [T,F]" testSig (RApp (RApp rAppend list2) list3) Nothing Nothing

        -- Tag and retained match (RCaseR)
        checkDiffRTerm "tag Z (RCaseR)" testSig (RApp rTag rZ) Nothing Nothing
        checkDiffRTerm "tag (S Z) (RCaseR)" testSig (RApp rTag (rS rZ)) Nothing Nothing
        checkDiffRTerm "deep (S (S Z)) (RCaseR + RFix)" testSig (RApp rDeep (rNat 2)) Nothing Nothing

        -- RBox/RUnbox, RCoLam/RCoApp, RLet, existential slots, RAbsurd
        checkDiffRTerm
            "RUnbox (RBox _) + RCoApp (RCoLam _)"
            testSig
            (RCoApp (RCoLam (RUnbox (RBox rTrue))))
            (Just True)
            Nothing
        checkDiffRTerm
            "RLet sharing"
            testSig
            (RLet (RApp rNot rFalse) (RApp (RApp rAnd (RVar (nat 0))) (RVar (nat 0))))
            (Just True)
            Nothing
        checkDiffRTerm
            "existential/coercion slots"
            testSig
            (RCase (rMkExBox rTrue) [RBox (RCoLam (RLam (RVar (nat 0))))])
            (Just True)
            Nothing
        checkDiffRTerm
            "dead RAbsurd branch"
            testSig
            (RCase rTrue [RAbsurd, rTrue])
            (Just True)
            Nothing

        -- Strict primitive fields (TagPrim) and RCaseLit
        checkDiffRTerm
            "TagPrim IBox 7#"
            testSig
            (RCase (rMkIBox (RLit (intLit 7))) [RLam (RApp (RVar (nat 0)) (RCon Zero Zero [] []))])
            Nothing
            Nothing
        checkDiffRTerm
            "RCaseLit match key"
            testSig
            (RCaseLit (RLit (wordLit 3)) [wordLit 1, wordLit 3] [rFalse, rTrue] rFalse)
            (Just True)
            Nothing
        checkDiffRTerm
            "RCaseLit default with bound scrutinee"
            testSig
            (RCaseLit (RLit (intLit 4)) [intLit 1, intLit 2] [RLit (intLit 9), RLit (intLit 8)] (RVar (nat 0)))
            Nothing
            Nothing
        checkDiffRTerm
            "RCaseLit char match"
            testSig
            (RCaseLit (RLit (charLit 'A')) [charLit 'A', charLit 'B'] [rTrue, rFalse] rFalse)
            (Just True)
            Nothing
        checkDiffRTerm
            "RCaseLit empty keys default"
            testSig
            (RCaseLit (RLit (intLit 5)) [] [] (RVar (nat 0)))
            Nothing
            Nothing

        -- Bonus proof-to-Iota and proof-to-BLC smoke test + selectable certificates
        testProofToIota
        testBLCAndCertificates
        testTierBatch

    -- Optional .ohs artifact checks
    when (not (null ohsCases)) $
        mapM_ (uncurry testOhsEntry) ohsCases

    -- Optional live self-bootstrapping execution of compiled checkLFDag (.blc / .comb)
    when (not (null (taBootCases targs))) $
        mapM_ (testLFDagBoot (taFastBoot targs)) (taBootCases targs)

    putStrLn "ALL TESTCOMB CHECKS PASSED"
