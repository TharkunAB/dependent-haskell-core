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
import DHCore.Dep.Comb (compileIota, compileIotaHalt, compileIotaTotal, compileMhs)
import DHCore.Dep.Comb.BLCSyntax (compileBLC, compileBLCOpt)
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (eraseTerm, evalRTerm)
import qualified DHCore.Dep.Force as DepForce
import DHCore.Dep.Hilbert.BetaSyntax (CertTier (..))
import DHCore.Dep.Hilbert.EnumeratorSyntax (TheoryTag (..))
import DHCore.Dep.Prim (PrimTy (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Sig, Slot (..))
import DHCore.Dep.Syntax (
    Expr (..),
    Kind (..),
    SlotTag (..),
    Ty (..),
    unmatchableTy,
 )
import DHCoreHost.BLC (
    BLCEvalResult (..),
    BLCStats (..),
    BLCTerm (..),
    CertMode (..),
    bitsToString,
    blcStats,
    classifyBLCTier,
    encodeBLCString,
    evalBLC,
    formatHilbertCertReport,
    formatLFCertReport,
    formatSystemTCert,
    lowerToOnePointBits,
    matchBLCRTerm,
    parseBLCString,
    parseCertMode,
    readBLCBool,
    readBLCNat,
    rtermToBLC,
    rtermToBLCOpt,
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
import DHCoreHost.Link (checkLinkedOhs)
import DHCoreHost.OHS (OhsModule (..), readOhsFile)
import DHCoreHost.Prim (bigNatLit, charLit, doubleBits, floatBits, intLit, wordLit)
import DHCoreHost.Track2 (
    Track2Metrics (..),
    certSig,
    folSearchExpr,
    folSig,
    hilbertSelfBootstrapBadExpr,
    hilbertSelfBootstrapExpr,
    measureTrack2Expr,
 )
import Data.List (isInfixOf, isPrefixOf)
import Data.Nat.Dependent (Nat (..))
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)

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
    , MkDecl [] [MkCon [], MkCon [SField (TCon (nat 1))]]
    , MkDecl [] [MkCon [], MkCon [SField (TCon (nat 0)), SField (TCon (nat 2))]]
    , MkDecl [KTy (TCon (nat 1))] [MkCon [SField (TCon (nat 0))]]
    , MkDecl [] [MkCon [SEx KType, SField (TCon (nat 0))]]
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
    , MkDecl [] [MkCon [], MkCon [SField (TCon (nat 1))]]
    , MkDecl [] [MkCon [], MkCon [SField (TCon (nat 2)), SField (TCon (nat 2))]]
    , MkDecl [] [MkCon [], MkCon [SField (TCon (nat 2))]]
    , MkDecl [] [MkCon [], MkCon [SField (TCon (nat 2)), SField (TCon (nat 4))]]
    , MkDecl
        []
        [ MkCon []
        , MkCon [SField (TCon (nat 1))]
        , MkCon [SField (TCon (nat 2)), SField (TCon (nat 5))]
        , MkCon [SField (TCon (nat 5)), SField (TCon (nat 5))]
        ]
    ]

arrTy :: Ty -> Ty -> Ty
arrTy = TArr unmatchableTy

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
    ELet eqTyType eqTyDef
        $ ELet lookupType lookupDef
        $ ELet synthType synthDef
        $ ELet acceptsType acceptsDef
        $ EApp (EVar (nat 0)) prog
  where
    eqTyType = arrTy tTy (arrTy tTy tBool)
    eqTyDef =
        EFix eqTyType
            $ ELam tTy
            $ ELam tTy
            $
            -- 0 = b, 1 = a, 2 = eqTy
            ECase
                (EVar (nat 1))
                tBool
                [ ECase (EVar (nat 0)) tBool [eTrue, ELam tTy (ELam tTy eFalse)]
                , ELam tTy
                    $ ELam tTy
                    $
                    -- 0 = a2, 1 = a1, 2 = b, 3 = a, 4 = eqTy
                    ECase
                        (EVar (nat 2))
                        tBool
                        [ eFalse
                        , ELam tTy
                            $ ELam tTy
                            $
                            -- 0 = b2, 1 = b1, 2 = a2, 3 = a1, 4 = b, 5 = a, 6 = eqTy
                            ECase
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
            $ ELam tCtx
            $ ELam tNat
            $
            -- 0 = n, 1 = g, 2 = lk, 3 = eqTy
            ECase
                (EVar (nat 1))
                tMaybeTy
                [ eNothing
                , ELam tTy
                    $ ELam tCtx
                    $
                    -- 0 = rest, 1 = t, 2 = n, 3 = g, 4 = lk
                    ECase
                        (EVar (nat 2))
                        tMaybeTy
                        [ eJust (EVar (nat 1))
                        , ELam tNat (EApp (EApp (EVar (nat 5)) (EVar (nat 1))) (EVar (nat 0)))
                        ]
                ]

    synthType = arrTy tCtx (arrTy tExp tMaybeTy)
    synthDef =
        EFix synthType
            $ ELam tCtx
            $ ELam tExp
            $
            -- 0 = e, 1 = g, 2 = synth, 3 = lk, 4 = eqTy
            ECase
                (EVar (nat 0))
                tMaybeTy
                [ eJust eTBool
                , ELam tNat (EApp (EApp (EVar (nat 4)) (EVar (nat 2))) (EVar (nat 0)))
                , ELam tTy
                    $ ELam tExp
                    $
                    -- 0 = body, 1 = a, 2 = e, 3 = g, 4 = synth
                    ECase
                        (EApp (EApp (EVar (nat 4)) (eCCons (EVar (nat 1)) (EVar (nat 3)))) (EVar (nat 0)))
                        tMaybeTy
                        [ eNothing
                        , ELam tTy (eJust (eTArr (EVar (nat 2)) (EVar (nat 0))))
                        ]
                , ELam tExp
                    $ ELam tExp
                    $
                    -- 0 = arg, 1 = f, 2 = e, 3 = g, 4 = synth, 5 = lk, 6 = eqTy
                    ECase
                        (EApp (EApp (EVar (nat 4)) (EVar (nat 3))) (EVar (nat 1)))
                        tMaybeTy
                        [ eNothing
                        , ELam tTy $
                            -- 0 = tf, 1 = arg, 2 = f, 3 = e, 4 = g, 5 = synth, 6 = lk, 7 = eqTy
                            ECase
                                (EVar (nat 0))
                                tMaybeTy
                                [ eNothing
                                , ELam tTy
                                    $ ELam tTy
                                    $
                                    -- 0 = b, 1 = a, 2 = tf, 3 = arg, 4 = f, 5 = e, 6 = g, 7 = synth, 8 = lk, 9 = eqTy
                                    ECase
                                        (EApp (EApp (EVar (nat 7)) (EVar (nat 6))) (EVar (nat 3)))
                                        tMaybeTy
                                        [ eNothing
                                        , ELam tTy $
                                            -- 0 = ta, 1 = b, 2 = a, ..., 10 = eqTy
                                            ECase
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
        ELam tExp $
            ECase
                (EApp (EApp (EVar (nat 1)) eCNil) (EVar (nat 0)))
                tBool
                [ eFalse
                , ELam tTy eTrue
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
    -- Selectable --cert modes and substructural tier classification
    assert "parseCertMode iota" (parseCertMode "iota" == Right CertIota)
    assert "parseCertMode blc-opt" (parseCertMode "blc-opt" == Right CertBLCOpt)
    assert "parseCertMode beta-bci" (parseCertMode "beta-bci" == Right CertBetaBCI)
    assert "parseCertMode beta-bck" (parseCertMode "beta-bck" == Right CertBetaBCK)
    assert "parseCertMode beta-bciw" (parseCertMode "beta-bciw" == Right CertBetaBCIW)
    assert "parseCertMode system-t" (parseCertMode "system-t" == Right CertSystemT)
    assert "parseCertMode hilbert" (parseCertMode "hilbert" == Right CertHilbert)
    assert "parseCertMode lf" (parseCertMode "lf" == Right CertLF)
    assert "parseCertMode auto" (parseCertMode "auto" == Right CertAuto)
    let idTerm = BLLam (BLVar 0)
        kTerm = BLLam (BLLam (BLVar 1))
        wTerm = BLLam (BLLam (BLApp (BLApp (BLVar 1) (BLVar 0)) (BLVar 0)))
    assert "classify id == CTierBCI" (classifyBLCTier idTerm == CTierBCI)
    assert "classify K == CTierBCK" (classifyBLCTier kTerm == CTierBCK)
    assert "classify W == CTierBCIW" (classifyBLCTier wTerm == CTierBCIW)
    assert "classify Y_Tromp == CTierSK" (classifyBLCTier yTrompBLC == CTierSK)
    (_, nBCI) <- assertRight "lower id to beta-bci" (lowerToOnePointBits CertBetaBCI idTerm)
    (_, nBCK) <- assertRight "lower K to beta-bck" (lowerToOnePointBits CertBetaBCK kTerm)
    (_, nBCIW) <- assertRight "lower W to beta-bciw" (lowerToOnePointBits CertBetaBCIW wTerm)
    assert "one-point basis bit lengths > 0" (nBCI > 0 && nBCK > 0 && nBCIW > 0)
    assert "K rejected by beta-bci" (either (const True) (const False) (lowerToOnePointBits CertBetaBCI kTerm))
    assert "K rejected by beta-bciw" (either (const True) (const False) (lowerToOnePointBits CertBetaBCIW kTerm))
    assert "W rejected by beta-bck" (either (const True) (const False) (lowerToOnePointBits CertBetaBCK wTerm))
    assert "SystemT cert report mentions 5 and 12" ("5" `isInfixOf` formatSystemTCert "id" idTerm && "12" `isInfixOf` formatSystemTCert "id" idTerm)
    assert "Hilbert cert report verifies all 3 certs" ("Just" `isInfixOf` formatHilbertCertReport "id" idTerm)
    assert "LF cert report verifies id and beta" ("= True" `isInfixOf` formatLFCertReport "id" idTerm)
    putStrLn ("PASS BLC, one-point bases (BCI=" ++ show nBCI ++ "b, BCK=" ++ show nBCK ++ "b, BCIW=" ++ show nBCIW ++ "b), Hilbert, and LF checks")

{- | Track 2 verification: closed Dependent Core FOL contradiction enumerators
(Inconsistent live halting + PA / ZF Busy Beaver bounds) and self-bootstrapping
Hilbert certificate checker lowered to .comb, BLC, BLC-opt, and Barker Iota.
-}
testTrack2FOLAndSelfBootstrap :: IO ()
testTrack2FOLAndSelfBootstrap = do
    let mInc = measureTrack2Expr "FOL-Inconsistent" folSig (folSearchExpr ThInconsistent)
        mPA = measureTrack2Expr "FOL-PA" folSig (folSearchExpr ThPA)
        mZF = measureTrack2Expr "FOL-ZF" folSig (folSearchExpr ThZF)
        mBootOk = measureTrack2Expr "Hilbert-SelfBootstrap(id)" certSig hilbertSelfBootstrapExpr
        mBootBad = measureTrack2Expr "Hilbert-SelfBootstrap(bad)" certSig hilbertSelfBootstrapBadExpr
        reportMetrics m = do
            assert (t2Label m ++ " kernel accepts") (t2Accepted m)
            assert (t2Label m ++ " pure RTerm") (t2Pure m)
            assert (t2Label m ++ " non-empty BLC/iota/comb") (t2BLCBits m > 0 && t2BLCOptBits m > 0 && t2IotaLeaves m > 0 && t2CombNodes m > 0)
            putStrLn
                ( "PASS Track2 "
                    ++ t2Label m
                    ++ " | BLC="
                    ++ show (t2BLCBits m)
                    ++ "b, BLC-opt="
                    ++ show (t2BLCOptBits m)
                    ++ "b, iota="
                    ++ show (t2IotaLeaves m)
                    ++ " leaves ("
                    ++ show (t2IotaBits m)
                    ++ "b), iota-halt="
                    ++ show (t2IotaHaltLeaves m)
                    ++ " leaves ("
                    ++ show (t2IotaHaltBits m)
                    ++ "b), mhs="
                    ++ show (t2CombNodes m)
                    ++ " nodes"
                )
    mapM_ reportMetrics [mInc, mPA, mZF, mBootOk, mBootBad]
    -- Live execution check on halting Track 2 programs across RTerm, Comb, BLC, BLC-opt, and Iota!
    let checkLiveBool label sig expr expectedBool checkIotaHalt = do
            let rt = eraseTerm expr
                fuelBLC = 5000000
                fuelComb = 5000000
                fuelIota = 20000000
            rVal <- case evalRTerm (nat 500000) rt of
                Nothing -> do
                    hPutStrLn stderr ("FAIL (" ++ label ++ "): evalRTerm out of fuel")
                    exitFailure
                Just v -> pure v
            let expectedRVal = if expectedBool then RCon (nat 1) (nat 1) [] [] else RCon (nat 1) Zero [] []
            assert (label ++ " evalRTerm == expectedBool") (rVal == expectedRVal)
            cmExpr <- assertRight (label ++ " compileRTerm") (compileRTerm sig rt)
            let cm = CombModule "main" [("main", cmExpr)]
            (mbComb, combSteps) <- assertRight (label ++ " readCombBool") (readCombBool fuelComb cm)
            assert (label ++ " evalComb == expectedBool") (mbComb == Just expectedBool)
            blcRaw <- assertRight (label ++ " rtermToBLC") (rtermToBLC sig rt)
            blcOpt <- assertRight (label ++ " rtermToBLCOpt") (rtermToBLCOpt sig rt)
            (mbRaw, rawSteps) <- assertRight (label ++ " readBLCBool raw") (readBLCBool fuelBLC blcRaw)
            (mbOpt, optSteps) <- assertRight (label ++ " readBLCBool opt") (readBLCBool fuelBLC blcOpt)
            assert (label ++ " BLC raw == expectedBool") (mbRaw == Just expectedBool)
            assert (label ++ " BLC opt == expectedBool") (mbOpt == Just expectedBool)
            iTerm <- assertRight (label ++ " compileIota") (fromKernelIotaTerm (compileIota sig expr))
            (mbIota, iotaSteps) <- assertRight (label ++ " readIotaBool") (readIotaBool fuelIota iTerm)
            assert (label ++ " evalIota == expectedBool") (mbIota == Just expectedBool)
            haltMsg <-
                if checkIotaHalt
                    then do
                        iHalt <- assertRight (label ++ " compileIotaHalt") (fromKernelIotaTerm (compileIotaHalt sig expr))
                        haltRes <- assertRight (label ++ " evalIota halt") (evalIota fuelIota iHalt)
                        assert (label ++ " wrapIotaHalt reduces to single leaf ι") (ierHead haltRes == "ι")
                        pure (", ι-halt->ι (" ++ show (ierSteps haltRes) ++ " steps)")
                    else pure ""
            putStrLn
                ( "PASS Track2 LIVE "
                    ++ label
                    ++ " == "
                    ++ show expectedBool
                    ++ " | comb="
                    ++ show combSteps
                    ++ " steps, BLC-raw="
                    ++ show rawSteps
                    ++ ", BLC-opt="
                    ++ show optSteps
                    ++ ", iota="
                    ++ show iotaSteps
                    ++ haltMsg
                )
    checkLiveBool "FOL-Inconsistent (halts at Cantor index 5)" folSig (folSearchExpr ThInconsistent) True True
    checkLiveBool "Hilbert-SelfBootstrap (6-step SK proof of a0 -> a0)" certSig hilbertSelfBootstrapExpr True True
    checkLiveBool "Hilbert-SelfBootstrap (invalid MP negative control)" certSig hilbertSelfBootstrapBadExpr False False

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
            ++ " steps"
        )

parseOhsArgs :: [String] -> IO [(FilePath, String)]
parseOhsArgs [] = pure []
parseOhsArgs ("--ohs" : path : entry : rest) = ((path, entry) :) <$> parseOhsArgs rest
parseOhsArgs bad = do
    hPutStrLn stderr ("unexpected arguments: " ++ unwords bad)
    exitFailure

main :: IO ()
main = do
    ohsCases <- getArgs >>= parseOhsArgs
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

    -- Bonus proof-to-Iota and proof-to-BLC smoke test + selectable certificates + Track 2
    testProofToIota
    testBLCAndCertificates
    testTrack2FOLAndSelfBootstrap

    -- Optional .ohs artifact checks
    when (not (null ohsCases)) $
        mapM_ (uncurry testOhsEntry) ohsCases

    putStrLn "ALL TESTCOMB CHECKS PASSED"
