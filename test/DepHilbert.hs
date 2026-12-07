{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime and compile-time tests for the 4-corner substructural Hilbert
calculi, Hindley-Meredith Condensed Detachment, pure-beta one-point bases,
strongly-normalizing Gödel System T combinators, and Tromp's Binary Lambda
Calculus (BLC) backend:

  * 4-corner constructive Deduction Theorems ('ndToHilbertBCI',
    'ndToHilbertBCK', 'ndToHilbertBCIW', 'ndToHilbertSK'), diamond inclusions,
    and sound erasure into 'InBasis'.
  * Robinson unification soundness, idempotent MGU principality, occurs-check
    refutation, and Hindley-Meredith Condensed Detachment (Rule D).
  * All 13 pure-beta one-point basis derivations (@beta_BCI@, @beta_BCK@,
    @beta_BCIW@, Rosser @rho@), Hindley (1989) Condensed Detachment type
    inference on all 7 linear/affine combinators, constructive untypability
    of Barker's @iota iota@, prefix bit-code round-trip, and compilation
    simulations.
  * Gödel System T hereditary model ('evalSysTAdd', 'evalSysTMul'), certified
    operational numeral evaluation ('evalNumeralCert'), and stratified
    embeddings into Scott lambda, MicroHs, @{S, K}@, and Barker Iota.
  * Tromp BLC 25-bit @Y_Tromp@, exact bit-length and round-trip proofs,
    semantics-preserving optimization ('optLamSound', 'hoistDupSound'),
    end-to-end typed Core adequacy ('typedStepsToBLC', 'typedStepsToBLCOpt'),
    and exact bit-size measurements (@BLC@ vs @BLC-opt@ vs @iota@ vs @.comb@).
-}
module DepHilbert (
    hilbertTests,
    blcSizeSummary,
) where

import DHCore.Dep.Check (Checked (..), checkClosed, wfSig)
import DHCore.Dep.Comb (compileIota, compileIotaPure, compileMhs, decidePureRTerm)
import DHCore.Dep.Comb.BLC (
    blcBitLenExact,
    blcOptJoin,
    blcRoundTrip,
    compileBLCOptRoundTrip,
    compileBLCOptTermPure,
    compileBLCRoundTrip,
    compileBLCTermPure,
    hoistDupSound,
    optLamIterSound,
    typedStepsToBLC,
    typedStepsToBLCOpt,
    yTrompBitLen,
    yTrompJoin,
    yTrompPure,
 )
import DHCore.Dep.Comb.BLCSyntax (
    blcBitLen,
    compileBLC,
    compileBLCOpt,
    decodeBLC,
    elimYLam,
    encodeBLC,
    hoistDup,
    optLamIter,
    yTromp,
 )
import DHCore.Dep.Comb.Elim (InBasis (..))
import DHCore.Dep.Comb.Iota (BetaStepsTo)
import DHCore.Dep.Comb.IotaSyntax (IotaTerm (..))
import DHCore.Dep.Comb.Lambda (LTerm (..), rtermToLam)
import DHCore.Dep.Comb.Syntax (CombTerm (..))
import DHCore.Dep.EraseThm.Step (eraseTerm)
import DHCore.Dep.Hilbert.BetaSyntax (
    BasisComb (..),
    BasisKind (..),
    BetaTree (..),
    CertTier (..),
    TTerm (TK, TRec, TS, TSucc, TZ),
    TTy (TNat),
    basisCombTree,
    basisLeaf,
    basisScheme,
    classifyHTerm,
    compileBCIToBeta,
    compileBCIWToBeta,
    compileBCKToBeta,
    decodeBetaBits,
    encodeBetaBits,
    inferBetaTree,
    lenBits,
    natToTTerm,
 )
import qualified DHCore.Dep.Hilbert.BetaSyntax as BS
import DHCore.Dep.Hilbert.Bracket (
    AffineVar (..),
    AllEmpty (..),
    HasNDBCI (..),
    HasNDBCIW (..),
    HasNDBCK (..),
    HasNDSK (..),
    Hilbert (..),
    HilbertBCI (..),
    LinShape (..),
    LookupInt (..),
    SingleVar (..),
    SomeHilbertBCI (..),
    SomeHilbertBCIW (..),
    SomeHilbertBCK (..),
    SomeHilbertSK (..),
    SplitLin (..),
    SplitRel (..),
    bciToBCIW,
    bciToBCK,
    bciwToSK,
    bckToSK,
    eraseHilbertBCI,
    eraseHilbertBCIW,
    eraseHilbertBCK,
    eraseHilbertSK,
    hilbertToNDBCI,
    hilbertToNDBCIW,
    hilbertToNDBCK,
    hilbertToNDSK,
    ndToHilbertBCI,
    ndToHilbertBCIW,
    ndToHilbertBCK,
    ndToHilbertSK,
 )
import DHCore.Dep.Hilbert.Cantor (
    decodeEncodeForm,
    decodeEncodeListNat,
    decodeEncodeTree,
    encodeDecodeForm,
    encodeDecodeListNat,
    encodeDecodeTree,
    pairUnpair,
    unpairPair,
 )
import DHCore.Dep.Hilbert.CantorSyntax (
    decodeFormNat,
    decodeListNat,
    decodeTreeNat,
    encodeFormNat,
    encodeListNat,
    encodeTreeNat,
    fst2,
    pair,
    snd2,
    unpair,
 )
import DHCore.Dep.Hilbert.Cert (
    SomeClosedHilbert (..),
    certBitsRoundTrip,
    certComposeBB_BCI,
    certIdentityBCI,
    certIdentitySK,
    checkHilbertCertSound,
 )
import DHCore.Dep.Hilbert.CertSyntax (
    HilbertStep (..),
    checkHilbertCert,
    decodeCertBits,
    encodeCertBits,
 )
import DHCore.Dep.Hilbert.Detachment (
    DetachResult (..),
    condensedDetachPrincipal,
    condensedDetachSound,
    occursNotUnifiable,
    unifyMGUComplete,
    unifyMGUPrincipal,
    unifyMGUSound,
 )
import DHCore.Dep.Hilbert.Enumerator (
    SomeHaltingIndex (..),
    checkFOLProofSound,
    decodeEncodeFOLForm,
    decodeEncodeFOLProof,
    decodeEncodeFOLTerm,
    haltsAtComplete,
    haltsAtSound,
    inconsistentDerivesBot,
    inconsistentHaltsAt5,
 )
import DHCore.Dep.Hilbert.EnumeratorSyntax (
    FOLForm (..),
    FOLProof (..),
    FOLTerm (..),
    TheoryTag (..),
    checkFOLProof,
    decodeFOLForm,
    decodeFOLProof,
    decodeFOLTerm,
    encodeFOLForm,
    encodeFOLProof,
    encodeFOLTerm,
    haltsAt,
 )
import DHCore.Dep.Hilbert.LF (
    checkLFObjSound,
    lfBetaCastObj,
    lfBetaCastTy,
    lfProofIdObj,
    lfProofIdTy,
    sigHilbertLF,
 )
import DHCore.Dep.Hilbert.LFSyntax (LFFam, LFObj (..), LFSig, checkLFObj)
import DHCore.Dep.Hilbert.LinearBasis (
    PBetaStepsTo (..),
    bciBTyped,
    bckITyped,
    betaBCIBRed,
    betaBCICRed,
    betaBCIIRed,
    betaBCIWBRed,
    betaBCIWCRed,
    betaBCIWIRed,
    betaBCIWWRed,
    betaBCKBRed,
    betaBCKCRed,
    betaBCKIRed,
    betaBCKKRed,
    betaBitsRoundTrip,
    compileBCISim,
    compileBCIWSim,
    compileBCKSim,
    inferBetaTreeBCISound,
    inferBetaTreeBCKSound,
    iotaIotaUntypable,
    rosserIRed,
    rosserJRed,
 )
import DHCore.Dep.Hilbert.Syntax (
    FSubst (..),
    Form (..),
    HTerm (..),
    PTerm (..),
    Tier (..),
    applyFSubst,
    condensedDetach,
    unifyMGU,
 )
import DHCore.Dep.Hilbert.SystemT (
    HaltsNat (..),
    HasSysT (..),
    SystemTProbeResult (..),
    TAddTerm,
    embedBCIWtoSK,
    embedBCItoBCIW,
    embedBCItoBCK,
    embedBCKtoSK,
    embedSystemTtoIota,
    embedSystemTtoLam,
    embedSystemTtoMhs,
    embedSystemTtoSK,
    evalNumeralCert,
    evalSysTAdd,
    evalSysTMul,
    natToTTermTyped,
    tAddTerm,
    tAddTyped,
    tMulTerm,
 )
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Sig (Con (..), Decl (..), Is (..), Sig, Slot (..))
import DHCore.Dep.Syntax (Expr (..), MatchFlag (..), SlotTag (..), Ty (..))
import Data.Nat.Dependent (Nat (..), plus)
import Data.Relation.Rewriting.Dependent (Join (..), Star (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2)

reveal :: foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

n0, n1, n2, n3, n4, n5, n10, n20, n30 :: Nat
n0 = Zero
n1 = Succ n0
n2 = Succ n1
n3 = Succ n2
n4 = Succ n3
n5 = Succ n4
n10 = plus n5 n5
n20 = plus n10 n10
n30 = plus n10 n20

natToInt :: Nat -> Int
natToInt Zero = 0
natToInt (Succ n) = 1 + natToInt n

pStepsLen :: PBetaStepsTo a b -> Int
pStepsLen PBetaRefl = 0
pStepsLen (PBetaCons _ rest) = 1 + pStepsLen rest

betaLen :: BetaStepsTo a b -> Int
betaLen StarRefl = 0
betaLen (StarStep _ rest) = 1 + betaLen rest

combNodes :: CombTerm -> Int
combNodes (CApp f a) = 1 + combNodes f + combNodes a
combNodes _ = 1

iotaLeaves :: IotaTerm -> Int
iotaLeaves (IApp f a) = iotaLeaves f + iotaLeaves a
iotaLeaves _ = 1

-- | Exact prefix-free bit length of an @n@-leaf binary Iota tree is @2n - 1@.
iotaPrefixBits :: IotaTerm -> Int
iotaPrefixBits t = 2 * iotaLeaves t - 1

inBasisNodes :: InBasis ops t -> Int
inBasisNodes IBVar = 1
inBasisNodes (IBComb _) = 1
inBasisNodes IBProbe = 1
inBasisNodes (IBApp f a) = 1 + inBasisNodes f + inBasisNodes a

--------------------------------------------------------------------------------
-- Part 1: 4-corner substructural Deduction Theorem, diamond, and erasure
--------------------------------------------------------------------------------

testFourCornerDeductionAndErasure :: Bool
testFourCornerDeductionAndErasure =
    let a0 = FAtom Zero
        a1 = FAtom (Succ Zero)
        a2 = FAtom (Succ (Succ Zero))
        -- BCI: \x. x : a0 -> a0
        ndIdBCI :: HasNDBCI [] (PLam (PVar Zero)) (FArr (FAtom Zero) (FAtom Zero))
        ndIdBCI = NDLamBCI (NDVarBCI (SVHere AENil))
        -- BCK: \x y. x : a0 -> a1 -> a0
        ndKBCK :: HasNDBCK [] (PLam (PLam (PVar (Succ Zero)))) (FArr (FAtom Zero) (FArr (FAtom (Succ Zero)) (FAtom Zero)))
        ndKBCK = NDLamBCK (NDLamBCK (NDVarBCK (AVThere AVHere)))
        -- BCIW: \f x. f x x : (a0 -> a0 -> a1) -> a0 -> a1
        ndWBCIW ::
            HasNDBCIW
                []
                (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero))))
                (FArr (FArr (FAtom Zero) (FArr (FAtom Zero) (FAtom (Succ Zero)))) (FArr (FAtom Zero) (FAtom (Succ Zero))))
        ndWBCIW =
            NDLamBCIW
                ( NDLamBCIW
                    ( NDAppBCIW
                        (SRBoth (SRLeft SRNil))
                        (NDAppBCIW (SRRight (SRLeft SRNil)) (NDVarBCIW (SVThere (SVHere AENil))) (NDVarBCIW (SVHere (AECons AENil))))
                        (NDVarBCIW (SVHere (AECons AENil)))
                    )
                )
        -- SK: \x y z. x z (y z)
        ndSSK ::
            HasNDSK
                []
                (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PApp (PVar (Succ Zero)) (PVar Zero))))))
                (FArr (FArr (FAtom Zero) (FArr (FAtom (Succ Zero)) (FAtom (Succ (Succ Zero))))) (FArr (FArr (FAtom Zero) (FAtom (Succ Zero))) (FArr (FAtom Zero) (FAtom (Succ (Succ Zero))))))
        ndSSK =
            NDLamSK
                ( NDLamSK
                    ( NDLamSK
                        ( NDAppSK
                            (NDAppSK (NDVarSK (LIThere (LIThere LIHere))) (NDVarSK LIHere))
                            (NDAppSK (NDVarSK (LIThere LIHere)) (NDVarSK LIHere))
                        )
                    )
                )
        okBCI = case ndToHilbertBCI ndIdBCI of
            SomeHilbertBCI (Is e1) h1 ->
                let ib1 = eraseHilbertBCI h1
                    _ndBack = hilbertToNDBCI h1
                    okBCKIncl = case bciToBCK h1 of
                        SomeHilbertBCK _ h1bck -> case bckToSK h1bck of
                            SomeHilbertSK _ h1sk -> inBasisNodes (eraseHilbertSK h1sk) > 0
                    okBCIWIncl = case bciwToSK (bciToBCIW h1) of
                        SomeHilbertSK _ h1sk -> inBasisNodes (eraseHilbertSK h1sk) > 0
                    sim1 = compileBCISim h1
                 in inBasisNodes ib1 > 0
                        && okBCKIncl
                        && okBCIWIncl
                        && pStepsLen sim1 >= 0
                        && classifyHTerm e1 == CTierBCI
        okBCK = case ndToHilbertBCK LSNil ndKBCK of
            SomeHilbertBCK (Is eK) hk ->
                let ibK = eraseHilbertBCK hk
                    _ndBack = hilbertToNDBCK LSNil hk
                    simK = compileBCKSim hk
                 in inBasisNodes ibK > 0
                        && pStepsLen simK >= 0
                        && classifyHTerm eK == CTierBCK
        okBCIW = case ndToHilbertBCIW ndWBCIW of
            SomeHilbertBCIW (Is eW) hw ->
                let ibW = eraseHilbertBCIW hw
                    _ndBack = hilbertToNDBCIW hw
                    simW = compileBCIWSim hw
                 in inBasisNodes ibW > 0
                        && pStepsLen simW >= 0
                        && classifyHTerm eW == CTierBCIW
        okSK = case ndToHilbertSK ndSSK of
            SomeHilbertSK (Is eS) hs ->
                let ibS = eraseHilbertSK hs
                    _ndBack = hilbertToNDSK hs
                 in inBasisNodes ibS > 0 && classifyHTerm eS == CTierSK
        _ = (a0, a1, a2)
     in okBCI && okBCK && okBCIW && okSK

--------------------------------------------------------------------------------
-- Part 2: Robinson unification & Hindley-Meredith Condensed Detachment
--------------------------------------------------------------------------------

testUnificationAndDetachment :: Bool
testUnificationAndDetachment =
    let a0 = FAtom Zero
        a1 = FAtom (Succ Zero)
        a2 = FAtom (Succ (Succ Zero))
        a3 = FAtom (Succ (Succ (Succ Zero)))
        -- Unify (a0 -> a1) with ((a2 -> a2) -> a3)
        fL = FArr a0 a1
        fR = FArr (FArr a2 a2) a3
        okUnify = case reveal (unifyMGU fL fR) of
            Reveal (Just s) eqS ->
                case unifyMGUSound fL fR s eqS of
                    Refl -> applyFSubst s fL == applyFSubst s fR
            Reveal Nothing _ -> False
        -- Occurs-check rejects a0 = a0 -> a1
        okOccurs = case unifyMGU a0 (FArr a0 a1) of
            Nothing -> True
            Just _ -> False
        -- Condensed detachment D(B, B) in BCI
        okDetach =
            case reveal
                ( condensedDetach
                    (FArr (FArr (FAtom (Succ Zero)) (FAtom (Succ (Succ Zero)))) (FArr (FArr (FAtom Zero) (FAtom (Succ Zero))) (FArr (FAtom Zero) (FAtom (Succ (Succ Zero))))))
                    (FArr (FArr (FAtom (Succ Zero)) (FAtom (Succ (Succ Zero)))) (FArr (FArr (FAtom Zero) (FAtom (Succ Zero))) (FArr (FAtom Zero) (FAtom (Succ (Succ Zero))))))
                ) of
                Reveal (Just res) eqD ->
                    let hB :: Hilbert TierBCI HB (FArr (FArr (FAtom (Succ Zero)) (FAtom (Succ (Succ Zero)))) (FArr (FArr (FAtom Zero) (FAtom (Succ Zero))) (FArr (FAtom Zero) (FAtom (Succ (Succ Zero))))))
                        hB = MkHilbertBCI (HBBCI AENil)
                        hDet =
                            condensedDetachSound
                                (FArr (FArr (FAtom (Succ Zero)) (FAtom (Succ (Succ Zero)))) (FArr (FArr (FAtom Zero) (FAtom (Succ Zero))) (FArr (FAtom Zero) (FAtom (Succ (Succ Zero))))))
                                (FArr (FArr (FAtom (Succ Zero)) (FAtom (Succ (Succ Zero)))) (FArr (FArr (FAtom Zero) (FAtom (Succ Zero))) (FArr (FAtom Zero) (FAtom (Succ (Succ Zero))))))
                                res
                                hB
                                hB
                                eqD
                     in case hDet of
                            MkHilbertBCI (HAppBCI SLNil _ _) ->
                                case condensedDetachPrincipal
                                    (FArr (FAtom (Succ Zero)) (FAtom (Succ (Succ Zero))))
                                    (FArr (FArr (FAtom Zero) (FAtom (Succ Zero))) (FArr (FAtom Zero) (FAtom (Succ (Succ Zero)))))
                                    (FArr (FArr (FAtom (Succ Zero)) (FAtom (Succ (Succ Zero)))) (FArr (FArr (FAtom Zero) (FAtom (Succ Zero))) (FArr (FAtom Zero) (FAtom (Succ (Succ Zero))))))
                                    ( FSCons
                                        (Succ Zero)
                                        (FArr (FAtom (Succ Zero)) (FAtom (Succ (Succ Zero))))
                                        (FSCons (Succ (Succ Zero)) (FArr (FArr (FAtom Zero) (FAtom (Succ Zero))) (FArr (FAtom Zero) (FAtom (Succ (Succ Zero))))) FSNil)
                                    )
                                    FSNil
                                    Refl of
                                    MkDetachResult _ _ _ _ -> True
                Reveal Nothing _ -> False
        _ = (occursNotUnifiable, unifyMGUComplete, unifyMGUPrincipal)
     in okUnify && okOccurs && okDetach

--------------------------------------------------------------------------------
-- Part 3: Pure-beta one-point bases, Hindley inference, and iota untypability
--------------------------------------------------------------------------------

checkInferBCI :: foreach (bc :: BasisComb) -> Bool
checkInferBCI bc = case reveal (inferBetaTree (basisScheme BasisBCI) (basisCombTree bc)) of
    Reveal (Just ty) eq -> case inferBetaTreeBCISound (basisCombTree bc) ty eq of
        _ -> True
    Reveal Nothing _ -> False

checkInferBCK :: foreach (bc :: BasisComb) -> Bool
checkInferBCK bc = case reveal (inferBetaTree (basisScheme BasisBCK) (basisCombTree bc)) of
    Reveal (Just ty) eq -> case inferBetaTreeBCKSound (basisCombTree bc) ty eq of
        _ -> True
    Reveal Nothing _ -> False

checkBetaRoundTrip :: foreach (t :: BetaTree) -> Bool
checkBetaRoundTrip t = case betaBitsRoundTrip t of
    Refl -> decodeBetaBits (encodeBetaBits t) == Just t

testOnePointBasesAndTypability :: Bool
testOnePointBasesAndTypability =
    let all13Red =
            pStepsLen betaBCIBRed > 0
                && pStepsLen betaBCICRed > 0
                && pStepsLen betaBCIIRed > 0
                && pStepsLen betaBCKIRed > 0
                && pStepsLen betaBCKKRed > 0
                && pStepsLen betaBCKCRed > 0
                && pStepsLen betaBCKBRed > 0
                && pStepsLen betaBCIWWRed > 0
                && pStepsLen betaBCIWCRed > 0
                && pStepsLen betaBCIWBRed > 0
                && pStepsLen betaBCIWIRed > 0
                && pStepsLen rosserIRed > 0
                && pStepsLen rosserJRed > 0
        all7Typed =
            checkInferBCI BC_BCI_B
                && checkInferBCI BC_BCI_C
                && checkInferBCI BC_BCI_I
                && checkInferBCK BC_BCK_I
                && checkInferBCK BC_BCK_K
                && checkInferBCK BC_BCK_C
                && checkInferBCK BC_BCK_B
        allRoundTrip =
            checkBetaRoundTrip (basisCombTree BC_BCI_I)
                && checkBetaRoundTrip (basisCombTree BC_BCK_B)
                && checkBetaRoundTrip (basisCombTree BC_BCIW_I)
                && checkBetaRoundTrip (basisCombTree BC_Rosser_J)
                && checkBetaRoundTrip (compileBCIToBeta (HApp HB HI))
                && checkBetaRoundTrip (compileBCKToBeta (HApp HK HC))
                && checkBetaRoundTrip (compileBCIWToBeta (HApp HW HB))
        _directTyped = (bciBTyped, bckITyped)
        _iotaContrast ::
            foreach (b :: Form) ->
            forall (a :: Form).
            HasNDSK [] (basisLeaf BasisIota) (FArr b a) ->
            HasNDSK [] (basisLeaf BasisIota) b ->
            Void
        _iotaContrast = iotaIotaUntypable
     in all13Red && all7Typed && allRoundTrip

--------------------------------------------------------------------------------
-- Part 4: Gödel System T combinators and stratified lattice embeddings
--------------------------------------------------------------------------------

runSysTAdd23 :: foreach (t :: TTerm) -> HasSysT t TNat -> Bool
runSysTAdd23 t ht = case evalNumeralCert n30 t of
    Nothing -> False
    Just h23@(MkHaltsNat (Is n) _) ->
        natToInt n == 5
            && case embedSystemTtoLam t h23 of
                MkSystemTProbe _ _ lamSteps ->
                    let _mhs = embedSystemTtoMhs t ht lamSteps
                        _sk = embedSystemTtoSK t ht lamSteps
                        _iota = embedSystemTtoIota t ht lamSteps
                     in True

testSystemTAndEmbeddings :: Bool
testSystemTAndEmbeddings =
    let okModel =
            natToInt (evalSysTAdd n2 n3) == 5
                && natToInt (evalSysTMul n3 n4) == 12
                && natToInt (evalSysTMul n0 n5) == 0
        t23Typed :: HasSysT (BS.TApp (BS.TApp TAddTerm (natToTTerm (Succ (Succ Zero)))) (natToTTerm (Succ (Succ (Succ Zero))))) TNat
        t23Typed = HTApp (Is TNat) (HTApp (Is TNat) tAddTyped (natToTTermTyped (Succ (Succ Zero)))) (natToTTermTyped (Succ (Succ (Succ Zero))))
        okEvalAdd =
            runSysTAdd23
                ( BS.TApp
                    ( BS.TApp
                        ( BS.TApp
                            ( BS.TApp
                                (BS.TApp (BS.TApp TS (BS.TApp (BS.TApp (BS.TApp (BS.TApp TS (BS.TApp TK TS)) TK) (BS.TApp (BS.TApp TS (BS.TApp TK TS)) TK)) TS)) (BS.TApp TK TK))
                                TRec
                            )
                            (BS.TApp TK TSucc)
                        )
                        (natToTTerm (Succ (Succ Zero)))
                    )
                    (natToTTerm (Succ (Succ (Succ Zero))))
                )
                t23Typed
        tMul23 = BS.TApp (BS.TApp tMulTerm (natToTTerm n2)) (natToTTerm n3)
        okEvalMul = case evalNumeralCert n30 tMul23 of
            Nothing -> False
            Just (MkHaltsNat (Is n) _) -> natToInt n == 6
        _embeddings = (embedBCItoBCK, embedBCItoBCIW, embedBCKtoSK, embedBCIWtoSK, tAddTerm)
     in okModel && okEvalAdd && okEvalMul

--------------------------------------------------------------------------------
-- Part 5: Verified Tromp BLC backend, optimizations, and bit-size comparison
--------------------------------------------------------------------------------

sigBoolNat :: Sig
sigBoolNat =
    [ MkDecl [] [MkCon [], MkCon []]
    , MkDecl [] [MkCon [], MkCon [SField (TCon (Succ Zero))]]
    ]

boolTy, natTy, unmatchTy :: Ty
boolTy = TCon Zero
natTy = TCon (Succ Zero)
unmatchTy = TTm (EMatch Unmatchable)

falseE, trueE, zE :: Expr
falseE = ECon Zero Zero [] [] [] [] []
trueE = ECon Zero (Succ Zero) [] [] [] [] []
zE = ECon (Succ Zero) Zero [] [] [] [] []

sE :: Expr -> Expr
sE x = ECon (Succ Zero) (Succ Zero) [] [TagTm] [] [] [x]

idBoolE :: Expr
idBoolE = ELam boolTy (EVar Zero)

notE :: Expr
notE = ELam boolTy (ECase (EVar Zero) boolTy [trueE, falseE])

plusE :: Expr
plusE =
    EFix
        (TArr unmatchTy natTy (TArr unmatchTy natTy natTy))
        ( ELam
            natTy
            ( ELam
                natTy
                ( ECase
                    (EVar (Succ Zero))
                    natTy
                    [ EVar Zero
                    , ELam natTy (sE (EApp (EApp (EVar (Succ (Succ (Succ Zero)))) (EVar Zero)) (EVar (Succ Zero))))
                    ]
                )
            )
        )

-- | Measure exact BLC, BLC-opt, Barker Iota, and MicroHs .comb sizes for a closed Expr.
measureExpr :: String -> Expr -> String
measureExpr label e =
    let blcBits = natToInt (lenBits (compileBLC sigBoolNat e))
        blcOptBits = natToInt (lenBits (compileBLCOpt sigBoolNat e))
        mhsNodes = combNodes (compileMhs sigBoolNat e)
        iTerm = compileIota sigBoolNat e
        iLeaves = iotaLeaves iTerm
        iBits = iotaPrefixBits iTerm
     in label
            ++ ": BLC="
            ++ show blcBits
            ++ "b, BLC-opt="
            ++ show blcOptBits
            ++ "b, iota="
            ++ show iLeaves
            ++ " leaves ("
            ++ show iBits
            ++ "b), mhs="
            ++ show mhsNodes
            ++ " nodes"

-- | Exact Stage 1 bit-size measurements across BLC, BLC-opt, Barker Iota, and MicroHs .comb.
blcSizeSummary :: List String
blcSizeSummary =
    [ measureExpr "id" idBoolE
    , measureExpr "not" notE
    , measureExpr "not True" (EApp notE trueE)
    , measureExpr "plus (EFix)" plusE
    , measureExpr "plus 1 2" (EApp (EApp plusE (sE zE)) (sE (sE zE)))
    ]

testBLCBackendAndAdequacy :: Bool
testBLCBackendAndAdequacy =
    let okYTromp = case (yTrompBitLen, blcBitLenExact (elimYLam LY) yTrompPure, blcRoundTrip (elimYLam LY) yTrompPure) of
            (Refl, Refl, Refl) ->
                natToInt (blcBitLen yTromp) == 25
                    && case yTrompJoin (elimYLam LY) of
                        MkJoin s1 s2 -> betaLen s1 == 3 && betaLen s2 == 2
        checkExprBLC :: foreach (e :: Expr) -> Bool
        checkExprBLC e =
            case (compileBLCRoundTrip sigBoolNat e, compileBLCOptRoundTrip sigBoolNat e) of
                (Refl, Refl) ->
                    let t0 = elimYLam (rtermToLam sigBoolNat (eraseTerm e))
                        tOpt = hoistDup (optLamIter n4 t0)
                        _p0 = compileBLCTermPure sigBoolNat e
                        _pOpt = compileBLCOptTermPure sigBoolNat e
                        okJoin = case blcOptJoin n4 t0 of
                            MkJoin s1 s2 -> betaLen s1 >= 0 && betaLen s2 >= 0
                        okOpt = betaLen (optLamIterSound n4 t0) >= 0 && betaLen (hoistDupSound (optLamIter n4 t0)) >= 0
                     in decodeBLC (encodeBLC t0) == Just t0
                            && decodeBLC (encodeBLC tOpt) == Just tOpt
                            && okJoin
                            && okOpt
        okRoundTrips =
            checkExprBLC idBoolE
                && checkExprBLC notE
                && checkExprBLC (EApp notE trueE)
                && checkExprBLC plusE
                && checkExprBLC (EApp (EApp plusE (sE zE)) (sE (sE zE)))
        -- End-to-end typed Core adequacy into both BLC and BLC-opt on (not True -> False)
        okTypedAdeq = case wfSig sigBoolNat of
            Nothing -> False
            Just ws -> case checkClosed sigBoolNat (EApp notE trueE) of
                Nothing -> False
                Just (Checked _ _ ht) -> case decidePureRTerm (eraseTerm (EApp notE trueE)) of
                    Nothing -> False
                    Just pe -> case eval sigBoolNat ws n30 (EApp notE trueE) ht of
                        OutOfFuel _ _ _ -> False
                        Evaluated v st _ _ ->
                            case typedStepsToBLC sigBoolNat ws (EApp notE trueE) v ht pe st of
                                MkJoin l1 r1 ->
                                    case typedStepsToBLCOpt sigBoolNat ws (EApp notE trueE) v ht pe st of
                                        MkJoin l2 r2 ->
                                            betaLen l1 >= 0 && betaLen r1 >= 0 && betaLen l2 >= 0 && betaLen r2 >= 0
        -- Confirm BLC-opt shrinks or matches unoptimized BLC on not True and plus 1 2
        okShrink =
            natToInt (lenBits (compileBLCOpt sigBoolNat (EApp notE trueE)))
                <= natToInt (lenBits (compileBLC sigBoolNat (EApp notE trueE)))
                && natToInt (lenBits (compileBLCOpt sigBoolNat (EApp (EApp plusE (sE zE)) (sE (sE zE)))))
                    <= natToInt (lenBits (compileBLC sigBoolNat (EApp (EApp plusE (sE zE)) (sE (sE zE)))))
        _ = compileIotaPure
     in okYTromp && okRoundTrips && okTypedAdeq && okShrink

-- | Verify flat-step Hilbert/MM0 certificates (soundness, tier gating, bit codec) and LF checker soundness.
testHilbertCertAndLF :: Bool
testHilbertCertAndLF =
    let checkCertTier :: foreach (t :: Tier) (c :: List HilbertStep) -> Bool
        checkCertTier t c = case reveal (checkHilbertCert t c) of
            Reveal (Just f) eq -> case checkHilbertCertSound t c f eq of
                MkSomeClosedHilbert _ _ -> case certBitsRoundTrip c of
                    Refl -> decodeCertBits (encodeCertBits c) == Just c
            Reveal Nothing _ -> False
        okCerts =
            checkCertTier TierBCI certIdentityBCI
                && checkCertTier TierSK certIdentitySK
                && checkCertTier TierBCI certComposeBB_BCI
                && checkCertTier TierBCK certComposeBB_BCI
                && checkCertTier TierBCIW certComposeBB_BCI
                && checkCertTier TierSK certComposeBB_BCI
        -- Tier gating: K rejected in BCI/BCIW, W rejected in BCI/BCK, S rejected in BCI/BCK/BCIW
        a0 = FAtom Zero
        a1 = FAtom (Succ Zero)
        a2 = FAtom (Succ (Succ Zero))
        okGating =
            checkHilbertCert TierBCI [HSK a0 a1] == Nothing
                && checkHilbertCert TierBCIW [HSK a0 a1] == Nothing
                && checkHilbertCert TierBCI [HSW a0 a1] == Nothing
                && checkHilbertCert TierBCK [HSW a0 a1] == Nothing
                && checkHilbertCert TierBCI [HSS a0 a1 a2] == Nothing
                && checkHilbertCert TierBCK [HSS a0 a1 a2] == Nothing
                && checkHilbertCert TierBCIW [HSS a0 a1 a2] == Nothing
        -- LF bidirectional checker soundness on sigHilbertLF
        checkLFCert :: foreach (sig :: LFSig) (m :: LFObj) (ty :: LFFam) -> Bool
        checkLFCert sig m ty = case reveal (checkLFObj sig [] m ty) of
            Reveal True eq -> case checkLFObjSound sig [] m ty eq of
                _ -> True
            Reveal False _ -> False
        okLF =
            checkLFCert sigHilbertLF lfProofIdObj lfProofIdTy
                && checkLFCert sigHilbertLF lfBetaCastObj lfBetaCastTy
                && not (checkLFObj sigHilbertLF [] (LOApp (LOCon Zero) (LOCon Zero)) lfProofIdTy)
     in okCerts && okGating && okLF

-- | Verify Cantor pairing bijections, syntax Gödel numbering, and FOL contradiction enumerator (PA/ZF/Inconsistent).
testCantorAndEnumerator :: Bool
testCantorAndEnumerator =
    let checkPair :: foreach (m :: Nat) (n :: Nat) -> Bool
        checkPair m n = case unpairPair m n of
            Refl -> unpair (pair m n) == (m, n)
        checkUnpair :: foreach (k :: Nat) -> Bool
        checkUnpair k = case pairUnpair k of
            Refl -> pair (fst2 (unpair k)) (snd2 (unpair k)) == k
        checkTree :: foreach (t :: BetaTree) -> Bool
        checkTree t = case decodeEncodeTree t of
            Refl -> decodeTreeNat (encodeTreeNat t) == t
        checkTreeInv :: foreach (n :: Nat) -> Bool
        checkTreeInv n = case encodeDecodeTree n of
            Refl -> encodeTreeNat (decodeTreeNat n) == n
        checkForm :: foreach (f :: Form) -> Bool
        checkForm f = case decodeEncodeForm f of
            Refl -> decodeFormNat (encodeFormNat f) == f
        checkFormInv :: foreach (n :: Nat) -> Bool
        checkFormInv n = case encodeDecodeForm n of
            Refl -> encodeFormNat (decodeFormNat n) == n
        checkList :: foreach (xs :: List Nat) -> Bool
        checkList xs = case decodeEncodeListNat xs of
            Refl -> decodeListNat (encodeListNat xs) == xs
        checkListInv :: foreach (n :: Nat) -> Bool
        checkListInv n = case encodeDecodeListNat n of
            Refl -> encodeListNat (decodeListNat n) == n
        okCantor =
            checkPair n0 n0
                && checkPair n2 n3
                && checkPair n4 n1
                && checkUnpair n0
                && checkUnpair n5
                && checkUnpair n10
                && checkTree (BApp BLeaf (BApp BLeaf BLeaf))
                && checkTreeInv n5
                && checkForm (FArr (FAtom n0) (FArr (FAtom n1) (FAtom n0)))
                && checkFormInv n5
                && checkList [n1, n0, n2]
                && checkListInv n5
        checkFOLTermRT :: foreach (t :: FOLTerm) -> Bool
        checkFOLTermRT t = case decodeEncodeFOLTerm t of
            Refl -> decodeFOLTerm (encodeFOLTerm t) == t
        checkFOLFormRT :: foreach (f :: FOLForm) -> Bool
        checkFOLFormRT f = case decodeEncodeFOLForm f of
            Refl -> decodeFOLForm (encodeFOLForm f) == f
        checkFOLProofRT :: foreach (p :: FOLProof) -> Bool
        checkFOLProofRT p = case decodeEncodeFOLProof p of
            Refl -> decodeFOLProof (encodeFOLProof p) == p
        okInconsistent =
            case inconsistentHaltsAt5 of
                Refl ->
                    haltsAt ThInconsistent n5
                        && not (haltsAt ThInconsistent n0)
                        && not (haltsAt ThInconsistent n1)
                        && case haltsAtComplete ThInconsistent inconsistentDerivesBot of
                            MkSomeHaltingIndex (Is idx) eqH ->
                                case haltsAtSound ThInconsistent idx eqH of
                                    _ -> natToInt idx == 5
        okPAZF =
            let pPA = PAxPAInd (FEq (FTVar n0) (FTVar n0))
                pZFSep = PAxZFSep (FEq (FTVar n0) (FTVar n0))
                pZFRep = PAxZFRep (FEq (FTVar n1) (FTVar n0))
                checkSound :: foreach (th :: TheoryTag) (p :: FOLProof) -> Bool
                checkSound th p = case reveal (checkFOLProof th p) of
                    Reveal (Just phi) eq -> case checkFOLProofSound th p phi eq of
                        _ -> True
                    Reveal Nothing _ -> False
             in checkFOLTermRT (FTAdd (FTSucc FTZero) (FTVar n1))
                    && checkFOLFormRT (FAll (FImp (FEq (FTVar n0) FTZero) FBot))
                    && checkFOLProofRT (PMP (PAxTheory n1) (PAxTheory n0))
                    && checkSound ThPA (PAxTheory n0)
                    && checkSound ThPA pPA
                    && checkSound ThZF (PAxTheory n0)
                    && checkSound ThZF pZFSep
                    && checkSound ThZF pZFRep
                    && checkFOLProof ThPA pZFSep == Nothing
                    && checkFOLProof ThZF pPA == Nothing
                    && not (haltsAt ThPA n0)
                    && not (haltsAt ThPA n5)
                    && not (haltsAt ThZF n0)
                    && not (haltsAt ThZF n5)
     in okCantor && okInconsistent && okPAZF

-- | Runtime test list for 4-corner Hilbert calculi, one-point bases, System T, BLC, Cert, LF, Cantor, and FOL enumerator.
hilbertTests :: List (Tuple2 String Bool)
hilbertTests =
    [ ("4-corner substructural Deduction Theorems (BCI/BCK/BCIW/SK), diamond inclusions, and erasure", testFourCornerDeductionAndErasure)
    , ("Robinson unification soundness/occurs-check and Hindley-Meredith Condensed Detachment", testUnificationAndDetachment)
    , ("all 13 pure-beta one-point basis derivations, Hindley 7-combinator typing, bit round-trip, and iota untypability", testOnePointBasesAndTypability)
    , ("Gödel System T hereditary model, certified numeral evaluation, and stratified lattice embeddings", testSystemTAndEmbeddings)
    , ("Tromp BLC 25-bit Y_Tromp, exact round-trip, proved-sound optimization, and typed Core adequacy", testBLCBackendAndAdequacy)
    , ("flat-step Hilbert/MM0 certificate soundness/codec and compact LF/lambda-Pi-modulo checker soundness", testHilbertCertAndLF)
    , ("Cantor pairing bijections, syntax Gödel numbering, and Hilbert FOL contradiction enumerator (PA/ZF/Inconsistent)", testCantorAndEnumerator)
    ]
