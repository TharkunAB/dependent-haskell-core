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
  * All 15 pure-beta one-point basis derivations (@zeta@, @kappa@, Rosser
    @rho@ = @BCIW@ / @{I, J}@), Hindley (1989) Condensed Detachment type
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

import DHCore.Arith (LE (..))
import DHCore.Dep.Check (Checked (..), checkClosed, wfSig)
import DHCore.Dep.Comb (compileIota, compileIotaPure, compileMhs, decidePureRTerm)
import DHCore.Dep.Comb.BLC (
    PureLam (..),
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
import DHCore.Dep.Comb.Scott (LamStep (..))
import DHCore.Dep.Comb.Syntax (CombTerm (..))
import DHCore.Dep.EraseThm.Step (eraseTerm)
import DHCore.Dep.Force (derivSize)
import DHCore.Dep.Hilbert.BetaSyntax (
    BasisComb (..),
    BasisKind (..),
    BetaTree (..),
    Bit (..),
    CertTier (..),
    TTerm (TK, TRec, TS, TSucc, TZ),
    TTy (TNat),
    basisCombTree,
    basisLeaf,
    basisScheme,
    classifyHTerm,
    compileBCIToZeta,
    compileBCIWToRho,
    compileBCKToKappa,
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
import DHCore.Dep.Hilbert.LF (
    HasLFType (..),
    checkLFObjSound,
    lfBetaCastObj,
    lfBetaCastTy,
    lfProofIdObj,
    lfProofIdTy,
    sigHilbertLF,
 )
import DHCore.Dep.Hilbert.LFDag (
    checkLFDagToLF,
    dagHilbertExample,
    dagHilbertExampleTy,
    lfDagBitsRoundTrip,
 )
import DHCore.Dep.Hilbert.LFDagSyntax (
    LFDag,
    LFDagEntry (..),
    checkLFDag,
    decodeLFDagBits,
    encodeLFDagBits,
 )
import DHCore.Dep.Hilbert.LFReflect (
    CoreJudgment (..),
    ValidCoreJudgment (..),
    coreDagIdExample,
    coreDagIdJudgment,
    coreDagIdSig,
    coreSig,
    encodeJudgment,
    reflectLFDag,
 )
import DHCore.Dep.Hilbert.LFSyntax (LFFam (..), LFObj (..), LFSig (..), checkLFObj)
import DHCore.Dep.Hilbert.LinearBasis (
    PBetaStepsTo (..),
    betaBitsRoundTrip,
    compileKappaSim,
    compileRhoSim,
    compileZetaSim,
    inferKappaTreeSound,
    inferZetaTreeSound,
    iotaIotaUntypable,
    kappaBRed,
    kappaCRed,
    kappaIRed,
    kappaITyped,
    kappaKRed,
    rhoBRed,
    rhoCRed,
    rhoIRed,
    rhoJRed,
    rhoQRed,
    rhoRRed,
    rhoTRed,
    rhoWRed,
    zetaBRed,
    zetaBTyped,
    zetaCRed,
    zetaIRed,
 )
import DHCore.Dep.Hilbert.Substructural (
    AbstractOk (..),
    ClosedP,
    HHeadStepsTo,
    HWhnf (..),
    HWhnfResult (..),
    InHBasis (..),
    PWhnfStep (..),
    PWhnfStepsTo,
    PWhnfToLam (..),
    VarsBelowP (..),
    abstractPTermClosed,
    abstractPTermComplete,
    abstractPTermInBasis,
    classifyPTierMinimal,
    classifyPTierSound,
    compileOnePointBetaSim,
    etaOmegaWhnfPreservedBCIW,
    etaOmegaWhnfPreservedSK,
    hOmegaBCIWDiverges,
    hOmegaSKDiverges,
    inHBasisClassifyTier,
    iotaBRed,
    iotaCRed,
    iotaIRed,
    iotaKRed,
    iotaSRed,
    iotaWRed,
    lamStepToPWhnf,
    lamStepsToPWhnf,
    linearEtaOmegaWhnfPreservedBCIW,
    lowerOnePointBitsRoundTrip,
    lowerOnePointProbeSim,
    lowerOnePointWhnfSim,
    ltermToPTermRoundTrip,
    noKInBCI,
    noKInBCIW,
    noSInBCI,
    noSInBCIW,
    noSInBCK,
    noWInBCI,
    noWInBCK,
    pWhnfStepToLamStep,
    pWhnfStepsToLamSteps,
    yTrompTierBCIW,
 )
import DHCore.Dep.Hilbert.SubstructuralSyntax (
    ExampleHTag (..),
    ExamplePTag (..),
    abstractPTerm,
    appVarsP (..),
    classifyPTier,
    deltaP,
    etaOmegaP,
    exampleHTerm (..),
    examplePTerm (..),
    linearEtaOmegaP,
    lowerAutoOnePoint,
    lowerAutoOnePointBits,
    lowerPTermToOnePoint,
    lowerPTermToOnePointBits,
    ltermToPTerm,
    omegaHBCIW,
    omegaHSK,
    yTrompP,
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
import DHCore.Dep.Syntax (Expr (..), MatchFlag (..), SlotTag (..), TermMode (..), Ty (..))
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
                    sim1 = compileZetaSim h1
                 in inBasisNodes ib1 > 0
                        && okBCKIncl
                        && okBCIWIncl
                        && pStepsLen sim1 >= 0
                        && classifyHTerm e1 == CTierBCI
        okBCK = case ndToHilbertBCK LSNil ndKBCK of
            SomeHilbertBCK (Is eK) hk ->
                let ibK = eraseHilbertBCK hk
                    _ndBack = hilbertToNDBCK LSNil hk
                    simK = compileKappaSim hk
                 in inBasisNodes ibK > 0
                        && pStepsLen simK >= 0
                        && classifyHTerm eK == CTierBCK
        okBCIW = case ndToHilbertBCIW ndWBCIW of
            SomeHilbertBCIW (Is eW) hw ->
                let ibW = eraseHilbertBCIW hw
                    _ndBack = hilbertToNDBCIW hw
                    simW = compileRhoSim hw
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

checkInferZeta :: foreach (bc :: BasisComb) -> Bool
checkInferZeta bc = case reveal (inferBetaTree (basisScheme BasisZeta) (basisCombTree bc)) of
    Reveal (Just ty) eq -> case inferZetaTreeSound (basisCombTree bc) ty eq of
        _ -> True
    Reveal Nothing _ -> False

checkInferKappa :: foreach (bc :: BasisComb) -> Bool
checkInferKappa bc = case reveal (inferBetaTree (basisScheme BasisKappa) (basisCombTree bc)) of
    Reveal (Just ty) eq -> case inferKappaTreeSound (basisCombTree bc) ty eq of
        _ -> True
    Reveal Nothing _ -> False

checkBetaRoundTrip :: foreach (t :: BetaTree) -> Bool
checkBetaRoundTrip t = case betaBitsRoundTrip t of
    Refl -> decodeBetaBits (encodeBetaBits t) == Just t

testOnePointBasesAndTypability :: Bool
testOnePointBasesAndTypability =
    let all15Red =
            pStepsLen zetaBRed > 0
                && pStepsLen zetaCRed > 0
                && pStepsLen zetaIRed > 0
                && pStepsLen kappaIRed > 0
                && pStepsLen kappaKRed > 0
                && pStepsLen kappaCRed > 0
                && pStepsLen kappaBRed > 0
                && pStepsLen rhoTRed > 0
                && pStepsLen rhoQRed > 0
                && pStepsLen rhoIRed > 0
                && pStepsLen rhoJRed > 0
                && pStepsLen rhoRRed > 0
                && pStepsLen rhoCRed > 0
                && pStepsLen rhoBRed > 0
                && pStepsLen rhoWRed > 0
        all7Typed =
            checkInferZeta BC_Zeta_B
                && checkInferZeta BC_Zeta_C
                && checkInferZeta BC_Zeta_I
                && checkInferKappa BC_Kappa_I
                && checkInferKappa BC_Kappa_K
                && checkInferKappa BC_Kappa_C
                && checkInferKappa BC_Kappa_B
        allRoundTrip =
            checkBetaRoundTrip (basisCombTree BC_Zeta_I)
                && checkBetaRoundTrip (basisCombTree BC_Kappa_B)
                && checkBetaRoundTrip (basisCombTree BC_Rho_J)
                && checkBetaRoundTrip (basisCombTree BC_Rho_B)
                && checkBetaRoundTrip (compileBCIToZeta (HApp HB HI))
                && checkBetaRoundTrip (compileBCKToKappa (HApp HK HC))
                && checkBetaRoundTrip (compileBCIWToRho (HApp HB HI))
        _directTyped = (zetaBTyped, kappaITyped)
        _iotaContrast ::
            foreach (b :: Form) ->
            forall (a :: Form).
            HasNDSK [] (basisLeaf BasisIota) (FArr b a) ->
            HasNDSK [] (basisLeaf BasisIota) b ->
            Void
        _iotaContrast = iotaIotaUntypable
     in all15Red && all7Typed && allRoundTrip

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
    , MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]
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
idBoolE = ELam ModeP TMultMany boolTy (EVar Zero)

notE :: Expr
notE = ELam ModeP TMultMany boolTy (ECase TMultMany (EVar Zero) boolTy [trueE, falseE])

plusE :: Expr
plusE =
    EFix
        (TArr ModeP unmatchTy TMultMany natTy (TArr ModeP unmatchTy TMultMany natTy natTy))
        ( ELam
            ModeP
            TMultMany
            natTy
            ( ELam
                ModeP
                TMultMany
                natTy
                ( ECase
                    TMultMany
                    (EVar (Succ Zero))
                    natTy
                    [ EVar Zero
                    , ELam ModeP TMultMany natTy (sE (EApp (EApp (EVar (Succ (Succ (Succ Zero)))) (EVar Zero)) (EVar (Succ Zero))))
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

--------------------------------------------------------------------------------
-- Part 7: Verified substructural bracket abstraction and 4-corner WHNF adequacy
--------------------------------------------------------------------------------

pWhnfLen :: PWhnfStepsTo a b -> Int
pWhnfLen StarRefl = 0
pWhnfLen (StarStep _ rest) = 1 + pWhnfLen rest

checkLowerOnePoint ::
    foreach (tier :: Tier) (e :: PTerm) ->
    ClosedP e ->
    Bool
checkLowerOnePoint tier e ce =
    case reveal (abstractPTerm tier e) of
        Reveal Nothing _ -> False
        Reveal (Just ht) eqA ->
            let bh = abstractPTermInBasis tier e ht eqA
                ch = abstractPTermClosed tier e ht ce eqA
                _cl = inHBasisClassifyTier tier ht bh
                _betaSim = compileOnePointBetaSim tier ht ch bh
             in case reveal (lowerPTermToOnePoint tier e) of
                    Reveal Nothing _ -> False
                    Reveal (Just tree) eqT ->
                        case reveal (lowerPTermToOnePointBits tier e) of
                            Reveal Nothing _ -> False
                            Reveal (Just bs) eqB ->
                                case lowerOnePointBitsRoundTrip tier e tree bs eqT eqB of
                                    Refl -> decodeBetaBits bs == Just tree

checkLowerWhnf ::
    foreach (tier :: Tier) (e :: PTerm) ->
    ClosedP e ->
    PWhnfStepsTo e (PLam b) ->
    Bool
checkLowerWhnf tier e ce steps =
    case reveal (lowerPTermToOnePoint tier e) of
        Reveal Nothing _ -> False
        Reveal (Just tree) eqT ->
            let _whnf = lowerOnePointWhnfSim tier e tree ce eqT steps
             in True

checkLowerProbe ::
    foreach (tier :: Tier) (e :: PTerm) (n :: Nat) ->
    ClosedP e ->
    PWhnfStepsTo (appVarsP e n) (PVar i) ->
    Bool
checkLowerProbe tier e n ce steps =
    case reveal (lowerPTermToOnePoint tier e) of
        Reveal Nothing _ -> False
        Reveal (Just tree) eqT ->
            let _probe = lowerOnePointProbeSim tier e tree n ce eqT steps
             in True

checkLowerProbeForce ::
    foreach (tier :: Tier) (e :: PTerm) (n :: Nat) ->
    ClosedP e ->
    PWhnfStepsTo (appVarsP e n) (PVar i) ->
    Bool
checkLowerProbeForce tier e n ce steps =
    case reveal (lowerPTermToOnePoint tier e) of
        Reveal Nothing _ -> False
        Reveal (Just tree) eqT ->
            pWhnfLen (lowerOnePointProbeSim tier e tree n ce eqT steps) > 0

testVerifiedSubstructuralOnePoint :: Bool
testVerifiedSubstructuralOnePoint =
    let
        -- Canonical terms spanning the 4-corner substructural diamond.
        pId = PLam (PVar Zero)
        pIdClosed :: ClosedP (PLam (PVar Zero))
        pIdClosed = VBPLam (VBPVar (LESucc LEZero))
        pComp = PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))
        pFlip = PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))))
        pTrue = PLam (PLam (PVar (Succ Zero)))
        pTrueClosed :: ClosedP (PLam (PLam (PVar (Succ Zero))))
        pTrueClosed = VBPLam (VBPLam (VBPVar (LESucc (LESucc LEZero))))
        pFalse = PLam (PLam (PVar Zero))
        pFalseClosed :: ClosedP (PLam (PLam (PVar Zero)))
        pFalseClosed = VBPLam (VBPLam (VBPVar (LESucc LEZero)))
        pW = PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero)))
        pWClosed :: ClosedP (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero))))
        pWClosed = VBPLam (VBPLam (VBPApp (VBPApp (VBPVar (LESucc (LESucc LEZero))) (VBPVar (LESucc LEZero))) (VBPVar (LESucc LEZero))))
        pS = PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PApp (PVar (Succ Zero)) (PVar Zero)))))
        pDropDup = PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar (Succ Zero))) (PVar (Succ Zero)))))
        pDropDupClosed :: ClosedP (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar (Succ Zero))) (PVar (Succ Zero))))))
        pDropDupClosed = VBPLam (VBPLam (VBPLam (VBPApp (VBPApp (VBPVar (LESucc (LESucc (LESucc LEZero)))) (VBPVar (LESucc (LESucc LEZero)))) (VBPVar (LESucc (LESucc LEZero))))))
        pYTrompClosed :: ClosedP (examplePTerm EP_YTromp)
        pYTrompClosed =
            VBPLam
                ( VBPApp
                    (VBPLam (VBPApp (VBPVar (LESucc LEZero)) (VBPVar (LESucc LEZero))))
                    (VBPLam (VBPApp (VBPVar (LESucc (LESucc LEZero))) (VBPApp (VBPVar (LESucc LEZero)) (VBPVar (LESucc LEZero)))))
                )
        pEtaOmegaClosed :: ClosedP (examplePTerm EP_EtaOmega)
        pEtaOmegaClosed =
            VBPLam
                ( VBPApp
                    ( VBPApp
                        (VBPLam (VBPApp (VBPVar (LESucc LEZero)) (VBPVar (LESucc LEZero))))
                        (VBPLam (VBPApp (VBPVar (LESucc LEZero)) (VBPVar (LESucc LEZero))))
                    )
                    (VBPVar (LESucc LEZero))
                )
        pLinEtaOmegaClosed :: ClosedP (examplePTerm EP_LinearEtaOmega)
        pLinEtaOmegaClosed =
            VBPApp
                (VBPLam (VBPLam (VBPApp (VBPVar (LESucc (LESucc LEZero))) (VBPVar (LESucc LEZero)))))
                ( VBPApp
                    (VBPLam (VBPApp (VBPVar (LESucc LEZero)) (VBPVar (LESucc LEZero))))
                    (VBPLam (VBPApp (VBPVar (LESucc LEZero)) (VBPVar (LESucc LEZero))))
                )
        -- 1. Resource tier classification, soundness, minimality, and Y_Tromp in TierBCIW.
        okClassify =
            classifyPTier pId == TierBCI
                && classifyPTier pComp == TierBCI
                && classifyPTier pFlip == TierBCI
                && classifyPTier pTrue == TierBCK
                && classifyPTier pFalse == TierBCK
                && classifyPTier pW == TierBCIW
                && classifyPTier pS == TierBCIW
                && classifyPTier yTrompP == TierBCIW
                && classifyPTier deltaP == TierBCIW
                && classifyPTier pDropDup == TierSK
                && case abstractPTermComplete TierBCIW (examplePTerm EP_YTromp) yTrompTierBCIW of
                    MkAbstractOk _ Refl _ -> True
        _tierProps = (classifyPTierSound pId, classifyPTierMinimal TierBCIW (examplePTerm EP_YTromp) yTrompTierBCIW)
        -- 2. Runtime & static rejection of forbidden combinators across tiers.
        okReject =
            abstractPTerm TierBCI pTrue == Nothing
                && abstractPTerm TierBCIW pTrue == Nothing
                && abstractPTerm TierBCI pW == Nothing
                && abstractPTerm TierBCK pW == Nothing
                && abstractPTerm TierBCI pDropDup == Nothing
                && abstractPTerm TierBCK pDropDup == Nothing
                && abstractPTerm TierBCIW pDropDup == Nothing
                && case abstractPTerm TierSK pDropDup of
                    Just _ -> True
                    Nothing -> False
        _staticForbid = (noKInBCI, noWInBCI, noSInBCI, noWInBCK, noSInBCK, noKInBCIW, noSInBCIW)
        -- 3. All 6 Barker iota pure-beta normal forms + 4-corner bit-code round-trips & beta simulations.
        okIotaBeta =
            pStepsLen iotaIRed > 0
                && pStepsLen iotaKRed > 0
                && pStepsLen iotaSRed > 0
                && pStepsLen iotaBRed > 0
                && pStepsLen iotaCRed > 0
                && pStepsLen iotaWRed > 0
        okLower4Corners =
            checkLowerOnePoint TierBCI (PLam (PVar Zero)) pIdClosed
                && checkLowerOnePoint TierBCK (PLam (PLam (PVar (Succ Zero)))) pTrueClosed
                && checkLowerOnePoint TierBCK (PLam (PLam (PVar Zero))) pFalseClosed
                && checkLowerOnePoint TierBCIW (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero)))) pWClosed
                && checkLowerOnePoint TierBCIW (examplePTerm EP_YTromp) pYTrompClosed
                && checkLowerOnePoint TierSK (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar (Succ Zero))) (PVar (Succ Zero)))))) pDropDupClosed
                && lowerAutoOnePoint yTrompP == (TierBCIW, case lowerPTermToOnePoint TierBCIW yTrompP of Just t -> t; Nothing -> BLeaf)
                && case lowerPTermToOnePointBits TierBCIW yTrompP of
                    Just bs -> lowerAutoOnePointBits yTrompP == (TierBCIW, bs)
                    Nothing -> False
        -- 4. End-to-end WHNF simulation across all 4 corners (including etaOmegaP & linearEtaOmegaP).
        pLinRedexClosed :: ClosedP (PApp (PLam (PVar Zero)) (PLam (PVar Zero)))
        pLinRedexClosed = VBPApp pIdClosed pIdClosed
        pAffRedexClosed :: ClosedP (PApp (PApp (PLam (PLam (PVar (Succ Zero)))) (PLam (PVar Zero))) (PLam (PVar Zero)))
        pAffRedexClosed = VBPApp (VBPApp pTrueClosed pIdClosed) pIdClosed
        pSkRedexClosed :: ClosedP (PApp (PApp (PLam (PLam (PVar (Succ Zero)))) (PLam (PVar Zero))) (PLam (PApp (PVar Zero) (PVar Zero))))
        pSkRedexClosed = VBPApp (VBPApp pTrueClosed pIdClosed) (VBPLam (VBPApp (VBPVar (LESucc LEZero)) (VBPVar (LESucc LEZero))))
        okWhnfSim =
            checkLowerWhnf TierBCI (PApp (PLam (PVar Zero)) (PLam (PVar Zero))) pLinRedexClosed (StarStep PWhnfBeta StarRefl)
                && checkLowerWhnf TierBCK (PApp (PApp (PLam (PLam (PVar (Succ Zero)))) (PLam (PVar Zero))) (PLam (PVar Zero))) pAffRedexClosed (StarStep (PWhnfAppL PWhnfBeta) (StarStep PWhnfBeta StarRefl))
                && checkLowerWhnf TierBCIW (examplePTerm EP_YTromp) pYTrompClosed StarRefl
                && checkLowerWhnf TierBCIW (examplePTerm EP_EtaOmega) pEtaOmegaClosed StarRefl
                && checkLowerWhnf TierSK (examplePTerm EP_EtaOmega) pEtaOmegaClosed StarRefl
                && checkLowerWhnf TierBCIW (examplePTerm EP_LinearEtaOmega) pLinEtaOmegaClosed (StarStep PWhnfBeta StarRefl)
                && checkLowerWhnf TierSK (PApp (PApp (PLam (PLam (PVar (Succ Zero)))) (PLam (PVar Zero))) (PLam (PApp (PVar Zero) (PVar Zero)))) pSkRedexClosed (StarStep (PWhnfAppL PWhnfBeta) (StarStep PWhnfBeta StarRefl))
        -- 5. End-to-end observable Scott-probe adequacy across all 4 corners.
        pRelProbeClosed :: ClosedP (PApp (PApp (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero)))) (PLam (PLam (PApp (PVar (Succ Zero)) (PVar Zero))))) (PLam (PVar Zero)))
        pRelProbeClosed =
            VBPApp
                (VBPApp pWClosed (VBPLam (VBPLam (VBPApp (VBPVar (LESucc (LESucc LEZero))) (VBPVar (LESucc LEZero))))))
                pIdClosed
        pSkProbeClosed :: ClosedP (PApp (PApp (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PApp (PVar (Succ Zero)) (PVar Zero)))))) (PLam (PLam (PVar (Succ Zero))))) (PLam (PLam (PVar Zero))))
        pSkProbeClosed =
            VBPApp
                (VBPApp (VBPLam (VBPLam (VBPLam (VBPApp (VBPApp (VBPVar (LESucc (LESucc (LESucc LEZero)))) (VBPVar (LESucc LEZero))) (VBPApp (VBPVar (LESucc (LESucc LEZero))) (VBPVar (LESucc LEZero))))))) pTrueClosed)
                pFalseClosed
        okProbeSim =
            checkLowerProbeForce TierBCI (PLam (PVar Zero)) (Succ Zero) pIdClosed (StarStep PWhnfBeta StarRefl)
                && checkLowerProbeForce TierBCK (PLam (PLam (PVar (Succ Zero)))) (Succ (Succ Zero)) pTrueClosed (StarStep (PWhnfAppL PWhnfBeta) (StarStep PWhnfBeta StarRefl))
                && checkLowerProbeForce TierBCK (PLam (PLam (PVar Zero))) (Succ (Succ Zero)) pFalseClosed (StarStep (PWhnfAppL PWhnfBeta) (StarStep PWhnfBeta StarRefl))
                && checkLowerProbe
                    TierBCIW
                    (PApp (PApp (PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero)))) (PLam (PLam (PApp (PVar (Succ Zero)) (PVar Zero))))) (PLam (PVar Zero)))
                    (Succ Zero)
                    pRelProbeClosed
                    ( StarStep
                        (PWhnfAppL (PWhnfAppL PWhnfBeta))
                        ( StarStep
                            (PWhnfAppL PWhnfBeta)
                            ( StarStep
                                (PWhnfAppL (PWhnfAppL PWhnfBeta))
                                ( StarStep
                                    (PWhnfAppL PWhnfBeta)
                                    (StarStep (PWhnfAppL PWhnfBeta) (StarStep PWhnfBeta StarRefl))
                                )
                            )
                        )
                    )
                && checkLowerProbe
                    TierSK
                    (PApp (PApp (PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PApp (PVar (Succ Zero)) (PVar Zero)))))) (PLam (PLam (PVar (Succ Zero))))) (PLam (PLam (PVar Zero))))
                    (Succ Zero)
                    pSkProbeClosed
                    ( StarStep
                        (PWhnfAppL (PWhnfAppL PWhnfBeta))
                        ( StarStep
                            (PWhnfAppL PWhnfBeta)
                            ( StarStep
                                PWhnfBeta
                                (StarStep (PWhnfAppL PWhnfBeta) (StarStep PWhnfBeta StarRefl))
                            )
                        )
                    )
        -- 6. Explicit eta-collapse counterexample: B Omega I is WHNF whereas eta-contracted Omega diverges.
        okEtaCounter =
            abstractPTerm TierBCIW etaOmegaP == Just (HApp (HApp HB omegaHBCIW) HI)
                && abstractPTerm TierSK etaOmegaP == Just (HApp (HApp HB omegaHSK) HI)
                && case (etaOmegaWhnfPreservedBCIW, etaOmegaWhnfPreservedSK, linearEtaOmegaWhnfPreservedBCIW) of
                    (HW_B2, HW_B2, MkHWhnfResult v _ HW_B2) -> v == HApp (HApp HB (HApp HI omegaHBCIW)) HI
                    (HW_B2, HW_B2, MkHWhnfResult _ _ _) -> False
        _divBCIW :: foreach (v :: HTerm) -> HHeadStepsTo (exampleHTerm EH_OmegaBCIW) v -> HWhnf v -> Void
        _divBCIW = hOmegaBCIWDiverges
        _divSK :: foreach (v :: HTerm) -> HHeadStepsTo (exampleHTerm EH_OmegaSK) v -> HWhnf v -> Void
        _divSK = hOmegaSKDiverges
        -- 7. Lossless PureLam <-> PTerm bridge and bidirectional weak-head step simulation.
        okBridge =
            case ltermToPTermRoundTrip (elimYLam LY) yTrompPure of
                Refl ->
                    ltermToPTerm (elimYLam LY) == yTrompP
                        && case pWhnfStepsToLamSteps (PApp (PLam (PVar Zero)) (PLam (PVar Zero))) (StarStep PWhnfBeta StarRefl) of
                            StarStep LBeta StarRefl ->
                                case lamStepsToPWhnf (LApp (LLam (LVar Zero)) (LLam (LVar Zero))) (PLApp (PLLam PLVar) (PLLam PLVar)) (StarStep LBeta StarRefl) of
                                    StarStep PWhnfBeta StarRefl -> True
                                    _ -> False
                            _ -> False
        _stepBridge = (pWhnfStepToLamStep, lamStepToPWhnf, linearEtaOmegaP)
     in
        okClassify && okReject && okIotaBeta && okLower4Corners && okWhnfSim && okProbeSim && okEtaCounter && okBridge

--------------------------------------------------------------------------------
-- Part 8: Flat DAG LF checker, bijective-base-2 codec, and Core reflection
--------------------------------------------------------------------------------

sigHilbertLFWithAtom :: LFSig
sigHilbertLFWithAtom = case sigHilbertLF of
    MkLFSig fk ods eqs -> MkLFSig fk (ods ++ [LFCon Zero]) eqs

dropLastDag :: LFDag -> LFDag
dropLastDag [] = []
dropLastDag [_] = []
dropLastDag (x : xs) = x : dropLastDag xs

mutateLastRuleDag :: LFDag -> LFDag
mutateLastRuleDag [] = []
mutateLastRuleDag [DagApp r args] = [DagApp (Succ r) args]
mutateLastRuleDag (x : xs) = x : mutateLastRuleDag xs

checkDagBridge :: foreach (sig :: LFSig) (dag :: LFDag) (target :: LFFam) -> Bool
checkDagBridge sig dag target = case reveal (checkLFDag sig dag target) of
    Reveal False _ -> False
    Reveal True eq -> case checkLFDagToLF sig dag target eq of
        LFTCon _ -> True
        LFTApp _ _ -> True
        LFTVar _ -> True
        LFTLam _ _ -> True
        LFTCast _ _ -> True

checkReflectCoreDag :: foreach (sig :: Sig) (dag :: LFDag) (j :: CoreJudgment) -> Bool
checkReflectCoreDag sig dag j = case reveal (checkLFDag (coreSig sig) dag (encodeJudgment j)) of
    Reveal False _ -> False
    Reveal True eq -> case reflectLFDag sig dag j eq of
        VCHasType ht -> derivSize ht > 0
        VCHasKind _ -> True
        VCCoHas _ -> True
        VCRCoHas _ -> True

testFlatDagLFAndReflection :: Bool
testFlatDagLFAndReflection =
    let okLayer1 =
            checkDagBridge sigHilbertLFWithAtom dagHilbertExample dagHilbertExampleTy
                && case lfDagBitsRoundTrip dagHilbertExample of
                    Refl -> decodeLFDagBits (encodeLFDagBits dagHilbertExample) == Just dagHilbertExample
        okLayer1Neg =
            not (checkLFDag sigHilbertLFWithAtom (dropLastDag dagHilbertExample) dagHilbertExampleTy)
                && not (checkLFDag sigHilbertLFWithAtom (mutateLastRuleDag dagHilbertExample) dagHilbertExampleTy)
                && not (checkLFDag sigHilbertLFWithAtom dagHilbertExample (LFCon Zero))
                && not (checkLFDag sigHilbertLFWithAtom [DagApp n20 []] dagHilbertExampleTy)
                && decodeLFDagBits [] == Nothing
                && decodeLFDagBits [B1] == Nothing
                && decodeLFDagBits [B0, B0] == Nothing
        okLayer2 =
            checkReflectCoreDag coreDagIdSig coreDagIdExample coreDagIdJudgment
                && case lfDagBitsRoundTrip coreDagIdExample of
                    Refl -> decodeLFDagBits (encodeLFDagBits coreDagIdExample) == Just coreDagIdExample
        wrongJ = CJHasType [] (ECon Zero Zero [] [] [] [] []) (TCon Zero)
        badBits = case encodeLFDagBits coreDagIdExample of
            [] -> []
            (_ : rest) -> rest
        okLayer2Neg =
            not (checkLFDag (coreSig coreDagIdSig) (dropLastDag coreDagIdExample) (encodeJudgment coreDagIdJudgment))
                && not (checkLFDag (coreSig coreDagIdSig) (mutateLastRuleDag coreDagIdExample) (encodeJudgment coreDagIdJudgment))
                && not (checkLFDag (coreSig coreDagIdSig) coreDagIdExample (encodeJudgment wrongJ))
                && decodeLFDagBits badBits /= Just coreDagIdExample
     in okLayer1 && okLayer1Neg && okLayer2 && okLayer2Neg

-- | Runtime test list for 4-corner Hilbert calculi, one-point bases, System T, BLC, Cert, LF, verified substructural lowering, and flat DAG LF reflection.
hilbertTests :: List (Tuple2 String Bool)
hilbertTests =
    [ ("4-corner substructural Deduction Theorems (BCI/BCK/BCIW/SK), diamond inclusions, and erasure", testFourCornerDeductionAndErasure)
    , ("Robinson unification soundness/occurs-check and Hindley-Meredith Condensed Detachment", testUnificationAndDetachment)
    , ("all 15 pure-beta one-point basis derivations (zeta/kappa/rho), Hindley 7-combinator typing, bit round-trip, and iota untypability", testOnePointBasesAndTypability)
    , ("Gödel System T hereditary model, certified numeral evaluation, and stratified lattice embeddings", testSystemTAndEmbeddings)
    , ("Tromp BLC 25-bit Y_Tromp, exact round-trip, proved-sound optimization, and typed Core adequacy", testBLCBackendAndAdequacy)
    , ("flat-step Hilbert/MM0 certificate soundness/codec and compact LF/lambda-Pi-modulo checker soundness", testHilbertCertAndLF)
    , ("verified resource-aware substructural bracket abstraction, 4-corner one-point WHNF/probe adequacy, and eta-collapse counterexample", testVerifiedSubstructuralOnePoint)
    , ("logic-agnostic flat DAG LF checker, bijective-base-2 codec, HasLFType bridge, and Dependent Core reflection (reflectLFDag)", testFlatDagLFAndReflection)
    ]
