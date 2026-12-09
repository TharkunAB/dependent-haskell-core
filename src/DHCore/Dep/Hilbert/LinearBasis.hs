{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Verified pure-beta single-combinator (one-point) bases across the 4-corner
substructural square (@zeta / kappa / rho / iota@):

  * Linear @BCI@ (= 1, zero structural rules): @zeta = \f. f C B I@
    generating @B@ (2), @C@ (4), @I@ (7) with exact pure-beta normal forms
    and linear simple typability.
  * Affine @BCK@ (<= 1, adds weakening @K@): @kappa = \f. f K* B C@
    generating @I@ (4), @K@ (5), @C@ (5), @B@ (6) with exact pure-beta
    normal forms and affine simple typability.
  * Relevant @BCIW@ / @{I, J}@ (>= 1, adds contraction @W@, Church lambda-I,
    zero @K@ weakening): Rosser's (1935) one-point basis @rho = \f. f J I I@
    generating @T@ (3), @Q@ (4), @I@ (6), @J@ (7), @R = J T@ (10),
    @C = R R R@ (30), @B = R (Q T) (J R)@ (34), and
    @W = B (R T) (B (R I) (C (B J T)))@ (152) with exact pure-beta normal
    forms, proving @{I, J} == {B, C, I, W}@ inside the kernel.
  * Intuitionistic @BCIWK@ / @{S, K}@ (>= 0, default): Barker's Iota
    @iota = \f. f S K@ with 'iotaIotaUntypable' refuting simple typability
    of @iota iota@ in intuitionistic natural deduction ('HasNDSK') via a
    constructive occurs-check contradiction on 'sizeForm'.
  * Hindley (1989) verified Condensed Detachment type inference on arbitrary
    'BetaTree's ('inferZetaTreeSound', 'inferKappaTreeSound'), prefix-free
    bit-code round-trip ('betaBitsRoundTrip'), and compilation simulations
    ('compileZetaSim', 'compileKappaSim', 'compileRhoSim').

See Note [Exact pure-beta one-point bases and Hindley typability contrast].
-}
module DHCore.Dep.Hilbert.LinearBasis (
    -- * Pure-beta reduction on PTerm and bridge into DHCore.Dep.Comb.Iota
    PBetaStep (..),
    PBetaStepsTo (..),
    pBetaStepsTrans,
    pBetaStepsAppL,
    pBetaStepsAppR,
    pBetaStepsApp,
    pBetaStepsLam,
    ptermToLTermShift,
    ptermToLTermSubst,
    pBetaStepToCombBeta,
    pBetaStepsToCombBeta,

    -- * Path-directed pure-beta reduction tactic
    stepAtSound,
    stepsAtSound,
    reduceByPath,

    -- * Exact pure-beta normal-form derivations for the 4-corner bases (zeta, kappa, rho)
    zetaBRed,
    zetaCRed,
    zetaIRed,
    kappaIRed,
    kappaKRed,
    kappaCRed,
    kappaBRed,
    rhoTRed,
    rhoQRed,
    rhoIRed,
    rhoJRed,
    rhoRRed,
    rhoCRed,
    rhoBRed,
    rhoWRed,

    -- * Simple typability of zeta and kappa, plus Hindley inference soundness
    substNDBCI,
    shiftNDBCI,
    substNDBCK,
    shiftNDBCK,
    condensedDetachNDBCI,
    condensedDetachNDBCK,
    zetaTyped,
    zetaSchemeTyped,
    kappaTyped,
    kappaSchemeTyped,
    inferZetaTreeSound,
    inferKappaTreeSound,
    zetaBTyped,
    kappaITyped,

    -- * Untypability contrast for Barker's Iota (BCIWK / SK)
    iotaIotaUntypable,

    -- * Bit-code round-trip and Hilbert-to-one-point compilation simulations
    betaBitsRoundTrip,
    compileZetaSim,
    compileKappaSim,
    compileRhoSim,
) where

import DHCore.Dep.Comb.Iota (BetaStep (..), BetaStepsTo)
import DHCore.Dep.Comb.Lambda (LTerm (..), shiftL (..), substL (..), substLVar (..))
import DHCore.Dep.Hilbert.BetaSyntax (
    BasisComb (..),
    BasisKind (..),
    BetaTree (..),
    Bit (..),
    CombName (..),
    InterComb (..),
    RedexPath (..),
    RhoCB (..),
    RhoPrim (..),
    RhoR (..),
    basisCombTree (..),
    basisLeaf (..),
    basisScheme (..),
    combPTerm (..),
    compileBCIToZeta (..),
    compileBCIWToRho (..),
    compileBCKToKappa (..),
    decodeBetaApp (..),
    decodeBetaAt (..),
    decodeBetaBits (..),
    decodeBetaFinish (..),
    decodeBetaStep (..),
    encodeBetaAcc (..),
    encodeBetaBits (..),
    expandBetaTree (..),
    inferBetaApp (..),
    inferBetaTree (..),
    interPTerm (..),
    lenBits (..),
    rhoCBTree (..),
    rhoPrimTree (..),
    rhoRTree (..),
    shiftLinCtx (..),
    shiftMaybeForm (..),
    sizeTree (..),
    stepAt (..),
    stepsAt (..),
    substLinCtx (..),
    substMaybeForm (..),
 )
import DHCore.Dep.Hilbert.Bracket (
    AffineVar (..),
    AllEmpty (..),
    HasNDBCI (..),
    HasNDBCK (..),
    HasNDSK (..),
    HilbertBCI (..),
    HilbertBCIW (..),
    HilbertBCK (..),
    LinCtx,
    LookupInt (..),
    SingleVar (..),
    SplitLin (..),
    SplitRel (..),
 )
import DHCore.Dep.Hilbert.Detachment (unifyMGUSound)
import DHCore.Dep.Hilbert.Syntax (
    FSubst (..),
    Form (..),
    HTerm (..),
    PTerm (..),
    applyFSubst (..),
    condensedDetach (..),
    detachApply (..),
    htermToPTerm (..),
    maxAtomForm (..),
    ptermToLTerm (..),
    shiftForm (..),
    shiftP (..),
    sizeForm (..),
    substP (..),
    substPVar (..),
    unifyMGU (..),
 )
import Data.Kind (Type)
import Data.List.Thinning.Dependent (shiftVar (..), thick (..))
import Data.Nat.Dependent (LE (..), LTNat, Nat (..), plus (..))
import Data.Nat.Dependent.Properties (
    congSucc,
    invLESucc,
    leRefl,
    leSuccR,
    leTrans,
    plusAssoc,
    plusComm,
    plusSucc,
    plusZero,
 )
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality (sym, trans, (:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..), cong)
import Data.Void (Void)
import GHC.List (List)

{- Note [Exact pure-beta one-point bases and Hindley typability contrast]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
All fifteen combinator identities in this module reduce to exact syntactic
pure-beta normal forms without any eta-conversion axiom, covering the four
canonical corners of the substructural square (@zeta / kappa / rho / iota@):

  * Linear @BCI@ (= 1): @zeta = \f. f C B I@ (Fokker 1992, FAC 4(6):776-780):
      - @B = zeta zeta@ (2 leaves, 13 normal-order steps)
      - @C = zeta (zeta (zeta zeta))@ (4 leaves, 29 steps)
      - @I = zeta ((zeta ((zeta zeta) (zeta zeta))) zeta)@ (7 leaves, 55 steps)
  * Affine @BCK@ (<= 1): @kappa = \f. f K* B C@ (@K* = \x y. y@):
      - @I = (kappa (kappa kappa)) kappa@ (4 leaves, 21 steps)
      - @K = ((kappa kappa) (kappa kappa)) kappa@ (5 leaves, 36 steps)
      - @C = kappa ((kappa (kappa kappa)) kappa)@ (5 leaves, 25 steps)
      - @B = ((kappa kappa) ((kappa kappa) kappa)) kappa@ (6 leaves, 38 steps)
  * Relevant @BCIW@ / @{I, J}@ (>= 1, Church lambda-I, zero @K@ weakening):
    Rosser's (1935, Ann. Math. 36(1):127-150; Curry & Feys 1958) one-point
    basis @rho = \f. f J I I@, where @{I, J}@ and @{B, C, I, W}@ generate the
    exact same lambda-I combinator algebra:
      - @T = rho (rho rho)@ (3 leaves, 26 steps, @\x y. y x@)
      - @Q = rho (rho (rho rho))@ (4 leaves, 33 steps, @\a b c. a (c b)@)
      - @I = rho (rho ((rho rho) (rho rho)))@ (6 leaves, 78 steps)
      - @J = rho (rho ((rho (rho (rho rho))) rho))@ (7 leaves, 59 steps)
      - @R = J T@ (10 leaves, 5 steps after @J, T@, @\a b c. b c a@)
      - @C = R R R@ (30 leaves, 6 steps after @R@)
      - @B = R (Q T) (J R)@ (34 leaves, 15 steps after @R, Q, T, J@)
      - @W = B (R T) (B (R I) (C (B J T)))@ (152 leaves, 27 steps after @B, C, R, T, J, I@)
  * Intuitionistic @BCIWK@ / @{S, K}@ (>= 0, @BCKW = SK@, default):
    Barker's Iota @iota = \f. f S K@ (Barker 2001).

By Hindley (1989, TCS 64:97-105) and Hindley & Meredith (1990, JSL 55(1):90-105),
every linear (@zeta@) or affine (@kappa@) combinator term has a simple type
computable by iterating Condensed Detachment ('inferZetaTreeSound',
'inferKappaTreeSound'). By contrast, Barker's Iota @iota = \f. f S K@ cannot
even type @I = iota iota@ in simple types ('iotaIotaUntypable'), because
unifying the two occurrences of @S@ and @K@ forces
@sizeForm u2 < sizeForm u1 < sizeForm u2@.
-}

reveal :: forall {a :: Type}. foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

--------------------------------------------------------------------------------
-- Part 1: Pure-beta reduction on PTerm and bridge into DHCore.Dep.Comb.Iota
--------------------------------------------------------------------------------

-- | One step of full pure-beta reduction on 'PTerm'.
type PBetaStep :: PTerm -> PTerm -> Type
data PBetaStep a b where
    PBetaRoot :: PBetaStep (PApp (PLam b) a) (substP Zero a b)
    PBetaLam :: PBetaStep b b' -> PBetaStep (PLam b) (PLam b')
    PBetaAppL :: PBetaStep f f' -> PBetaStep (PApp f a) (PApp f' a)
    PBetaAppR :: PBetaStep a a' -> PBetaStep (PApp f a) (PApp f a')

-- | Reflexive-transitive closure of pure-beta reduction on 'PTerm'.
type PBetaStepsTo :: PTerm -> PTerm -> Type
data PBetaStepsTo a b where
    PBetaRefl :: PBetaStepsTo a a
    PBetaCons :: PBetaStep a b -> PBetaStepsTo b c -> PBetaStepsTo a c

-- | Transitivity of multi-step pure-beta reduction.
pBetaStepsTrans :: PBetaStepsTo a b -> PBetaStepsTo b c -> PBetaStepsTo a c
pBetaStepsTrans PBetaRefl q = q
pBetaStepsTrans (PBetaCons s p) q = PBetaCons s (pBetaStepsTrans p q)

-- | Left application congruence for 'PBetaStepsTo'.
pBetaStepsAppL :: PBetaStepsTo f f' -> PBetaStepsTo (PApp f a) (PApp f' a)
pBetaStepsAppL PBetaRefl = PBetaRefl
pBetaStepsAppL (PBetaCons s p) = PBetaCons (PBetaAppL s) (pBetaStepsAppL p)

-- | Right application congruence for 'PBetaStepsTo'.
pBetaStepsAppR :: PBetaStepsTo a a' -> PBetaStepsTo (PApp f a) (PApp f a')
pBetaStepsAppR PBetaRefl = PBetaRefl
pBetaStepsAppR (PBetaCons s p) = PBetaCons (PBetaAppR s) (pBetaStepsAppR p)

-- | Combined application congruence for 'PBetaStepsTo'.
pBetaStepsApp :: PBetaStepsTo f f' -> PBetaStepsTo a a' -> PBetaStepsTo (PApp f a) (PApp f' a')
pBetaStepsApp pf pa = pBetaStepsTrans (pBetaStepsAppL pf) (pBetaStepsAppR pa)

-- | Lambda body congruence for 'PBetaStepsTo'.
pBetaStepsLam :: PBetaStepsTo b b' -> PBetaStepsTo (PLam b) (PLam b')
pBetaStepsLam PBetaRefl = PBetaRefl
pBetaStepsLam (PBetaCons s p) = PBetaCons (PBetaLam s) (pBetaStepsLam p)

-- | Embedding 'ptermToLTerm' commutes with de Bruijn shifting.
ptermToLTermShift ::
    foreach (c :: Nat) (t :: PTerm) ->
    ptermToLTerm (shiftP c t) :~: shiftL c (ptermToLTerm t)
ptermToLTermShift _ (PVar _) = Refl
ptermToLTermShift c (PLam b) = cong LLam (ptermToLTermShift (Succ c) b)
ptermToLTermShift c (PApp f a) = case ptermToLTermShift c f of
    Refl -> case ptermToLTermShift c a of
        Refl -> Refl

-- | Embedding 'ptermToLTerm' commutes with capture-avoiding substitution.
ptermToLTermSubst ::
    foreach (c :: Nat) (s :: PTerm) (t :: PTerm) ->
    ptermToLTerm (substP c s t) :~: substL c (ptermToLTerm s) (ptermToLTerm t)
ptermToLTermSubst c s (PVar x) = case reveal (thick c x) of
    Reveal Nothing eq -> case eq of Refl -> Refl
    Reveal (Just _) eq -> case eq of Refl -> Refl
ptermToLTermSubst c s (PLam b) = case ptermToLTermShift Zero s of
    Refl -> cong LLam (ptermToLTermSubst (Succ c) (shiftP Zero s) b)
ptermToLTermSubst c s (PApp f a) = case ptermToLTermSubst c s f of
    Refl -> case ptermToLTermSubst c s a of
        Refl -> Refl

-- | Every pure-beta step on 'PTerm' embeds directly into 'BetaStep' on 'LTerm'.
pBetaStepToCombBeta ::
    foreach (a :: PTerm) (b :: PTerm) ->
    PBetaStep a b ->
    BetaStep (ptermToLTerm a) (ptermToLTerm b)
pBetaStepToCombBeta (PApp (PLam body) arg) _ PBetaRoot =
    case ptermToLTermSubst Zero arg body of
        Refl -> BetaRoot
pBetaStepToCombBeta (PLam body) (PLam body') (PBetaLam st) =
    BetaLam (pBetaStepToCombBeta body body' st)
pBetaStepToCombBeta (PApp f _) (PApp f' _) (PBetaAppL st) =
    BetaAppL (pBetaStepToCombBeta f f' st)
pBetaStepToCombBeta (PApp _ arg) (PApp _ arg') (PBetaAppR st) =
    BetaAppR (pBetaStepToCombBeta arg arg' st)

-- | Multi-step embedding of 'PBetaStepsTo' into "DHCore.Dep.Comb.Iota.BetaStepsTo".
pBetaStepsToCombBeta ::
    foreach (a :: PTerm) (b :: PTerm) ->
    PBetaStepsTo a b ->
    BetaStepsTo (ptermToLTerm a) (ptermToLTerm b)
pBetaStepsToCombBeta _ _ PBetaRefl = StarRefl
pBetaStepsToCombBeta a c (PBetaCons st rest) = case pBetaStepTarget a st of
    Reveal mid Refl -> StarStep (pBetaStepToCombBeta a mid st) (pBetaStepsToCombBeta mid c rest)

-- | Compute the target term of a 'PBetaStep' (witnessing explicit intermediate terms).
pBetaStepTarget :: forall {b :: PTerm}. foreach (a :: PTerm) -> PBetaStep a b -> Inspect b
pBetaStepTarget (PApp (PLam body) arg) PBetaRoot = Reveal (substP Zero arg body) Refl
pBetaStepTarget (PLam body) (PBetaLam st) = case pBetaStepTarget body st of
    Reveal b' Refl -> Reveal (PLam b') Refl
pBetaStepTarget (PApp f arg) (PBetaAppL st) = case pBetaStepTarget f st of
    Reveal f' Refl -> Reveal (PApp f' arg) Refl
pBetaStepTarget (PApp f arg) (PBetaAppR st) = case pBetaStepTarget arg st of
    Reveal a' Refl -> Reveal (PApp f a') Refl

--------------------------------------------------------------------------------
-- Part 2: Path-directed pure-beta soundness tactic (zero search)
--------------------------------------------------------------------------------

-- | Every direct contraction 'stepAt' is a valid zero-or-one-step 'PBetaStepsTo'.
stepAtSound :: foreach (p :: RedexPath) (t :: PTerm) -> PBetaStepsTo t (stepAt p t)
stepAtSound RHere (PVar _) = PBetaRefl
stepAtSound RHere (PLam _) = PBetaRefl
stepAtSound RHere (PApp (PVar _) _) = PBetaRefl
stepAtSound RHere (PApp (PApp _ _) _) = PBetaRefl
stepAtSound RHere (PApp (PLam _) _) = PBetaCons PBetaRoot PBetaRefl
stepAtSound (RLam _) (PVar _) = PBetaRefl
stepAtSound (RLam p) (PLam b) = pBetaStepsLam (stepAtSound p b)
stepAtSound (RLam _) (PApp _ _) = PBetaRefl
stepAtSound (RAppL _) (PVar _) = PBetaRefl
stepAtSound (RAppL _) (PLam _) = PBetaRefl
stepAtSound (RAppL p) (PApp f _) = pBetaStepsAppL (stepAtSound p f)
stepAtSound (RAppR _) (PVar _) = PBetaRefl
stepAtSound (RAppR _) (PLam _) = PBetaRefl
stepAtSound (RAppR p) (PApp _ a) = pBetaStepsAppR (stepAtSound p a)

-- | Soundness of executing a finite list of direct redex paths.
stepsAtSound :: foreach (ps :: List RedexPath) (t :: PTerm) -> PBetaStepsTo t (stepsAt ps t)
stepsAtSound [] _ = PBetaRefl
stepsAtSound (p : ps) t = pBetaStepsTrans (stepAtSound p t) (stepsAtSound ps (stepAt p t))

-- | Path-directed reflective tactic: prove @PBetaStepsTo t u@ via @stepsAt ps t == u@.
reduceByPath ::
    foreach (ps :: List RedexPath) (t :: PTerm) (u :: PTerm) ->
    stepsAt ps t :~: u ->
    PBetaStepsTo t u
reduceByPath ps t _ Refl = stepsAtSound ps t

--------------------------------------------------------------------------------
-- Part 3: Compositional exact pure-beta normal-form proofs for all 4 bases
--------------------------------------------------------------------------------

red_bci_B :: PBetaStepsTo (PApp (basisLeaf BasisZeta) (basisLeaf BasisZeta)) (combPTerm CN_B)
red_bci_B = pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL (RAppL RHere)) : (RAppL RHere) : []) (PApp (basisLeaf BasisZeta) (basisLeaf BasisZeta)) (interPTerm IC_bci_B_m0) Refl) (reduceByPath (RHere : (RLam RHere) : (RLam (RLam (RLam (RAppL RHere)))) : []) (interPTerm IC_bci_B_m0) (combPTerm CN_B) Refl)

red_bci_bB :: PBetaStepsTo (PApp (basisLeaf BasisZeta) (combPTerm CN_B)) (interPTerm IC_bci_bB)
red_bci_bB = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : RHere : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : (RLam (RLam RHere)) : []) (PApp (basisLeaf BasisZeta) (combPTerm CN_B)) (interPTerm IC_bci_bB) Refl

red_bci_C :: PBetaStepsTo (PApp (basisLeaf BasisZeta) (interPTerm IC_bci_bB)) (combPTerm CN_C)
red_bci_C = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL RHere) : RHere : (RLam RHere) : (RLam (RLam (RLam (RAppL (RAppL RHere))))) : []) (PApp (basisLeaf BasisZeta) (interPTerm IC_bci_bB)) (combPTerm CN_C) Refl

red_bci_BB :: PBetaStepsTo (PApp (combPTerm CN_B) (combPTerm CN_B)) (interPTerm IC_bci_BB)
red_bci_BB = reduceByPath (RHere : (RLam (RLam RHere)) : []) (PApp (combPTerm CN_B) (combPTerm CN_B)) (interPTerm IC_bci_BB) Refl

red_bci_bBB :: PBetaStepsTo (PApp (basisLeaf BasisZeta) (interPTerm IC_bci_BB)) (interPTerm IC_bci_bBB)
red_bci_bBB = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : (RLam (RAppL RHere)) : (RLam RHere) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : (RLam (RLam (RLam (RAppR (RAppL RHere))))) : []) (PApp (basisLeaf BasisZeta) (interPTerm IC_bci_BB)) (interPTerm IC_bci_bBB) Refl

red_bci_bBBb :: PBetaStepsTo (PApp (interPTerm IC_bci_bBB) (basisLeaf BasisZeta)) (interPTerm IC_bci_bBBb)
red_bci_bBBb = reduceByPath (RHere : (RLam (RLam (RAppR RHere))) : []) (PApp (interPTerm IC_bci_bBB) (basisLeaf BasisZeta)) (interPTerm IC_bci_bBBb) Refl

red_bci_I :: PBetaStepsTo (PApp (basisLeaf BasisZeta) (interPTerm IC_bci_bBBb)) (combPTerm CN_I)
red_bci_I = pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL RHere) : RHere : (RLam (RAppL (RAppL (RAppL (RAppL RHere))))) : (RLam (RAppL (RAppL (RAppL RHere)))) : (RLam (RAppL (RAppL RHere))) : (RLam (RAppL (RAppL RHere))) : (RLam (RAppL RHere)) : []) (PApp (basisLeaf BasisZeta) (interPTerm IC_bci_bBBb)) (interPTerm IC_bci_I_m0) Refl) (reduceByPath ((RLam RHere) : (RLam (RAppL (RAppL RHere))) : (RLam (RAppL RHere)) : (RLam RHere) : (RLam RHere) : (RLam RHere) : []) (interPTerm IC_bci_I_m0) (combPTerm CN_I) Refl)

red_bck_2 :: PBetaStepsTo (PApp (basisLeaf BasisKappa) (basisLeaf BasisKappa)) (interPTerm IC_bck_2)
red_bck_2 = pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : RHere : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : []) (PApp (basisLeaf BasisKappa) (basisLeaf BasisKappa)) (interPTerm IC_bck_2_m0) Refl) (reduceByPath ((RLam (RLam RHere)) : (RLam (RLam RHere)) : []) (interPTerm IC_bck_2_m0) (interPTerm IC_bck_2) Refl)

red_bck_b2 :: PBetaStepsTo (PApp (basisLeaf BasisKappa) (interPTerm IC_bck_2)) (interPTerm IC_bck_b2)
red_bck_b2 = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : (RLam (RAppL (RAppL RHere))) : (RLam (RAppL RHere)) : (RLam RHere) : (RLam RHere) : []) (PApp (basisLeaf BasisKappa) (interPTerm IC_bck_2)) (interPTerm IC_bck_b2) Refl

red_bck_I :: PBetaStepsTo (PApp (interPTerm IC_bck_b2) (basisLeaf BasisKappa)) (combPTerm CN_I)
red_bck_I = reduceByPath (RHere : []) (PApp (interPTerm IC_bck_b2) (basisLeaf BasisKappa)) (combPTerm CN_I) Refl

red_bck_22 :: PBetaStepsTo (PApp (interPTerm IC_bck_2) (interPTerm IC_bck_2)) (interPTerm IC_bck_22)
red_bck_22 = reduceByPath (RHere : []) (PApp (interPTerm IC_bck_2) (interPTerm IC_bck_2)) (interPTerm IC_bck_22) Refl

red_bck_K :: PBetaStepsTo (PApp (interPTerm IC_bck_22) (basisLeaf BasisKappa)) (combPTerm CN_K)
red_bck_K = pBetaStepsTrans (reduceByPath (RHere : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL (RAppL (RAppL (RAppL RHere)))))) : (RLam (RLam (RAppL (RAppL (RAppL RHere))))) : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : (RLam (RLam (RAppL (RAppL (RAppL RHere))))) : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : (RLam (RLam (RAppL RHere))) : []) (PApp (interPTerm IC_bck_22) (basisLeaf BasisKappa)) (interPTerm IC_bck_K_m0) Refl) (reduceByPath ((RLam (RLam RHere)) : []) (interPTerm IC_bck_K_m0) (combPTerm CN_K) Refl)

red_bck_C :: PBetaStepsTo (PApp (basisLeaf BasisKappa) (combPTerm CN_I)) (combPTerm CN_C)
red_bck_C = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : []) (PApp (basisLeaf BasisKappa) (combPTerm CN_I)) (combPTerm CN_C) Refl

red_bck_2b :: PBetaStepsTo (PApp (interPTerm IC_bck_2) (basisLeaf BasisKappa)) (interPTerm IC_bck_2b)
red_bck_2b = reduceByPath (RHere : []) (PApp (interPTerm IC_bck_2) (basisLeaf BasisKappa)) (interPTerm IC_bck_2b) Refl

red_bck_2_2b :: PBetaStepsTo (PApp (interPTerm IC_bck_2) (interPTerm IC_bck_2b)) (interPTerm IC_bck_2_2b)
red_bck_2_2b = reduceByPath (RHere : []) (PApp (interPTerm IC_bck_2) (interPTerm IC_bck_2b)) (interPTerm IC_bck_2_2b) Refl

red_bck_B :: PBetaStepsTo (PApp (interPTerm IC_bck_2_2b) (basisLeaf BasisKappa)) (combPTerm CN_B)
red_bck_B = pBetaStepsTrans (reduceByPath (RHere : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL (RAppL (RAppL (RAppL RHere)))))) : (RLam (RLam (RAppL (RAppL (RAppL RHere))))) : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL (RAppL (RAppL (RAppL RHere)))))) : (RLam (RLam (RAppL (RAppL (RAppL RHere))))) : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : []) (PApp (interPTerm IC_bck_2_2b) (basisLeaf BasisKappa)) (interPTerm IC_bck_B_m0) Refl) (reduceByPath ((RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : []) (interPTerm IC_bck_B_m0) (combPTerm CN_B) Refl)

red_r_2 :: PBetaStepsTo (PApp (basisLeaf BasisRho) (basisLeaf BasisRho)) (interPTerm IC_r_2)
red_r_2 = pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : (RLam (RAppL RHere)) : []) (PApp (basisLeaf BasisRho) (basisLeaf BasisRho)) (interPTerm IC_r_2_m0) Refl) (reduceByPath ((RLam (RAppL (RAppL RHere))) : (RLam (RAppL RHere)) : (RLam RHere) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : (RLam (RLam (RAppL RHere))) : (RLam (RLam (RAppR (RAppL RHere)))) : []) (interPTerm IC_r_2_m0) (interPTerm IC_r_2) Refl)

red_r_22 :: PBetaStepsTo (PApp (interPTerm IC_r_2) (interPTerm IC_r_2)) (interPTerm IC_r_22)
red_r_22 = reduceByPath (RHere : (RLam (RAppR RHere)) : (RLam (RAppR (RLam (RAppR RHere)))) : []) (PApp (interPTerm IC_r_2) (interPTerm IC_r_2)) (interPTerm IC_r_22) Refl

red_r_b22 :: PBetaStepsTo (PApp (basisLeaf BasisRho) (interPTerm IC_r_22)) (interPTerm IC_r_b22)
red_r_b22 = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : (RLam (RAppL RHere)) : (RLam (RAppL RHere)) : (RLam RHere) : (RLam (RAppL RHere)) : []) (PApp (basisLeaf BasisRho) (interPTerm IC_r_22)) (interPTerm IC_r_b22) Refl

red_r_I :: PBetaStepsTo (PApp (basisLeaf BasisRho) (interPTerm IC_r_b22)) (combPTerm CN_I)
red_r_I = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : (RAppL RHere) : RHere : (RAppL RHere) : RHere : []) (PApp (basisLeaf BasisRho) (interPTerm IC_r_b22)) (combPTerm CN_I) Refl

red_r_b2 :: PBetaStepsTo (PApp (basisLeaf BasisRho) (interPTerm IC_r_2)) (interPTerm IC_r_b2)
red_r_b2 = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL RHere) : (RAppL RHere) : RHere : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : (RLam (RLam (RAppL RHere))) : []) (PApp (basisLeaf BasisRho) (interPTerm IC_r_2)) (interPTerm IC_r_b2) Refl

red_r_bb2 :: PBetaStepsTo (PApp (basisLeaf BasisRho) (interPTerm IC_r_b2)) (interPTerm IC_r_bb2)
red_r_bb2 = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL RHere) : RHere : (RLam (RLam (RLam (RAppL RHere)))) : (RLam (RLam (RLam (RAppR (RAppL RHere))))) : []) (PApp (basisLeaf BasisRho) (interPTerm IC_r_b2)) (interPTerm IC_r_bb2) Refl

red_r_bb2b :: PBetaStepsTo (PApp (interPTerm IC_r_bb2) (basisLeaf BasisRho)) (interPTerm IC_r_bb2b)
red_r_bb2b = reduceByPath (RHere : (RLam (RLam RHere)) : []) (PApp (interPTerm IC_r_bb2) (basisLeaf BasisRho)) (interPTerm IC_r_bb2b) Refl

red_r_b_bb2b :: PBetaStepsTo (PApp (basisLeaf BasisRho) (interPTerm IC_r_bb2b)) (interPTerm IC_r_b_bb2b)
red_r_b_bb2b = pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : (RAppL RHere) : RHere : []) (PApp (basisLeaf BasisRho) (interPTerm IC_r_bb2b)) (interPTerm IC_r_b_bb2b_m0) Refl) (reduceByPath ((RLam (RLam (RAppL RHere))) : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : (RLam (RLam (RLam (RAppL RHere)))) : (RLam (RLam (RLam RHere))) : (RLam (RLam (RLam (RAppL RHere)))) : (RLam (RLam (RLam (RAppR (RAppL RHere))))) : []) (interPTerm IC_r_b_bb2b_m0) (interPTerm IC_r_b_bb2b) Refl)

red_r_J :: PBetaStepsTo (PApp (basisLeaf BasisRho) (interPTerm IC_r_b_bb2b)) (combPTerm CN_J)
red_r_J = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : RHere : RHere : []) (PApp (basisLeaf BasisRho) (interPTerm IC_r_b_bb2b)) (combPTerm CN_J) Refl

red_r_R :: PBetaStepsTo (PApp (combPTerm CN_J) (interPTerm IC_r_b2)) (interPTerm IC_r_R)
red_r_R = reduceByPath (RHere : (RLam (RLam (RLam (RAppL RHere)))) : (RLam (RLam (RLam RHere))) : (RLam (RLam (RLam (RAppL (RAppL RHere))))) : (RLam (RLam (RLam (RAppL RHere)))) : []) (PApp (combPTerm CN_J) (interPTerm IC_r_b2)) (interPTerm IC_r_R) Refl

red_r_C :: PBetaStepsTo (PApp (PApp (interPTerm IC_r_R) (interPTerm IC_r_R)) (interPTerm IC_r_R)) (combPTerm CN_C)
red_r_C = reduceByPath ((RAppL RHere) : RHere : (RLam (RAppL RHere)) : (RLam RHere) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : []) (PApp (PApp (interPTerm IC_r_R) (interPTerm IC_r_R)) (interPTerm IC_r_R)) (combPTerm CN_C) Refl

red_r_B :: PBetaStepsTo (PApp (PApp (interPTerm IC_r_R) (PApp (interPTerm IC_r_bb2) (interPTerm IC_r_b2))) (PApp (combPTerm CN_J) (interPTerm IC_r_R))) (combPTerm CN_B)
red_r_B = pBetaStepsTrans (reduceByPath ((RAppL RHere) : RHere : (RLam (RAppL (RAppL RHere))) : (RLam (RAppL RHere)) : (RLam RHere) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : (RLam (RLam (RLam (RAppL (RAppL (RAppL RHere)))))) : (RLam (RLam (RLam (RAppL (RAppL RHere))))) : (RLam (RLam (RLam (RAppL RHere)))) : []) (PApp (PApp (interPTerm IC_r_R) (PApp (interPTerm IC_r_bb2) (interPTerm IC_r_b2))) (PApp (combPTerm CN_J) (interPTerm IC_r_R))) (interPTerm IC_r_B_m0) Refl) (reduceByPath ((RLam (RLam (RLam (RAppL (RAppL (RAppL RHere)))))) : (RLam (RLam (RLam (RAppL (RAppL RHere))))) : (RLam (RLam (RLam (RAppL RHere)))) : (RLam (RLam (RLam (RAppL RHere)))) : (RLam (RLam (RLam RHere))) : []) (interPTerm IC_r_B_m0) (combPTerm CN_B) Refl)

red_r_W :: PBetaStepsTo (PApp (PApp (combPTerm CN_B) (PApp (interPTerm IC_r_R) (interPTerm IC_r_b2))) (PApp (PApp (combPTerm CN_B) (PApp (interPTerm IC_r_R) (combPTerm CN_I))) (PApp (combPTerm CN_C) (PApp (PApp (combPTerm CN_B) (combPTerm CN_J)) (interPTerm IC_r_b2))))) (combPTerm CN_W)
red_r_W = pBetaStepsTrans (pBetaStepsTrans (reduceByPath ((RAppL RHere) : RHere : (RLam (RAppL RHere)) : (RLam RHere) : (RLam (RLam (RAppL (RAppL (RAppL (RAppL RHere)))))) : (RLam (RLam (RAppL (RAppL (RAppL RHere))))) : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL (RAppL (RAppL RHere))))) : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : []) (PApp (PApp (combPTerm CN_B) (PApp (interPTerm IC_r_R) (interPTerm IC_r_b2))) (PApp (PApp (combPTerm CN_B) (PApp (interPTerm IC_r_R) (combPTerm CN_I))) (PApp (combPTerm CN_C) (PApp (PApp (combPTerm CN_B) (combPTerm CN_J)) (interPTerm IC_r_b2))))) (interPTerm IC_r_W_m0) Refl) (reduceByPath ((RLam (RLam (RAppL (RAppL (RAppL (RAppL RHere)))))) : (RLam (RLam (RAppL (RAppL (RAppL RHere))))) : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL (RAppL (RAppL (RAppL (RAppL RHere))))))) : (RLam (RLam (RAppL (RAppL (RAppL (RAppL RHere)))))) : (RLam (RLam (RAppL (RAppL (RAppL RHere))))) : (RLam (RLam (RAppL (RAppL (RAppL RHere))))) : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : []) (interPTerm IC_r_W_m0) (interPTerm IC_r_W_m1) Refl)) (reduceByPath ((RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : (RLam (RLam (RAppR (RAppL (RAppL RHere))))) : (RLam (RLam (RAppR (RAppL RHere)))) : (RLam (RLam (RAppR (RAppL RHere)))) : (RLam (RLam (RAppR RHere))) : (RLam (RLam (RAppR RHere))) : []) (interPTerm IC_r_W_m1) (combPTerm CN_W) Refl)

-- | @zeta zeta ->* B@ (2 leaves).
zetaBRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisZeta) (basisCombTree BC_Zeta_B)) (combPTerm CN_B)
zetaBRed = red_bci_B

-- | @zeta (zeta (zeta zeta)) ->* C@ (4 leaves).
zetaCRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisZeta) (basisCombTree BC_Zeta_C)) (combPTerm CN_C)
zetaCRed =
    pBetaStepsTrans
        (pBetaStepsAppR (pBetaStepsTrans (pBetaStepsAppR red_bci_B) red_bci_bB))
        red_bci_C

-- | @zeta ((zeta ((zeta zeta) (zeta zeta))) zeta) ->* I@ (7 leaves).
zetaIRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisZeta) (basisCombTree BC_Zeta_I)) (combPTerm CN_I)
zetaIRed =
    pBetaStepsTrans
        ( pBetaStepsAppR
            ( pBetaStepsTrans
                ( pBetaStepsAppL
                    ( pBetaStepsTrans
                        (pBetaStepsAppR (pBetaStepsTrans (pBetaStepsApp red_bci_B red_bci_B) red_bci_BB))
                        red_bci_bBB
                    )
                )
                red_bci_bBBb
            )
        )
        red_bci_I

-- | @(kappa (kappa kappa)) kappa ->* I@ (4 leaves).
kappaIRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisKappa) (basisCombTree BC_Kappa_I)) (combPTerm CN_I)
kappaIRed =
    pBetaStepsTrans
        (pBetaStepsAppL (pBetaStepsTrans (pBetaStepsAppR red_bck_2) red_bck_b2))
        red_bck_I

-- | @((kappa kappa) (kappa kappa)) kappa ->* K@ (5 leaves).
kappaKRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisKappa) (basisCombTree BC_Kappa_K)) (combPTerm CN_K)
kappaKRed =
    pBetaStepsTrans
        (pBetaStepsAppL (pBetaStepsTrans (pBetaStepsApp red_bck_2 red_bck_2) red_bck_22))
        red_bck_K

-- | @kappa ((kappa (kappa kappa)) kappa) ->* C@ (5 leaves).
kappaCRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisKappa) (basisCombTree BC_Kappa_C)) (combPTerm CN_C)
kappaCRed = pBetaStepsTrans (pBetaStepsAppR kappaIRed) red_bck_C

-- | @((kappa kappa) ((kappa kappa) kappa)) kappa ->* B@ (6 leaves).
kappaBRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisKappa) (basisCombTree BC_Kappa_B)) (combPTerm CN_B)
kappaBRed =
    pBetaStepsTrans
        ( pBetaStepsAppL
            ( pBetaStepsTrans
                (pBetaStepsApp red_bck_2 (pBetaStepsTrans (pBetaStepsAppL red_bck_2) red_bck_2b))
                red_bck_2_2b
            )
        )
        red_bck_B

-- | Rosser's @rho (rho rho) ->* T = \x y. y x@ (3 leaves).
rhoTRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisRho) (basisCombTree BC_Rho_T)) (interPTerm IC_r_b2)
rhoTRed = pBetaStepsTrans (pBetaStepsAppR red_r_2) red_r_b2

-- | Rosser's @rho (rho (rho rho)) ->* Q = \a b c. a (c b)@ (4 leaves).
rhoQRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisRho) (basisCombTree BC_Rho_Q)) (interPTerm IC_r_bb2)
rhoQRed = pBetaStepsTrans (pBetaStepsAppR rhoTRed) red_r_bb2

-- | Rosser's @rho (rho ((rho rho) (rho rho))) ->* I@ (6 leaves).
rhoIRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisRho) (basisCombTree BC_Rho_I)) (combPTerm CN_I)
rhoIRed =
    pBetaStepsTrans
        ( pBetaStepsAppR
            ( pBetaStepsTrans
                (pBetaStepsAppR (pBetaStepsTrans (pBetaStepsApp red_r_2 red_r_2) red_r_22))
                red_r_b22
            )
        )
        red_r_I

-- | Rosser's @rho (rho ((rho (rho (rho rho))) rho)) ->* J@ (7 leaves).
rhoJRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisRho) (basisCombTree BC_Rho_J)) (combPTerm CN_J)
rhoJRed =
    pBetaStepsTrans
        ( pBetaStepsAppR
            ( pBetaStepsTrans
                ( pBetaStepsAppR
                    ( pBetaStepsTrans
                        ( pBetaStepsAppL
                            ( pBetaStepsTrans
                                (pBetaStepsAppR (pBetaStepsTrans (pBetaStepsAppR red_r_2) red_r_b2))
                                red_r_bb2
                            )
                        )
                        red_r_bb2b
                    )
                )
                red_r_b_bb2b
            )
        )
        red_r_J

-- | Rosser's @R = J T ->* \a b c. b c a@ (10 leaves).
rhoRRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisRho) (basisCombTree BC_Rho_R)) (interPTerm IC_r_R)
rhoRRed = pBetaStepsTrans (pBetaStepsApp rhoJRed rhoTRed) red_r_R

-- | Rosser's @C = R R R ->* \a b c. a c b@ (30 leaves).
rhoCRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisRho) (basisCombTree BC_Rho_C)) (combPTerm CN_C)
rhoCRed = pBetaStepsTrans (pBetaStepsApp (pBetaStepsApp rhoRRed rhoRRed) rhoRRed) red_r_C

-- | Rosser's @B = R (Q T) (J R) ->* \a b c. a (b c)@ (34 leaves).
rhoBRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisRho) (basisCombTree BC_Rho_B)) (combPTerm CN_B)
rhoBRed =
    pBetaStepsTrans
        ( pBetaStepsApp
            (pBetaStepsApp rhoRRed (pBetaStepsApp rhoQRed rhoTRed))
            (pBetaStepsApp rhoJRed rhoRRed)
        )
        red_r_B

-- | Rosser's @W = B (R T) (B (R I) (C (B J T))) ->* \f x. f x x@ (152 leaves).
rhoWRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisRho) (basisCombTree BC_Rho_W)) (combPTerm CN_W)
rhoWRed =
    pBetaStepsTrans
        ( pBetaStepsApp
            (pBetaStepsApp rhoBRed (pBetaStepsApp rhoRRed rhoTRed))
            ( pBetaStepsApp
                (pBetaStepsApp rhoBRed (pBetaStepsApp rhoRRed rhoIRed))
                (pBetaStepsApp rhoCRed (pBetaStepsApp (pBetaStepsApp rhoBRed rhoJRed) rhoTRed))
            )
        )
        red_r_W

--------------------------------------------------------------------------------
-- Part 4: Simple typability of zeta & kappa + Hindley inference soundness
--------------------------------------------------------------------------------

substAllEmpty :: foreach (s :: FSubst) -> AllEmpty g -> AllEmpty (substLinCtx s g)
substAllEmpty _ AENil = AENil
substAllEmpty s (AECons ae) = AECons (substAllEmpty s ae)

shiftAllEmpty :: foreach (k :: Nat) -> AllEmpty g -> AllEmpty (shiftLinCtx k g)
shiftAllEmpty _ AENil = AENil
shiftAllEmpty k (AECons ae) = AECons (shiftAllEmpty k ae)

substSingleVar :: foreach (s :: FSubst) -> SingleVar g x a -> SingleVar (substLinCtx s g) x (applyFSubst s a)
substSingleVar s (SVHere ae) = SVHere (substAllEmpty s ae)
substSingleVar s (SVThere sv) = SVThere (substSingleVar s sv)

shiftSingleVar :: foreach (k :: Nat) -> SingleVar g x a -> SingleVar (shiftLinCtx k g) x (shiftForm k a)
shiftSingleVar k (SVHere ae) = SVHere (shiftAllEmpty k ae)
shiftSingleVar k (SVThere sv) = SVThere (shiftSingleVar k sv)

substAffineVar :: foreach (s :: FSubst) -> AffineVar g x a -> AffineVar (substLinCtx s g) x (applyFSubst s a)
substAffineVar _ AVHere = AVHere
substAffineVar s (AVThere av) = AVThere (substAffineVar s av)

shiftAffineVar :: foreach (k :: Nat) -> AffineVar g x a -> AffineVar (shiftLinCtx k g) x (shiftForm k a)
shiftAffineVar _ AVHere = AVHere
shiftAffineVar k (AVThere av) = AVThere (shiftAffineVar k av)

substSplitLin :: foreach (s :: FSubst) -> SplitLin g g1 g2 -> SplitLin (substLinCtx s g) (substLinCtx s g1) (substLinCtx s g2)
substSplitLin _ SLNil = SLNil
substSplitLin s (SLNone sp) = SLNone (substSplitLin s sp)
substSplitLin s (SLLeft sp) = SLLeft (substSplitLin s sp)
substSplitLin s (SLRight sp) = SLRight (substSplitLin s sp)

shiftSplitLin :: foreach (k :: Nat) -> SplitLin g g1 g2 -> SplitLin (shiftLinCtx k g) (shiftLinCtx k g1) (shiftLinCtx k g2)
shiftSplitLin _ SLNil = SLNil
shiftSplitLin k (SLNone sp) = SLNone (shiftSplitLin k sp)
shiftSplitLin k (SLLeft sp) = SLLeft (shiftSplitLin k sp)
shiftSplitLin k (SLRight sp) = SLRight (shiftSplitLin k sp)

-- | Formula substitution admissibility for linear natural deduction ('HasNDBCI').
substNDBCI :: foreach (s :: FSubst) -> HasNDBCI g e a -> HasNDBCI (substLinCtx s g) e (applyFSubst s a)
substNDBCI s (NDVarBCI sv) = NDVarBCI (substSingleVar s sv)
substNDBCI s (NDLamBCI d) = NDLamBCI (substNDBCI s d)
substNDBCI s (NDAppBCI sp df da) = NDAppBCI (substSplitLin s sp) (substNDBCI s df) (substNDBCI s da)

-- | Atom shifting admissibility for linear natural deduction ('HasNDBCI').
shiftNDBCI :: foreach (k :: Nat) -> HasNDBCI g e a -> HasNDBCI (shiftLinCtx k g) e (shiftForm k a)
shiftNDBCI k (NDVarBCI sv) = NDVarBCI (shiftSingleVar k sv)
shiftNDBCI k (NDLamBCI d) = NDLamBCI (shiftNDBCI k d)
shiftNDBCI k (NDAppBCI sp df da) = NDAppBCI (shiftSplitLin k sp) (shiftNDBCI k df) (shiftNDBCI k da)

-- | Formula substitution admissibility for affine natural deduction ('HasNDBCK').
substNDBCK :: foreach (s :: FSubst) -> HasNDBCK g e a -> HasNDBCK (substLinCtx s g) e (applyFSubst s a)
substNDBCK s (NDVarBCK av) = NDVarBCK (substAffineVar s av)
substNDBCK s (NDLamBCK d) = NDLamBCK (substNDBCK s d)
substNDBCK s (NDAppBCK sp df da) = NDAppBCK (substSplitLin s sp) (substNDBCK s df) (substNDBCK s da)

-- | Atom shifting admissibility for affine natural deduction ('HasNDBCK').
shiftNDBCK :: foreach (k :: Nat) -> HasNDBCK g e a -> HasNDBCK (shiftLinCtx k g) e (shiftForm k a)
shiftNDBCK k (NDVarBCK av) = NDVarBCK (shiftAffineVar k av)
shiftNDBCK k (NDLamBCK d) = NDLamBCK (shiftNDBCK k d)
shiftNDBCK k (NDAppBCK sp df da) = NDAppBCK (shiftSplitLin k sp) (shiftNDBCK k df) (shiftNDBCK k da)

-- | Condensed Detachment soundness directly on closed linear ND terms ('HasNDBCI').
condensedDetachNDBCI ::
    foreach (maj :: Form) (minF :: Form) (res :: Form) ->
    HasNDBCI [] e1 maj ->
    HasNDBCI [] e2 minF ->
    condensedDetach maj minF :~: Just res ->
    HasNDBCI [] (PApp e1 e2) res
condensedDetachNDBCI (FAtom _) _ _ _ _ eq = case eq of {}
condensedDetachNDBCI (FArr a b) minF _ d1 d2 eq =
    case reveal (unifyMGU a (shiftForm (maxAtomForm (FArr a b)) minF)) of
        Reveal Nothing eqU -> case eqU of Refl -> case eq of {}
        Reveal (Just s) eqU -> case eqU of
            Refl -> case eq of
                Refl ->
                    case unifyMGUSound a (shiftForm (maxAtomForm (FArr a b)) minF) s eqU of
                        Refl -> NDAppBCI SLNil (substNDBCI s d1) (substNDBCI s (shiftNDBCI (maxAtomForm (FArr a b)) d2))

-- | Condensed Detachment soundness directly on closed affine ND terms ('HasNDBCK').
condensedDetachNDBCK ::
    foreach (maj :: Form) (minF :: Form) (res :: Form) ->
    HasNDBCK [] e1 maj ->
    HasNDBCK [] e2 minF ->
    condensedDetach maj minF :~: Just res ->
    HasNDBCK [] (PApp e1 e2) res
condensedDetachNDBCK (FAtom _) _ _ _ _ eq = case eq of {}
condensedDetachNDBCK (FArr a b) minF _ d1 d2 eq =
    case reveal (unifyMGU a (shiftForm (maxAtomForm (FArr a b)) minF)) of
        Reveal Nothing eqU -> case eqU of Refl -> case eq of {}
        Reveal (Just s) eqU -> case eqU of
            Refl -> case eq of
                Refl ->
                    case unifyMGUSound a (shiftForm (maxAtomForm (FArr a b)) minF) s eqU of
                        Refl -> NDAppBCK SLNil (substNDBCK s d1) (substNDBCK s (shiftNDBCK (maxAtomForm (FArr a b)) d2))

-- | Polymorphic linear typing of @C = \x y z. x z y@ in any empty context.
ndCLin :: AllEmpty g -> HasNDBCI g (combPTerm CN_C) (FArr (FArr c1 (FArr c2 c3)) (FArr c2 (FArr c1 c3)))
ndCLin ae =
    NDLamBCI
        ( NDLamBCI
            ( NDLamBCI
                ( NDAppBCI
                    (SLLeft (SLRight (SLLeft (emptySplitLin ae))))
                    ( NDAppBCI
                        (SLRight (SLNone (SLLeft (emptySplitLin ae))))
                        (NDVarBCI (SVThere (SVThere (SVHere ae))))
                        (NDVarBCI (SVHere (AECons (AECons ae))))
                    )
                    (NDVarBCI (SVThere (SVHere (AECons ae))))
                )
            )
        )

-- | Polymorphic linear typing of @B = \x y z. x (y z)@ in any empty context.
ndBLin :: AllEmpty g -> HasNDBCI g (combPTerm CN_B) (FArr (FArr b2 b3) (FArr (FArr b1 b2) (FArr b1 b3)))
ndBLin ae =
    NDLamBCI
        ( NDLamBCI
            ( NDLamBCI
                ( NDAppBCI
                    (SLRight (SLRight (SLLeft (emptySplitLin ae))))
                    (NDVarBCI (SVThere (SVThere (SVHere ae))))
                    ( NDAppBCI
                        (SLRight (SLLeft (SLNone (emptySplitLin ae))))
                        (NDVarBCI (SVThere (SVHere (AECons ae))))
                        (NDVarBCI (SVHere (AECons (AECons ae))))
                    )
                )
            )
        )

-- | Polymorphic linear typing of @I = \x. x@ in any empty context.
ndILin :: AllEmpty g -> HasNDBCI g (combPTerm CN_I) (FArr i1 i1)
ndILin ae = NDLamBCI (NDVarBCI (SVHere ae))

-- | Self-split of an all-empty linear context.
emptySplitLin :: AllEmpty g -> SplitLin g g g
emptySplitLin AENil = SLNil
emptySplitLin (AECons ae) = SLNone (emptySplitLin ae)

-- | Polymorphic linear typing of @zeta = \f. f C B I@ at its exact principal type.
zetaTyped ::
    HasNDBCI
        []
        (basisLeaf BasisZeta)
        ( FArr
            ( FArr
                (FArr (FArr c1 (FArr c2 c3)) (FArr c2 (FArr c1 c3)))
                ( FArr
                    (FArr (FArr b2 b3) (FArr (FArr b1 b2) (FArr b1 b3)))
                    (FArr (FArr i1 i1) r)
                )
            )
            r
        )
zetaTyped =
    NDLamBCI
        ( NDAppBCI
            (SLLeft SLNil)
            ( NDAppBCI
                (SLLeft SLNil)
                ( NDAppBCI
                    (SLLeft SLNil)
                    (NDVarBCI (SVHere AENil))
                    (ndCLin (AECons AENil))
                )
                (ndBLin (AECons AENil))
            )
            (ndILin (AECons AENil))
        )

-- | Closed linear typing of @zeta@ at its canonical fresh-atom scheme 'basisScheme BasisZeta'.
zetaSchemeTyped :: HasNDBCI [] (basisLeaf BasisZeta) (basisScheme BasisZeta)
zetaSchemeTyped = zetaTyped

-- | Polymorphic affine typing of @K* = \x y. y@ in an empty context.
ndKStarAff :: HasNDBCK g (combPTerm CN_KStar) (FArr k1 (FArr k2 k2))
ndKStarAff = NDLamBCK (NDLamBCK (NDVarBCK AVHere))

-- | Polymorphic affine typing of @B = \x y z. x (y z)@ in any all-empty context.
ndBAff :: AllEmpty g -> HasNDBCK g (combPTerm CN_B) (FArr (FArr b2 b3) (FArr (FArr b1 b2) (FArr b1 b3)))
ndBAff ae =
    NDLamBCK
        ( NDLamBCK
            ( NDLamBCK
                ( NDAppBCK
                    (SLRight (SLRight (SLLeft (emptySplitLin ae))))
                    (NDVarBCK (AVThere (AVThere AVHere)))
                    ( NDAppBCK
                        (SLRight (SLLeft (SLNone (emptySplitLin ae))))
                        (NDVarBCK (AVThere AVHere))
                        (NDVarBCK AVHere)
                    )
                )
            )
        )

-- | Polymorphic affine typing of @C = \x y z. x z y@ in any all-empty context.
ndCAff :: AllEmpty g -> HasNDBCK g (combPTerm CN_C) (FArr (FArr c1 (FArr c2 c3)) (FArr c2 (FArr c1 c3)))
ndCAff ae =
    NDLamBCK
        ( NDLamBCK
            ( NDLamBCK
                ( NDAppBCK
                    (SLLeft (SLRight (SLLeft (emptySplitLin ae))))
                    ( NDAppBCK
                        (SLRight (SLNone (SLLeft (emptySplitLin ae))))
                        (NDVarBCK (AVThere (AVThere AVHere)))
                        (NDVarBCK AVHere)
                    )
                    (NDVarBCK (AVThere AVHere))
                )
            )
        )

-- | Polymorphic affine typing of @kappa = \f. f K* B C@ at its exact principal type.
kappaTyped ::
    HasNDBCK
        []
        (basisLeaf BasisKappa)
        ( FArr
            ( FArr
                (FArr k1 (FArr k2 k2))
                ( FArr
                    (FArr (FArr b2 b3) (FArr (FArr b1 b2) (FArr b1 b3)))
                    (FArr (FArr (FArr c1 (FArr c2 c3)) (FArr c2 (FArr c1 c3))) r)
                )
            )
            r
        )
kappaTyped =
    NDLamBCK
        ( NDAppBCK
            (SLLeft SLNil)
            ( NDAppBCK
                (SLLeft SLNil)
                ( NDAppBCK
                    (SLLeft SLNil)
                    (NDVarBCK AVHere)
                    ndKStarAff
                )
                (ndBAff (AECons AENil))
            )
            (ndCAff (AECons AENil))
        )

-- | Closed affine typing of @kappa@ at its canonical fresh-atom scheme 'basisScheme BasisKappa'.
kappaSchemeTyped :: HasNDBCK [] (basisLeaf BasisKappa) (basisScheme BasisKappa)
kappaSchemeTyped = kappaTyped

{- | Hindley (1989) soundness theorem for @zeta@: every 'BetaTree' whose
iterated Condensed Detachment type inference succeeds is linearly well-typed
('HasNDBCI') in the empty context.
-}
inferZetaTreeSound ::
    foreach (t :: BetaTree) (ty :: Form) ->
    inferBetaTree (basisScheme BasisZeta) t :~: Just ty ->
    HasNDBCI [] (expandBetaTree (basisLeaf BasisZeta) t) ty
inferZetaTreeSound BLeaf _ Refl = zetaSchemeTyped
inferZetaTreeSound (BApp l r) ty eq = case reveal (inferBetaTree (basisScheme BasisZeta) l) of
    Reveal Nothing eqL -> case eqL of Refl -> case eq of {}
    Reveal (Just maj) eqL -> case eqL of
        Refl -> case reveal (inferBetaTree (basisScheme BasisZeta) r) of
            Reveal Nothing eqR -> case eqR of Refl -> case eq of {}
            Reveal (Just minF) eqR -> case eqR of
                Refl ->
                    condensedDetachNDBCI
                        maj
                        minF
                        ty
                        (inferZetaTreeSound l maj eqL)
                        (inferZetaTreeSound r minF eqR)
                        eq

{- | Hindley (1989) soundness theorem for @kappa@: every 'BetaTree' whose
iterated Condensed Detachment type inference succeeds is affinely well-typed
('HasNDBCK') in the empty context.
-}
inferKappaTreeSound ::
    foreach (t :: BetaTree) (ty :: Form) ->
    inferBetaTree (basisScheme BasisKappa) t :~: Just ty ->
    HasNDBCK [] (expandBetaTree (basisLeaf BasisKappa) t) ty
inferKappaTreeSound BLeaf _ Refl = kappaSchemeTyped
inferKappaTreeSound (BApp l r) ty eq = case reveal (inferBetaTree (basisScheme BasisKappa) l) of
    Reveal Nothing eqL -> case eqL of Refl -> case eq of {}
    Reveal (Just maj) eqL -> case eqL of
        Refl -> case reveal (inferBetaTree (basisScheme BasisKappa) r) of
            Reveal Nothing eqR -> case eqR of Refl -> case eq of {}
            Reveal (Just minF) eqR -> case eqR of
                Refl ->
                    condensedDetachNDBCK
                        maj
                        minF
                        ty
                        (inferKappaTreeSound l maj eqL)
                        (inferKappaTreeSound r minF eqR)
                        eq

-- | Direct polymorphic linear typing of @B = zeta zeta@ at its exact principal type.
zetaBTyped ::
    HasNDBCI
        []
        (expandBetaTree (basisLeaf BasisZeta) (basisCombTree BC_Zeta_B))
        (FArr (FArr a0 a1) (FArr (FArr a2 a0) (FArr a2 a1)))
zetaBTyped = NDAppBCI SLNil zetaTyped zetaTyped

-- | Direct polymorphic affine typing of @I = (kappa (kappa kappa)) kappa@ at @a -> a@.
kappaITyped ::
    HasNDBCK
        []
        (expandBetaTree (basisLeaf BasisKappa) (basisCombTree BC_Kappa_I))
        (FArr a0 a0)
kappaITyped =
    NDAppBCK
        SLNil
        (NDAppBCK SLNil kappaTyped (NDAppBCK SLNil kappaTyped kappaTyped))
        kappaTyped

--------------------------------------------------------------------------------
-- Part 5: Untypability contrast for Barker's Iota (iota iota has no simple type)
--------------------------------------------------------------------------------

-- | Witness of the principal shape of any simple type of @S = \x y z. x z (y z)@.
type SShape :: Form -> Type
data SShape ty where
    MkSShape ::
        ty :~: FArr (FArr u1 (FArr u2 u3)) (FArr (FArr u1 u2) (FArr u1 u3)) ->
        SShape ty

invertSType :: HasNDSK g (combPTerm CN_S) ty -> SShape ty
invertSType
    ( NDLamSK
            ( NDLamSK
                    ( NDLamSK
                            ( NDAppSK
                                    (NDAppSK (NDVarSK (LIThere (LIThere LIHere))) (NDVarSK LIHere))
                                    (NDAppSK (NDVarSK (LIThere LIHere)) (NDVarSK LIHere))
                                )
                        )
                )
        ) = MkSShape Refl

-- | Witness of the principal shape of any simple type of @K = \x y. x@.
type KShape :: Form -> Type
data KShape ty where
    MkKShape :: ty :~: FArr v1 (FArr v2 v1) -> KShape ty

invertKType :: HasNDSK g (combPTerm CN_K) ty -> KShape ty
invertKType (NDLamSK (NDLamSK (NDVarSK (LIThere LIHere)))) = MkKShape Refl

-- | Witness of the shape of any simple type of @iota = \f. f S K@.
type IotaShape :: Form -> Type
data IotaShape ty where
    MkIotaShape ::
        forall (ty :: Form) (ts :: Form) (tk :: Form) (r :: Form).
        ty :~: FArr (FArr ts (FArr tk r)) r ->
        SShape ts ->
        KShape tk ->
        IotaShape ty

invertIotaType :: HasNDSK [] (basisLeaf BasisIota) ty -> IotaShape ty
invertIotaType (NDLamSK (NDAppSK (NDAppSK (NDVarSK LIHere) dS) dK)) =
    MkIotaShape Refl (invertSType dS) (invertKType dK)

ltIrreflL :: foreach (n :: Nat) -> LTNat n n -> Void
ltIrreflL (Succ n) (LESucc lt) = ltIrreflL n lt

lePlusLL :: foreach (m :: Nat) (n :: Nat) -> LE m (plus m n)
lePlusLL Zero _ = LEZero
lePlusLL (Succ m) n = LESucc (lePlusLL m n)

lePlusRL :: foreach (m :: Nat) (n :: Nat) -> LE n (plus m n)
lePlusRL Zero n = leRefl n
lePlusRL (Succ m) n = leSuccR (lePlusRL m n)

sizeArrL :: foreach (a :: Form) (b :: Form) -> LTNat (sizeForm a) (sizeForm (FArr a b))
sizeArrL a b = LESucc (lePlusLL (sizeForm a) (sizeForm b))

sizeArrR :: foreach (a :: Form) (b :: Form) -> LTNat (sizeForm b) (sizeForm (FArr a b))
sizeArrR a b = LESucc (lePlusRL (sizeForm a) (sizeForm b))

sizeFormPos :: foreach (a :: Form) -> LTNat Zero (sizeForm a)
sizeFormPos (FAtom _) = LESucc LEZero
sizeFormPos (FArr _ _) = LESucc LEZero

plusMonoR :: foreach (k :: Nat) (a :: Nat) (b :: Nat) -> LE a b -> LE (plus k a) (plus k b)
plusMonoR Zero _ _ le = le
plusMonoR (Succ k) a b le = LESucc (plusMonoR k a b le)

sizeU2LtU1 ::
    foreach (w1 :: Form) (w2 :: Form) (w3 :: Form) ->
    LTNat (sizeForm (FArr w1 w2)) (sizeForm (FArr w1 (FArr w2 w3)))
sizeU2LtU1 w1 w2 w3 =
    case plusSucc (sizeForm w1) (sizeForm w2) of
        Refl ->
            LESucc
                ( plusMonoR
                    (sizeForm w1)
                    (Succ (sizeForm w2))
                    (Succ (plus (sizeForm w2) (sizeForm w3)))
                    (LESucc (lePlusLL (sizeForm w2) (sizeForm w3)))
                )

arrDomEq :: FArr x1 x2 :~: FArr y1 y2 -> x1 :~: y1
arrDomEq Refl = Refl

arrCodEq :: FArr x1 x2 :~: FArr y1 y2 -> x2 :~: y2
arrCodEq Refl = Refl

-- | Extract the three non-cyclic component equalities from the two @iota@ shapes.
iotaExtract ::
    foreach (w1 :: Form) (w2 :: Form) (w3 :: Form) (z2 :: Form) ->
    forall (b :: Form) (a :: Form) (ts :: Form) (tk :: Form) (r :: Form) (ts1 :: Form) (tk1 :: Form) (r1 :: Form) (u1 :: Form) (u2 :: Form) (u3 :: Form) (z1 :: Form).
    FArr b a :~: FArr (FArr ts (FArr tk r)) r ->
    b :~: FArr (FArr ts1 (FArr tk1 r1)) r1 ->
    ts :~: FArr (FArr u1 (FArr u2 u3)) (FArr (FArr u1 u2) (FArr u1 u3)) ->
    ts1 :~: FArr (FArr w1 (FArr w2 w3)) (FArr (FArr w1 w2) (FArr w1 w3)) ->
    tk1 :~: FArr z1 (FArr z2 z1) ->
    Void
iotaExtract w1 w2 w3 z2 eq1 eq2 eqS1 eqS2 eqK2 =
    let eqTs = arrDomEq (trans (sym (arrDomEq eq1)) eq2)
        eqLeft = arrDomEq (trans (sym eqS1) eqTs)
        eqRight = arrCodEq (trans (sym eqS1) eqTs)
        eqU1 = arrDomEq (trans eqLeft eqS2)
        eqU2A = arrDomEq (arrCodEq (trans eqLeft eqS2))
        eqTk1 = trans (arrDomEq eqRight) eqK2
        eqU2B = trans (arrCodEq eqTk1) (cong (FArr z2) (sym (arrDomEq eqTk1)))
     in iotaSizeContra w1 w2 w3 z2 eqU1 eqU2A eqU2B

-- | Match the required shape of @b@ first so @w1, w2, w3, z2@ refine before @Refl@.
iotaIotaUntypable ::
    foreach (b :: Form) ->
    forall (a :: Form).
    HasNDSK [] (basisLeaf BasisIota) (FArr b a) ->
    HasNDSK [] (basisLeaf BasisIota) b ->
    Void
iotaIotaUntypable b d1 d2 = case invertIotaType d1 of
    MkIotaShape eq1 (MkSShape eqS1) (MkKShape _) -> case invertIotaType d2 of
        MkIotaShape eq2 (MkSShape eqS2) (MkKShape eqK2) ->
            iotaMatchB b eq1 eq2 eqS1 eqS2 eqK2

iotaMatchB ::
    foreach (b :: Form) ->
    forall (a :: Form) (ts :: Form) (tk :: Form) (r :: Form) (ts1 :: Form) (tk1 :: Form) (r1 :: Form) (u1 :: Form) (u2 :: Form) (u3 :: Form) (w1 :: Form) (w2 :: Form) (w3 :: Form) (z1 :: Form) (z2 :: Form).
    FArr b a :~: FArr (FArr ts (FArr tk r)) r ->
    b :~: FArr (FArr ts1 (FArr tk1 r1)) r1 ->
    ts :~: FArr (FArr u1 (FArr u2 u3)) (FArr (FArr u1 u2) (FArr u1 u3)) ->
    ts1 :~: FArr (FArr w1 (FArr w2 w3)) (FArr (FArr w1 w2) (FArr w1 w3)) ->
    tk1 :~: FArr z1 (FArr z2 z1) ->
    Void
iotaMatchB (FArr (FArr (FArr (FArr w1 (FArr w2 w3)) _) (FArr (FArr _ (FArr z2 _)) _)) _) eq1 eq2 eqS1 eqS2 eqK2 =
    case eqS2 of
        Refl -> case eqK2 of
            Refl -> case eq2 of
                Refl -> iotaExtract w1 w2 w3 z2 eq1 Refl eqS1 Refl Refl
iotaMatchB _ _ eq2 _ eqS2 eqK2 = case eqS2 of
    Refl -> case eqK2 of
        Refl -> case eq2 of {}

-- | Helper extracting the exact size contradiction without forming a cyclic @Form@ equality.
iotaSizeContra ::
    foreach (w1 :: Form) (w2 :: Form) (w3 :: Form) (z2 :: Form) ->
    forall (u1 :: Form) (u2 :: Form).
    u1 :~: FArr w1 (FArr w2 w3) ->
    u2 :~: FArr w1 w2 ->
    u2 :~: FArr z2 u1 ->
    Void
iotaSizeContra w1 w2 w3 z2 eqU1 eqU2A eqU2B =
    let lt1 :: LTNat (sizeForm (FArr w1 (FArr w2 w3))) (sizeForm (FArr z2 (FArr w1 (FArr w2 w3))))
        lt1 = sizeArrR z2 (FArr w1 (FArr w2 w3))
        lt2 :: LTNat (sizeForm (FArr w1 w2)) (sizeForm (FArr w1 (FArr w2 w3)))
        lt2 = sizeU2LtU1 w1 w2 w3
        ltLoop :: LTNat (sizeForm (FArr w1 w2)) (sizeForm (FArr z2 (FArr w1 (FArr w2 w3))))
        ltLoop = leTrans lt2 (leSuccR (invLESucc lt1))
        eqSz :: sizeForm (FArr w1 w2) :~: sizeForm (FArr z2 (FArr w1 (FArr w2 w3)))
        eqSz = case cong sizeForm eqU1 of
            Refl -> trans (sym (cong sizeForm eqU2A)) (cong sizeForm eqU2B)
     in case eqSz of
            Refl -> ltIrreflL (sizeForm (FArr w1 w2)) ltLoop

--------------------------------------------------------------------------------
-- Part 6: Prefix bit-code round-trip and Hilbert-to-one-point simulation
--------------------------------------------------------------------------------

lenEncodeBetaAcc ::
    foreach (t :: BetaTree) (rest :: List Bit) ->
    lenBits (encodeBetaAcc t rest) :~: plus (sizeTree t) (lenBits rest)
lenEncodeBetaAcc BLeaf _ = Refl
lenEncodeBetaAcc (BApp l r) rest =
    case lenEncodeBetaAcc l (encodeBetaAcc r rest) of
        Refl -> case lenEncodeBetaAcc r rest of
            Refl -> cong Succ (sym (plusAssoc (sizeTree l) (sizeTree r) (lenBits rest)))

decodeBetaAtFuel ::
    foreach (t :: BetaTree) (rest :: List Bit) (fuel :: Nat) ->
    LE (sizeTree t) fuel ->
    decodeBetaAt fuel (encodeBetaAcc t rest) :~: Just (t, rest)
decodeBetaAtFuel BLeaf _ Zero le = case le of {}
decodeBetaAtFuel BLeaf _ (Succ _) _ = Refl
decodeBetaAtFuel (BApp _ _) _ Zero le = case le of {}
decodeBetaAtFuel (BApp l r) rest (Succ k) (LESucc leSum) =
    let leL = leTrans (lePlusLL (sizeTree l) (sizeTree r)) leSum
        leR = leTrans (lePlusRL (sizeTree l) (sizeTree r)) leSum
     in case decodeBetaAtFuel l (encodeBetaAcc r rest) k leL of
            Refl -> case decodeBetaAtFuel r rest k leR of
                Refl -> Refl

-- | Exact prefix-free bit-code round-trip for every one-point 'BetaTree'.
betaBitsRoundTrip :: foreach (t :: BetaTree) -> decodeBetaBits (encodeBetaBits t) :~: Just t
betaBitsRoundTrip t =
    let eqLen :: lenBits (encodeBetaAcc t []) :~: sizeTree t
        eqLen = trans (lenEncodeBetaAcc t []) (plusZero (sizeTree t))
     in case eqLen of
            Refl -> case decodeBetaAtFuel t [] (sizeTree t) (leRefl (sizeTree t)) of
                Refl -> Refl

-- | Compilation simulation for linear @BCI@ proofs into @zeta@ one-point trees.
compileZetaSim ::
    HilbertBCI [] e a ->
    PBetaStepsTo (expandBetaTree (basisLeaf BasisZeta) (compileBCIToZeta e)) (htermToPTerm e)
compileZetaSim (HVarBCI sv) = case sv of {}
compileZetaSim (HBBCI AENil) = zetaBRed
compileZetaSim (HCBCI AENil) = zetaCRed
compileZetaSim (HIBCI AENil) = zetaIRed
compileZetaSim (HAppBCI SLNil hf ha) = pBetaStepsApp (compileZetaSim hf) (compileZetaSim ha)

-- | Compilation simulation for affine @BCK@ proofs into @kappa@ one-point trees.
compileKappaSim ::
    HilbertBCK [] e a ->
    PBetaStepsTo (expandBetaTree (basisLeaf BasisKappa) (compileBCKToKappa e)) (htermToPTerm e)
compileKappaSim (HVarBCK av) = case av of {}
compileKappaSim HBBCK = kappaBRed
compileKappaSim HCBCK = kappaCRed
compileKappaSim HKBCK = kappaKRed
compileKappaSim (HAppBCK SLNil hf ha) = pBetaStepsApp (compileKappaSim hf) (compileKappaSim ha)

-- | Compilation simulation for relevant @BCIW@ proofs into Rosser @rho@ one-point trees.
compileRhoSim ::
    HilbertBCIW [] e a ->
    PBetaStepsTo (expandBetaTree (basisLeaf BasisRho) (compileBCIWToRho e)) (htermToPTerm e)
compileRhoSim (HVarBCIW sv) = case sv of {}
compileRhoSim (HBBCIW AENil) = rhoBRed
compileRhoSim (HCBCIW AENil) = rhoCRed
compileRhoSim (HIBCIW AENil) = rhoIRed
compileRhoSim (HWBCIW AENil) = rhoWRed
compileRhoSim (HAppBCIW SRNil hf ha) = pBetaStepsApp (compileRhoSim hf) (compileRhoSim ha)
