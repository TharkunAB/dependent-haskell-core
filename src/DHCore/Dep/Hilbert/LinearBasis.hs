{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Verified pure-beta single-combinator (one-point) bases across the 4-corner
substructural lattice:

  * Linear @BCI@ (= 1): @beta_BCI = \f. f C B I@ generating @B@ (2), @C@ (4),
    @I@ (7) with exact pure-beta normal forms and linear simple typability.
  * Affine @BCK@ (<= 1): @beta_BCK = \f. f K* B C@ generating @I@ (4), @K@ (5),
    @C@ (5), @B@ (6) with exact pure-beta normal forms and affine simple
    typability.
  * Relevant @BCIW@ (>= 1, Church lambda-I): @beta_BCIW = \f. f W I B C@
    generating @W@ (6), @C@ (6), @B@ (7), @I@ (16) with zero @K@ weakening,
    plus Rosser's (1935) classical lambda-I basis @rho = \f. f J I I@
    generating @I@ (6) and @J@ (7).
  * Untypability contrast for Barker's Iota: 'iotaIotaUntypable' refutes simple
    typability of @iota iota@ in intuitionistic natural deduction ('HasNDSK')
    via a constructive occurs-check contradiction on 'sizeForm'.
  * Hindley (1989) verified Condensed Detachment type inference on arbitrary
    'BetaTree's ('inferBetaTreeBCISound', 'inferBetaTreeBCKSound'), prefix-free
    bit-code round-trip ('betaBitsRoundTrip'), and compilation simulation
    ('compileBCISim', 'compileBCKSim', 'compileBCIWSim').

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

    -- * Exact pure-beta normal-form derivations for all 4 one-point bases
    betaBCIBRed,
    betaBCICRed,
    betaBCIIRed,
    betaBCKIRed,
    betaBCKKRed,
    betaBCKCRed,
    betaBCKBRed,
    betaBCIWWRed,
    betaBCIWCRed,
    betaBCIWBRed,
    betaBCIWIRed,
    rosserIRed,
    rosserJRed,

    -- * Simple typability of beta_BCI and beta_BCK, plus Hindley inference soundness
    substNDBCI,
    shiftNDBCI,
    substNDBCK,
    shiftNDBCK,
    condensedDetachNDBCI,
    condensedDetachNDBCK,
    betaBCITyped,
    betaBCISchemeTyped,
    betaBCKTyped,
    betaBCKSchemeTyped,
    inferBetaTreeBCISound,
    inferBetaTreeBCKSound,
    bciBTyped,
    bckITyped,

    -- * Untypability contrast for Barker's Iota
    iotaIotaUntypable,

    -- * Bit-code round-trip and Hilbert-to-one-point compilation simulation
    betaBitsRoundTrip,
    compileBCISim,
    compileBCKSim,
    compileBCIWSim,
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
    basisCombTree (..),
    basisLeaf (..),
    basisScheme (..),
    combPTerm (..),
    compileBCIToBeta (..),
    compileBCIWToBeta (..),
    compileBCKToBeta (..),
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
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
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
All thirteen combinator identities in this module reduce to the exact syntactic
pure-beta normal forms of @B@, @C@, @I@, @K@, @W@, and @J@ without any
eta-conversion axiom:

  * @beta_BCI = \f. f C B I@ (Fokker 1992, FAC 4(6):776-780):
      - @B = beta beta@ (2 leaves, 13 normal-order steps)
      - @C = beta (beta (beta beta))@ (4 leaves, 29 steps)
      - @I = beta ((beta ((beta beta) (beta beta))) beta)@ (7 leaves, 55 steps)
  * @beta_BCK = \f. f K* B C@ (@K* = \x y. y@):
      - @I = (beta (beta beta)) beta@ (4 leaves, 21 steps)
      - @K = ((beta beta) (beta beta)) beta@ (5 leaves, 36 steps)
      - @C = beta ((beta (beta beta)) beta)@ (5 leaves, 25 steps)
      - @B = ((beta beta) ((beta beta) beta)) beta@ (6 leaves, 38 steps)
  * @beta_BCIW = \f. f W I B C@ (relevant / Church lambda-I, zero @K@):
      - @W = beta (beta ((beta (beta beta)) beta))@ (6 leaves, 69 steps)
      - @C = beta ((beta ((beta beta) beta)) beta)@ (6 leaves, 73 steps)
      - @B = beta (((beta (beta beta)) (beta beta)) beta)@ (7 leaves, 76 steps)
      - @I = beta ((beta beta) (W B))@ (16 leaves expanded, 49 steps after @W, B@)
  * Rosser's (1935) lambda-I basis @rho = \f. f J I I@:
      - @I = rho (rho ((rho rho) (rho rho)))@ (6 leaves, 78 steps)
      - @J = rho (rho ((rho (rho (rho rho))) rho))@ (7 leaves, 59 steps)

By Hindley (1989, TCS 64:97-105) and Hindley & Meredith (1990, JSL 55(1):90-105),
every linear or affine combinator term has a simple type computable by iterating
Condensed Detachment ('inferBetaTreeBCISound', 'inferBetaTreeBCKSound'). By
contrast, Barker's Iota @iota = \f. f S K@ (Barker 2001) cannot even type
@I = iota iota@ in simple types ('iotaIotaUntypable'), because unifying the two
occurrences of @S@ and @K@ forces @sizeForm u2 < sizeForm u1 < sizeForm u2@.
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

red_bci_B :: PBetaStepsTo (PApp (basisLeaf BasisBCI) (basisLeaf BasisBCI)) (combPTerm CN_B)
red_bci_B = pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL (RAppL RHere)) : (RAppL RHere) : []) (PApp (basisLeaf BasisBCI) (basisLeaf BasisBCI)) (interPTerm IC_bci_B_m0) Refl) (reduceByPath (RHere : (RLam RHere) : (RLam (RLam (RLam (RAppL RHere)))) : []) (interPTerm IC_bci_B_m0) (combPTerm CN_B) Refl)

red_bci_bB :: PBetaStepsTo (PApp (basisLeaf BasisBCI) (combPTerm CN_B)) (interPTerm IC_bci_bB)
red_bci_bB = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : RHere : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : (RLam (RLam RHere)) : []) (PApp (basisLeaf BasisBCI) (combPTerm CN_B)) (interPTerm IC_bci_bB) Refl

red_bci_C :: PBetaStepsTo (PApp (basisLeaf BasisBCI) (interPTerm IC_bci_bB)) (combPTerm CN_C)
red_bci_C = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL RHere) : RHere : (RLam RHere) : (RLam (RLam (RLam (RAppL (RAppL RHere))))) : []) (PApp (basisLeaf BasisBCI) (interPTerm IC_bci_bB)) (combPTerm CN_C) Refl

red_bci_BB :: PBetaStepsTo (PApp (combPTerm CN_B) (combPTerm CN_B)) (interPTerm IC_bci_BB)
red_bci_BB = reduceByPath (RHere : (RLam (RLam RHere)) : []) (PApp (combPTerm CN_B) (combPTerm CN_B)) (interPTerm IC_bci_BB) Refl

red_bci_bBB :: PBetaStepsTo (PApp (basisLeaf BasisBCI) (interPTerm IC_bci_BB)) (interPTerm IC_bci_bBB)
red_bci_bBB = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : (RLam (RAppL RHere)) : (RLam RHere) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : (RLam (RLam (RLam (RAppR (RAppL RHere))))) : []) (PApp (basisLeaf BasisBCI) (interPTerm IC_bci_BB)) (interPTerm IC_bci_bBB) Refl

red_bci_bBBb :: PBetaStepsTo (PApp (interPTerm IC_bci_bBB) (basisLeaf BasisBCI)) (interPTerm IC_bci_bBBb)
red_bci_bBBb = reduceByPath (RHere : (RLam (RLam (RAppR RHere))) : []) (PApp (interPTerm IC_bci_bBB) (basisLeaf BasisBCI)) (interPTerm IC_bci_bBBb) Refl

red_bci_I :: PBetaStepsTo (PApp (basisLeaf BasisBCI) (interPTerm IC_bci_bBBb)) (combPTerm CN_I)
red_bci_I = pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL RHere) : RHere : (RLam (RAppL (RAppL (RAppL (RAppL RHere))))) : (RLam (RAppL (RAppL (RAppL RHere)))) : (RLam (RAppL (RAppL RHere))) : (RLam (RAppL (RAppL RHere))) : (RLam (RAppL RHere)) : []) (PApp (basisLeaf BasisBCI) (interPTerm IC_bci_bBBb)) (interPTerm IC_bci_I_m0) Refl) (reduceByPath ((RLam RHere) : (RLam (RAppL (RAppL RHere))) : (RLam (RAppL RHere)) : (RLam RHere) : (RLam RHere) : (RLam RHere) : []) (interPTerm IC_bci_I_m0) (combPTerm CN_I) Refl)

red_bck_2 :: PBetaStepsTo (PApp (basisLeaf BasisBCK) (basisLeaf BasisBCK)) (interPTerm IC_bck_2)
red_bck_2 = pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : RHere : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : []) (PApp (basisLeaf BasisBCK) (basisLeaf BasisBCK)) (interPTerm IC_bck_2_m0) Refl) (reduceByPath ((RLam (RLam RHere)) : (RLam (RLam RHere)) : []) (interPTerm IC_bck_2_m0) (interPTerm IC_bck_2) Refl)

red_bck_b2 :: PBetaStepsTo (PApp (basisLeaf BasisBCK) (interPTerm IC_bck_2)) (interPTerm IC_bck_b2)
red_bck_b2 = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : (RLam (RAppL (RAppL RHere))) : (RLam (RAppL RHere)) : (RLam RHere) : (RLam RHere) : []) (PApp (basisLeaf BasisBCK) (interPTerm IC_bck_2)) (interPTerm IC_bck_b2) Refl

red_bck_I :: PBetaStepsTo (PApp (interPTerm IC_bck_b2) (basisLeaf BasisBCK)) (combPTerm CN_I)
red_bck_I = reduceByPath (RHere : []) (PApp (interPTerm IC_bck_b2) (basisLeaf BasisBCK)) (combPTerm CN_I) Refl

red_bck_22 :: PBetaStepsTo (PApp (interPTerm IC_bck_2) (interPTerm IC_bck_2)) (interPTerm IC_bck_22)
red_bck_22 = reduceByPath (RHere : []) (PApp (interPTerm IC_bck_2) (interPTerm IC_bck_2)) (interPTerm IC_bck_22) Refl

red_bck_K :: PBetaStepsTo (PApp (interPTerm IC_bck_22) (basisLeaf BasisBCK)) (combPTerm CN_K)
red_bck_K = pBetaStepsTrans (reduceByPath (RHere : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL (RAppL (RAppL (RAppL RHere)))))) : (RLam (RLam (RAppL (RAppL (RAppL RHere))))) : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : (RLam (RLam (RAppL (RAppL (RAppL RHere))))) : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : (RLam (RLam (RAppL RHere))) : []) (PApp (interPTerm IC_bck_22) (basisLeaf BasisBCK)) (interPTerm IC_bck_K_m0) Refl) (reduceByPath ((RLam (RLam RHere)) : []) (interPTerm IC_bck_K_m0) (combPTerm CN_K) Refl)

red_bck_C :: PBetaStepsTo (PApp (basisLeaf BasisBCK) (combPTerm CN_I)) (combPTerm CN_C)
red_bck_C = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : []) (PApp (basisLeaf BasisBCK) (combPTerm CN_I)) (combPTerm CN_C) Refl

red_bck_2b :: PBetaStepsTo (PApp (interPTerm IC_bck_2) (basisLeaf BasisBCK)) (interPTerm IC_bck_2b)
red_bck_2b = reduceByPath (RHere : []) (PApp (interPTerm IC_bck_2) (basisLeaf BasisBCK)) (interPTerm IC_bck_2b) Refl

red_bck_2_2b :: PBetaStepsTo (PApp (interPTerm IC_bck_2) (interPTerm IC_bck_2b)) (interPTerm IC_bck_2_2b)
red_bck_2_2b = reduceByPath (RHere : []) (PApp (interPTerm IC_bck_2) (interPTerm IC_bck_2b)) (interPTerm IC_bck_2_2b) Refl

red_bck_B :: PBetaStepsTo (PApp (interPTerm IC_bck_2_2b) (basisLeaf BasisBCK)) (combPTerm CN_B)
red_bck_B = pBetaStepsTrans (reduceByPath (RHere : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL (RAppL (RAppL (RAppL RHere)))))) : (RLam (RLam (RAppL (RAppL (RAppL RHere))))) : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL (RAppL (RAppL (RAppL RHere)))))) : (RLam (RLam (RAppL (RAppL (RAppL RHere))))) : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : []) (PApp (interPTerm IC_bck_2_2b) (basisLeaf BasisBCK)) (interPTerm IC_bck_B_m0) Refl) (reduceByPath ((RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : []) (interPTerm IC_bck_B_m0) (combPTerm CN_B) Refl)

red_w_2 :: PBetaStepsTo (PApp (basisLeaf BasisBCIW) (basisLeaf BasisBCIW)) (interPTerm IC_w_2)
red_w_2 = pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL (RAppL (RAppL (RAppL (RAppL RHere)))))) : (RAppL (RAppL (RAppL (RAppL (RAppL RHere))))) : (RAppL (RAppL (RAppL (RAppL (RAppL (RAppL RHere)))))) : (RAppL (RAppL (RAppL (RAppL (RAppL RHere))))) : (RAppL (RAppL (RAppL (RAppL (RAppL (RAppL RHere)))))) : (RAppL (RAppL (RAppL (RAppL (RAppL RHere))))) : (RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL RHere))) : []) (PApp (basisLeaf BasisBCIW) (basisLeaf BasisBCIW)) (interPTerm IC_w_2_m0) Refl) (reduceByPath ((RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL RHere) : RHere : (RLam (RAppL (RAppL RHere))) : (RLam (RAppL RHere)) : (RLam RHere) : (RLam (RLam (RAppR RHere))) : []) (interPTerm IC_w_2_m0) (interPTerm IC_w_2) Refl)

red_w_b2 :: PBetaStepsTo (PApp (basisLeaf BasisBCIW) (interPTerm IC_w_2)) (interPTerm IC_w_b2)
red_w_b2 = pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : []) (PApp (basisLeaf BasisBCIW) (interPTerm IC_w_2)) (interPTerm IC_w_b2_m0) Refl) (reduceByPath ((RLam RHere) : (RLam (RLam (RLam (RAppL RHere)))) : (RLam (RLam (RLam RHere))) : []) (interPTerm IC_w_b2_m0) (interPTerm IC_w_b2) Refl)

red_w_b2b :: PBetaStepsTo (PApp (interPTerm IC_w_b2) (basisLeaf BasisBCIW)) (interPTerm IC_w_b2b)
red_w_b2b = reduceByPath (RHere : (RLam (RLam (RLam (RAppL RHere)))) : []) (PApp (interPTerm IC_w_b2) (basisLeaf BasisBCIW)) (interPTerm IC_w_b2b) Refl

red_w_b_b2b :: PBetaStepsTo (PApp (basisLeaf BasisBCIW) (interPTerm IC_w_b2b)) (interPTerm IC_w_b_b2b)
red_w_b_b2b = pBetaStepsTrans (pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL (RAppL (RAppL (RAppL (RAppL RHere))))) : (RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL (RAppL (RAppL (RAppL RHere)))) : []) (PApp (basisLeaf BasisBCIW) (interPTerm IC_w_b2b)) (interPTerm IC_w_b_b2b_m0) Refl) (reduceByPath ((RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL RHere) : RHere : (RLam (RAppL (RAppL RHere))) : (RLam (RAppL RHere)) : (RLam RHere) : (RLam (RAppL (RAppL RHere))) : (RLam (RAppL RHere)) : []) (interPTerm IC_w_b_b2b_m0) (interPTerm IC_w_b_b2b_m1) Refl)) (reduceByPath ((RLam (RAppL (RAppL RHere))) : (RLam (RAppL RHere)) : (RLam RHere) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : []) (interPTerm IC_w_b_b2b_m1) (interPTerm IC_w_b_b2b) Refl)

red_w_W :: PBetaStepsTo (PApp (basisLeaf BasisBCIW) (interPTerm IC_w_b_b2b)) (combPTerm CN_W)
red_w_W = pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : (RLam RHere) : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : []) (PApp (basisLeaf BasisBCIW) (interPTerm IC_w_b_b2b)) (interPTerm IC_w_W_m0) Refl) (reduceByPath ((RLam (RLam RHere)) : []) (interPTerm IC_w_W_m0) (combPTerm CN_W) Refl)

red_w_2b :: PBetaStepsTo (PApp (interPTerm IC_w_2) (basisLeaf BasisBCIW)) (interPTerm IC_w_2b)
red_w_2b = reduceByPath (RHere : (RLam RHere) : (RLam (RAppL (RAppL (RAppL RHere)))) : (RLam (RAppL (RAppL RHere))) : []) (PApp (interPTerm IC_w_2) (basisLeaf BasisBCIW)) (interPTerm IC_w_2b) Refl

red_w_b_2b :: PBetaStepsTo (PApp (basisLeaf BasisBCIW) (interPTerm IC_w_2b)) (interPTerm IC_w_b_2b)
red_w_b_2b = pBetaStepsTrans (pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL (RAppL (RAppL (RAppL (RAppL RHere)))))) : (RAppL (RAppL (RAppL (RAppL (RAppL RHere))))) : (RAppL (RAppL (RAppL (RAppL (RAppL (RAppL RHere)))))) : (RAppL (RAppL (RAppL (RAppL (RAppL RHere))))) : (RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL (RAppL (RAppL RHere))))) : (RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL (RAppL (RAppL RHere))))) : []) (PApp (basisLeaf BasisBCIW) (interPTerm IC_w_2b)) (interPTerm IC_w_b_2b_m0) Refl) (reduceByPath ((RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : RHere : (RLam (RLam (RAppL (RAppL (RAppL RHere))))) : []) (interPTerm IC_w_b_2b_m0) (interPTerm IC_w_b_2b_m1) Refl)) (reduceByPath ((RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : (RLam (RLam RHere)) : []) (interPTerm IC_w_b_2b_m1) (interPTerm IC_w_b_2b) Refl)

red_w_b_2b_b :: PBetaStepsTo (PApp (interPTerm IC_w_b_2b) (basisLeaf BasisBCIW)) (interPTerm IC_w_b_2b_b)
red_w_b_2b_b = reduceByPath (RHere : []) (PApp (interPTerm IC_w_b_2b) (basisLeaf BasisBCIW)) (interPTerm IC_w_b_2b_b) Refl

red_w_C :: PBetaStepsTo (PApp (basisLeaf BasisBCIW) (interPTerm IC_w_b_2b_b)) (combPTerm CN_C)
red_w_C = pBetaStepsTrans (pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL (RAppL (RAppL (RAppL (RAppL RHere)))))) : (RAppL (RAppL (RAppL (RAppL (RAppL RHere))))) : (RAppL (RAppL (RAppL (RAppL RHere)))) : []) (PApp (basisLeaf BasisBCIW) (interPTerm IC_w_b_2b_b)) (interPTerm IC_w_C_m0) Refl) (reduceByPath ((RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL (RAppL (RAppL (RAppL RHere))))) : (RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : (RAppL (RAppL RHere)) : []) (interPTerm IC_w_C_m0) (interPTerm IC_w_C_m1) Refl)) (reduceByPath ((RAppL RHere) : RHere : (RAppL RHere) : RHere : (RLam RHere) : (RLam RHere) : []) (interPTerm IC_w_C_m1) (combPTerm CN_C) Refl)

red_w_b2_2 :: PBetaStepsTo (PApp (interPTerm IC_w_b2) (interPTerm IC_w_2)) (interPTerm IC_w_b2_2)
red_w_b2_2 = reduceByPath (RHere : (RLam (RLam (RLam (RAppL RHere)))) : (RLam (RLam (RLam RHere))) : []) (PApp (interPTerm IC_w_b2) (interPTerm IC_w_2)) (interPTerm IC_w_b2_2) Refl

red_w_b2_2_b :: PBetaStepsTo (PApp (interPTerm IC_w_b2_2) (basisLeaf BasisBCIW)) (interPTerm IC_w_b2_2_b)
red_w_b2_2_b = reduceByPath (RHere : (RLam (RLam (RAppR (RLam (RLam (RAppL (RAppL RHere))))))) : []) (PApp (interPTerm IC_w_b2_2) (basisLeaf BasisBCIW)) (interPTerm IC_w_b2_2_b) Refl

red_w_B :: PBetaStepsTo (PApp (basisLeaf BasisBCIW) (interPTerm IC_w_b2_2_b)) (combPTerm CN_B)
red_w_B = pBetaStepsTrans (pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : (RAppL (RAppL (RAppL (RAppL (RAppL RHere))))) : (RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL (RAppL (RAppL RHere))))) : (RAppL (RAppL (RAppL (RAppL RHere)))) : []) (PApp (basisLeaf BasisBCIW) (interPTerm IC_w_b2_2_b)) (interPTerm IC_w_B_m0) Refl) (reduceByPath ((RAppL (RAppL (RAppL (RAppL (RAppL RHere))))) : (RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : RHere : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : []) (interPTerm IC_w_B_m0) (interPTerm IC_w_B_m1) Refl)) (reduceByPath ((RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : []) (interPTerm IC_w_B_m1) (combPTerm CN_B) Refl)

red_w_WB :: PBetaStepsTo (PApp (combPTerm CN_W) (combPTerm CN_B)) (interPTerm IC_w_WB)
red_w_WB = reduceByPath (RHere : (RLam (RAppL RHere)) : (RLam RHere) : []) (PApp (combPTerm CN_W) (combPTerm CN_B)) (interPTerm IC_w_WB) Refl

red_w_2_WB :: PBetaStepsTo (PApp (interPTerm IC_w_2) (interPTerm IC_w_WB)) (interPTerm IC_w_2_WB)
red_w_2_WB = reduceByPath (RHere : (RLam RHere) : (RLam (RLam RHere)) : (RLam (RLam (RLam (RAppR RHere)))) : []) (PApp (interPTerm IC_w_2) (interPTerm IC_w_WB)) (interPTerm IC_w_2_WB) Refl

red_w_I :: PBetaStepsTo (PApp (basisLeaf BasisBCIW) (interPTerm IC_w_2_WB)) (combPTerm CN_I)
red_w_I = pBetaStepsTrans (pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : RHere : []) (PApp (basisLeaf BasisBCIW) (interPTerm IC_w_2_WB)) (interPTerm IC_w_I_m0) Refl) (reduceByPath ((RAppL RHere) : RHere : (RAppL (RAppL RHere)) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL (RAppL RHere)) : (RAppL RHere) : []) (interPTerm IC_w_I_m0) (interPTerm IC_w_I_m1) Refl)) (reduceByPath (RHere : []) (interPTerm IC_w_I_m1) (combPTerm CN_I) Refl)

red_r_2 :: PBetaStepsTo (PApp (basisLeaf BasisRosser) (basisLeaf BasisRosser)) (interPTerm IC_r_2)
red_r_2 = pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : (RLam (RAppL RHere)) : []) (PApp (basisLeaf BasisRosser) (basisLeaf BasisRosser)) (interPTerm IC_r_2_m0) Refl) (reduceByPath ((RLam (RAppL (RAppL RHere))) : (RLam (RAppL RHere)) : (RLam RHere) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : (RLam (RLam (RAppL RHere))) : (RLam (RLam (RAppR (RAppL RHere)))) : []) (interPTerm IC_r_2_m0) (interPTerm IC_r_2) Refl)

red_r_22 :: PBetaStepsTo (PApp (interPTerm IC_r_2) (interPTerm IC_r_2)) (interPTerm IC_r_22)
red_r_22 = reduceByPath (RHere : (RLam (RAppR RHere)) : (RLam (RAppR (RLam (RAppR RHere)))) : []) (PApp (interPTerm IC_r_2) (interPTerm IC_r_2)) (interPTerm IC_r_22) Refl

red_r_b22 :: PBetaStepsTo (PApp (basisLeaf BasisRosser) (interPTerm IC_r_22)) (interPTerm IC_r_b22)
red_r_b22 = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : (RLam (RAppL RHere)) : (RLam (RAppL RHere)) : (RLam RHere) : (RLam (RAppL RHere)) : []) (PApp (basisLeaf BasisRosser) (interPTerm IC_r_22)) (interPTerm IC_r_b22) Refl

red_r_I :: PBetaStepsTo (PApp (basisLeaf BasisRosser) (interPTerm IC_r_b22)) (combPTerm CN_I)
red_r_I = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : (RAppL RHere) : RHere : (RAppL RHere) : RHere : []) (PApp (basisLeaf BasisRosser) (interPTerm IC_r_b22)) (combPTerm CN_I) Refl

red_r_b2 :: PBetaStepsTo (PApp (basisLeaf BasisRosser) (interPTerm IC_r_2)) (interPTerm IC_r_b2)
red_r_b2 = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL RHere) : (RAppL RHere) : RHere : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : (RLam (RLam (RAppL RHere))) : []) (PApp (basisLeaf BasisRosser) (interPTerm IC_r_2)) (interPTerm IC_r_b2) Refl

red_r_bb2 :: PBetaStepsTo (PApp (basisLeaf BasisRosser) (interPTerm IC_r_b2)) (interPTerm IC_r_bb2)
red_r_bb2 = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL RHere) : RHere : (RLam (RLam (RLam (RAppL RHere)))) : (RLam (RLam (RLam (RAppR (RAppL RHere))))) : []) (PApp (basisLeaf BasisRosser) (interPTerm IC_r_b2)) (interPTerm IC_r_bb2) Refl

red_r_bb2b :: PBetaStepsTo (PApp (interPTerm IC_r_bb2) (basisLeaf BasisRosser)) (interPTerm IC_r_bb2b)
red_r_bb2b = reduceByPath (RHere : (RLam (RLam RHere)) : []) (PApp (interPTerm IC_r_bb2) (basisLeaf BasisRosser)) (interPTerm IC_r_bb2b) Refl

red_r_b_bb2b :: PBetaStepsTo (PApp (basisLeaf BasisRosser) (interPTerm IC_r_bb2b)) (interPTerm IC_r_b_bb2b)
red_r_b_bb2b = pBetaStepsTrans (reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : (RAppL (RAppL (RAppL (RAppL RHere)))) : (RAppL (RAppL (RAppL RHere))) : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : (RAppL RHere) : RHere : []) (PApp (basisLeaf BasisRosser) (interPTerm IC_r_bb2b)) (interPTerm IC_r_b_bb2b_m0) Refl) (reduceByPath ((RLam (RLam (RAppL RHere))) : (RLam (RLam (RAppL (RAppL RHere)))) : (RLam (RLam (RAppL RHere))) : (RLam (RLam RHere)) : (RLam (RLam (RLam (RAppL RHere)))) : (RLam (RLam (RLam RHere))) : (RLam (RLam (RLam (RAppL RHere)))) : (RLam (RLam (RLam (RAppR (RAppL RHere))))) : []) (interPTerm IC_r_b_bb2b_m0) (interPTerm IC_r_b_bb2b) Refl)

red_r_J :: PBetaStepsTo (PApp (basisLeaf BasisRosser) (interPTerm IC_r_b_bb2b)) (combPTerm CN_J)
red_r_J = reduceByPath (RHere : (RAppL (RAppL RHere)) : (RAppL RHere) : RHere : RHere : RHere : []) (PApp (basisLeaf BasisRosser) (interPTerm IC_r_b_bb2b)) (combPTerm CN_J) Refl

-- | @beta_BCI beta_BCI ->* B@ (2 leaves).
betaBCIBRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisBCI) (basisCombTree BC_BCI_B)) (combPTerm CN_B)
betaBCIBRed = red_bci_B

-- | @beta_BCI (beta_BCI (beta_BCI beta_BCI)) ->* C@ (4 leaves).
betaBCICRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisBCI) (basisCombTree BC_BCI_C)) (combPTerm CN_C)
betaBCICRed =
    pBetaStepsTrans
        (pBetaStepsAppR (pBetaStepsTrans (pBetaStepsAppR red_bci_B) red_bci_bB))
        red_bci_C

-- | @beta_BCI ((beta_BCI ((beta_BCI beta_BCI) (beta_BCI beta_BCI))) beta_BCI) ->* I@ (7 leaves).
betaBCIIRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisBCI) (basisCombTree BC_BCI_I)) (combPTerm CN_I)
betaBCIIRed =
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

-- | @(beta_BCK (beta_BCK beta_BCK)) beta_BCK ->* I@ (4 leaves).
betaBCKIRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisBCK) (basisCombTree BC_BCK_I)) (combPTerm CN_I)
betaBCKIRed =
    pBetaStepsTrans
        (pBetaStepsAppL (pBetaStepsTrans (pBetaStepsAppR red_bck_2) red_bck_b2))
        red_bck_I

-- | @((beta_BCK beta_BCK) (beta_BCK beta_BCK)) beta_BCK ->* K@ (5 leaves).
betaBCKKRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisBCK) (basisCombTree BC_BCK_K)) (combPTerm CN_K)
betaBCKKRed =
    pBetaStepsTrans
        (pBetaStepsAppL (pBetaStepsTrans (pBetaStepsApp red_bck_2 red_bck_2) red_bck_22))
        red_bck_K

-- | @beta_BCK ((beta_BCK (beta_BCK beta_BCK)) beta_BCK) ->* C@ (5 leaves).
betaBCKCRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisBCK) (basisCombTree BC_BCK_C)) (combPTerm CN_C)
betaBCKCRed = pBetaStepsTrans (pBetaStepsAppR betaBCKIRed) red_bck_C

-- | @((beta_BCK beta_BCK) ((beta_BCK beta_BCK) beta_BCK)) beta_BCK ->* B@ (6 leaves).
betaBCKBRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisBCK) (basisCombTree BC_BCK_B)) (combPTerm CN_B)
betaBCKBRed =
    pBetaStepsTrans
        ( pBetaStepsAppL
            ( pBetaStepsTrans
                (pBetaStepsApp red_bck_2 (pBetaStepsTrans (pBetaStepsAppL red_bck_2) red_bck_2b))
                red_bck_2_2b
            )
        )
        red_bck_B

-- | @beta_BCIW (beta_BCIW ((beta_BCIW (beta_BCIW beta_BCIW)) beta_BCIW)) ->* W@ (6 leaves).
betaBCIWWRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisBCIW) (basisCombTree BC_BCIW_W)) (combPTerm CN_W)
betaBCIWWRed =
    pBetaStepsTrans
        ( pBetaStepsAppR
            ( pBetaStepsTrans
                ( pBetaStepsAppR
                    ( pBetaStepsTrans
                        (pBetaStepsAppL (pBetaStepsTrans (pBetaStepsAppR red_w_2) red_w_b2))
                        red_w_b2b
                    )
                )
                red_w_b_b2b
            )
        )
        red_w_W

-- | @beta_BCIW ((beta_BCIW ((beta_BCIW beta_BCIW) beta_BCIW)) beta_BCIW) ->* C@ (6 leaves).
betaBCIWCRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisBCIW) (basisCombTree BC_BCIW_C)) (combPTerm CN_C)
betaBCIWCRed =
    pBetaStepsTrans
        ( pBetaStepsAppR
            ( pBetaStepsTrans
                ( pBetaStepsAppL
                    ( pBetaStepsTrans
                        (pBetaStepsAppR (pBetaStepsTrans (pBetaStepsAppL red_w_2) red_w_2b))
                        red_w_b_2b
                    )
                )
                red_w_b_2b_b
            )
        )
        red_w_C

-- | @beta_BCIW (((beta_BCIW (beta_BCIW beta_BCIW)) (beta_BCIW beta_BCIW)) beta_BCIW) ->* B@ (7 leaves).
betaBCIWBRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisBCIW) (basisCombTree BC_BCIW_B)) (combPTerm CN_B)
betaBCIWBRed =
    pBetaStepsTrans
        ( pBetaStepsAppR
            ( pBetaStepsTrans
                ( pBetaStepsAppL
                    ( pBetaStepsTrans
                        (pBetaStepsApp (pBetaStepsTrans (pBetaStepsAppR red_w_2) red_w_b2) red_w_2)
                        red_w_b2_2
                    )
                )
                red_w_b2_2_b
            )
        )
        red_w_B

-- | @beta_BCIW ((beta_BCIW beta_BCIW) (W B)) ->* I@ (16 leaves expanded).
betaBCIWIRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisBCIW) (basisCombTree BC_BCIW_I)) (combPTerm CN_I)
betaBCIWIRed =
    pBetaStepsTrans
        ( pBetaStepsAppR
            ( pBetaStepsTrans
                (pBetaStepsApp red_w_2 (pBetaStepsTrans (pBetaStepsApp betaBCIWWRed betaBCIWBRed) red_w_WB))
                red_w_2_WB
            )
        )
        red_w_I

-- | Rosser's @rho (rho ((rho rho) (rho rho))) ->* I@ (6 leaves).
rosserIRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisRosser) (basisCombTree BC_Rosser_I)) (combPTerm CN_I)
rosserIRed =
    pBetaStepsTrans
        ( pBetaStepsAppR
            ( pBetaStepsTrans
                (pBetaStepsAppR (pBetaStepsTrans (pBetaStepsApp red_r_2 red_r_2) red_r_22))
                red_r_b22
            )
        )
        red_r_I

-- | Rosser's @rho (rho ((rho (rho (rho rho))) rho)) ->* J@ (7 leaves).
rosserJRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisRosser) (basisCombTree BC_Rosser_J)) (combPTerm CN_J)
rosserJRed =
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

--------------------------------------------------------------------------------
-- Part 4: Simple typability of beta_BCI & beta_BCK + Hindley inference soundness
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

-- | Polymorphic linear typing of @beta_BCI = \f. f C B I@ at its exact principal type.
betaBCITyped ::
    HasNDBCI
        []
        (basisLeaf BasisBCI)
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
betaBCITyped =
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

-- | Closed linear typing of @beta_BCI@ at its canonical fresh-atom scheme 'basisScheme BasisBCI'.
betaBCISchemeTyped :: HasNDBCI [] (basisLeaf BasisBCI) (basisScheme BasisBCI)
betaBCISchemeTyped = betaBCITyped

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

-- | Polymorphic affine typing of @beta_BCK = \f. f K* B C@ at its exact principal type.
betaBCKTyped ::
    HasNDBCK
        []
        (basisLeaf BasisBCK)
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
betaBCKTyped =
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

-- | Closed affine typing of @beta_BCK@ at its canonical fresh-atom scheme 'basisScheme BasisBCK'.
betaBCKSchemeTyped :: HasNDBCK [] (basisLeaf BasisBCK) (basisScheme BasisBCK)
betaBCKSchemeTyped = betaBCKTyped

{- | Hindley (1989) soundness theorem for @beta_BCI@: every 'BetaTree' whose
iterated Condensed Detachment type inference succeeds is linearly well-typed
('HasNDBCI') in the empty context.
-}
inferBetaTreeBCISound ::
    foreach (t :: BetaTree) (ty :: Form) ->
    inferBetaTree (basisScheme BasisBCI) t :~: Just ty ->
    HasNDBCI [] (expandBetaTree (basisLeaf BasisBCI) t) ty
inferBetaTreeBCISound BLeaf _ Refl = betaBCISchemeTyped
inferBetaTreeBCISound (BApp l r) ty eq = case reveal (inferBetaTree (basisScheme BasisBCI) l) of
    Reveal Nothing eqL -> case eqL of Refl -> case eq of {}
    Reveal (Just maj) eqL -> case eqL of
        Refl -> case reveal (inferBetaTree (basisScheme BasisBCI) r) of
            Reveal Nothing eqR -> case eqR of Refl -> case eq of {}
            Reveal (Just minF) eqR -> case eqR of
                Refl ->
                    condensedDetachNDBCI
                        maj
                        minF
                        ty
                        (inferBetaTreeBCISound l maj eqL)
                        (inferBetaTreeBCISound r minF eqR)
                        eq

{- | Hindley (1989) soundness theorem for @beta_BCK@: every 'BetaTree' whose
iterated Condensed Detachment type inference succeeds is affinely well-typed
('HasNDBCK') in the empty context.
-}
inferBetaTreeBCKSound ::
    foreach (t :: BetaTree) (ty :: Form) ->
    inferBetaTree (basisScheme BasisBCK) t :~: Just ty ->
    HasNDBCK [] (expandBetaTree (basisLeaf BasisBCK) t) ty
inferBetaTreeBCKSound BLeaf _ Refl = betaBCKSchemeTyped
inferBetaTreeBCKSound (BApp l r) ty eq = case reveal (inferBetaTree (basisScheme BasisBCK) l) of
    Reveal Nothing eqL -> case eqL of Refl -> case eq of {}
    Reveal (Just maj) eqL -> case eqL of
        Refl -> case reveal (inferBetaTree (basisScheme BasisBCK) r) of
            Reveal Nothing eqR -> case eqR of Refl -> case eq of {}
            Reveal (Just minF) eqR -> case eqR of
                Refl ->
                    condensedDetachNDBCK
                        maj
                        minF
                        ty
                        (inferBetaTreeBCKSound l maj eqL)
                        (inferBetaTreeBCKSound r minF eqR)
                        eq

-- | Direct polymorphic linear typing of @B = beta_BCI beta_BCI@ at its exact principal type.
bciBTyped ::
    HasNDBCI
        []
        (expandBetaTree (basisLeaf BasisBCI) (basisCombTree BC_BCI_B))
        (FArr (FArr a0 a1) (FArr (FArr a2 a0) (FArr a2 a1)))
bciBTyped = NDAppBCI SLNil betaBCITyped betaBCITyped

-- | Direct polymorphic affine typing of @I = (beta_BCK (beta_BCK beta_BCK)) beta_BCK@ at @a -> a@.
bckITyped ::
    HasNDBCK
        []
        (expandBetaTree (basisLeaf BasisBCK) (basisCombTree BC_BCK_I))
        (FArr a0 a0)
bckITyped =
    NDAppBCK
        SLNil
        (NDAppBCK SLNil betaBCKTyped (NDAppBCK SLNil betaBCKTyped betaBCKTyped))
        betaBCKTyped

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

-- | Compilation simulation for linear @BCI@ proofs into @beta_BCI@ one-point trees.
compileBCISim ::
    HilbertBCI [] e a ->
    PBetaStepsTo (expandBetaTree (basisLeaf BasisBCI) (compileBCIToBeta e)) (htermToPTerm e)
compileBCISim (HVarBCI sv) = case sv of {}
compileBCISim (HBBCI AENil) = betaBCIBRed
compileBCISim (HCBCI AENil) = betaBCICRed
compileBCISim (HIBCI AENil) = betaBCIIRed
compileBCISim (HAppBCI SLNil hf ha) = pBetaStepsApp (compileBCISim hf) (compileBCISim ha)

-- | Compilation simulation for affine @BCK@ proofs into @beta_BCK@ one-point trees.
compileBCKSim ::
    HilbertBCK [] e a ->
    PBetaStepsTo (expandBetaTree (basisLeaf BasisBCK) (compileBCKToBeta e)) (htermToPTerm e)
compileBCKSim (HVarBCK av) = case av of {}
compileBCKSim HBBCK = betaBCKBRed
compileBCKSim HCBCK = betaBCKCRed
compileBCKSim HKBCK = betaBCKKRed
compileBCKSim (HAppBCK SLNil hf ha) = pBetaStepsApp (compileBCKSim hf) (compileBCKSim ha)

-- | Compilation simulation for relevant @BCIW@ proofs into @beta_BCIW@ one-point trees.
compileBCIWSim ::
    HilbertBCIW [] e a ->
    PBetaStepsTo (expandBetaTree (basisLeaf BasisBCIW) (compileBCIWToBeta e)) (htermToPTerm e)
compileBCIWSim (HVarBCIW sv) = case sv of {}
compileBCIWSim (HBBCIW AENil) = betaBCIWBRed
compileBCIWSim (HCBCIW AENil) = betaBCIWCRed
compileBCIWSim (HIBCIW AENil) = betaBCIWIRed
compileBCIWSim (HWBCIW AENil) = betaBCIWWRed
compileBCIWSim (HAppBCIW SRNil hf ha) = pBetaStepsApp (compileBCIWSim hf) (compileBCIWSim ha)
