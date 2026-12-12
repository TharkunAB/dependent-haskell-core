{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Verified resource-aware substructural bracket abstraction (@BCI@, @BCK@,
@BCIW@, @SK@) and 4-corner one-point tree lowering (@zeta@, @kappa@, Rosser
@rho@, Barker @iota@) with genuine WHNF-preserving operational simulation.

  * Resource discipline ('InTier', 'TierLe') with soundness and minimality of
    'classifyPTier' ('classifyPTierSound', 'classifyPTierMinimal'), including
    Tromp's 25-bit fixed-point combinator 'yTrompP' in relevant 'TierBCIW'.
  * Combinator basis discipline ('InHBasis') statically forbidding @K@/@W@/@S@
    in @zeta@, @W@/@S@ in @kappa@, and @K@/@S@ in @rho@ ('noKInBCI',
    'noWInBCI', 'noWInBCK', 'noKInBCIW'), with soundness, completeness, and
    closedness of 'abstractPTerm'.
  * Eta-free WHNF preservation ('elimVarWhnf'): every abstracted lambda
    compiles directly to an under-saturated combinator WHNF ('HWhnf'), with
    an explicit in-kernel counterexample ('etaOmegaWhnfPreservedBCIW',
    'etaOmegaWhnfPreservedSK', 'linearEtaOmegaWhnfPreservedBCIW',
    'hOmegaBCIWDiverges', 'hOmegaSKDiverges') contrasting @B Omega I@
    against divergent eta-contracted @Omega@.
  * Layer 1 forward WHNF-preserving simulation ('HRef', 'HSim',
    'abstractWhnfSim', 'abstractProbeSim') from pure lambda weak-head
    reduction ('PWhnfStep') to deterministic combinator head reduction
    ('HHeadStep') with zero backward conversion steps.
  * Layer 2 forward one-point WHNF simulation ('PSim', 'compileOnePointWhnfSim',
    'compileOnePointProbeSim', 'compileOnePointBetaSim') across all four
    one-point bases (@zeta@, @kappa@, @rho@, @iota@), composing into end-to-end
    'lowerOnePointWhnfSim', 'lowerOnePointProbeSim', and
    'lowerOnePointBitsRoundTrip'.

See Note [Forward WHNF-preserving simulation via HRef, HSim, and PSim] and
Note [Non-collapse counterexample for unconditional eta-contraction].
-}
module Data.Logic.Hilbert.Substructural.Properties.Dependent (
    -- * Resource discipline and tier classification
    TierLe (..),
    tierLeTrans,
    tierLeJoinL,
    tierLeJoinR,
    tierJoinLub,
    BinderOk (..),
    InTier (..),
    binderOkMono,
    tierMono,
    classifyPTierSound,
    classifyPTierMinimal,
    yTrompTierBCIW,

    -- * Combinator basis discipline, closedness, and completeness of abstractPTerm
    CombInTier (..),
    InHBasis (..),
    noKInBCI,
    noWInBCI,
    noSInBCI,
    noWInBCK,
    noSInBCK,
    noKInBCIW,
    noSInBCIW,
    inHBasisMono,
    VarsBelowP (..),
    VarsBelowH (..),
    ClosedP,
    ClosedH,
    elimVarInBasis,
    abstractPTermInBasis,
    elimVarCount,
    abstractPTermCount,
    AbstractOk (..),
    abstractPTermComplete,
    abstractPTermVarsBelow,
    abstractPTermClosed,
    inHBasisClassifyTier,

    -- * Weak-head lambda and combinator operational semantics
    PWhnfStep (..),
    PWhnfStepsTo,
    PWhnfVal (..),
    PWhnfToLam (..),
    pWhnfStepTarget,
    pWhnfStepUnique,
    pWhnfStepsAppL,
    pWhnfStepsAppSpine,
    HHeadStep (..),
    HHeadStepsTo,
    HWhnf (..),
    HWhnfResult (..),
    hHeadStepTarget,
    hWhnfNoStep,
    hHeadStepUnique,
    hHeadStepsAppL,
    hHeadStepsAppSpine,
    hWhnfPsubst,
    elimVarWhnf,

    -- * Non-collapse counterexample for unconditional eta-contraction
    hOmegaBCIWDiverges,
    hOmegaSKDiverges,
    etaOmegaWhnfPreservedBCIW,
    etaOmegaWhnfPreservedSK,
    linearEtaOmegaWhnfPreservedBCIW,

    -- * Layer 1: Forward WHNF-preserving bracket-abstraction simulation (PTerm -> HTerm)
    HRef (..),
    HRefAppInv (..),
    hrefVar,
    hrefWhnf,
    hrefStep,
    hrefSteps,
    elimVarRef,
    HSim (..),
    hsimLamWhnf,
    hsimVar,
    hsimStep,
    hsimSteps,
    hsimAppVars,
    abstractWhnfSim,
    abstractProbeSim,

    -- * Layer 2: One-point pure-WHNF laws, PSim, and end-to-end adequacy (zeta/kappa/rho/iota)
    whnfStepPSound,
    whnfStepsPSound,
    whnfSteps10Sound,
    reduceWhnf,
    reduceWhnf10,
    reduceWhnfToLam,
    reduceWhnf10ToLam,
    pWhnfStepSubst,
    pWhnfStepsSubst,
    PSim (..),
    compileOnePointPSim,
    psimStep,
    psimSteps,
    psimWhnf,
    psimVar,
    compileOnePointWhnfSim,
    compileOnePointProbeSim,
    iotaIRed,
    iotaKRed,
    iotaSRed,
    iotaBRed,
    iotaCRed,
    iotaWRed,
    compileOnePointBetaSim,
    lowerOnePointWhnfSim,
    lowerOnePointProbeSim,
    lowerOnePointBitsRoundTrip,

    -- * Mixed-basis closed applications
    MixedBatch (..),
    mixedBatchWhnf,
    mixedBatchProbe,

    -- * Lossless bridge with Data.Lambda.Binary.Properties.Dependent (PureLam <-> PTerm)
    ltermToPTermRoundTrip,
    pWhnfStepToLamStep,
    pWhnfStepsToLamSteps,
    lamStepToPWhnf,
    lamStepsToPWhnf,
    shiftSubstPGe (..),
    rJ_lam1 (..),
    rJ_lam2 (..),
) where

import Data.Kind (Type)
import Data.Lambda.Binary.Properties.Dependent (PureLam (..), lamStepTarget, pureLamShift, pureLamSubst)
import Data.Lambda.Dependent (
    LTerm (..),
    shiftL (..),
    subNat (..),
    substL (..),
 )
import Data.Lambda.Substitution.Dependent (LamStep (..), LamStepsTo)
import Data.List.Dependent.All (All2 (..))
import Data.List.Thinning.Dependent (
    shiftVarGe,
    shiftVarLt,
    shiftVarShiftVarE,
    thick (..),
    thickEq,
    thickGt,
    thickLt,
    thickShiftVar,
 )
import Data.Logic.Hilbert.Dependent (
    HTerm (..),
    PTerm (..),
    Tier (..),
    htermToPTerm (..),
    orBool (..),
    ptermToLTerm (..),
    shiftP (..),
    substP (..),
    unshiftH (..),
 )
import Data.Logic.Hilbert.OnePoint.Dependent (
    BasisComb (..),
    BasisKind (..),
    BetaTree (..),
    Bit (..),
    CertTier (..),
    CombName (..),
    RedexPath (..),
    RhoPrim (..),
    RhoR (..),
    basisCombTree (..),
    basisLeaf (..),
    classifyHTerm (..),
    combPTerm (..),
    decodeBetaBits (..),
    expandBetaTree (..),
    rhoPrimTree (..),
    rhoRTree (..),
    tierJoin (..),
 )
import Data.Logic.Hilbert.OnePoint.LinearBasis.Dependent (
    PBetaStepsTo (..),
    betaBitsRoundTrip,
    kappaBRed,
    kappaCRed,
    kappaIRed,
    kappaKRed,
    pBetaStepsApp,
    pBetaStepsAppR,
    pBetaStepsTrans,
    ptermToLTermSubst,
    reduceByPath,
    rhoBRed,
    rhoCRed,
    rhoIRed,
    rhoWRed,
    zetaBRed,
    zetaCRed,
    zetaIRed,
 )
import Data.Logic.Hilbert.Substructural.Dependent (
    ExampleHTag (..),
    ExamplePTag (..),
    IotaBTag (..),
    IotaComb (..),
    IotaPrim (..),
    abstractPTerm (..),
    appSpineH (..),
    appSpineP (..),
    appVarsH (..),
    appVarsP (..),
    binderTierFromCount (..),
    certToTier (..),
    classifyPTier (..),
    compileOnePoint (..),
    countFreeH (..),
    countFreeP (..),
    elimBoth (..),
    elimUsed (..),
    elimVarH (..),
    exampleHTerm (..),
    examplePTerm (..),
    expandOnePointOpen (..),
    freeInH (..),
    iotaBTree (..),
    iotaCombTree (..),
    iotaPrimTree (..),
    isLamP (..),
    joinTier (..),
    lookupAtDepthP (..),
    lookupTailH (..),
    lookupTailP (..),
    lowerPTermToOnePoint (..),
    lowerPTermToOnePointBits (..),
    ltermToPTerm (..),
    psubstH (..),
    psubstP (..),
    shiftPN (..),
    tierBasis (..),
    varListH (..),
    varListP (..),
    whnfStepApp (..),
    whnfStepP (..),
    whnfSteps10 (..),
    whnfStepsP (..),
 )
import Data.Nat.Dependent (Nat (..), eqNat (..), plus (..))
import Data.Nat.Dependent.Properties (plusZero)
import Data.Nat.Order.Dependent (
    LE (..),
    LTNat,
    Tri (..),
    addZeroR,
    leSuccR,
    leTrans,
    ltLeTrans,
    tri,
 )
import Data.Relation.Rewriting.Dependent (Star (..), StepTarget, starSingle, starTrans)
import Data.Retained.Dependent (Is (..))
import Data.Type.Equality (
    trans,
    (:~:) (Refl),
 )
import Data.Type.Equality.Dependent (Inspect (..), cong)
import Data.Void (Void)
import GHC.List (List)

{- Note [Forward WHNF-preserving simulation via HRef, HSim, and PSim]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Unlike "Data.Combinator.Bracket.Dependent" (whose MicroHs smart constructors apply
eta-contraction and therefore require symmetric 'CombConv' plus confluence
and standardization), eta-free substructural abstraction preserves weak-head
normal forms directly under forward deterministic head reduction:

  1. Layer 1 ('PTerm' -> 'HTerm'):
     'HRef h1 h2' is a three-constructor forward head-preserving refinement
     ('HRRefl', 'HRApp', 'HRHead' with forward 'HHeadStepsTo' only). Every
     clause of 'elimVarH' satisfies 'elimVarRef' by structural induction on
     the abstracted body without any backward step. 'HRef' preserves every
     combinator WHNF shape ('hrefWhnf') and simulates every 'HHeadStep'
     ('hrefStep'). Packaging 'HRef' inside the strictly-positive closure
     simulation 'HSim' yields 'abstractWhnfSim' and 'abstractProbeSim'
     without confluence or standardization.
  2. Layer 2 ('HTerm' -> one-point 'BetaTree'):
     'PSim tier h p' is a four-constructor strictly-positive forward WHNF
     simulation ('PSVar', 'PSComb', 'PSApp', 'PSWhnf') from 'HTerm' to the
     expanded one-point lambda term. Each of the 14 primitive combinators
     (@zeta@: @I, B, C@; @kappa@: @I, K, B, C@; @rho@: @T, Q, I, J@;
     @iota@: @I, K, S@) reaches a lambda WHNF at every under-saturated arity
     and fires its reduction rule under pure 'PWhnfStepsTo' (proved by
     reflective 'reduceWhnf' on concrete open templates plus 'pWhnfStepsSubst').
     Derived combinators (@R, C, B, W@ in @rho@; @B, C, W@ in @iota@) follow
     compositionally in a few head steps; delayed sub-arguments in @rB@, @rW@,
     @iC@, and @iW@ are absorbed directly by 'PSWhnf'.
-}

{- Note [Non-collapse counterexample for unconditional eta-contraction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Let @delta = \x. x x@ and @Omega = delta delta@. Both @etaOmega = \y. Omega y@
and @linearEtaOmega = (\x. \y. x y) Omega@ lie in 'TierBCIW' (and 'TierSK').

  * Under weak-head reduction, @etaOmega@ is already a lambda WHNF and
    @linearEtaOmega@ reaches @\y. Omega y@ in one 'PWhnfBeta' step.
  * Under 'abstractPTerm' (using @B f I@), @etaOmega@ compiles directly to
    @B Omega_H I@ ('HW_B2', a combinator WHNF in zero steps) and
    @linearEtaOmega@ head-reduces in two steps to @B (I Omega_H) I@ ('HW_B2').
  * Under unconditional eta-contraction, both terms collapse to @Omega_H@ (or
    @I Omega_H -> Omega_H@), which never reaches any 'HWhnf'
    ('hOmegaBCIWDiverges', 'hOmegaSKDiverges').
-}

reveal :: forall {a :: Type}. foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

orBoolFalseL :: foreach (a :: Bool) (b :: Bool) -> orBool a b :~: False -> a :~: False
orBoolFalseL False _ _ = Refl
orBoolFalseL True _ eq = case eq of {}

orBoolFalseR :: foreach (a :: Bool) (b :: Bool) -> orBool a b :~: False -> b :~: False
orBoolFalseR False _ eq = eq
orBoolFalseR True _ eq = case eq of {}

--------------------------------------------------------------------------------
-- Part 1: Resource discipline, combinator basis discipline, and completeness
--------------------------------------------------------------------------------

-- | Diamond inclusion order on the 4-corner substructural lattice (@BCI <= BCK, BCIW <= SK@).
type TierLe :: Tier -> Tier -> Type
data TierLe t1 t2 where
    TLRefl :: TierLe t t
    TLBCI_BCK :: TierLe TierBCI TierBCK
    TLBCI_BCIW :: TierLe TierBCI TierBCIW
    TLBCI_SK :: TierLe TierBCI TierSK
    TLBCK_SK :: TierLe TierBCK TierSK
    TLBCIW_SK :: TierLe TierBCIW TierSK

-- | Transitivity of the substructural diamond order 'TierLe'.
tierLeTrans :: TierLe a b -> TierLe b c -> TierLe a c
tierLeTrans TLRefl q = q
tierLeTrans p TLRefl = p
tierLeTrans TLBCI_BCK TLBCK_SK = TLBCI_SK
tierLeTrans TLBCI_BCIW TLBCIW_SK = TLBCI_SK

-- | Left injection into 'joinTier'.
tierLeJoinL :: foreach (a :: Tier) (b :: Tier) -> TierLe a (joinTier a b)
tierLeJoinL TierBCI TierBCI = TLRefl
tierLeJoinL TierBCI TierBCK = TLBCI_BCK
tierLeJoinL TierBCI TierBCIW = TLBCI_BCIW
tierLeJoinL TierBCI TierSK = TLBCI_SK
tierLeJoinL TierBCK TierBCI = TLRefl
tierLeJoinL TierBCK TierBCK = TLRefl
tierLeJoinL TierBCK TierBCIW = TLBCK_SK
tierLeJoinL TierBCK TierSK = TLBCK_SK
tierLeJoinL TierBCIW TierBCI = TLRefl
tierLeJoinL TierBCIW TierBCK = TLBCIW_SK
tierLeJoinL TierBCIW TierBCIW = TLRefl
tierLeJoinL TierBCIW TierSK = TLBCIW_SK
tierLeJoinL TierSK _ = TLRefl

-- | Right injection into 'joinTier'.
tierLeJoinR :: foreach (a :: Tier) (b :: Tier) -> TierLe b (joinTier a b)
tierLeJoinR TierBCI _ = TLRefl
tierLeJoinR TierBCK TierBCI = TLBCI_BCK
tierLeJoinR TierBCK TierBCK = TLRefl
tierLeJoinR TierBCK TierBCIW = TLBCIW_SK
tierLeJoinR TierBCK TierSK = TLRefl
tierLeJoinR TierBCIW TierBCI = TLBCI_BCIW
tierLeJoinR TierBCIW TierBCK = TLBCK_SK
tierLeJoinR TierBCIW TierBCIW = TLRefl
tierLeJoinR TierBCIW TierSK = TLRefl
tierLeJoinR TierSK TierBCI = TLBCI_SK
tierLeJoinR TierSK TierBCK = TLBCK_SK
tierLeJoinR TierSK TierBCIW = TLBCIW_SK
tierLeJoinR TierSK TierSK = TLRefl

-- | Least-upper-bound property of 'joinTier' with respect to 'TierLe'.
tierJoinLub :: foreach (a :: Tier) (b :: Tier) (c :: Tier) -> TierLe a c -> TierLe b c -> TierLe (joinTier a b) c
tierJoinLub TierBCI _ _ _ q = q
tierJoinLub TierBCK TierBCI _ p _ = p
tierJoinLub TierBCK TierBCK _ p _ = p
tierJoinLub TierBCK TierBCIW TierSK _ _ = TLRefl
tierJoinLub TierBCK TierBCIW TierBCI p _ = case p of {}
tierJoinLub TierBCK TierBCIW TierBCK _ q = case q of {}
tierJoinLub TierBCK TierBCIW TierBCIW p _ = case p of {}
tierJoinLub TierBCK TierSK _ _ q = q
tierJoinLub TierBCIW TierBCI _ p _ = p
tierJoinLub TierBCIW TierBCK TierSK _ _ = TLRefl
tierJoinLub TierBCIW TierBCK TierBCI p _ = case p of {}
tierJoinLub TierBCIW TierBCK TierBCK p _ = case p of {}
tierJoinLub TierBCIW TierBCK TierBCIW _ q = case q of {}
tierJoinLub TierBCIW TierBCIW _ p _ = p
tierJoinLub TierBCIW TierSK _ _ q = q
tierJoinLub TierSK _ _ p _ = p

-- | Occurrence-count discipline permitted for a single lambda binder in @tier@.
type BinderOk :: Tier -> Nat -> Type
data BinderOk t n where
    BO_BCI :: BinderOk TierBCI (Succ Zero)
    BO_BCK0 :: BinderOk TierBCK Zero
    BO_BCK1 :: BinderOk TierBCK (Succ Zero)
    BO_BCIW :: BinderOk TierBCIW (Succ n)
    BO_SK :: BinderOk TierSK n

-- | Resource-discipline predicate stating that every binder in @e@ obeys @tier@.
type InTier :: Tier -> PTerm -> Type
data InTier t e where
    ITVar :: InTier t (PVar x)
    ITLam :: BinderOk t (countFreeP Zero b) -> InTier t b -> InTier t (PLam b)
    ITApp :: InTier t f -> InTier t a -> InTier t (PApp f a)

-- | Monotonicity of 'BinderOk' along 'TierLe'.
binderOkMono :: TierLe t1 t2 -> BinderOk t1 n -> BinderOk t2 n
binderOkMono TLRefl bo = bo
binderOkMono TLBCI_BCK BO_BCI = BO_BCK1
binderOkMono TLBCI_BCIW BO_BCI = BO_BCIW
binderOkMono TLBCI_SK BO_BCI = BO_SK
binderOkMono TLBCK_SK BO_BCK0 = BO_SK
binderOkMono TLBCK_SK BO_BCK1 = BO_SK
binderOkMono TLBCIW_SK BO_BCIW = BO_SK

-- | Monotonicity of 'InTier' along the substructural diamond order 'TierLe'.
tierMono :: TierLe t1 t2 -> InTier t1 e -> InTier t2 e
tierMono _ ITVar = ITVar
tierMono le (ITLam bo d) = ITLam (binderOkMono le bo) (tierMono le d)
tierMono le (ITApp df da) = ITApp (tierMono le df) (tierMono le da)

binderTierOk :: foreach (n :: Nat) -> BinderOk (binderTierFromCount n) n
binderTierOk Zero = BO_BCK0
binderTierOk (Succ Zero) = BO_BCI
binderTierOk (Succ (Succ _)) = BO_BCIW

binderTierMinimal :: foreach (n :: Nat) -> BinderOk t n -> TierLe (binderTierFromCount n) t
binderTierMinimal Zero BO_BCK0 = TLRefl
binderTierMinimal Zero BO_SK = TLBCK_SK
binderTierMinimal (Succ Zero) BO_BCI = TLRefl
binderTierMinimal (Succ Zero) BO_BCK1 = TLBCI_BCK
binderTierMinimal (Succ Zero) BO_BCIW = TLBCI_BCIW
binderTierMinimal (Succ Zero) BO_SK = TLBCI_SK
binderTierMinimal (Succ (Succ _)) BO_BCIW = TLRefl
binderTierMinimal (Succ (Succ _)) BO_SK = TLBCIW_SK

-- | Soundness of 'classifyPTier': every pure lambda term inhabits its classified tier.
classifyPTierSound :: foreach (e :: PTerm) -> InTier (classifyPTier e) e
classifyPTierSound (PVar _) = ITVar
classifyPTierSound (PLam b) =
    let tb = binderTierFromCount (countFreeP Zero b)
        tr = classifyPTier b
     in ITLam
            (binderOkMono (tierLeJoinL tb tr) (binderTierOk (countFreeP Zero b)))
            (tierMono (tierLeJoinR tb tr) (classifyPTierSound b))
classifyPTierSound (PApp f a) =
    ITApp
        (tierMono (tierLeJoinL (classifyPTier f) (classifyPTier a)) (classifyPTierSound f))
        (tierMono (tierLeJoinR (classifyPTier f) (classifyPTier a)) (classifyPTierSound a))

-- | 'TierBCI' is the bottom element of the 4-corner substructural diamond.
tierLeBottom :: foreach (t :: Tier) -> TierLe TierBCI t
tierLeBottom TierBCI = TLRefl
tierLeBottom TierBCK = TLBCI_BCK
tierLeBottom TierBCIW = TLBCI_BCIW
tierLeBottom TierSK = TLBCI_SK

-- | Minimality of 'classifyPTier': it selects the strongest sound tier in the diamond.
classifyPTierMinimal :: foreach (t :: Tier) (e :: PTerm) -> InTier t e -> TierLe (classifyPTier e) t
classifyPTierMinimal t (PVar _) ITVar = tierLeBottom t
classifyPTierMinimal t (PLam b) (ITLam bo db) =
    tierJoinLub
        (binderTierFromCount (countFreeP Zero b))
        (classifyPTier b)
        t
        (binderTierMinimal (countFreeP Zero b) bo)
        (classifyPTierMinimal t b db)
classifyPTierMinimal t (PApp f a) (ITApp df da) =
    tierJoinLub
        (classifyPTier f)
        (classifyPTier a)
        t
        (classifyPTierMinimal t f df)
        (classifyPTierMinimal t a da)

-- | Tromp's 25-bit fixed-point combinator 'yTrompP' lies strictly in relevant 'TierBCIW' (zero @K@ weakening).
yTrompTierBCIW :: InTier TierBCIW (examplePTerm EP_YTromp)
yTrompTierBCIW = classifyPTierSound (examplePTerm EP_YTromp)

-- | Static membership of an atomic combinator leaf in a substructural tier.
type CombInTier :: Tier -> HTerm -> Type
data CombInTier t h where
    CIT_B :: CombInTier t HB
    CIT_C :: CombInTier t HC
    CIT_I :: CombInTier t HI
    CIT_K_BCK :: CombInTier TierBCK HK
    CIT_K_SK :: CombInTier TierSK HK
    CIT_W_BCIW :: CombInTier TierBCIW HW
    CIT_W_SK :: CombInTier TierSK HW
    CIT_S_SK :: CombInTier TierSK HS

-- | Static combinator-basis discipline for 'HTerm' across all four tiers.
type InHBasis :: Tier -> HTerm -> Type
data InHBasis t h where
    IHVar :: InHBasis t (HVar x)
    IHComb :: CombInTier t h -> InHBasis t h
    IHApp :: InHBasis t f -> InHBasis t a -> InHBasis t (HApp f a)

-- | Linear @zeta@ ('TierBCI') statically forbids @K@.
noKInBCI :: InHBasis TierBCI HK -> Void
noKInBCI (IHComb c) = case c of {}

-- | Linear @zeta@ ('TierBCI') statically forbids @W@.
noWInBCI :: InHBasis TierBCI HW -> Void
noWInBCI (IHComb c) = case c of {}

-- | Linear @zeta@ ('TierBCI') statically forbids @S@.
noSInBCI :: InHBasis TierBCI HS -> Void
noSInBCI (IHComb c) = case c of {}

-- | Affine @kappa@ ('TierBCK') statically forbids @W@.
noWInBCK :: InHBasis TierBCK HW -> Void
noWInBCK (IHComb c) = case c of {}

-- | Affine @kappa@ ('TierBCK') statically forbids @S@.
noSInBCK :: InHBasis TierBCK HS -> Void
noSInBCK (IHComb c) = case c of {}

-- | Relevant Rosser @rho@ ('TierBCIW') statically forbids @K@.
noKInBCIW :: InHBasis TierBCIW HK -> Void
noKInBCIW (IHComb c) = case c of {}

-- | Relevant Rosser @rho@ ('TierBCIW') statically forbids @S@.
noSInBCIW :: InHBasis TierBCIW HS -> Void
noSInBCIW (IHComb c) = case c of {}

combInTierMono :: TierLe t1 t2 -> CombInTier t1 h -> CombInTier t2 h
combInTierMono TLRefl c = c
combInTierMono TLBCI_BCK CIT_B = CIT_B
combInTierMono TLBCI_BCK CIT_C = CIT_C
combInTierMono TLBCI_BCK CIT_I = CIT_I
combInTierMono TLBCI_BCIW CIT_B = CIT_B
combInTierMono TLBCI_BCIW CIT_C = CIT_C
combInTierMono TLBCI_BCIW CIT_I = CIT_I
combInTierMono TLBCI_SK CIT_B = CIT_B
combInTierMono TLBCI_SK CIT_C = CIT_C
combInTierMono TLBCI_SK CIT_I = CIT_I
combInTierMono TLBCK_SK CIT_B = CIT_B
combInTierMono TLBCK_SK CIT_C = CIT_C
combInTierMono TLBCK_SK CIT_I = CIT_I
combInTierMono TLBCK_SK CIT_K_BCK = CIT_K_SK
combInTierMono TLBCIW_SK CIT_B = CIT_B
combInTierMono TLBCIW_SK CIT_C = CIT_C
combInTierMono TLBCIW_SK CIT_I = CIT_I
combInTierMono TLBCIW_SK CIT_W_BCIW = CIT_W_SK

-- | Monotonicity of 'InHBasis' along the substructural diamond order 'TierLe'.
inHBasisMono :: TierLe t1 t2 -> InHBasis t1 h -> InHBasis t2 h
inHBasisMono _ IHVar = IHVar
inHBasisMono le (IHComb c) = IHComb (combInTierMono le c)
inHBasisMono le (IHApp df da) = IHApp (inHBasisMono le df) (inHBasisMono le da)

-- | Free de Bruijn variables in a 'PTerm' are strictly below @n@.
type VarsBelowP :: Nat -> PTerm -> Type
data VarsBelowP n e where
    VBPVar :: LTNat x n -> VarsBelowP n (PVar x)
    VBPLam :: VarsBelowP (Succ n) b -> VarsBelowP n (PLam b)
    VBPApp :: VarsBelowP n f -> VarsBelowP n a -> VarsBelowP n (PApp f a)

-- | Free de Bruijn variables in an 'HTerm' are strictly below @n@.
type VarsBelowH :: Nat -> HTerm -> Type
data VarsBelowH n h where
    VBHVar :: LTNat x n -> VarsBelowH n (HVar x)
    VBHB :: VarsBelowH n HB
    VBHC :: VarsBelowH n HC
    VBHI :: VarsBelowH n HI
    VBHK :: VarsBelowH n HK
    VBHW :: VarsBelowH n HW
    VBHS :: VarsBelowH n HS
    VBHApp :: VarsBelowH n f -> VarsBelowH n a -> VarsBelowH n (HApp f a)

-- | Closed pure lambda term (no free variables).
type ClosedP = VarsBelowP Zero

-- | Closed combinator term (no free variables).
type ClosedH = VarsBelowH Zero

unshiftHInBasis :: foreach (c :: Nat) (h :: HTerm) -> InHBasis t h -> InHBasis t (unshiftH c h)
unshiftHInBasis c (HVar x) IHVar = case reveal (thick c x) of
    Reveal Nothing eq -> case eq of Refl -> IHVar
    Reveal (Just _) eq -> case eq of Refl -> IHVar
unshiftHInBasis _ (HVar _) (IHComb c) = case c of {}
unshiftHInBasis _ HB (IHComb c) = IHComb c
unshiftHInBasis _ HC (IHComb c) = IHComb c
unshiftHInBasis _ HI (IHComb c) = IHComb c
unshiftHInBasis _ HK (IHComb c) = IHComb c
unshiftHInBasis _ HW (IHComb c) = IHComb c
unshiftHInBasis _ HS (IHComb c) = IHComb c
unshiftHInBasis _ (HApp _ _) (IHComb c) = case c of {}
unshiftHInBasis c (HApp f a) (IHApp df da) = IHApp (unshiftHInBasis c f df) (unshiftHInBasis c a da)

elimBothNothingInBasis ::
    foreach (tier :: Tier) (ma :: Maybe HTerm) ->
    elimBoth tier Nothing ma :~: Just ht ->
    InHBasis tier ht
elimBothNothingInBasis TierBCI _ eq = case eq of {}
elimBothNothingInBasis TierBCK _ eq = case eq of {}
elimBothNothingInBasis TierBCIW _ eq = case eq of {}
elimBothNothingInBasis TierSK _ eq = case eq of {}

elimBothJustNothingInBasis ::
    foreach (tier :: Tier) (f' :: HTerm) ->
    elimBoth tier (Just f') Nothing :~: Just ht ->
    InHBasis tier ht
elimBothJustNothingInBasis TierBCI _ eq = case eq of {}
elimBothJustNothingInBasis TierBCK _ eq = case eq of {}
elimBothJustNothingInBasis TierBCIW _ eq = case eq of {}
elimBothJustNothingInBasis TierSK _ eq = case eq of {}

elimBothJustJustInBasis ::
    foreach (tier :: Tier) (f' :: HTerm) (a' :: HTerm) (ht :: HTerm) ->
    InHBasis tier f' ->
    InHBasis tier a' ->
    elimBoth tier (Just f') (Just a') :~: Just ht ->
    InHBasis tier ht
elimBothJustJustInBasis TierBCI _ _ _ _ _ eq = case eq of {}
elimBothJustJustInBasis TierBCK _ _ _ _ _ eq = case eq of {}
elimBothJustJustInBasis TierBCIW _ _ _ df' da' Refl =
    IHApp
        (IHComb CIT_W_BCIW)
        ( IHApp
            (IHApp (IHComb CIT_C) (IHApp (IHApp (IHComb CIT_B) (IHComb CIT_B)) df'))
            da'
        )
elimBothJustJustInBasis TierSK _ _ _ df' da' Refl = IHApp (IHApp (IHComb CIT_S_SK) df') da'

elimBothInBasis ::
    foreach (tier :: Tier) (c :: Nat) (f :: HTerm) (a :: HTerm) (ht :: HTerm) ->
    InHBasis tier f ->
    InHBasis tier a ->
    elimBoth tier (elimVarH tier c f) (elimVarH tier c a) :~: Just ht ->
    InHBasis tier ht
elimBothInBasis tier c f a ht df da eq = case reveal (elimVarH tier c f) of
    Reveal Nothing eqEf -> case eqEf of
        Refl -> elimBothNothingInBasis tier (elimVarH tier c a) eq
    Reveal (Just f') eqEf -> case eqEf of
        Refl -> case reveal (elimVarH tier c a) of
            Reveal Nothing eqEa -> case eqEa of
                Refl -> elimBothJustNothingInBasis tier f' eq
            Reveal (Just a') eqEa -> case eqEa of
                Refl -> elimBothJustJustInBasis tier f' a' ht (elimVarInBasis tier c f f' df eqEf) (elimVarInBasis tier c a a' da eqEa) eq

elimUsedInBasis ::
    foreach (tier :: Tier) (c :: Nat) (h :: HTerm) (ht :: HTerm) ->
    InHBasis tier h ->
    elimUsed tier c h :~: Just ht ->
    InHBasis tier ht
elimUsedInBasis _ _ (HVar _) _ _ Refl = IHComb CIT_I
elimUsedInBasis _ _ HB _ _ eq = case eq of {}
elimUsedInBasis _ _ HC _ _ eq = case eq of {}
elimUsedInBasis _ _ HI _ _ eq = case eq of {}
elimUsedInBasis _ _ HK _ _ eq = case eq of {}
elimUsedInBasis _ _ HW _ _ eq = case eq of {}
elimUsedInBasis _ _ HS _ _ eq = case eq of {}
elimUsedInBasis _ _ (HApp _ _) _ (IHComb c) _ = case c of {}
elimUsedInBasis tier c (HApp f a) ht (IHApp df da) eq = case reveal (freeInH c f) of
    Reveal False eqFf -> case eqFf of
        Refl -> case reveal (freeInH c a) of
            Reveal False eqFa -> case eqFa of Refl -> case eq of {}
            Reveal True eqFa -> case eqFa of
                Refl -> case reveal (elimVarH tier c a) of
                    Reveal Nothing eqEa -> case eqEa of Refl -> case eq of {}
                    Reveal (Just a') eqEa -> case eqEa of
                        Refl -> case eq of
                            Refl ->
                                IHApp
                                    (IHApp (IHComb CIT_B) (unshiftHInBasis c f df))
                                    (elimVarInBasis tier c a a' da eqEa)
    Reveal True eqFf -> case eqFf of
        Refl -> case reveal (freeInH c a) of
            Reveal False eqFa -> case eqFa of
                Refl -> case reveal (elimVarH tier c f) of
                    Reveal Nothing eqEf -> case eqEf of Refl -> case eq of {}
                    Reveal (Just f') eqEf -> case eqEf of
                        Refl -> case eq of
                            Refl ->
                                IHApp
                                    (IHApp (IHComb CIT_C) (elimVarInBasis tier c f f' df eqEf))
                                    (unshiftHInBasis c a da)
            Reveal True eqFa -> case eqFa of
                Refl -> elimBothInBasis tier c f a ht df da eq

-- | Soundness of 'elimVarH': every emitted term obeys 'InHBasis'.
elimVarInBasis ::
    foreach (tier :: Tier) (c :: Nat) (h :: HTerm) (ht :: HTerm) ->
    InHBasis tier h ->
    elimVarH tier c h :~: Just ht ->
    InHBasis tier ht
elimVarInBasis tier c h ht dh eq = case reveal (freeInH c h) of
    Reveal False eqF -> case eqF of
        Refl -> case tier of
            TierBCI -> case eq of {}
            TierBCK -> case eq of Refl -> IHApp (IHComb CIT_K_BCK) (unshiftHInBasis c h dh)
            TierBCIW -> case eq of {}
            TierSK -> case eq of Refl -> IHApp (IHComb CIT_K_SK) (unshiftHInBasis c h dh)
    Reveal True eqT -> case eqT of
        Refl -> elimUsedInBasis tier c h ht dh eq

-- | Soundness of 'abstractPTerm': it never emits a combinator forbidden by @tier@.
abstractPTermInBasis ::
    foreach (tier :: Tier) (e :: PTerm) (ht :: HTerm) ->
    abstractPTerm tier e :~: Just ht ->
    InHBasis tier ht
abstractPTermInBasis _ (PVar _) _ Refl = IHVar
abstractPTermInBasis tier (PLam b) ht eq = case reveal (abstractPTerm tier b) of
    Reveal Nothing eqB -> case eqB of Refl -> case eq of {}
    Reveal (Just hb) eqB -> case eqB of
        Refl -> elimVarInBasis tier Zero hb ht (abstractPTermInBasis tier b hb eqB) eq
abstractPTermInBasis tier (PApp f a) _ eq = case reveal (abstractPTerm tier f) of
    Reveal Nothing eqF -> case eqF of Refl -> case eq of {}
    Reveal (Just hf) eqF -> case eqF of
        Refl -> case reveal (abstractPTerm tier a) of
            Reveal Nothing eqA -> case eqA of Refl -> case eq of {}
            Reveal (Just ha) eqA -> case eqA of
                Refl -> case eq of
                    Refl -> IHApp (abstractPTermInBasis tier f hf eqF) (abstractPTermInBasis tier a ha eqA)

-- | When @freeInH Zero h == False@, 'unshiftH Zero' shifts every outer variable count down by one.
countFreeHUnshift ::
    foreach (k :: Nat) (h :: HTerm) ->
    freeInH Zero h :~: False ->
    countFreeH k (unshiftH Zero h) :~: countFreeH (Succ k) h
countFreeHUnshift _ (HVar Zero) eq = case eq of {}
countFreeHUnshift _ (HVar (Succ _)) _ = Refl
countFreeHUnshift _ HB _ = Refl
countFreeHUnshift _ HC _ = Refl
countFreeHUnshift _ HI _ = Refl
countFreeHUnshift _ HK _ = Refl
countFreeHUnshift _ HW _ = Refl
countFreeHUnshift _ HS _ = Refl
countFreeHUnshift k (HApp f a) eq =
    case countFreeHUnshift k f (orBoolFalseL (freeInH Zero f) (freeInH Zero a) eq) of
        Refl -> case countFreeHUnshift k a (orBoolFalseR (freeInH Zero f) (freeInH Zero a) eq) of
            Refl -> Refl

elimBothNothingCount ::
    forall ht r.
    foreach (tier :: Tier) (ma :: Maybe HTerm) ->
    elimBoth tier Nothing ma :~: Just ht ->
    r
elimBothNothingCount TierBCI _ eq = case eq of {}
elimBothNothingCount TierBCK _ eq = case eq of {}
elimBothNothingCount TierBCIW _ eq = case eq of {}
elimBothNothingCount TierSK _ eq = case eq of {}

elimBothJustNothingCount ::
    forall ht r.
    foreach (tier :: Tier) (f' :: HTerm) ->
    elimBoth tier (Just f') Nothing :~: Just ht ->
    r
elimBothJustNothingCount TierBCI _ eq = case eq of {}
elimBothJustNothingCount TierBCK _ eq = case eq of {}
elimBothJustNothingCount TierBCIW _ eq = case eq of {}
elimBothJustNothingCount TierSK _ eq = case eq of {}

elimBothJustJustCount ::
    foreach (tier :: Tier) (f' :: HTerm) (a' :: HTerm) (ht :: HTerm) (k :: Nat) ->
    elimBoth tier (Just f') (Just a') :~: Just ht ->
    countFreeH k ht :~: plus (countFreeH k f') (countFreeH k a')
elimBothJustJustCount TierBCI _ _ _ _ eq = case eq of {}
elimBothJustJustCount TierBCK _ _ _ _ eq = case eq of {}
elimBothJustJustCount TierBCIW _ _ _ _ Refl = Refl
elimBothJustJustCount TierSK _ _ _ _ Refl = Refl

elimBothCount ::
    foreach (tier :: Tier) (f :: HTerm) (a :: HTerm) (ht :: HTerm) (k :: Nat) ->
    elimBoth tier (elimVarH tier Zero f) (elimVarH tier Zero a) :~: Just ht ->
    countFreeH k ht :~: plus (countFreeH (Succ k) f) (countFreeH (Succ k) a)
elimBothCount tier f a ht k eq = case reveal (elimVarH tier Zero f) of
    Reveal Nothing eqEf -> case eqEf of
        Refl -> elimBothNothingCount tier (elimVarH tier Zero a) eq
    Reveal (Just f') eqEf -> case eqEf of
        Refl -> case reveal (elimVarH tier Zero a) of
            Reveal Nothing eqEa -> case eqEa of
                Refl -> elimBothJustNothingCount tier f' eq
            Reveal (Just a') eqEa -> case eqEa of
                Refl -> case elimVarCount tier f f' k eqEf of
                    Refl -> case elimVarCount tier a a' k eqEa of
                        Refl -> elimBothJustJustCount tier f' a' ht k eq

elimUsedCount ::
    foreach (tier :: Tier) (h :: HTerm) (ht :: HTerm) (k :: Nat) ->
    freeInH Zero h :~: True ->
    elimUsed tier Zero h :~: Just ht ->
    countFreeH k ht :~: countFreeH (Succ k) h
elimUsedCount _ (HVar x) _ _ eqT eq = case x of
    Zero -> case eq of Refl -> Refl
    Succ _ -> case eqT of {}
elimUsedCount _ HB _ _ _ eq = case eq of {}
elimUsedCount _ HC _ _ _ eq = case eq of {}
elimUsedCount _ HI _ _ _ eq = case eq of {}
elimUsedCount _ HK _ _ _ eq = case eq of {}
elimUsedCount _ HW _ _ _ eq = case eq of {}
elimUsedCount _ HS _ _ _ eq = case eq of {}
elimUsedCount tier (HApp f a) ht k _ eq = case reveal (freeInH Zero f) of
    Reveal False eqFf -> case eqFf of
        Refl -> case reveal (freeInH Zero a) of
            Reveal False eqFa -> case eqFa of Refl -> case eq of {}
            Reveal True eqFa -> case eqFa of
                Refl -> case reveal (elimVarH tier Zero a) of
                    Reveal Nothing eqEa -> case eqEa of Refl -> case eq of {}
                    Reveal (Just a') eqEa -> case eqEa of
                        Refl -> case eq of
                            Refl -> case countFreeHUnshift k f eqFf of
                                Refl -> case elimVarCount tier a a' k eqEa of
                                    Refl -> Refl
    Reveal True eqFf -> case eqFf of
        Refl -> case reveal (freeInH Zero a) of
            Reveal False eqFa -> case eqFa of
                Refl -> case reveal (elimVarH tier Zero f) of
                    Reveal Nothing eqEf -> case eqEf of Refl -> case eq of {}
                    Reveal (Just f') eqEf -> case eqEf of
                        Refl -> case eq of
                            Refl -> case elimVarCount tier f f' k eqEf of
                                Refl -> case countFreeHUnshift k a eqFa of
                                    Refl -> Refl
            Reveal True eqFa -> case eqFa of
                Refl -> elimBothCount tier f a ht k eq

-- | 'elimVarH' is strictly linear in every outer variable @k@ (preserves exact occurrence counts).
elimVarCount ::
    foreach (tier :: Tier) (h :: HTerm) (ht :: HTerm) (k :: Nat) ->
    elimVarH tier Zero h :~: Just ht ->
    countFreeH k ht :~: countFreeH (Succ k) h
elimVarCount tier h ht k eq = case reveal (freeInH Zero h) of
    Reveal False eqF -> case eqF of
        Refl -> case tier of
            TierBCI -> case eq of {}
            TierBCK -> case eq of Refl -> countFreeHUnshift k h eqF
            TierBCIW -> case eq of {}
            TierSK -> case eq of Refl -> countFreeHUnshift k h eqF
    Reveal True eqT -> elimUsedCount tier h ht k eqT (case eqT of Refl -> eq)

-- | 'abstractPTerm' preserves the exact occurrence count of every free variable @k@.
abstractPTermCount ::
    foreach (tier :: Tier) (e :: PTerm) (ht :: HTerm) (k :: Nat) ->
    abstractPTerm tier e :~: Just ht ->
    countFreeH k ht :~: countFreeP k e
abstractPTermCount _ (PVar _) _ _ Refl = Refl
abstractPTermCount tier (PLam b) ht k eq = case reveal (abstractPTerm tier b) of
    Reveal Nothing eqB -> case eqB of Refl -> case eq of {}
    Reveal (Just hb) eqB -> case eqB of
        Refl -> trans (elimVarCount tier hb ht k eq) (abstractPTermCount tier b hb (Succ k) eqB)
abstractPTermCount tier (PApp f a) _ k eq = case reveal (abstractPTerm tier f) of
    Reveal Nothing eqF -> case eqF of Refl -> case eq of {}
    Reveal (Just hf) eqF -> case eqF of
        Refl -> case reveal (abstractPTerm tier a) of
            Reveal Nothing eqA -> case eqA of Refl -> case eq of {}
            Reveal (Just ha) eqA -> case eqA of
                Refl -> case eq of
                    Refl -> case abstractPTermCount tier f hf k eqF of
                        Refl -> case abstractPTermCount tier a ha k eqA of
                            Refl -> Refl

countFreeHZeroFalse :: foreach (c :: Nat) (h :: HTerm) -> countFreeH c h :~: Zero -> freeInH c h :~: False
countFreeHZeroFalse c (HVar x) eq = case reveal (eqNat c x) of
    Reveal False eqN -> eqN
    Reveal True eqN -> case eqN of Refl -> case eq of {}
countFreeHZeroFalse _ HB _ = Refl
countFreeHZeroFalse _ HC _ = Refl
countFreeHZeroFalse _ HI _ = Refl
countFreeHZeroFalse _ HK _ = Refl
countFreeHZeroFalse _ HW _ = Refl
countFreeHZeroFalse _ HS _ = Refl
countFreeHZeroFalse c (HApp f a) eq =
    let eqA :: countFreeH c a :~: Zero
        eqA = addZeroR (countFreeH c f) eq
     in case eqA of
            Refl -> case plusZero (countFreeH c f) of
                Refl -> case countFreeHZeroFalse c f eq of
                    Refl -> case countFreeHZeroFalse c a eqA of Refl -> Refl

countFreeHSuccTrue :: foreach (c :: Nat) (h :: HTerm) -> countFreeH c h :~: Succ n -> freeInH c h :~: True
countFreeHSuccTrue c (HVar x) eq = case reveal (eqNat c x) of
    Reveal True eqN -> eqN
    Reveal False eqN -> case eqN of Refl -> case eq of {}
countFreeHSuccTrue _ HB eq = case eq of {}
countFreeHSuccTrue _ HC eq = case eq of {}
countFreeHSuccTrue _ HI eq = case eq of {}
countFreeHSuccTrue _ HK eq = case eq of {}
countFreeHSuccTrue _ HW eq = case eq of {}
countFreeHSuccTrue _ HS eq = case eq of {}
countFreeHSuccTrue c (HApp f a) eq = case reveal (countFreeH c f) of
    Reveal Zero eqCf -> case eqCf of
        Refl -> case countFreeHSuccTrue c a eq of
            Refl -> case reveal (freeInH c f) of
                Reveal False eqFf -> case eqFf of Refl -> Refl
                Reveal True eqFf -> case eqFf of Refl -> Refl
    Reveal (Succ _) eqCf -> case countFreeHSuccTrue c f eqCf of
        Refl -> Refl

-- | Existential witness that 'elimVarH' succeeds at cutoff @Zero@.
type SomeElim :: Tier -> HTerm -> Type
data SomeElim tier h where
    MkSomeElim :: foreach (ht :: HTerm) -> elimVarH tier Zero h :~: Just ht -> SomeElim tier h

elimUsedCompleteSK :: foreach (h :: HTerm) -> freeInH Zero h :~: True -> SomeElim TierSK h
elimUsedCompleteSK (HVar _) eqT = case eqT of Refl -> MkSomeElim HI Refl
elimUsedCompleteSK HB eqT = case eqT of {}
elimUsedCompleteSK HC eqT = case eqT of {}
elimUsedCompleteSK HI eqT = case eqT of {}
elimUsedCompleteSK HK eqT = case eqT of {}
elimUsedCompleteSK HW eqT = case eqT of {}
elimUsedCompleteSK HS eqT = case eqT of {}
elimUsedCompleteSK (HApp f a) eqT = case reveal (freeInH Zero f) of
    Reveal False eqFf -> case eqFf of
        Refl -> case reveal (freeInH Zero a) of
            Reveal False eqFa -> case eqFa of Refl -> case eqT of {}
            Reveal True eqFa -> case eqFa of
                Refl -> case elimVarComplete TierSK a BO_SK of
                    MkSomeElim a' eqEa -> case eqEa of
                        Refl -> MkSomeElim (HApp (HApp HB (unshiftH Zero f)) a') Refl
    Reveal True eqFf -> case eqFf of
        Refl -> case reveal (freeInH Zero a) of
            Reveal False eqFa -> case eqFa of
                Refl -> case elimVarComplete TierSK f BO_SK of
                    MkSomeElim f' eqEf -> case eqEf of
                        Refl -> MkSomeElim (HApp (HApp HC f') (unshiftH Zero a)) Refl
            Reveal True eqFa -> case eqFa of
                Refl -> case elimVarComplete TierSK f BO_SK of
                    MkSomeElim f' eqEf -> case eqEf of
                        Refl -> case elimVarComplete TierSK a BO_SK of
                            MkSomeElim a' eqEa -> case eqEa of
                                Refl -> MkSomeElim (HApp (HApp HS f') a') Refl

elimVarCompleteBCI ::
    foreach (h :: HTerm) ->
    BinderOk TierBCI (countFreeH Zero h) ->
    SomeElim TierBCI h
elimVarCompleteBCI (HVar x) bo = case x of
    Zero -> MkSomeElim HI Refl
    Succ _ -> case bo of {}
elimVarCompleteBCI HB bo = case bo of {}
elimVarCompleteBCI HC bo = case bo of {}
elimVarCompleteBCI HI bo = case bo of {}
elimVarCompleteBCI HK bo = case bo of {}
elimVarCompleteBCI HW bo = case bo of {}
elimVarCompleteBCI HS bo = case bo of {}
elimVarCompleteBCI (HApp f a) bo = case reveal (countFreeH Zero f) of
    Reveal Zero eqCf -> case eqCf of
        Refl -> case bo of
            BO_BCI -> case countFreeHZeroFalse Zero f eqCf of
                Refl -> case countFreeHSuccTrue Zero a Refl of
                    Refl -> case elimVarCompleteBCI a BO_BCI of
                        MkSomeElim a' eqEa -> case eqEa of
                            Refl -> MkSomeElim (HApp (HApp HB (unshiftH Zero f)) a') Refl
    Reveal (Succ Zero) eqCf -> case eqCf of
        Refl -> case reveal (countFreeH Zero a) of
            Reveal Zero eqCa -> case eqCa of
                Refl -> case countFreeHSuccTrue Zero f eqCf of
                    Refl -> case countFreeHZeroFalse Zero a eqCa of
                        Refl -> case elimVarCompleteBCI f (case eqCf of Refl -> BO_BCI) of
                            MkSomeElim f' eqEf -> case eqEf of
                                Refl -> MkSomeElim (HApp (HApp HC f') (unshiftH Zero a)) Refl
            Reveal (Succ _) eqCa -> case eqCa of Refl -> case bo of {}
    Reveal (Succ (Succ _)) eqCf -> case eqCf of Refl -> case bo of {}

elimVarCompleteBCK1 ::
    foreach (h :: HTerm) ->
    countFreeH Zero h :~: Succ Zero ->
    SomeElim TierBCK h
elimVarCompleteBCK1 (HVar x) eq = case x of
    Zero -> MkSomeElim HI Refl
    Succ _ -> case eq of {}
elimVarCompleteBCK1 HB eq = case eq of {}
elimVarCompleteBCK1 HC eq = case eq of {}
elimVarCompleteBCK1 HI eq = case eq of {}
elimVarCompleteBCK1 HK eq = case eq of {}
elimVarCompleteBCK1 HW eq = case eq of {}
elimVarCompleteBCK1 HS eq = case eq of {}
elimVarCompleteBCK1 (HApp f a) eq = case reveal (countFreeH Zero f) of
    Reveal Zero eqCf -> case eqCf of
        Refl -> case eq of
            Refl -> case countFreeHZeroFalse Zero f eqCf of
                Refl -> case countFreeHSuccTrue Zero a Refl of
                    Refl -> case elimVarCompleteBCK1 a Refl of
                        MkSomeElim a' eqEa -> case eqEa of
                            Refl -> MkSomeElim (HApp (HApp HB (unshiftH Zero f)) a') Refl
    Reveal (Succ Zero) eqCf -> case eqCf of
        Refl -> case reveal (countFreeH Zero a) of
            Reveal Zero eqCa -> case eqCa of
                Refl -> case countFreeHSuccTrue Zero f eqCf of
                    Refl -> case countFreeHZeroFalse Zero a eqCa of
                        Refl -> case elimVarCompleteBCK1 f eqCf of
                            MkSomeElim f' eqEf -> case eqEf of
                                Refl -> MkSomeElim (HApp (HApp HC f') (unshiftH Zero a)) Refl
            Reveal (Succ _) eqCa -> case eqCa of Refl -> case eq of {}
    Reveal (Succ (Succ _)) eqCf -> case eqCf of Refl -> case eq of {}

elimVarCompleteBCIW ::
    foreach (h :: HTerm) ->
    BinderOk TierBCIW (countFreeH Zero h) ->
    SomeElim TierBCIW h
elimVarCompleteBCIW (HVar x) bo = case x of
    Zero -> MkSomeElim HI Refl
    Succ _ -> case bo of {}
elimVarCompleteBCIW HB bo = case bo of {}
elimVarCompleteBCIW HC bo = case bo of {}
elimVarCompleteBCIW HI bo = case bo of {}
elimVarCompleteBCIW HK bo = case bo of {}
elimVarCompleteBCIW HW bo = case bo of {}
elimVarCompleteBCIW HS bo = case bo of {}
elimVarCompleteBCIW (HApp f a) bo = case reveal (countFreeH Zero f) of
    Reveal Zero eqCf -> case eqCf of
        Refl -> case bo of
            BO_BCIW -> case countFreeHZeroFalse Zero f eqCf of
                Refl -> case countFreeHSuccTrue Zero a Refl of
                    Refl -> case elimVarCompleteBCIW a BO_BCIW of
                        MkSomeElim a' eqEa -> case eqEa of
                            Refl -> MkSomeElim (HApp (HApp HB (unshiftH Zero f)) a') Refl
    Reveal (Succ _) eqCf -> case countFreeHSuccTrue Zero f eqCf of
        Refl -> case reveal (countFreeH Zero a) of
            Reveal Zero eqCa -> case countFreeHZeroFalse Zero a eqCa of
                Refl -> case elimVarCompleteBCIW f (case eqCf of Refl -> BO_BCIW) of
                    MkSomeElim f' eqEf -> case eqEf of
                        Refl -> MkSomeElim (HApp (HApp HC f') (unshiftH Zero a)) Refl
            Reveal (Succ _) eqCa -> case countFreeHSuccTrue Zero a eqCa of
                Refl -> case elimVarCompleteBCIW f (case eqCf of Refl -> BO_BCIW) of
                    MkSomeElim f' eqEf -> case eqEf of
                        Refl -> case elimVarCompleteBCIW a (case eqCa of Refl -> BO_BCIW) of
                            MkSomeElim a' eqEa -> case eqEa of
                                Refl -> MkSomeElim (HApp HW (HApp (HApp HC (HApp (HApp HB HB) f')) a')) Refl

elimVarComplete ::
    foreach (tier :: Tier) (h :: HTerm) ->
    BinderOk tier (countFreeH Zero h) ->
    SomeElim tier h
elimVarComplete TierBCI h bo = elimVarCompleteBCI h bo
elimVarComplete TierBCK h BO_BCK0 = case countFreeHZeroFalse Zero h Refl of
    Refl -> MkSomeElim (HApp HK (unshiftH Zero h)) Refl
elimVarComplete TierBCK h BO_BCK1 = elimVarCompleteBCK1 h Refl
elimVarComplete TierBCIW h bo = elimVarCompleteBCIW h bo
elimVarComplete TierSK h BO_SK = case reveal (freeInH Zero h) of
    Reveal False eqF -> case eqF of Refl -> MkSomeElim (HApp HK (unshiftH Zero h)) Refl
    Reveal True eqT -> elimUsedCompleteSK h eqT

-- | Result witnessing that 'abstractPTerm' succeeds and respects 'InHBasis'.
type AbstractOk :: Tier -> PTerm -> Type
data AbstractOk tier e where
    MkAbstractOk ::
        foreach (ht :: HTerm) ->
        abstractPTerm tier e :~: Just ht ->
        InHBasis tier ht ->
        AbstractOk tier e

-- | Completeness of 'abstractPTerm': every term satisfying 'InTier' compiles cleanly within 'InHBasis'.
abstractPTermComplete :: foreach (tier :: Tier) (e :: PTerm) -> InTier tier e -> AbstractOk tier e
abstractPTermComplete _ (PVar x) ITVar = MkAbstractOk (HVar x) Refl IHVar
abstractPTermComplete tier (PLam b) (ITLam bo db) = case abstractPTermComplete tier b db of
    MkAbstractOk hb eqB dhB -> case eqB of
        Refl -> case abstractPTermCount tier b hb Zero eqB of
            Refl -> case elimVarComplete tier hb bo of
                MkSomeElim ht eqE ->
                    MkAbstractOk ht eqE (elimVarInBasis tier Zero hb ht dhB eqE)
abstractPTermComplete tier (PApp f a) (ITApp df da) = case abstractPTermComplete tier f df of
    MkAbstractOk hf eqF dhF -> case eqF of
        Refl -> case abstractPTermComplete tier a da of
            MkAbstractOk ha eqA dhA -> case eqA of
                Refl -> MkAbstractOk (HApp hf ha) Refl (IHApp dhF dhA)

unshiftHVarsBelow ::
    foreach (n :: Nat) (h :: HTerm) ->
    freeInH Zero h :~: False ->
    VarsBelowH (Succ n) h ->
    VarsBelowH n (unshiftH Zero h)
unshiftHVarsBelow _ (HVar Zero) eq _ = case eq of {}
unshiftHVarsBelow _ (HVar (Succ _)) _ (VBHVar (LESucc lt)) = VBHVar lt
unshiftHVarsBelow _ HB _ VBHB = VBHB
unshiftHVarsBelow _ HC _ VBHC = VBHC
unshiftHVarsBelow _ HI _ VBHI = VBHI
unshiftHVarsBelow _ HK _ VBHK = VBHK
unshiftHVarsBelow _ HW _ VBHW = VBHW
unshiftHVarsBelow _ HS _ VBHS = VBHS
unshiftHVarsBelow n (HApp f a) eq (VBHApp df da) =
    VBHApp
        (unshiftHVarsBelow n f (orBoolFalseL (freeInH Zero f) (freeInH Zero a) eq) df)
        (unshiftHVarsBelow n a (orBoolFalseR (freeInH Zero f) (freeInH Zero a) eq) da)

elimBothNothingVars ::
    foreach (tier :: Tier) (ma :: Maybe HTerm) ->
    elimBoth tier Nothing ma :~: Just ht ->
    VarsBelowH n ht
elimBothNothingVars TierBCI _ eq = case eq of {}
elimBothNothingVars TierBCK _ eq = case eq of {}
elimBothNothingVars TierBCIW _ eq = case eq of {}
elimBothNothingVars TierSK _ eq = case eq of {}

elimBothJustNothingVars ::
    foreach (tier :: Tier) (f' :: HTerm) ->
    elimBoth tier (Just f') Nothing :~: Just ht ->
    VarsBelowH n ht
elimBothJustNothingVars TierBCI _ eq = case eq of {}
elimBothJustNothingVars TierBCK _ eq = case eq of {}
elimBothJustNothingVars TierBCIW _ eq = case eq of {}
elimBothJustNothingVars TierSK _ eq = case eq of {}

elimBothJustJustVars ::
    foreach (tier :: Tier) (f' :: HTerm) (a' :: HTerm) (ht :: HTerm) ->
    VarsBelowH n f' ->
    VarsBelowH n a' ->
    elimBoth tier (Just f') (Just a') :~: Just ht ->
    VarsBelowH n ht
elimBothJustJustVars TierBCI _ _ _ _ _ eq = case eq of {}
elimBothJustJustVars TierBCK _ _ _ _ _ eq = case eq of {}
elimBothJustJustVars TierBCIW _ _ _ df' da' Refl =
    VBHApp VBHW (VBHApp (VBHApp VBHC (VBHApp (VBHApp VBHB VBHB) df')) da')
elimBothJustJustVars TierSK _ _ _ df' da' Refl = VBHApp (VBHApp VBHS df') da'

elimBothVarsBelow ::
    foreach (tier :: Tier) (n :: Nat) (f :: HTerm) (a :: HTerm) (ht :: HTerm) ->
    VarsBelowH (Succ n) f ->
    VarsBelowH (Succ n) a ->
    elimBoth tier (elimVarH tier Zero f) (elimVarH tier Zero a) :~: Just ht ->
    VarsBelowH n ht
elimBothVarsBelow tier n f a ht df da eq = case reveal (elimVarH tier Zero f) of
    Reveal Nothing eqEf -> case eqEf of
        Refl -> elimBothNothingVars tier (elimVarH tier Zero a) eq
    Reveal (Just f') eqEf -> case eqEf of
        Refl -> case reveal (elimVarH tier Zero a) of
            Reveal Nothing eqEa -> case eqEa of
                Refl -> elimBothJustNothingVars tier f' eq
            Reveal (Just a') eqEa -> case eqEa of
                Refl ->
                    elimBothJustJustVars
                        tier
                        f'
                        a'
                        ht
                        (elimVarVarsBelow tier n f f' df eqEf)
                        (elimVarVarsBelow tier n a a' da eqEa)
                        eq

elimUsedVarsBelow ::
    foreach (tier :: Tier) (n :: Nat) (h :: HTerm) (ht :: HTerm) ->
    VarsBelowH (Succ n) h ->
    elimUsed tier Zero h :~: Just ht ->
    VarsBelowH n ht
elimUsedVarsBelow _ _ (HVar _) _ _ Refl = VBHI
elimUsedVarsBelow _ _ HB _ _ eq = case eq of {}
elimUsedVarsBelow _ _ HC _ _ eq = case eq of {}
elimUsedVarsBelow _ _ HI _ _ eq = case eq of {}
elimUsedVarsBelow _ _ HK _ _ eq = case eq of {}
elimUsedVarsBelow _ _ HW _ _ eq = case eq of {}
elimUsedVarsBelow _ _ HS _ _ eq = case eq of {}
elimUsedVarsBelow tier n (HApp f a) ht (VBHApp df da) eq = case reveal (freeInH Zero f) of
    Reveal False eqFf -> case eqFf of
        Refl -> case reveal (freeInH Zero a) of
            Reveal False eqFa -> case eqFa of Refl -> case eq of {}
            Reveal True eqFa -> case eqFa of
                Refl -> case reveal (elimVarH tier Zero a) of
                    Reveal Nothing eqEa -> case eqEa of Refl -> case eq of {}
                    Reveal (Just a') eqEa -> case eqEa of
                        Refl -> case eq of
                            Refl ->
                                VBHApp
                                    (VBHApp VBHB (unshiftHVarsBelow n f eqFf df))
                                    (elimVarVarsBelow tier n a a' da eqEa)
    Reveal True eqFf -> case eqFf of
        Refl -> case reveal (freeInH Zero a) of
            Reveal False eqFa -> case eqFa of
                Refl -> case reveal (elimVarH tier Zero f) of
                    Reveal Nothing eqEf -> case eqEf of Refl -> case eq of {}
                    Reveal (Just f') eqEf -> case eqEf of
                        Refl -> case eq of
                            Refl ->
                                VBHApp
                                    (VBHApp VBHC (elimVarVarsBelow tier n f f' df eqEf))
                                    (unshiftHVarsBelow n a eqFa da)
            Reveal True eqFa -> case eqFa of
                Refl -> elimBothVarsBelow tier n f a ht df da eq

elimVarVarsBelow ::
    foreach (tier :: Tier) (n :: Nat) (h :: HTerm) (ht :: HTerm) ->
    VarsBelowH (Succ n) h ->
    elimVarH tier Zero h :~: Just ht ->
    VarsBelowH n ht
elimVarVarsBelow tier n h ht dh eq = case reveal (freeInH Zero h) of
    Reveal False eqF -> case eqF of
        Refl -> case tier of
            TierBCI -> case eq of {}
            TierBCK -> case eq of Refl -> VBHApp VBHK (unshiftHVarsBelow n h eqF dh)
            TierBCIW -> case eq of {}
            TierSK -> case eq of Refl -> VBHApp VBHK (unshiftHVarsBelow n h eqF dh)
    Reveal True eqT -> case eqT of
        Refl -> elimUsedVarsBelow tier n h ht dh eq

-- | 'abstractPTerm' preserves free-variable upper bounds.
abstractPTermVarsBelow ::
    foreach (tier :: Tier) (n :: Nat) (e :: PTerm) (ht :: HTerm) ->
    VarsBelowP n e ->
    abstractPTerm tier e :~: Just ht ->
    VarsBelowH n ht
abstractPTermVarsBelow _ _ (PVar _) _ (VBPVar lt) Refl = VBHVar lt
abstractPTermVarsBelow tier n (PLam b) ht (VBPLam db) eq = case reveal (abstractPTerm tier b) of
    Reveal Nothing eqB -> case eqB of Refl -> case eq of {}
    Reveal (Just hb) eqB -> case eqB of
        Refl -> elimVarVarsBelow tier n hb ht (abstractPTermVarsBelow tier (Succ n) b hb db eqB) eq
abstractPTermVarsBelow tier n (PApp f a) _ (VBPApp df da) eq = case reveal (abstractPTerm tier f) of
    Reveal Nothing eqF -> case eqF of Refl -> case eq of {}
    Reveal (Just hf) eqF -> case eqF of
        Refl -> case reveal (abstractPTerm tier a) of
            Reveal Nothing eqA -> case eqA of Refl -> case eq of {}
            Reveal (Just ha) eqA -> case eqA of
                Refl -> case eq of
                    Refl -> VBHApp (abstractPTermVarsBelow tier n f hf df eqF) (abstractPTermVarsBelow tier n a ha da eqA)

-- | Every closed pure lambda term compiles via 'abstractPTerm' to a closed 'HTerm'.
abstractPTermClosed ::
    foreach (tier :: Tier) (e :: PTerm) (ht :: HTerm) ->
    ClosedP e ->
    abstractPTerm tier e :~: Just ht ->
    ClosedH ht
abstractPTermClosed tier e ht ce eq = abstractPTermVarsBelow tier Zero e ht ce eq

certJoinLe :: foreach (c1 :: CertTier) (c2 :: CertTier) -> TierLe (certToTier (tierJoin c1 c2)) (joinTier (certToTier c1) (certToTier c2))
certJoinLe CTierBCI _ = TLRefl
certJoinLe CTierBCK CTierBCI = TLRefl
certJoinLe CTierBCK CTierBCK = TLRefl
certJoinLe CTierBCK CTierSystemT = TLRefl
certJoinLe CTierBCK CTierBCIW = TLRefl
certJoinLe CTierBCK CTierSK = TLRefl
certJoinLe CTierSystemT CTierBCI = TLRefl
certJoinLe CTierSystemT CTierBCK = TLRefl
certJoinLe CTierSystemT CTierSystemT = TLRefl
certJoinLe CTierSystemT CTierBCIW = TLRefl
certJoinLe CTierSystemT CTierSK = TLRefl
certJoinLe CTierBCIW CTierBCI = TLRefl
certJoinLe CTierBCIW CTierBCK = TLRefl
certJoinLe CTierBCIW CTierSystemT = TLRefl
certJoinLe CTierBCIW CTierBCIW = TLRefl
certJoinLe CTierBCIW CTierSK = TLRefl
certJoinLe CTierSK CTierBCI = TLRefl
certJoinLe CTierSK CTierBCK = TLRefl
certJoinLe CTierSK CTierSystemT = TLRefl
certJoinLe CTierSK CTierBCIW = TLRefl
certJoinLe CTierSK CTierSK = TLRefl

-- | Agreement between 'InHBasis' and 'classifyHTerm' in "Data.Logic.Hilbert.OnePoint.Dependent".
inHBasisClassifyTier :: foreach (tier :: Tier) (h :: HTerm) -> InHBasis tier h -> TierLe (certToTier (classifyHTerm h)) tier
inHBasisClassifyTier tier _ IHVar = tierLeBottom tier
inHBasisClassifyTier tier _ (IHComb CIT_B) = tierLeBottom tier
inHBasisClassifyTier tier _ (IHComb CIT_C) = tierLeBottom tier
inHBasisClassifyTier tier _ (IHComb CIT_I) = tierLeBottom tier
inHBasisClassifyTier _ _ (IHComb CIT_K_BCK) = TLRefl
inHBasisClassifyTier _ _ (IHComb CIT_K_SK) = TLBCK_SK
inHBasisClassifyTier _ _ (IHComb CIT_W_BCIW) = TLRefl
inHBasisClassifyTier _ _ (IHComb CIT_W_SK) = TLBCIW_SK
inHBasisClassifyTier _ _ (IHComb CIT_S_SK) = TLRefl
inHBasisClassifyTier tier (HApp f a) (IHApp df da) =
    let leF = inHBasisClassifyTier tier f df
        leA = inHBasisClassifyTier tier a da
     in tierLeTrans
            (certJoinLe (classifyHTerm f) (classifyHTerm a))
            (tierJoinLub (certToTier (classifyHTerm f)) (certToTier (classifyHTerm a)) tier leF leA)

--------------------------------------------------------------------------------
-- Part 2: Weak-head lambda and combinator operational semantics + counterexample
--------------------------------------------------------------------------------

-- | Single-step deterministic weak-head call-by-name beta reduction on 'PTerm'.
type PWhnfStep :: PTerm -> PTerm -> Type
data PWhnfStep a b where
    PWhnfBeta :: PWhnfStep (PApp (PLam b) a) (substP Zero a b)
    PWhnfAppL :: PWhnfStep f f' -> PWhnfStep (PApp f a) (PApp f' a)

-- | Multi-step weak-head call-by-name reduction on 'PTerm'.
type PWhnfStepsTo = Star PWhnfStep

-- | Weak-head value predicate on closed 'PTerm' (a lambda abstraction).
type PWhnfVal :: PTerm -> Type
data PWhnfVal e where
    PWVLam :: PWhnfVal (PLam b)

-- | Existential witness that a 'PTerm' weak-head reduces to some lambda WHNF.
type PWhnfToLam :: PTerm -> Type
data PWhnfToLam e where
    PWhnfToLam :: foreach (b :: PTerm) -> PWhnfStepsTo e (PLam b) -> PWhnfToLam e

-- | Recover the retained right endpoint of a 'PWhnfStep'.
pWhnfStepTarget :: StepTarget PWhnfStep
pWhnfStepTarget a st = case st of
    PWhnfBeta -> case a of
        PApp f arg -> case f of
            PLam body -> Reveal (substP Zero arg body) Refl
    PWhnfAppL sf -> case a of
        PApp f arg -> case pWhnfStepTarget f sf of
            Reveal f' Refl -> Reveal (PApp f' arg) Refl

-- | Determinism of single-step weak-head beta reduction on 'PTerm'.
pWhnfStepUnique :: PWhnfStep a b1 -> PWhnfStep a b2 -> b1 :~: b2
pWhnfStepUnique PWhnfBeta PWhnfBeta = Refl
pWhnfStepUnique PWhnfBeta (PWhnfAppL sf) = case sf of {}
pWhnfStepUnique (PWhnfAppL sf) PWhnfBeta = case sf of {}
pWhnfStepUnique (PWhnfAppL s1) (PWhnfAppL s2) = case pWhnfStepUnique s1 s2 of Refl -> Refl

-- | Lift 'PWhnfStepsTo' into the function position of 'PApp'.
pWhnfStepsAppL :: PWhnfStepsTo f f' -> PWhnfStepsTo (PApp f a) (PApp f' a)
pWhnfStepsAppL StarRefl = StarRefl
pWhnfStepsAppL (StarStep s rest) = StarStep (PWhnfAppL s) (pWhnfStepsAppL rest)

-- | Lift 'PWhnfStepsTo' across a left-associated argument spine 'appSpineP'.
pWhnfStepsAppSpine :: forall f f'. foreach (as :: List PTerm) -> PWhnfStepsTo f f' -> PWhnfStepsTo (appSpineP f as) (appSpineP f' as)
pWhnfStepsAppSpine [] st = st
pWhnfStepsAppSpine (a : as) st = pWhnfStepsAppSpine as (pWhnfStepsAppL st :: PWhnfStepsTo (PApp f a) (PApp f' a))

-- | Single-step deterministic leftmost-outermost head reduction on 'HTerm'.
type HHeadStep :: HTerm -> HTerm -> Type
data HHeadStep a b where
    HHeadI :: HHeadStep (HApp HI x) x
    HHeadK :: HHeadStep (HApp (HApp HK x) y) x
    HHeadB :: HHeadStep (HApp (HApp (HApp HB f) g) x) (HApp f (HApp g x))
    HHeadC :: HHeadStep (HApp (HApp (HApp HC f) x) y) (HApp (HApp f y) x)
    HHeadW :: HHeadStep (HApp (HApp HW f) x) (HApp (HApp f x) x)
    HHeadS :: HHeadStep (HApp (HApp (HApp HS f) g) x) (HApp (HApp f x) (HApp g x))
    HHeadAppL :: HHeadStep f f' -> HHeadStep (HApp f a) (HApp f' a)

-- | Multi-step deterministic head reduction on 'HTerm'.
type HHeadStepsTo = Star HHeadStep

-- | Under-saturated combinator WHNF value (cannot take an 'HHeadStep').
type HWhnf :: HTerm -> Type
data HWhnf h where
    HW_I0 :: HWhnf HI
    HW_K0 :: HWhnf HK
    HW_K1 :: HWhnf (HApp HK x)
    HW_B0 :: HWhnf HB
    HW_B1 :: HWhnf (HApp HB f)
    HW_B2 :: HWhnf (HApp (HApp HB f) g)
    HW_C0 :: HWhnf HC
    HW_C1 :: HWhnf (HApp HC f)
    HW_C2 :: HWhnf (HApp (HApp HC f) x)
    HW_W0 :: HWhnf HW
    HW_W1 :: HWhnf (HApp HW f)
    HW_S0 :: HWhnf HS
    HW_S1 :: HWhnf (HApp HS f)
    HW_S2 :: HWhnf (HApp (HApp HS f) g)

-- | Existential witness that an 'HTerm' head-reduces to a combinator WHNF.
type HWhnfResult :: HTerm -> Type
data HWhnfResult h where
    MkHWhnfResult :: foreach (v :: HTerm) -> HHeadStepsTo h v -> HWhnf v -> HWhnfResult h

-- | Recover the retained right endpoint of an 'HHeadStep'.
hHeadStepTarget :: StepTarget HHeadStep
hHeadStepTarget a st = case st of
    HHeadI -> case a of HApp _ x -> Reveal x Refl
    HHeadK -> case a of HApp f _ -> case f of HApp _ x -> Reveal x Refl
    HHeadB -> case a of HApp f x -> case f of HApp f1 g -> case f1 of HApp _ h -> Reveal (HApp h (HApp g x)) Refl
    HHeadC -> case a of HApp f y -> case f of HApp f1 x -> case f1 of HApp _ h -> Reveal (HApp (HApp h y) x) Refl
    HHeadW -> case a of HApp f x -> case f of HApp _ h -> Reveal (HApp (HApp h x) x) Refl
    HHeadS -> case a of HApp f x -> case f of HApp f1 g -> case f1 of HApp _ h -> Reveal (HApp (HApp h x) (HApp g x)) Refl
    HHeadAppL sf -> case a of
        HApp f arg -> case hHeadStepTarget f sf of
            Reveal f' Refl -> Reveal (HApp f' arg) Refl

-- | No 'HWhnf' combinator value can take a head step.
hWhnfNoStep :: HWhnf h -> HHeadStep h h' -> Void
hWhnfNoStep HW_I0 st = case st of {}
hWhnfNoStep HW_K0 st = case st of {}
hWhnfNoStep HW_K1 (HHeadAppL st) = case st of {}
hWhnfNoStep HW_B0 st = case st of {}
hWhnfNoStep HW_B1 (HHeadAppL st) = case st of {}
hWhnfNoStep HW_B2 (HHeadAppL (HHeadAppL st)) = case st of {}
hWhnfNoStep HW_C0 st = case st of {}
hWhnfNoStep HW_C1 (HHeadAppL st) = case st of {}
hWhnfNoStep HW_C2 (HHeadAppL (HHeadAppL st)) = case st of {}
hWhnfNoStep HW_W0 st = case st of {}
hWhnfNoStep HW_W1 (HHeadAppL st) = case st of {}
hWhnfNoStep HW_S0 st = case st of {}
hWhnfNoStep HW_S1 (HHeadAppL st) = case st of {}
hWhnfNoStep HW_S2 (HHeadAppL (HHeadAppL st)) = case st of {}

-- | Determinism of single-step combinator head reduction 'HHeadStep'.
hHeadStepUnique :: HHeadStep a b1 -> HHeadStep a b2 -> b1 :~: b2
hHeadStepUnique HHeadI HHeadI = Refl
hHeadStepUnique HHeadI (HHeadAppL s) = case hWhnfNoStep HW_I0 s of {}
hHeadStepUnique (HHeadAppL s) HHeadI = case hWhnfNoStep HW_I0 s of {}
hHeadStepUnique HHeadK HHeadK = Refl
hHeadStepUnique HHeadK (HHeadAppL s) = case hWhnfNoStep HW_K1 s of {}
hHeadStepUnique (HHeadAppL s) HHeadK = case hWhnfNoStep HW_K1 s of {}
hHeadStepUnique HHeadB HHeadB = Refl
hHeadStepUnique HHeadB (HHeadAppL s) = case hWhnfNoStep HW_B2 s of {}
hHeadStepUnique (HHeadAppL s) HHeadB = case hWhnfNoStep HW_B2 s of {}
hHeadStepUnique HHeadC HHeadC = Refl
hHeadStepUnique HHeadC (HHeadAppL s) = case hWhnfNoStep HW_C2 s of {}
hHeadStepUnique (HHeadAppL s) HHeadC = case hWhnfNoStep HW_C2 s of {}
hHeadStepUnique HHeadW HHeadW = Refl
hHeadStepUnique HHeadW (HHeadAppL s) = case hWhnfNoStep HW_W1 s of {}
hHeadStepUnique (HHeadAppL s) HHeadW = case hWhnfNoStep HW_W1 s of {}
hHeadStepUnique HHeadS HHeadS = Refl
hHeadStepUnique HHeadS (HHeadAppL s) = case hWhnfNoStep HW_S2 s of {}
hHeadStepUnique (HHeadAppL s) HHeadS = case hWhnfNoStep HW_S2 s of {}
hHeadStepUnique (HHeadAppL s1) (HHeadAppL s2) = case hHeadStepUnique s1 s2 of Refl -> Refl

-- | Lift 'HHeadStepsTo' into the function position of 'HApp'.
hHeadStepsAppL :: HHeadStepsTo f f' -> HHeadStepsTo (HApp f a) (HApp f' a)
hHeadStepsAppL StarRefl = StarRefl
hHeadStepsAppL (StarStep s rest) = StarStep (HHeadAppL s) (hHeadStepsAppL rest)

-- | Lift 'HHeadStepsTo' across a left-associated argument spine 'appSpineH'.
hHeadStepsAppSpine :: forall f f'. foreach (as :: List HTerm) -> HHeadStepsTo f f' -> HHeadStepsTo (appSpineH f as) (appSpineH f' as)
hHeadStepsAppSpine [] st = st
hHeadStepsAppSpine (a : as) st = hHeadStepsAppSpine as (hHeadStepsAppL st :: HHeadStepsTo (HApp f a) (HApp f' a))

-- | Parallel substitution preserves every combinator WHNF.
hWhnfPsubst :: foreach (hs :: List HTerm) (h :: HTerm) -> HWhnf h -> HWhnf (psubstH hs h)
hWhnfPsubst _ HI HW_I0 = HW_I0
hWhnfPsubst _ HK HW_K0 = HW_K0
hWhnfPsubst _ (HApp HK _) HW_K1 = HW_K1
hWhnfPsubst _ HB HW_B0 = HW_B0
hWhnfPsubst _ (HApp HB _) HW_B1 = HW_B1
hWhnfPsubst _ (HApp (HApp HB _) _) HW_B2 = HW_B2
hWhnfPsubst _ HC HW_C0 = HW_C0
hWhnfPsubst _ (HApp HC _) HW_C1 = HW_C1
hWhnfPsubst _ (HApp (HApp HC _) _) HW_C2 = HW_C2
hWhnfPsubst _ HW HW_W0 = HW_W0
hWhnfPsubst _ (HApp HW _) HW_W1 = HW_W1
hWhnfPsubst _ HS HW_S0 = HW_S0
hWhnfPsubst _ (HApp HS _) HW_S1 = HW_S1
hWhnfPsubst _ (HApp (HApp HS _) _) HW_S2 = HW_S2

elimBothWhnf ::
    foreach (tier :: Tier) (mf :: Maybe HTerm) (ma :: Maybe HTerm) (ht :: HTerm) ->
    elimBoth tier mf ma :~: Just ht ->
    HWhnf ht
elimBothWhnf TierBCI _ _ _ eq = case eq of {}
elimBothWhnf TierBCK _ _ _ eq = case eq of {}
elimBothWhnf TierBCIW Nothing _ _ eq = case eq of {}
elimBothWhnf TierBCIW (Just _) Nothing _ eq = case eq of {}
elimBothWhnf TierBCIW (Just _) (Just _) _ Refl = HW_W1
elimBothWhnf TierSK Nothing _ _ eq = case eq of {}
elimBothWhnf TierSK (Just _) Nothing _ eq = case eq of {}
elimBothWhnf TierSK (Just _) (Just _) _ Refl = HW_S2

elimUsedWhnf ::
    foreach (tier :: Tier) (c :: Nat) (hb :: HTerm) (ht :: HTerm) ->
    elimUsed tier c hb :~: Just ht ->
    HWhnf ht
elimUsedWhnf _ _ (HVar _) _ Refl = HW_I0
elimUsedWhnf _ _ HB _ eq = case eq of {}
elimUsedWhnf _ _ HC _ eq = case eq of {}
elimUsedWhnf _ _ HI _ eq = case eq of {}
elimUsedWhnf _ _ HK _ eq = case eq of {}
elimUsedWhnf _ _ HW _ eq = case eq of {}
elimUsedWhnf _ _ HS _ eq = case eq of {}
elimUsedWhnf tier c (HApp f a) ht eq = case reveal (freeInH c f) of
    Reveal False eqFf -> case eqFf of
        Refl -> case reveal (freeInH c a) of
            Reveal False eqFa -> case eqFa of Refl -> case eq of {}
            Reveal True eqFa -> case eqFa of
                Refl -> case reveal (elimVarH tier c a) of
                    Reveal Nothing eqEa -> case eqEa of Refl -> case eq of {}
                    Reveal (Just _) eqEa -> case eqEa of
                        Refl -> case eq of Refl -> HW_B2
    Reveal True eqFf -> case eqFf of
        Refl -> case reveal (freeInH c a) of
            Reveal False eqFa -> case eqFa of
                Refl -> case reveal (elimVarH tier c f) of
                    Reveal Nothing eqEf -> case eqEf of Refl -> case eq of {}
                    Reveal (Just _) eqEf -> case eqEf of
                        Refl -> case eq of Refl -> HW_C2
            Reveal True eqFa -> case eqFa of
                Refl -> elimBothWhnf tier (elimVarH tier c f) (elimVarH tier c a) ht eq

{- | Unconditional WHNF preservation of eta-free bracket abstraction:
every result of 'elimVarH' is immediately an under-saturated combinator WHNF.
-}
elimVarWhnf ::
    foreach (tier :: Tier) (c :: Nat) (hb :: HTerm) (ht :: HTerm) ->
    elimVarH tier c hb :~: Just ht ->
    HWhnf ht
elimVarWhnf tier c hb ht eq = case reveal (freeInH c hb) of
    Reveal False eqF -> case eqF of
        Refl -> case tier of
            TierBCI -> case eq of {}
            TierBCK -> case eq of Refl -> HW_K1
            TierBCIW -> case eq of {}
            TierSK -> case eq of Refl -> HW_K1
    Reveal True eqT -> case eqT of
        Refl -> elimUsedWhnf tier c hb ht eq

-- Length-bounded combinator head reduction for structural divergence proofs.
type HHeadStepsLe :: Nat -> HTerm -> HTerm -> Type
data HHeadStepsLe k a b where
    HHLRefl :: HHeadStepsLe k a a
    HHLStep :: HHeadStep a b -> HHeadStepsLe k b c -> HHeadStepsLe (Succ k) a c

type SomeHHeadLe :: HTerm -> HTerm -> Type
data SomeHHeadLe a b where
    MkSomeHHeadLe :: foreach (k :: Nat) -> HHeadStepsLe k a b -> SomeHHeadLe a b

hHeadStepsToLe :: HHeadStepsTo a b -> SomeHHeadLe a b
hHeadStepsToLe StarRefl = MkSomeHHeadLe Zero HHLRefl
hHeadStepsToLe (StarStep s rest) = case hHeadStepsToLe rest of
    MkSomeHHeadLe k lrest -> MkSomeHHeadLe (Succ k) (HHLStep s lrest)

hhlWeaken :: HHeadStepsLe k a b -> HHeadStepsLe (Succ k) a b
hhlWeaken HHLRefl = HHLRefl
hhlWeaken (HHLStep s rest) = HHLStep s (hhlWeaken rest)

hHeadStepPeelLe :: HHeadStep a b -> HHeadStepsLe (Succ k) a v -> HWhnf v -> HHeadStepsLe k b v
hHeadStepPeelLe s HHLRefl wv = case hWhnfNoStep wv s of {}
hHeadStepPeelLe s (HHLStep s' rest) _ = case hHeadStepUnique s s' of Refl -> rest

hHeadStepPeelSame :: HHeadStep a b -> HHeadStepsLe k a v -> HWhnf v -> HHeadStepsLe k b v
hHeadStepPeelSame s HHLRefl wv = case hWhnfNoStep wv s of {}
hHeadStepPeelSame s (HHLStep s' rest) _ = case hHeadStepUnique s s' of Refl -> hhlWeaken rest

hHeadStepsPeelSame :: HHeadStepsTo a b -> HHeadStepsLe k a v -> HWhnf v -> HHeadStepsLe k b v
hHeadStepsPeelSame StarRefl le _ = le
hHeadStepsPeelSame (StarStep s rest) le wv = hHeadStepsPeelSame rest (hHeadStepPeelSame s le wv) wv

hOmegaBCIWArgDiv ::
    foreach (k :: Nat) (x :: HTerm) (v :: HTerm) ->
    HHeadStepsTo x (exampleHTerm EH_DeltaBCIW) ->
    HHeadStepsLe k (HApp (exampleHTerm EH_DeltaBCIW) x) v ->
    HWhnf v ->
    Void
hOmegaBCIWArgDiv Zero _ _ _ HHLRefl wv = case wv of {}
hOmegaBCIWArgDiv (Succ k) x v sx le wv =
    let le1 = hHeadStepPeelLe HHeadW le wv
        stRest ::
            HHeadStepsTo
                (HApp (HApp (HApp (HApp HC (HApp (HApp HB HB) HI)) HI) x) x)
                (HApp (exampleHTerm EH_DeltaBCIW) (HApp HI x))
        stRest =
            StarStep
                (HHeadAppL HHeadC)
                ( StarStep
                    (HHeadAppL (HHeadAppL HHeadB))
                    ( StarStep
                        HHeadB
                        (StarStep (HHeadAppL HHeadI) (hHeadStepsAppL sx))
                    )
                )
        leNext = hHeadStepsPeelSame stRest le1 wv
     in hOmegaBCIWArgDiv k (HApp HI x) v (StarStep HHeadI sx) leNext wv

-- | Eta-contracted 'omegaHBCIW' diverges under deterministic combinator head reduction.
hOmegaBCIWDiverges :: foreach (v :: HTerm) -> HHeadStepsTo (exampleHTerm EH_OmegaBCIW) v -> HWhnf v -> Void
hOmegaBCIWDiverges v st wv = case hHeadStepsToLe st of
    MkSomeHHeadLe k le -> hOmegaBCIWArgDiv k (exampleHTerm EH_DeltaBCIW) v StarRefl le wv

hOmegaSKArgDiv ::
    foreach (k :: Nat) (x :: HTerm) (v :: HTerm) ->
    HHeadStepsTo x (exampleHTerm EH_DeltaSK) ->
    HHeadStepsLe k (HApp (exampleHTerm EH_DeltaSK) x) v ->
    HWhnf v ->
    Void
hOmegaSKArgDiv Zero _ _ _ HHLRefl wv = case wv of {}
hOmegaSKArgDiv (Succ k) x v sx le wv =
    let le1 = hHeadStepPeelLe HHeadS le wv
        stRest :: HHeadStepsTo (HApp (HApp HI x) (HApp HI x)) (HApp (exampleHTerm EH_DeltaSK) (HApp HI x))
        stRest = StarStep (HHeadAppL HHeadI) (hHeadStepsAppL sx)
        leNext = hHeadStepsPeelSame stRest le1 wv
     in hOmegaSKArgDiv k (HApp HI x) v (StarStep HHeadI sx) leNext wv

-- | Eta-contracted 'omegaHSK' diverges under deterministic combinator head reduction.
hOmegaSKDiverges :: foreach (v :: HTerm) -> HHeadStepsTo (exampleHTerm EH_OmegaSK) v -> HWhnf v -> Void
hOmegaSKDiverges v st wv = case hHeadStepsToLe st of
    MkSomeHHeadLe k le -> hOmegaSKArgDiv k (exampleHTerm EH_DeltaSK) v StarRefl le wv

-- | Eta-free 'abstractPTerm TierBCIW etaOmegaP' compiles directly to WHNF @B omegaHBCIW I@ (contrast 'hOmegaBCIWDiverges').
etaOmegaWhnfPreservedBCIW :: HWhnf (HApp (HApp HB (exampleHTerm EH_OmegaBCIW)) HI)
etaOmegaWhnfPreservedBCIW =
    elimVarWhnf
        TierBCIW
        Zero
        (HApp (exampleHTerm EH_OmegaBCIW) (HVar Zero))
        (HApp (HApp HB (exampleHTerm EH_OmegaBCIW)) HI)
        Refl

-- | Eta-free 'abstractPTerm TierSK etaOmegaP' compiles directly to WHNF @B omegaHSK I@ (contrast 'hOmegaSKDiverges').
etaOmegaWhnfPreservedSK :: HWhnf (HApp (HApp HB (exampleHTerm EH_OmegaSK)) HI)
etaOmegaWhnfPreservedSK =
    elimVarWhnf
        TierSK
        Zero
        (HApp (exampleHTerm EH_OmegaSK) (HVar Zero))
        (HApp (HApp HB (exampleHTerm EH_OmegaSK)) HI)
        Refl

-- | Eta-free 'abstractPTerm TierBCIW linearEtaOmegaP' head-reduces in two steps to WHNF @B (I omegaHBCIW) I@.
linearEtaOmegaWhnfPreservedBCIW ::
    HWhnfResult (HApp (HApp (HApp HC (HApp (HApp HB HB) HI)) HI) (exampleHTerm EH_OmegaBCIW))
linearEtaOmegaWhnfPreservedBCIW =
    MkHWhnfResult
        (HApp (HApp HB (HApp HI (exampleHTerm EH_OmegaBCIW))) HI)
        (StarStep HHeadC (StarStep (HHeadAppL HHeadB) StarRefl))
        HW_B2

--------------------------------------------------------------------------------
-- Part 3: Layer 1 forward WHNF-preserving bracket-abstraction simulation
--------------------------------------------------------------------------------

-- | Forward head-preserving combinator refinement (zero backward conversion steps).
type HRef :: HTerm -> HTerm -> Type
data HRef h1 h2 where
    HRRefl :: HRef h h
    HRApp :: HRef f1 f2 -> HRef a1 a2 -> HRef (HApp f1 a1) (HApp f2 a2)
    HRHead :: Is h' -> HHeadStepsTo h1 h' -> HRef h' h2 -> HRef h1 h2

-- | Head-variable preservation along 'HRef'.
hrefVar :: HRef h (HVar x) -> HHeadStepsTo h (HVar x)
hrefVar HRRefl = StarRefl
hrefVar (HRHead _ st r) = starTrans st (hrefVar r)

hrefI :: HRef h HI -> HHeadStepsTo h HI
hrefI HRRefl = StarRefl
hrefI (HRHead _ st r) = starTrans st (hrefI r)

hrefK :: HRef h HK -> HHeadStepsTo h HK
hrefK HRRefl = StarRefl
hrefK (HRHead _ st r) = starTrans st (hrefK r)

hrefB :: HRef h HB -> HHeadStepsTo h HB
hrefB HRRefl = StarRefl
hrefB (HRHead _ st r) = starTrans st (hrefB r)

hrefC :: HRef h HC -> HHeadStepsTo h HC
hrefC HRRefl = StarRefl
hrefC (HRHead _ st r) = starTrans st (hrefC r)

hrefW :: HRef h HW -> HHeadStepsTo h HW
hrefW HRRefl = StarRefl
hrefW (HRHead _ st r) = starTrans st (hrefW r)

hrefS :: HRef h HS -> HHeadStepsTo h HS
hrefS HRRefl = StarRefl
hrefS (HRHead _ st r) = starTrans st (hrefS r)

-- | Result of inverting 'HRef' against an application target @HApp f2 a2@.
type HRefAppInv :: HTerm -> HTerm -> HTerm -> Type
data HRefAppInv f2 a2 h1 where
    MkHRefAppInv ::
        foreach (f1 :: HTerm) (a1 :: HTerm) ->
        HHeadStepsTo h1 (HApp f1 a1) ->
        HRef f1 f2 ->
        HRef a1 a2 ->
        HRefAppInv f2 a2 h1

hrefAppInv :: foreach (h1 :: HTerm) (f2 :: HTerm) (a2 :: HTerm) -> HRef h1 (HApp f2 a2) -> HRefAppInv f2 a2 h1
hrefAppInv _ f2 a2 HRRefl = MkHRefAppInv f2 a2 StarRefl HRRefl HRRefl
hrefAppInv (HApp f1 a1) _ _ (HRApp rf ra) = MkHRefAppInv f1 a1 StarRefl rf ra
hrefAppInv _ f2 a2 (HRHead (Is h') st r) = case hrefAppInv h' f2 a2 r of
    MkHRefAppInv f1 a1 st1 rf ra -> MkHRefAppInv f1 a1 (starTrans st st1) rf ra

-- | 'HRef' preserves every combinator WHNF via pure forward head reduction.
hrefWhnf :: foreach (h1 :: HTerm) (h2 :: HTerm) -> HRef h1 h2 -> HWhnf h2 -> HWhnfResult h1
hrefWhnf _ HI r HW_I0 = MkHWhnfResult HI (hrefI r) HW_I0
hrefWhnf _ HK r HW_K0 = MkHWhnfResult HK (hrefK r) HW_K0
hrefWhnf h1 (HApp HK x2) r HW_K1 = case hrefAppInv h1 HK x2 r of
    MkHRefAppInv _ x1 st1 rf _ ->
        MkHWhnfResult (HApp HK x1) (starTrans st1 (hHeadStepsAppL (hrefK rf))) HW_K1
hrefWhnf _ HB r HW_B0 = MkHWhnfResult HB (hrefB r) HW_B0
hrefWhnf h1 (HApp HB f2) r HW_B1 = case hrefAppInv h1 HB f2 r of
    MkHRefAppInv _ f1 st1 rf _ ->
        MkHWhnfResult (HApp HB f1) (starTrans st1 (hHeadStepsAppL (hrefB rf))) HW_B1
hrefWhnf h1 (HApp (HApp HB f2) g2) r HW_B2 = case hrefAppInv h1 (HApp HB f2) g2 r of
    MkHRefAppInv fg1 g1 st1 rfg _ -> case hrefAppInv fg1 HB f2 rfg of
        MkHRefAppInv _ f1 st2 rf _ ->
            MkHWhnfResult
                (HApp (HApp HB f1) g1)
                (starTrans st1 (hHeadStepsAppL (starTrans st2 (hHeadStepsAppL (hrefB rf)))))
                HW_B2
hrefWhnf _ HC r HW_C0 = MkHWhnfResult HC (hrefC r) HW_C0
hrefWhnf h1 (HApp HC f2) r HW_C1 = case hrefAppInv h1 HC f2 r of
    MkHRefAppInv _ f1 st1 rf _ ->
        MkHWhnfResult (HApp HC f1) (starTrans st1 (hHeadStepsAppL (hrefC rf))) HW_C1
hrefWhnf h1 (HApp (HApp HC f2) x2) r HW_C2 = case hrefAppInv h1 (HApp HC f2) x2 r of
    MkHRefAppInv fx1 x1 st1 rfx _ -> case hrefAppInv fx1 HC f2 rfx of
        MkHRefAppInv _ f1 st2 rf _ ->
            MkHWhnfResult
                (HApp (HApp HC f1) x1)
                (starTrans st1 (hHeadStepsAppL (starTrans st2 (hHeadStepsAppL (hrefC rf)))))
                HW_C2
hrefWhnf _ HW r HW_W0 = MkHWhnfResult HW (hrefW r) HW_W0
hrefWhnf h1 (HApp HW f2) r HW_W1 = case hrefAppInv h1 HW f2 r of
    MkHRefAppInv _ f1 st1 rf _ ->
        MkHWhnfResult (HApp HW f1) (starTrans st1 (hHeadStepsAppL (hrefW rf))) HW_W1
hrefWhnf _ HS r HW_S0 = MkHWhnfResult HS (hrefS r) HW_S0
hrefWhnf h1 (HApp HS f2) r HW_S1 = case hrefAppInv h1 HS f2 r of
    MkHRefAppInv _ f1 st1 rf _ ->
        MkHWhnfResult (HApp HS f1) (starTrans st1 (hHeadStepsAppL (hrefS rf))) HW_S1
hrefWhnf h1 (HApp (HApp HS f2) g2) r HW_S2 = case hrefAppInv h1 (HApp HS f2) g2 r of
    MkHRefAppInv fg1 g1 st1 rfg _ -> case hrefAppInv fg1 HS f2 rfg of
        MkHRefAppInv _ f1 st2 rf _ ->
            MkHWhnfResult
                (HApp (HApp HS f1) g1)
                (starTrans st1 (hHeadStepsAppL (starTrans st2 (hHeadStepsAppL (hrefS rf)))))
                HW_S2

-- | Single-step forward head simulation for 'HRef'.
hrefStep :: foreach (h1 :: HTerm) (h2 :: HTerm) -> HRef h1 h2 -> HHeadStep h2 h2' -> HRef h1 h2'
hrefStep h1 (HApp HI x2) r HHeadI = case hrefAppInv h1 HI x2 r of
    MkHRefAppInv _ x1 st1 rI rx ->
        HRHead (Is x1) (starTrans st1 (starTrans (hHeadStepsAppL (hrefI rI)) (starSingle HHeadI))) rx
hrefStep h1 (HApp (HApp HK x2) y2) r HHeadK = case hrefAppInv h1 (HApp HK x2) y2 r of
    MkHRefAppInv kx1 _ st1 rkx _ -> case hrefAppInv kx1 HK x2 rkx of
        MkHRefAppInv _ x1 st2 rK rx ->
            HRHead
                (Is x1)
                (starTrans st1 (starTrans (hHeadStepsAppL (starTrans st2 (hHeadStepsAppL (hrefK rK)))) (starSingle HHeadK)))
                rx
hrefStep h1 (HApp (HApp (HApp HB f2) g2) x2) r HHeadB = case hrefAppInv h1 (HApp (HApp HB f2) g2) x2 r of
    MkHRefAppInv bfg1 x1 st1 rbfg rx -> case hrefAppInv bfg1 (HApp HB f2) g2 rbfg of
        MkHRefAppInv bf1 g1 st2 rbf rg -> case hrefAppInv bf1 HB f2 rbf of
            MkHRefAppInv _ f1 st3 rB rf ->
                let stHead =
                        starTrans
                            st1
                            ( starTrans
                                (hHeadStepsAppL (starTrans st2 (hHeadStepsAppL (starTrans st3 (hHeadStepsAppL (hrefB rB))))))
                                (starSingle HHeadB)
                            )
                 in HRHead (Is (HApp f1 (HApp g1 x1))) stHead (HRApp rf (HRApp rg rx))
hrefStep h1 (HApp (HApp (HApp HC f2) x2) y2) r HHeadC = case hrefAppInv h1 (HApp (HApp HC f2) x2) y2 r of
    MkHRefAppInv cfx1 y1 st1 rcfx ry -> case hrefAppInv cfx1 (HApp HC f2) x2 rcfx of
        MkHRefAppInv cf1 x1 st2 rcf rx -> case hrefAppInv cf1 HC f2 rcf of
            MkHRefAppInv _ f1 st3 rC rf ->
                let stHead =
                        starTrans
                            st1
                            ( starTrans
                                (hHeadStepsAppL (starTrans st2 (hHeadStepsAppL (starTrans st3 (hHeadStepsAppL (hrefC rC))))))
                                (starSingle HHeadC)
                            )
                 in HRHead (Is (HApp (HApp f1 y1) x1)) stHead (HRApp (HRApp rf ry) rx)
hrefStep h1 (HApp (HApp HW f2) x2) r HHeadW = case hrefAppInv h1 (HApp HW f2) x2 r of
    MkHRefAppInv wf1 x1 st1 rwf rx -> case hrefAppInv wf1 HW f2 rwf of
        MkHRefAppInv _ f1 st2 rW rf ->
            let stHead =
                    starTrans
                        st1
                        ( starTrans
                            (hHeadStepsAppL (starTrans st2 (hHeadStepsAppL (hrefW rW))))
                            (starSingle HHeadW)
                        )
             in HRHead (Is (HApp (HApp f1 x1) x1)) stHead (HRApp (HRApp rf rx) rx)
hrefStep h1 (HApp (HApp (HApp HS f2) g2) x2) r HHeadS = case hrefAppInv h1 (HApp (HApp HS f2) g2) x2 r of
    MkHRefAppInv sfg1 x1 st1 rsfg rx -> case hrefAppInv sfg1 (HApp HS f2) g2 rsfg of
        MkHRefAppInv sf1 g1 st2 rsf rg -> case hrefAppInv sf1 HS f2 rsf of
            MkHRefAppInv _ f1 st3 rS rf ->
                let stHead =
                        starTrans
                            st1
                            ( starTrans
                                (hHeadStepsAppL (starTrans st2 (hHeadStepsAppL (starTrans st3 (hHeadStepsAppL (hrefS rS))))))
                                (starSingle HHeadS)
                            )
                 in HRHead (Is (HApp (HApp f1 x1) (HApp g1 x1))) stHead (HRApp (HRApp rf rx) (HRApp rg rx))
hrefStep h1 (HApp f2 a2) r (HHeadAppL sf) = case hrefAppInv h1 f2 a2 r of
    MkHRefAppInv f1 a1 st1 rf ra -> case hHeadStepTarget f2 sf of
        Reveal _ Refl -> HRHead (Is (HApp f1 a1)) st1 (HRApp (hrefStep f1 f2 rf sf) ra)

-- | Multi-step forward head simulation for 'HRef'.
hrefSteps :: foreach (h1 :: HTerm) (h2 :: HTerm) -> HRef h1 h2 -> HHeadStepsTo h2 h3 -> HRef h1 h3
hrefSteps _ _ r StarRefl = r
hrefSteps h1 h2 r (StarStep s rest) = case hHeadStepTarget h2 s of
    Reveal mid Refl -> hrefSteps h1 mid (hrefStep h1 h2 r s) rest

-- | Unshifting an unused variable @Zero@ agrees with extending the parallel substitution environment.
psubstHUnshift ::
    foreach (h :: HTerm) (ha :: HTerm) (hs :: List HTerm) ->
    freeInH Zero h :~: False ->
    psubstH hs (unshiftH Zero h) :~: psubstH (ha : hs) h
psubstHUnshift (HVar Zero) _ _ eq = case eq of {}
psubstHUnshift (HVar (Succ _)) _ _ _ = Refl
psubstHUnshift HB _ _ _ = Refl
psubstHUnshift HC _ _ _ = Refl
psubstHUnshift HI _ _ _ = Refl
psubstHUnshift HK _ _ _ = Refl
psubstHUnshift HW _ _ _ = Refl
psubstHUnshift HS _ _ _ = Refl
psubstHUnshift (HApp f a) ha hs eq =
    case psubstHUnshift f ha hs (orBoolFalseL (freeInH Zero f) (freeInH Zero a) eq) of
        Refl -> case psubstHUnshift a ha hs (orBoolFalseR (freeInH Zero f) (freeInH Zero a) eq) of
            Refl -> Refl

-- | Parallel substitution with the empty environment is the identity on 'HTerm'.
psubstHNil :: foreach (h :: HTerm) -> psubstH [] h :~: h
psubstHNil (HVar _) = Refl
psubstHNil HB = Refl
psubstHNil HC = Refl
psubstHNil HI = Refl
psubstHNil HK = Refl
psubstHNil HW = Refl
psubstHNil HS = Refl
psubstHNil (HApp f a) = case psubstHNil f of
    Refl -> case psubstHNil a of Refl -> Refl

elimBothNothingRef ::
    foreach (tier :: Tier) (ma :: Maybe HTerm) ->
    elimBoth tier Nothing ma :~: Just ht ->
    HRef h1 h2
elimBothNothingRef TierBCI _ eq = case eq of {}
elimBothNothingRef TierBCK _ eq = case eq of {}
elimBothNothingRef TierBCIW _ eq = case eq of {}
elimBothNothingRef TierSK _ eq = case eq of {}

elimBothJustNothingRef ::
    foreach (tier :: Tier) (f' :: HTerm) ->
    elimBoth tier (Just f') Nothing :~: Just ht ->
    HRef h1 h2
elimBothJustNothingRef TierBCI _ eq = case eq of {}
elimBothJustNothingRef TierBCK _ eq = case eq of {}
elimBothJustNothingRef TierBCIW _ eq = case eq of {}
elimBothJustNothingRef TierSK _ eq = case eq of {}

elimBothJustJustRef ::
    foreach (tier :: Tier) (hs :: List HTerm) (f' :: HTerm) (a' :: HTerm) (ht :: HTerm) (ha :: HTerm) ->
    HRef (HApp (psubstH hs f') ha) f2 ->
    HRef (HApp (psubstH hs a') ha) a2 ->
    elimBoth tier (Just f') (Just a') :~: Just ht ->
    HRef (HApp (psubstH hs ht) ha) (HApp f2 a2)
elimBothJustJustRef TierBCI _ _ _ _ _ _ _ eq = case eq of {}
elimBothJustJustRef TierBCK _ _ _ _ _ _ _ eq = case eq of {}
elimBothJustJustRef TierBCIW hs f' a' _ ha rf ra Refl =
    let ef = psubstH hs f'
        ea = psubstH hs a'
        steps4 =
            StarStep
                HHeadW
                ( StarStep
                    (HHeadAppL HHeadC)
                    ( StarStep
                        (HHeadAppL (HHeadAppL HHeadB))
                        (StarStep HHeadB StarRefl)
                    )
                )
     in HRHead (Is (HApp (HApp ef ha) (HApp ea ha))) steps4 (HRApp rf ra)
elimBothJustJustRef TierSK hs f' a' _ ha rf ra Refl =
    HRHead (Is (HApp (HApp (psubstH hs f') ha) (HApp (psubstH hs a') ha))) (starSingle HHeadS) (HRApp rf ra)

elimBothRef ::
    foreach (tier :: Tier) (hs :: List HTerm) (f :: HTerm) (a :: HTerm) (ht :: HTerm) (ha :: HTerm) ->
    elimBoth tier (elimVarH tier Zero f) (elimVarH tier Zero a) :~: Just ht ->
    HRef (HApp (psubstH hs ht) ha) (HApp (psubstH (ha : hs) f) (psubstH (ha : hs) a))
elimBothRef tier hs f a ht ha eq = case reveal (elimVarH tier Zero f) of
    Reveal Nothing eqEf -> case eqEf of
        Refl -> elimBothNothingRef tier (elimVarH tier Zero a) eq
    Reveal (Just f') eqEf -> case eqEf of
        Refl -> case reveal (elimVarH tier Zero a) of
            Reveal Nothing eqEa -> case eqEa of
                Refl -> elimBothJustNothingRef tier f' eq
            Reveal (Just a') eqEa -> case eqEa of
                Refl ->
                    elimBothJustJustRef
                        tier
                        hs
                        f'
                        a'
                        ht
                        ha
                        (elimVarRef tier hs f f' ha eqEf)
                        (elimVarRef tier hs a a' ha eqEa)
                        eq

elimUsedRef ::
    foreach (tier :: Tier) (hs :: List HTerm) (hb :: HTerm) (ht :: HTerm) (ha :: HTerm) ->
    freeInH Zero hb :~: True ->
    elimUsed tier Zero hb :~: Just ht ->
    HRef (HApp (psubstH hs ht) ha) (psubstH (ha : hs) hb)
elimUsedRef _ _ (HVar x) _ ha eqT eq = case x of
    Zero -> case eq of
        Refl -> HRHead (Is ha) (starSingle HHeadI) HRRefl
    Succ _ -> case eqT of {}
elimUsedRef _ _ HB _ _ _ eq = case eq of {}
elimUsedRef _ _ HC _ _ _ eq = case eq of {}
elimUsedRef _ _ HI _ _ _ eq = case eq of {}
elimUsedRef _ _ HK _ _ _ eq = case eq of {}
elimUsedRef _ _ HW _ _ _ eq = case eq of {}
elimUsedRef _ _ HS _ _ _ eq = case eq of {}
elimUsedRef tier hs (HApp f a) ht ha _ eq = case reveal (freeInH Zero f) of
    Reveal False eqFf -> case eqFf of
        Refl -> case reveal (freeInH Zero a) of
            Reveal False eqFa -> case eqFa of Refl -> case eq of {}
            Reveal True eqFa -> case eqFa of
                Refl -> case reveal (elimVarH tier Zero a) of
                    Reveal Nothing eqEa -> case eqEa of Refl -> case eq of {}
                    Reveal (Just a') eqEa -> case eqEa of
                        Refl -> case eq of
                            Refl -> case psubstHUnshift f ha hs eqFf of
                                Refl ->
                                    HRHead
                                        (Is (HApp (psubstH hs (unshiftH Zero f)) (HApp (psubstH hs a') ha)))
                                        (starSingle HHeadB)
                                        (HRApp HRRefl (elimVarRef tier hs a a' ha eqEa))
    Reveal True eqFf -> case eqFf of
        Refl -> case reveal (freeInH Zero a) of
            Reveal False eqFa -> case eqFa of
                Refl -> case reveal (elimVarH tier Zero f) of
                    Reveal Nothing eqEf -> case eqEf of Refl -> case eq of {}
                    Reveal (Just f') eqEf -> case eqEf of
                        Refl -> case eq of
                            Refl -> case psubstHUnshift a ha hs eqFa of
                                Refl ->
                                    HRHead
                                        (Is (HApp (HApp (psubstH hs f') ha) (psubstH hs (unshiftH Zero a))))
                                        (starSingle HHeadC)
                                        (HRApp (elimVarRef tier hs f f' ha eqEf) HRRefl)
            Reveal True eqFa -> case eqFa of
                Refl -> elimBothRef tier hs f a ht ha eq

{- | Forward head-preserving beta-law for 'elimVarH' across all four substructural tiers.
Uses only forward 'HHeadStepsTo' inside 'HRef' (zero backward conversion steps).
-}
elimVarRef ::
    foreach (tier :: Tier) (hs :: List HTerm) (hb :: HTerm) (ht :: HTerm) (ha :: HTerm) ->
    elimVarH tier Zero hb :~: Just ht ->
    HRef (HApp (psubstH hs ht) ha) (psubstH (ha : hs) hb)
elimVarRef tier hs hb ht ha eq = case reveal (freeInH Zero hb) of
    Reveal False eqF -> case eqF of
        Refl -> case psubstHUnshift hb ha hs eqF of
            Refl -> case tier of
                TierBCI -> case eq of {}
                TierBCK -> case eq of
                    Refl -> HRHead (Is (psubstH hs (unshiftH Zero hb))) (starSingle HHeadK) HRRefl
                TierBCIW -> case eq of {}
                TierSK -> case eq of
                    Refl -> HRHead (Is (psubstH hs (unshiftH Zero hb))) (starSingle HHeadK) HRRefl
    Reveal True eqT -> elimUsedRef tier hs hb ht ha eqT (case eqT of Refl -> eq)

-- Standard de Bruijn shifting and substitution lemmas for PTerm (mirroring Data.Combinator.Scott).
shiftShiftP ::
    foreach (c :: Nat) (d :: Nat) (t :: PTerm) ->
    LE c d ->
    shiftP c (shiftP d t) :~: shiftP (Succ d) (shiftP c t)
shiftShiftP _ _ (PVar x) le = case shiftVarShiftVarE le x of Refl -> Refl
shiftShiftP c d (PLam b) le = cong PLam (shiftShiftP (Succ c) (Succ d) b (LESucc le))
shiftShiftP c d (PApp f a) le = case shiftShiftP c d f le of
    Refl -> case shiftShiftP c d a le of Refl -> Refl

substShiftP :: foreach (c :: Nat) (s :: PTerm) (t :: PTerm) -> substP c s (shiftP c t) :~: t
substShiftP c _ (PVar x) = case thickShiftVar c x of Refl -> Refl
substShiftP c s (PLam b) = cong PLam (substShiftP (Succ c) (shiftP Zero s) b)
substShiftP c s (PApp f a) = case substShiftP c s f of
    Refl -> case substShiftP c s a of Refl -> Refl

shiftSubstP ::
    foreach (c :: Nat) (d :: Nat) (s :: PTerm) (t :: PTerm) ->
    LE c d ->
    shiftP c (substP d s t) :~: substP (Succ d) (shiftP c s) (shiftP c t)
shiftSubstP c d _ (PVar x) le = case tri x d of
    TriLt lt -> case thickLt d x lt of
        Refl -> case tri x c of
            TriLt lt1 -> case shiftVarLt c x lt1 of
                Refl -> case thickLt (Succ d) x (leSuccR lt) of Refl -> Refl
            TriEq Refl -> case shiftVarGe c c (leRefl' c) of
                Refl -> case thickLt (Succ d) (Succ c) (LESucc lt) of Refl -> Refl
            TriGt y Refl le1 -> case shiftVarGe c (Succ y) (leSuccR le1) of
                Refl -> case thickLt (Succ d) (Succ (Succ y)) (LESucc lt) of Refl -> Refl
    TriEq Refl -> case thickEq d of
        Refl -> case shiftVarGe c d le of
            Refl -> case thickEq (Succ d) of Refl -> Refl
    TriGt y Refl le2 -> case thickGt d y le2 of
        Refl -> case shiftVarGe c y (leTrans le le2) of
            Refl -> case shiftVarGe c (Succ y) (leSuccR (leTrans le le2)) of
                Refl -> case thickGt (Succ d) (Succ y) (LESucc le2) of Refl -> Refl
shiftSubstP c d s (PLam b) le = case shiftShiftP Zero c s LEZero of
    Refl -> cong PLam (shiftSubstP (Succ c) (Succ d) (shiftP Zero s) b (LESucc le))
shiftSubstP c d s (PApp f a) le = case shiftSubstP c d s f le of
    Refl -> case shiftSubstP c d s a le of Refl -> Refl

shiftSubstPGe ::
    foreach (c :: Nat) (d :: Nat) (s :: PTerm) (t :: PTerm) ->
    LE d c ->
    shiftP c (substP d s t) :~: substP d (shiftP c s) (shiftP (Succ c) t)
shiftSubstPGe c d _ (PVar x) le = case tri x d of
    TriLt lt -> case thickLt d x lt of
        Refl ->
            let lt2 = ltLeTrans lt le
             in case shiftVarLt c x lt2 of
                    Refl -> case shiftVarLt (Succ c) x (leSuccR lt2) of
                        Refl -> case thickLt d x lt of Refl -> Refl
    TriEq Refl -> case thickEq d of
        Refl -> case shiftVarLt (Succ c) d (LESucc le) of
            Refl -> case thickEq d of Refl -> Refl
    TriGt y Refl le1 -> case thickGt d y le1 of
        Refl -> case tri y c of
            TriLt lt2 -> case shiftVarLt c y lt2 of
                Refl -> case shiftVarLt (Succ c) (Succ y) (LESucc lt2) of
                    Refl -> case thickGt d y le1 of Refl -> Refl
            TriEq Refl -> case shiftVarGe c c (leRefl' c) of
                Refl -> case shiftVarGe (Succ c) (Succ c) (leRefl' (Succ c)) of
                    Refl -> case thickGt d (Succ c) (leSuccR le1) of Refl -> Refl
            TriGt z Refl le2 -> case shiftVarGe c (Succ z) (leSuccR le2) of
                Refl -> case shiftVarGe (Succ c) (Succ (Succ z)) (LESucc (leSuccR le2)) of
                    Refl -> case thickGt d (Succ (Succ z)) (leSuccR le1) of Refl -> Refl
shiftSubstPGe c d s (PLam b) le = case shiftShiftP Zero c s LEZero of
    Refl -> cong PLam (shiftSubstPGe (Succ c) (Succ d) (shiftP Zero s) b (LESucc le))
shiftSubstPGe c d s (PApp f a) le = case shiftSubstPGe c d s f le of
    Refl -> case shiftSubstPGe c d s a le of Refl -> Refl

leRefl' :: foreach (n :: Nat) -> LE n n
leRefl' Zero = LEZero
leRefl' (Succ n) = LESucc (leRefl' n)

substSubstP ::
    foreach (c :: Nat) (d :: Nat) (s1 :: PTerm) (s2 :: PTerm) (t :: PTerm) ->
    LE c d ->
    substP c (substP d s2 s1) (substP (Succ d) (shiftP c s2) t) :~: substP d s2 (substP c s1 t)
substSubstP c d s1 s2 (PVar x) le = case tri x c of
    TriLt lt -> case thickLt c x lt of
        Refl ->
            let lt2 = ltLeTrans lt le
             in case thickLt d x lt2 of
                    Refl -> case thickLt (Succ d) x (leSuccR lt2) of
                        Refl -> case thickLt c x lt of Refl -> Refl
    TriEq Refl -> case thickEq c of
        Refl -> case thickLt (Succ d) c (LESucc le) of
            Refl -> case thickEq c of Refl -> Refl
    TriGt y Refl le1 -> case thickGt c y le1 of
        Refl -> case tri y d of
            TriLt lt2 -> case thickLt d y lt2 of
                Refl -> case thickLt (Succ d) (Succ y) (LESucc lt2) of
                    Refl -> case thickGt c y le1 of Refl -> Refl
            TriEq Refl -> case thickEq d of
                Refl -> case thickEq (Succ d) of
                    Refl -> substShiftP c (substP d s2 s1) s2
            TriGt z Refl le2 -> case thickGt d z le2 of
                Refl -> case thickGt (Succ d) (Succ z) (LESucc le2) of
                    Refl -> case thickGt c z (leTrans le le2) of Refl -> Refl
substSubstP c d s1 s2 (PLam b) le =
    case shiftSubstP Zero d s2 s1 LEZero of
        Refl -> case shiftShiftP Zero c s2 LEZero of
            Refl ->
                cong
                    PLam
                    (substSubstP (Succ c) (Succ d) (shiftP Zero s1) (shiftP Zero s2) b (LESucc le))
substSubstP c d s1 s2 (PApp f a) le = case substSubstP c d s1 s2 f le of
    Refl -> case substSubstP c d s1 s2 a le of Refl -> Refl

plusSuccR' :: foreach (a :: Nat) (b :: Nat) -> plus a (Succ b) :~: Succ (plus a b)
plusSuccR' Zero _ = Refl
plusSuccR' (Succ a) b = cong Succ (plusSuccR' a b)

lookupAtDepthPNilAux ::
    foreach (d :: Nat) (u :: Nat) (x :: Nat) ->
    lookupAtDepthP (plus d u) (plus d x) [] u x :~: PVar (plus d x)
lookupAtDepthPNilAux d Zero _ = case plusZero d of Refl -> Refl
lookupAtDepthPNilAux _ (Succ _) Zero = Refl
lookupAtDepthPNilAux d (Succ u) (Succ x) =
    case plusSuccR' d u of
        Refl -> case plusSuccR' d x of
            Refl -> lookupAtDepthPNilAux (Succ d) u x

-- | Parallel substitution with the empty environment is the identity on 'PTerm'.
psubstPNil :: foreach (u :: Nat) (t :: PTerm) -> psubstP u [] t :~: t
psubstPNil u (PVar x) = lookupAtDepthPNilAux Zero u x
psubstPNil u (PLam b) = cong PLam (psubstPNil (Succ u) b)
psubstPNil u (PApp f a) = case psubstPNil u f of
    Refl -> case psubstPNil u a of Refl -> Refl

substLookupTailPCons ::
    foreach (u :: Nat) (a :: PTerm) (es :: List PTerm) (r :: Nat) ->
    substP u (shiftPN u a) (lookupTailP (Succ u) es r) :~: lookupTailP u es r
substLookupTailPCons u _ [] r = case thickGt u (plus u r) (leAddRF' u r) of Refl -> Refl
substLookupTailPCons u a (e : _) Zero =
    case shiftPShiftPN u e of
        Refl -> substShiftP u (shiftPN u a) (shiftPN u e)
substLookupTailPCons u a (_ : es) (Succ j) = substLookupTailPCons u a es j

leAddRF' :: foreach (a :: Nat) (b :: Nat) -> LE a (plus a b)
leAddRF' Zero _ = LEZero
leAddRF' (Succ a) b = LESucc (leAddRF' a b)

shiftPShiftPN :: foreach (k :: Nat) (t :: PTerm) -> shiftP Zero (shiftPN k t) :~: shiftP k (shiftPN k t)
shiftPShiftPN Zero _ = Refl
shiftPShiftPN (Succ k) t = case shiftPShiftPN k t of
    Refl -> shiftShiftP Zero k (shiftPN k t) LEZero

psubstPConsVar ::
    foreach (u :: Nat) (x :: Nat) (a :: PTerm) (es :: List PTerm) ->
    substP u (shiftPN u a) (lookupAtDepthP (Succ u) x es (Succ u) x)
        :~: lookupAtDepthP u x (a : es) u x
psubstPConsVar u x a es = case tri x u of
    TriLt lt ->
        case lookupAtDepthLt (Succ u) x (Succ u) x es (leSuccR lt) of
            Refl -> case lookupAtDepthLt u x u x (a : es) lt of
                Refl -> case thickLt u x lt of Refl -> Refl
    TriEq Refl ->
        case lookupAtDepthEq u (Succ u) u es of
            Refl -> case lookupAtDepthEq2 u u (a : es) of
                Refl -> case thickEq u of Refl -> Refl
    TriGt x' Refl leUx' ->
        case lookupAtDepthGe u x' (Succ u) (Succ x') es leUx' of
            Refl -> case lookupAtDepthGe2 u x' u (Succ x') a es leUx' of
                Refl -> substLookupTailPCons u a es (subNat x' u)

lookupAtDepthLt ::
    foreach (u :: Nat) (x :: Nat) (origU :: Nat) (origX :: Nat) (es :: List PTerm) ->
    LTNat x u ->
    lookupAtDepthP origU origX es u x :~: PVar origX
lookupAtDepthLt Zero _ _ _ _ lt = case lt of {}
lookupAtDepthLt (Succ _) Zero _ _ _ _ = Refl
lookupAtDepthLt (Succ u) (Succ x) origU origX es (LESucc lt) = lookupAtDepthLt u x origU origX es lt

lookupAtDepthEq ::
    foreach (u :: Nat) (origU :: Nat) (origX :: Nat) (es :: List PTerm) ->
    lookupAtDepthP origU origX es (Succ u) u :~: PVar origX
lookupAtDepthEq Zero _ _ _ = Refl
lookupAtDepthEq (Succ u) origU origX es = lookupAtDepthEq u origU origX es

lookupAtDepthEq2 ::
    foreach (u :: Nat) (origU :: Nat) (es :: List PTerm) ->
    lookupAtDepthP origU origU es u u :~: lookupTailP origU es Zero
lookupAtDepthEq2 Zero _ _ = Refl
lookupAtDepthEq2 (Succ u) origU es = lookupAtDepthEq2 u origU es

lookupAtDepthGe ::
    foreach (u :: Nat) (x' :: Nat) (origU :: Nat) (origX :: Nat) (es :: List PTerm) ->
    LE u x' ->
    lookupAtDepthP origU origX es (Succ u) (Succ x') :~: lookupTailP origU es (subNat x' u)
lookupAtDepthGe Zero _ _ _ _ _ = Refl
lookupAtDepthGe (Succ u) (Succ x') origU origX es (LESucc le) = lookupAtDepthGe u x' origU origX es le
lookupAtDepthGe (Succ _) Zero _ _ _ le = case le of {}

lookupAtDepthGe2 ::
    foreach (u :: Nat) (x' :: Nat) (origU :: Nat) (origX :: Nat) (a :: PTerm) (es :: List PTerm) ->
    LE u x' ->
    lookupAtDepthP origU origX (a : es) u (Succ x') :~: lookupTailP origU es (subNat x' u)
lookupAtDepthGe2 Zero _ _ _ _ _ _ = Refl
lookupAtDepthGe2 (Succ u) (Succ x') origU origX a es (LESucc le) = lookupAtDepthGe2 u x' origU origX a es le
lookupAtDepthGe2 (Succ _) Zero _ _ _ _ le = case le of {}

-- | Extending parallel substitution by one argument equals a single beta substitution.
psubstPCons ::
    foreach (u :: Nat) (a :: PTerm) (es :: List PTerm) (t :: PTerm) ->
    substP u (shiftPN u a) (psubstP (Succ u) es t) :~: psubstP u (a : es) t
psubstPCons u a es (PVar x) = psubstPConsVar u x a es
psubstPCons u a es (PLam b) = cong PLam (psubstPCons (Succ u) a es b)
psubstPCons u a es (PApp f arg) = case psubstPCons u a es f of
    Refl -> case psubstPCons u a es arg of Refl -> Refl

-- | Strictly-positive forward closure simulation from 'PTerm' to 'HTerm'.
type HSim :: PTerm -> HTerm -> Type
data HSim e h where
    HSVar :: HSim (PVar x) (HVar x)
    HSApp :: HSim f hf -> HSim a ha -> HSim (PApp f a) (HApp hf ha)
    HSRef :: Is h2 -> HRef h1 h2 -> HSim e h2 -> HSim e h1
    HSClos ::
        Is tier ->
        Is es ->
        Is hs ->
        Is t ->
        Is ht ->
        All2 HSim es hs ->
        abstractPTerm tier t :~: Just ht ->
        HSim (psubstP Zero es t) (psubstH hs ht)

-- | Every 'HSim'-related lambda term deterministically head-reduces to an 'HWhnf'.
hsimLamWhnf :: foreach (h :: HTerm) -> HSim (PLam body) h -> HWhnfResult h
hsimLamWhnf h1 (HSRef (Is h2) r s2) = case hsimLamWhnf h2 s2 of
    MkHWhnfResult v st wv -> hrefWhnf h1 v (hrefSteps h1 h2 r st) wv
hsimLamWhnf _ (HSClos (Is tier) (Is es) (Is hs) (Is t) (Is ht) env eqAbs) = case t of
    PVar x -> case eqAbs of Refl -> hsimEnvLamWhnf es hs env x Refl
    PLam b -> case reveal (abstractPTerm tier b) of
        Reveal Nothing eqB -> case eqB of Refl -> case eqAbs of {}
        Reveal (Just hb) eqB -> case eqB of
            Refl -> MkHWhnfResult (psubstH hs ht) StarRefl (hWhnfPsubst hs ht (elimVarWhnf tier Zero hb ht eqAbs))

hsimEnvLamWhnf ::
    foreach (es :: List PTerm) (hs :: List HTerm) ->
    All2 HSim es hs ->
    foreach (x :: Nat) ->
    lookupTailP Zero es x :~: PLam body ->
    HWhnfResult (lookupTailH hs x)
hsimEnvLamWhnf [] [] ANil2 _ eq = case eq of {}
hsimEnvLamWhnf (_ : _) (h0 : _) (ACons2 s0 _) Zero Refl = hsimLamWhnf h0 s0
hsimEnvLamWhnf (_ : es) (_ : hs) (ACons2 _ rest) (Succ j) eq = hsimEnvLamWhnf es hs rest j eq

-- | Inversion of 'HSim' on a lambda abstraction simulates beta reduction via 'elimVarRef'.
hsimLamInv ::
    forall body hf.
    foreach (a :: PTerm) (ha :: HTerm) ->
    HSim (PLam body) hf ->
    HSim a ha ->
    HSim (substP Zero a body) (HApp hf ha)
hsimLamInv a ha s sa = case s of
    HSRef (Is hf2) r s2 -> HSRef (Is (HApp hf2 ha)) (HRApp r HRRefl) (hsimLamInv a ha s2 sa)
    HSClos (Is tier) (Is es) (Is hs) (Is t) (Is ht) env eqAbs -> case t of
        PVar x -> case eqAbs of Refl -> hsimEnvLamInv a ha es hs env x Refl sa
        PLam b -> case reveal (abstractPTerm tier b) of
            Reveal Nothing eqB -> case eqB of Refl -> case eqAbs of {}
            Reveal (Just hb) eqB -> case eqB of
                Refl -> case psubstPCons Zero a es b of
                    Refl ->
                        HSRef
                            (Is (psubstH (ha : hs) hb))
                            (elimVarRef tier hs hb ht ha eqAbs)
                            (HSClos (Is tier) (Is (a : es)) (Is (ha : hs)) (Is b) (Is hb) (ACons2 sa env) eqB)

hsimEnvLamInv ::
    forall body.
    foreach (a :: PTerm) (ha :: HTerm) (es :: List PTerm) (hs :: List HTerm) ->
    All2 HSim es hs ->
    foreach (x :: Nat) ->
    lookupTailP Zero es x :~: PLam body ->
    HSim a ha ->
    HSim (substP Zero a body) (HApp (lookupTailH hs x) ha)
hsimEnvLamInv _ _ [] [] ANil2 _ eq _ = case eq of {}
hsimEnvLamInv a ha (_ : _) (_ : _) (ACons2 s0 _) Zero Refl sa = hsimLamInv a ha s0 sa
hsimEnvLamInv a ha (_ : es) (_ : hs) (ACons2 _ rest) (Succ j) eq sa = hsimEnvLamInv a ha es hs rest j eq sa

-- | Inversion of 'HSim' on an inert head variable probe @PVar i@.
hsimVar :: foreach (h :: HTerm) -> HSim (PVar i) h -> HHeadStepsTo h (HVar i)
hsimVar _ HSVar = StarRefl
hsimVar h1 (HSRef (Is h2) r s2) = hrefVar (hrefSteps h1 h2 r (hsimVar h2 s2))
hsimVar _ (HSClos _ (Is es) (Is hs) (Is t) _ env eqAbs) = case t of
    PVar x -> case eqAbs of Refl -> hsimEnvVar es hs env x Refl

hsimEnvVar ::
    foreach (es :: List PTerm) (hs :: List HTerm) ->
    All2 HSim es hs ->
    foreach (x :: Nat) ->
    lookupTailP Zero es x :~: PVar i ->
    HHeadStepsTo (lookupTailH hs x) (HVar i)
hsimEnvVar [] [] ANil2 _ Refl = StarRefl
hsimEnvVar (_ : _) (h0 : _) (ACons2 s0 _) Zero Refl = hsimVar h0 s0
hsimEnvVar (_ : es) (_ : hs) (ACons2 _ rest) (Succ j) eq = hsimEnvVar es hs rest j eq

-- | Single-step preservation of 'HSim' under weak-head lambda reduction 'PWhnfStep'.
hsimStep ::
    foreach (e1 :: PTerm) (h1 :: HTerm) ->
    PWhnfStep e1 e2 ->
    HSim e1 h1 ->
    HSim e2 h1
hsimStep _ _ st HSVar = case st of {}
hsimStep e1 _ st (HSRef (Is h2) r s2) = HSRef (Is h2) r (hsimStep e1 h2 st s2)
hsimStep e1 h1 st (HSApp sf sa) = case e1 of
    PApp f a -> case h1 of
        HApp hf ha -> case st of
            PWhnfBeta -> hsimLamInv a ha sf sa
            PWhnfAppL stF -> HSApp (hsimStep f hf stF sf) sa
hsimStep _ _ st (HSClos (Is tier) (Is es) (Is hs) (Is t) (Is ht) env eqAbs) =
    hsimClosStep tier es hs env t ht eqAbs st

hsimClosStep ::
    foreach (tier :: Tier) (es :: List PTerm) (hs :: List HTerm) ->
    All2 HSim es hs ->
    foreach (t :: PTerm) (ht :: HTerm) ->
    abstractPTerm tier t :~: Just ht ->
    PWhnfStep (psubstP Zero es t) e2 ->
    HSim e2 (psubstH hs ht)
hsimClosStep _ es hs env (PVar x) _ Refl st = hsimEnvStep es hs env x st
hsimClosStep _ _ _ _ (PLam _) _ _ st = case st of {}
hsimClosStep tier es hs env (PApp tf ta) _ eqAbs st = case reveal (abstractPTerm tier tf) of
    Reveal Nothing eqF -> case eqF of Refl -> case eqAbs of {}
    Reveal (Just hf) eqF -> case eqF of
        Refl -> case reveal (abstractPTerm tier ta) of
            Reveal Nothing eqA -> case eqA of Refl -> case eqAbs of {}
            Reveal (Just ha) eqA -> case eqA of
                Refl -> case eqAbs of
                    Refl ->
                        let sf = HSClos (Is tier) (Is es) (Is hs) (Is tf) (Is hf) env eqF
                            sa = HSClos (Is tier) (Is es) (Is hs) (Is ta) (Is ha) env eqA
                         in case st of
                                PWhnfBeta -> hsimLamInv (psubstP Zero es ta) (psubstH hs ha) sf sa
                                PWhnfAppL stF -> HSApp (hsimClosStep tier es hs env tf hf eqF stF) sa

hsimEnvStep ::
    foreach (es :: List PTerm) (hs :: List HTerm) ->
    All2 HSim es hs ->
    foreach (x :: Nat) ->
    PWhnfStep (lookupTailP Zero es x) e2 ->
    HSim e2 (lookupTailH hs x)
hsimEnvStep [] [] ANil2 _ st = case st of {}
hsimEnvStep (e0 : _) (h0 : _) (ACons2 s0 _) Zero st = hsimStep e0 h0 st s0
hsimEnvStep (_ : es) (_ : hs) (ACons2 _ rest) (Succ j) st = hsimEnvStep es hs rest j st

-- | Multi-step preservation of 'HSim' under 'PWhnfStepsTo'.
hsimSteps ::
    foreach (e1 :: PTerm) (h1 :: HTerm) ->
    PWhnfStepsTo e1 e2 ->
    HSim e1 h1 ->
    HSim e2 h1
hsimSteps _ _ StarRefl s = s
hsimSteps e1 h1 (StarStep st rest) s = case pWhnfStepTarget e1 st of
    Reveal mid Refl -> hsimSteps mid h1 rest (hsimStep e1 h1 st s)

hsimAppVarsAcc ::
    forall e h.
    foreach (k :: Nat) (n :: Nat) ->
    HSim e h ->
    HSim (appSpineP e (varListP k n)) (appSpineH h (varListH k n))
hsimAppVarsAcc _ Zero s = s
hsimAppVarsAcc k (Succ n) s =
    hsimAppVarsAcc @(PApp e (PVar k)) @(HApp h (HVar k)) (Succ k) n (HSApp s HSVar)

-- | Applying @n@ matching free-variable probes preserves 'HSim'.
hsimAppVars :: foreach (n :: Nat) -> HSim e h -> HSim (appVarsP e n) (appVarsH h n)
hsimAppVars n s = hsimAppVarsAcc Zero n s

hsimInit ::
    foreach (tier :: Tier) (e :: PTerm) (ht :: HTerm) ->
    abstractPTerm tier e :~: Just ht ->
    HSim e ht
hsimInit tier e ht eq = case psubstPNil Zero e of
    Refl -> case psubstHNil ht of
        Refl -> HSClos (Is tier) (Is []) (Is []) (Is e) (Is ht) ANil2 eq

{- | Layer 1 WHNF-preserving simulation: if @e@ weak-head reduces to any lambda
WHNF, then its eta-free substructural compilation @ht@ deterministically
head-reduces to a combinator WHNF ('HWhnf').
-}
abstractWhnfSim ::
    foreach (tier :: Tier) (e :: PTerm) (ht :: HTerm) ->
    abstractPTerm tier e :~: Just ht ->
    PWhnfStepsTo e (PLam b) ->
    HWhnfResult ht
abstractWhnfSim tier e ht eq steps =
    hsimLamWhnf ht (hsimSteps e ht steps (hsimInit tier e ht eq))

{- | Layer 1 observable Scott-probe adequacy: if @appVarsP e n@ weak-head
reduces to probe @PVar i@, then @appVarsH ht n@ deterministically head-reduces
to @HVar i@.
-}
abstractProbeSim ::
    foreach (tier :: Tier) (e :: PTerm) (ht :: HTerm) (n :: Nat) ->
    abstractPTerm tier e :~: Just ht ->
    PWhnfStepsTo (appVarsP e n) (PVar i) ->
    HHeadStepsTo (appVarsH ht n) (HVar i)
abstractProbeSim tier e ht n eq steps =
    hsimVar (appVarsH ht n) (hsimSteps (appVarsP e n) (appVarsH ht n) steps (hsimAppVars n (hsimInit tier e ht eq)))

--------------------------------------------------------------------------------
-- Part 4: Layer 2 one-point pure-WHNF simulation (zeta, kappa, rho, iota)
--------------------------------------------------------------------------------

-- | Soundness of one reflective weak-head step on an application.
whnfStepAppSound :: foreach (f :: PTerm) (a :: PTerm) -> PWhnfStepsTo (PApp f a) (whnfStepApp f a)
whnfStepAppSound (PLam _) _ = starSingle PWhnfBeta
whnfStepAppSound (PVar _) _ = StarRefl
whnfStepAppSound (PApp f1 f2) _ = pWhnfStepsAppL (whnfStepAppSound f1 f2)

-- | Soundness of one reflective weak-head step 'whnfStepP'.
whnfStepPSound :: foreach (t :: PTerm) -> PWhnfStepsTo t (whnfStepP t)
whnfStepPSound (PVar _) = StarRefl
whnfStepPSound (PLam _) = StarRefl
whnfStepPSound (PApp f a) = whnfStepAppSound f a

-- | Soundness of iterating 'whnfStepP' @n@ times.
whnfStepsPSound :: foreach (n :: Nat) (t :: PTerm) -> PWhnfStepsTo t (whnfStepsP n t)
whnfStepsPSound Zero _ = StarRefl
whnfStepsPSound (Succ n) t = starTrans (whnfStepPSound t) (whnfStepsPSound n (whnfStepP t))

-- | Soundness of iterating 'whnfStepP' in blocks of ten steps.
whnfSteps10Sound :: foreach (k :: Nat) (t :: PTerm) -> PWhnfStepsTo t (whnfSteps10 k t)
whnfSteps10Sound Zero _ = StarRefl
whnfSteps10Sound (Succ k) t =
    starTrans
        (whnfStepsPSound (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) t)
        (whnfSteps10Sound k (whnfStepsP (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) t))

-- | Reflective tactic proving @PWhnfStepsTo t u@ via @whnfStepsP n t == u@.
reduceWhnf ::
    foreach (n :: Nat) (t :: PTerm) (u :: PTerm) ->
    whnfStepsP n t :~: u ->
    PWhnfStepsTo t u
reduceWhnf n t _ Refl = whnfStepsPSound n t

-- | Reflective tactic proving @PWhnfStepsTo t u@ via @whnfSteps10 k t == u@.
reduceWhnf10 ::
    foreach (k :: Nat) (t :: PTerm) (u :: PTerm) ->
    whnfSteps10 k t :~: u ->
    PWhnfStepsTo t u
reduceWhnf10 k t _ Refl = whnfSteps10Sound k t

isLamWhnf :: foreach (t :: PTerm) -> isLamP t :~: True -> PWhnfToLam t
isLamWhnf (PVar _) eq = case eq of {}
isLamWhnf (PApp _ _) eq = case eq of {}
isLamWhnf (PLam b) _ = PWhnfToLam b StarRefl

-- | Reflective tactic proving @PWhnfToLam t@ via @isLamP (whnfStepsP n t) == True@.
reduceWhnfToLam ::
    foreach (n :: Nat) (t :: PTerm) ->
    isLamP (whnfStepsP n t) :~: True ->
    PWhnfToLam t
reduceWhnfToLam n t eq = case isLamWhnf (whnfStepsP n t) eq of
    PWhnfToLam b st -> PWhnfToLam b (starTrans (whnfStepsPSound n t) st)

-- | Reflective tactic proving @PWhnfToLam t@ via @isLamP (whnfSteps10 k t) == True@.
reduceWhnf10ToLam ::
    foreach (k :: Nat) (t :: PTerm) ->
    isLamP (whnfSteps10 k t) :~: True ->
    PWhnfToLam t
reduceWhnf10ToLam k t eq = case isLamWhnf (whnfSteps10 k t) eq of
    PWhnfToLam b st -> PWhnfToLam b (starTrans (whnfSteps10Sound k t) st)

pWhnfToLamPre :: PWhnfStepsTo e1 e2 -> PWhnfToLam e2 -> PWhnfToLam e1
pWhnfToLamPre st1 (PWhnfToLam b st2) = PWhnfToLam b (starTrans st1 st2)

-- | Substitution preserves single-step weak-head beta reduction on 'PTerm'.
pWhnfStepSubst ::
    foreach (c :: Nat) (s :: PTerm) (e1 :: PTerm) ->
    PWhnfStep e1 e2 ->
    PWhnfStep (substP c s e1) (substP c s e2)
pWhnfStepSubst c s (PApp (PLam body) arg) PWhnfBeta =
    case substSubstP Zero c arg s body LEZero of
        Refl -> PWhnfBeta
pWhnfStepSubst c s (PApp f _) (PWhnfAppL sf) = PWhnfAppL (pWhnfStepSubst c s f sf)

-- | Substitution preserves multi-step weak-head beta reduction on 'PTerm'.
pWhnfStepsSubst ::
    foreach (c :: Nat) (s :: PTerm) (e1 :: PTerm) ->
    PWhnfStepsTo e1 e2 ->
    PWhnfStepsTo (substP c s e1) (substP c s e2)
pWhnfStepsSubst _ _ _ StarRefl = StarRefl
pWhnfStepsSubst c s e1 (StarStep st rest) = case pWhnfStepTarget e1 st of
    Reveal mid Refl -> StarStep (pWhnfStepSubst c s e1 st) (pWhnfStepsSubst c s mid rest)

pWhnfToLamSubst ::
    foreach (c :: Nat) (s :: PTerm) (e :: PTerm) ->
    PWhnfToLam e ->
    PWhnfToLam (substP c s e)
pWhnfToLamSubst c s e (PWhnfToLam b st) =
    PWhnfToLam (substP (Succ c) (shiftP Zero s) b) (pWhnfStepsSubst c s e st)

varsBelowPWeaken :: foreach (n :: Nat) (m :: Nat) (t :: PTerm) -> LE n m -> VarsBelowP n t -> VarsBelowP m t
varsBelowPWeaken _ _ (PVar _) le (VBPVar lt) = VBPVar (leTrans lt le)
varsBelowPWeaken n m (PLam b) le (VBPLam db) = VBPLam (varsBelowPWeaken (Succ n) (Succ m) b (LESucc le) db)
varsBelowPWeaken n m (PApp f a) le (VBPApp df da) =
    VBPApp (varsBelowPWeaken n m f le df) (varsBelowPWeaken n m a le da)

substPVarsBelow ::
    foreach (c :: Nat) (s :: PTerm) (t :: PTerm) ->
    VarsBelowP c t ->
    substP c s t :~: t
substPVarsBelow c _ (PVar x) (VBPVar lt) = case thickLt c x lt of Refl -> Refl
substPVarsBelow c s (PLam b) (VBPLam db) = cong PLam (substPVarsBelow (Succ c) (shiftP Zero s) b db)
substPVarsBelow c s (PApp f a) (VBPApp df da) = case substPVarsBelow c s f df of
    Refl -> case substPVarsBelow c s a da of Refl -> Refl

substPClosed :: foreach (c :: Nat) (s :: PTerm) (t :: PTerm) -> ClosedP t -> substP c s t :~: t
substPClosed c s t ct = substPVarsBelow c s t (varsBelowPWeaken Zero c t LEZero ct)

basisLeafClosed :: foreach (bk :: BasisKind) -> ClosedP (basisLeaf bk)
basisLeafClosed BasisZeta =
    VBPLam
        ( VBPApp
            ( VBPApp
                ( VBPApp
                    (VBPVar (LESucc LEZero))
                    (VBPLam (VBPLam (VBPLam (VBPApp (VBPApp (VBPVar (LESucc (LESucc (LESucc LEZero)))) (VBPVar (LESucc LEZero))) (VBPVar (LESucc (LESucc LEZero)))))))
                )
                (VBPLam (VBPLam (VBPLam (VBPApp (VBPVar (LESucc (LESucc (LESucc LEZero)))) (VBPApp (VBPVar (LESucc (LESucc LEZero))) (VBPVar (LESucc LEZero)))))))
            )
            (VBPLam (VBPVar (LESucc LEZero)))
        )
basisLeafClosed BasisKappa =
    VBPLam
        ( VBPApp
            ( VBPApp
                ( VBPApp
                    (VBPVar (LESucc LEZero))
                    (VBPLam (VBPLam (VBPVar (LESucc LEZero))))
                )
                (VBPLam (VBPLam (VBPLam (VBPApp (VBPVar (LESucc (LESucc (LESucc LEZero)))) (VBPApp (VBPVar (LESucc (LESucc LEZero))) (VBPVar (LESucc LEZero)))))))
            )
            (VBPLam (VBPLam (VBPLam (VBPApp (VBPApp (VBPVar (LESucc (LESucc (LESucc LEZero)))) (VBPVar (LESucc LEZero))) (VBPVar (LESucc (LESucc LEZero)))))))
        )
basisLeafClosed BasisRho =
    VBPLam
        ( VBPApp
            ( VBPApp
                ( VBPApp
                    (VBPVar (LESucc LEZero))
                    ( VBPLam
                        ( VBPLam
                            ( VBPLam
                                ( VBPLam
                                    ( VBPApp
                                        (VBPApp (VBPVar (LESucc (LESucc (LESucc (LESucc LEZero))))) (VBPVar (LESucc (LESucc (LESucc LEZero)))))
                                        (VBPApp (VBPApp (VBPVar (LESucc (LESucc (LESucc (LESucc LEZero))))) (VBPVar (LESucc LEZero))) (VBPVar (LESucc (LESucc LEZero))))
                                    )
                                )
                            )
                        )
                    )
                )
                (VBPLam (VBPVar (LESucc LEZero)))
            )
            (VBPLam (VBPVar (LESucc LEZero)))
        )
basisLeafClosed BasisIota =
    VBPLam
        ( VBPApp
            ( VBPApp
                (VBPVar (LESucc LEZero))
                (VBPLam (VBPLam (VBPLam (VBPApp (VBPApp (VBPVar (LESucc (LESucc (LESucc LEZero)))) (VBPVar (LESucc LEZero))) (VBPApp (VBPVar (LESucc (LESucc LEZero))) (VBPVar (LESucc LEZero)))))))
            )
            (VBPLam (VBPLam (VBPVar (LESucc (LESucc LEZero)))))
        )

expandBetaClosed :: foreach (bk :: BasisKind) (t :: BetaTree) -> ClosedP (expandBetaTree (basisLeaf bk) t)
expandBetaClosed bk BLeaf = basisLeafClosed bk
expandBetaClosed bk (BApp l r) = VBPApp (expandBetaClosed bk l) (expandBetaClosed bk r)

-- Open-term instantiation helpers using shift-and-peel via substShiftP (zero capture).
instLamP1 ::
    foreach (comb :: PTerm) (a :: PTerm) ->
    ClosedP comb ->
    PWhnfToLam (PApp comb (PVar Zero)) ->
    PWhnfToLam (PApp comb a)
instLamP1 comb a cc w0 = case substPClosed Zero a comb cc of
    Refl -> pWhnfToLamSubst Zero a (PApp comb (PVar Zero)) w0

instLamP2 ::
    foreach (comb :: PTerm) (a :: PTerm) (b :: PTerm) ->
    ClosedP comb ->
    PWhnfToLam (PApp (PApp comb (PVar (Succ Zero))) (PVar Zero)) ->
    PWhnfToLam (PApp (PApp comb a) b)
instLamP2 comb a b cc w0 =
    let sb = shiftP Zero b
     in case substPClosed Zero sb comb cc of
            Refl ->
                let w1 = pWhnfToLamSubst Zero sb (PApp (PApp comb (PVar (Succ Zero))) (PVar Zero)) w0
                 in case substPClosed Zero a comb cc of
                        Refl -> case substShiftP Zero a b of
                            Refl -> pWhnfToLamSubst Zero a (PApp (PApp comb (PVar Zero)) sb) w1

instLamP3 ::
    foreach (comb :: PTerm) (a :: PTerm) (b :: PTerm) (c :: PTerm) ->
    ClosedP comb ->
    PWhnfToLam (PApp (PApp (PApp comb (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero)) ->
    PWhnfToLam (PApp (PApp (PApp comb a) b) c)
instLamP3 comb a b c cc w0 =
    let sc1 = shiftP Zero c
        sc2 = shiftP Zero sc1
        sb1 = shiftP Zero b
     in case substPClosed Zero sc2 comb cc of
            Refl ->
                let w1 = pWhnfToLamSubst Zero sc2 (PApp (PApp (PApp comb (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero)) w0
                 in case substPClosed Zero sb1 comb cc of
                        Refl -> case substShiftP Zero sb1 sc1 of
                            Refl ->
                                let w2 = pWhnfToLamSubst Zero sb1 (PApp (PApp (PApp comb (PVar (Succ Zero))) (PVar Zero)) sc2) w1
                                 in case substPClosed Zero a comb cc of
                                        Refl -> case substShiftP Zero a b of
                                            Refl -> case substShiftP Zero a c of
                                                Refl -> pWhnfToLamSubst Zero a (PApp (PApp (PApp comb (PVar Zero)) sb1) sc1) w2

instP_I ::
    foreach (comb :: PTerm) (x :: PTerm) ->
    ClosedP comb ->
    PWhnfStepsTo (PApp comb (PVar Zero)) (PVar Zero) ->
    PWhnfStepsTo (PApp comb x) x
instP_I comb x cc st0 = case substPClosed Zero x comb cc of
    Refl -> pWhnfStepsSubst Zero x (PApp comb (PVar Zero)) st0

instP_K ::
    foreach (comb :: PTerm) (x :: PTerm) (y :: PTerm) ->
    ClosedP comb ->
    PWhnfStepsTo (PApp (PApp comb (PVar (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)) ->
    PWhnfStepsTo (PApp (PApp comb x) y) x
instP_K comb x y cc st0 =
    let sy = shiftP Zero y
     in case substPClosed Zero sy comb cc of
            Refl ->
                let st1 = pWhnfStepsSubst Zero sy (PApp (PApp comb (PVar (Succ Zero))) (PVar Zero)) st0
                 in case substPClosed Zero x comb cc of
                        Refl -> case substShiftP Zero x y of
                            Refl -> pWhnfStepsSubst Zero x (PApp (PApp comb (PVar Zero)) sy) st1

instP_T ::
    foreach (comb :: PTerm) (x :: PTerm) (y :: PTerm) ->
    ClosedP comb ->
    PWhnfStepsTo (PApp (PApp comb (PVar (Succ Zero))) (PVar Zero)) (PApp (PVar Zero) (PVar (Succ Zero))) ->
    PWhnfStepsTo (PApp (PApp comb x) y) (PApp y x)
instP_T comb x y cc st0 =
    let sy = shiftP Zero y
     in case substPClosed Zero sy comb cc of
            Refl ->
                let st1 = pWhnfStepsSubst Zero sy (PApp (PApp comb (PVar (Succ Zero))) (PVar Zero)) st0
                 in case substPClosed Zero x comb cc of
                        Refl -> case substShiftP Zero x y of
                            Refl -> pWhnfStepsSubst Zero x (PApp (PApp comb (PVar Zero)) sy) st1

instP_B ::
    foreach (comb :: PTerm) (f :: PTerm) (g :: PTerm) (x :: PTerm) ->
    ClosedP comb ->
    PWhnfStepsTo
        (PApp (PApp (PApp comb (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero))
        (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero))) ->
    PWhnfStepsTo (PApp (PApp (PApp comb f) g) x) (PApp f (PApp g x))
instP_B comb f g x cc st0 =
    let sx1 = shiftP Zero x
        sx2 = shiftP Zero sx1
        sg1 = shiftP Zero g
     in case substPClosed Zero sx2 comb cc of
            Refl ->
                let st1 = pWhnfStepsSubst Zero sx2 (PApp (PApp (PApp comb (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero)) st0
                 in case substPClosed Zero sg1 comb cc of
                        Refl -> case substShiftP Zero sg1 sx1 of
                            Refl ->
                                let st2 = pWhnfStepsSubst Zero sg1 (PApp (PApp (PApp comb (PVar (Succ Zero))) (PVar Zero)) sx2) st1
                                 in case substPClosed Zero f comb cc of
                                        Refl -> case substShiftP Zero f g of
                                            Refl -> case substShiftP Zero f x of
                                                Refl -> pWhnfStepsSubst Zero f (PApp (PApp (PApp comb (PVar Zero)) sg1) sx1) st2

instP_C ::
    foreach (comb :: PTerm) (f :: PTerm) (x :: PTerm) (y :: PTerm) ->
    ClosedP comb ->
    PWhnfStepsTo
        (PApp (PApp (PApp comb (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero))
        (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero))) ->
    PWhnfStepsTo (PApp (PApp (PApp comb f) x) y) (PApp (PApp f y) x)
instP_C comb f x y cc st0 =
    let sy1 = shiftP Zero y
        sy2 = shiftP Zero sy1
        sx1 = shiftP Zero x
     in case substPClosed Zero sy2 comb cc of
            Refl ->
                let st1 = pWhnfStepsSubst Zero sy2 (PApp (PApp (PApp comb (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero)) st0
                 in case substPClosed Zero sx1 comb cc of
                        Refl -> case substShiftP Zero sx1 sy1 of
                            Refl ->
                                let st2 = pWhnfStepsSubst Zero sx1 (PApp (PApp (PApp comb (PVar (Succ Zero))) (PVar Zero)) sy2) st1
                                 in case substPClosed Zero f comb cc of
                                        Refl -> case substShiftP Zero f x of
                                            Refl -> case substShiftP Zero f y of
                                                Refl -> pWhnfStepsSubst Zero f (PApp (PApp (PApp comb (PVar Zero)) sx1) sy1) st2

instP_S ::
    foreach (comb :: PTerm) (f :: PTerm) (g :: PTerm) (x :: PTerm) ->
    ClosedP comb ->
    PWhnfStepsTo
        (PApp (PApp (PApp comb (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero))
        (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PApp (PVar (Succ Zero)) (PVar Zero))) ->
    PWhnfStepsTo (PApp (PApp (PApp comb f) g) x) (PApp (PApp f x) (PApp g x))
instP_S comb f g x cc st0 =
    let sx1 = shiftP Zero x
        sx2 = shiftP Zero sx1
        sg1 = shiftP Zero g
     in case substPClosed Zero sx2 comb cc of
            Refl ->
                let st1 = pWhnfStepsSubst Zero sx2 (PApp (PApp (PApp comb (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero)) st0
                 in case substPClosed Zero sg1 comb cc of
                        Refl -> case substShiftP Zero sg1 sx1 of
                            Refl ->
                                let st2 = pWhnfStepsSubst Zero sg1 (PApp (PApp (PApp comb (PVar (Succ Zero))) (PVar Zero)) sx2) st1
                                 in case substPClosed Zero f comb cc of
                                        Refl -> case substShiftP Zero f g of
                                            Refl -> case substShiftP Zero f x of
                                                Refl -> pWhnfStepsSubst Zero f (PApp (PApp (PApp comb (PVar Zero)) sg1) sx1) st2

instP_Q ::
    foreach (comb :: PTerm) (a :: PTerm) (b :: PTerm) (c :: PTerm) ->
    ClosedP comb ->
    PWhnfStepsTo
        (PApp (PApp (PApp comb (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero))
        (PApp (PVar (Succ (Succ Zero))) (PApp (PApp (PLam (PVar Zero)) (PVar Zero)) (PVar (Succ Zero)))) ->
    PWhnfStepsTo (PApp (PApp (PApp comb a) b) c) (PApp a (PApp (PApp (PLam (PVar Zero)) c) b))
instP_Q comb a b c cc st0 =
    let sc1 = shiftP Zero c
        sc2 = shiftP Zero sc1
        sb1 = shiftP Zero b
     in case substPClosed Zero sc2 comb cc of
            Refl ->
                let st1 = pWhnfStepsSubst Zero sc2 (PApp (PApp (PApp comb (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero)) st0
                 in case substPClosed Zero sb1 comb cc of
                        Refl -> case substShiftP Zero sb1 sc1 of
                            Refl ->
                                let st2 = pWhnfStepsSubst Zero sb1 (PApp (PApp (PApp comb (PVar (Succ Zero))) (PVar Zero)) sc2) st1
                                 in case substPClosed Zero a comb cc of
                                        Refl -> case substShiftP Zero a b of
                                            Refl -> case substShiftP Zero a c of
                                                Refl -> pWhnfStepsSubst Zero a (PApp (PApp (PApp comb (PVar Zero)) sb1) sc1) st2

instP_J ::
    foreach (comb :: PTerm) (a :: PTerm) (b :: PTerm) (c :: PTerm) (d :: PTerm) ->
    ClosedP comb ->
    PWhnfStepsTo
        (PApp (PApp (PApp (PApp comb (PVar (Succ (Succ (Succ Zero))))) (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero))
        (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar (Succ (Succ Zero)))) (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar Zero)) (PVar (Succ Zero)))) ->
    PWhnfStepsTo
        (PApp (PApp (PApp (PApp comb a) b) c) d)
        (PApp (PApp a b) (PApp (PApp a d) c))
instP_J comb a b c d cc st0 =
    let sd1 = shiftP Zero d
        sd2 = shiftP Zero sd1
        sd3 = shiftP Zero sd2
        sc1 = shiftP Zero c
        sc2 = shiftP Zero sc1
        sb1 = shiftP Zero b
     in case substPClosed Zero sd3 comb cc of
            Refl ->
                let st1 = pWhnfStepsSubst Zero sd3 (PApp (PApp (PApp (PApp comb (PVar (Succ (Succ (Succ Zero))))) (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero)) st0
                 in case substPClosed Zero sc2 comb cc of
                        Refl -> case substShiftP Zero sc2 sd2 of
                            Refl ->
                                let st2 = pWhnfStepsSubst Zero sc2 (PApp (PApp (PApp (PApp comb (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero)) sd3) st1
                                 in case substPClosed Zero sb1 comb cc of
                                        Refl -> case substShiftP Zero sb1 sc1 of
                                            Refl -> case substShiftP Zero sb1 sd1 of
                                                Refl ->
                                                    let st3 = pWhnfStepsSubst Zero sb1 (PApp (PApp (PApp (PApp comb (PVar (Succ Zero))) (PVar Zero)) sc2) sd2) st2
                                                     in case substPClosed Zero a comb cc of
                                                            Refl -> case substShiftP Zero a b of
                                                                Refl -> case substShiftP Zero a c of
                                                                    Refl -> case substShiftP Zero a d of
                                                                        Refl -> pWhnfStepsSubst Zero a (PApp (PApp (PApp (PApp comb (PVar Zero)) sb1) sc1) sd1) st3

-- Primitive pure-WHNF laws for linear zeta (I, B, C).
zI_lam0 :: PWhnfToLam (expandOnePointOpen TierBCI HI)
zI_lam0 =
    reduceWhnf10ToLam
        (Succ (Succ (Succ (Succ (Succ Zero)))))
        (expandOnePointOpen TierBCI HI)
        Refl

zI_step :: foreach (x :: PTerm) -> PWhnfStepsTo (PApp (expandOnePointOpen TierBCI HI) x) x
zI_step x =
    instP_I
        (expandOnePointOpen TierBCI HI)
        x
        (expandBetaClosed BasisZeta (basisCombTree BC_Zeta_I))
        ( reduceWhnf10
            (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
            (PApp (expandOnePointOpen TierBCI HI) (PVar Zero))
            (PVar Zero)
            Refl
        )

zB_lam0 :: PWhnfToLam (expandOnePointOpen TierBCI HB)
zB_lam0 = reduceWhnf10ToLam (Succ (Succ Zero)) (expandOnePointOpen TierBCI HB) Refl

zB_lam1 :: foreach (f :: PTerm) -> PWhnfToLam (PApp (expandOnePointOpen TierBCI HB) f)
zB_lam1 f =
    instLamP1
        (expandOnePointOpen TierBCI HB)
        f
        (expandBetaClosed BasisZeta (basisCombTree BC_Zeta_B))
        (reduceWhnf10ToLam (Succ (Succ Zero)) (PApp (expandOnePointOpen TierBCI HB) (PVar Zero)) Refl)

zB_lam2 :: foreach (f :: PTerm) (g :: PTerm) -> PWhnfToLam (PApp (PApp (expandOnePointOpen TierBCI HB) f) g)
zB_lam2 f g =
    instLamP2
        (expandOnePointOpen TierBCI HB)
        f
        g
        (expandBetaClosed BasisZeta (basisCombTree BC_Zeta_B))
        (reduceWhnf10ToLam (Succ (Succ Zero)) (PApp (PApp (expandOnePointOpen TierBCI HB) (PVar (Succ Zero))) (PVar Zero)) Refl)

zB_step ::
    foreach (f :: PTerm) (g :: PTerm) (x :: PTerm) ->
    PWhnfStepsTo (PApp (PApp (PApp (expandOnePointOpen TierBCI HB) f) g) x) (PApp f (PApp g x))
zB_step f g x =
    instP_B
        (expandOnePointOpen TierBCI HB)
        f
        g
        x
        (expandBetaClosed BasisZeta (basisCombTree BC_Zeta_B))
        ( reduceWhnf10
            (Succ (Succ Zero))
            (PApp (PApp (PApp (expandOnePointOpen TierBCI HB) (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero))
            (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))
            Refl
        )

zC_lam0 :: PWhnfToLam (expandOnePointOpen TierBCI HC)
zC_lam0 = reduceWhnf10ToLam (Succ (Succ (Succ Zero))) (expandOnePointOpen TierBCI HC) Refl

zC_lam1 :: foreach (f :: PTerm) -> PWhnfToLam (PApp (expandOnePointOpen TierBCI HC) f)
zC_lam1 f =
    instLamP1
        (expandOnePointOpen TierBCI HC)
        f
        (expandBetaClosed BasisZeta (basisCombTree BC_Zeta_C))
        (reduceWhnf10ToLam (Succ (Succ (Succ Zero))) (PApp (expandOnePointOpen TierBCI HC) (PVar Zero)) Refl)

zC_lam2 :: foreach (f :: PTerm) (x :: PTerm) -> PWhnfToLam (PApp (PApp (expandOnePointOpen TierBCI HC) f) x)
zC_lam2 f x =
    instLamP2
        (expandOnePointOpen TierBCI HC)
        f
        x
        (expandBetaClosed BasisZeta (basisCombTree BC_Zeta_C))
        (reduceWhnf10ToLam (Succ (Succ (Succ Zero))) (PApp (PApp (expandOnePointOpen TierBCI HC) (PVar (Succ Zero))) (PVar Zero)) Refl)

zC_step ::
    foreach (f :: PTerm) (x :: PTerm) (y :: PTerm) ->
    PWhnfStepsTo (PApp (PApp (PApp (expandOnePointOpen TierBCI HC) f) x) y) (PApp (PApp f y) x)
zC_step f x y =
    instP_C
        (expandOnePointOpen TierBCI HC)
        f
        x
        y
        (expandBetaClosed BasisZeta (basisCombTree BC_Zeta_C))
        ( reduceWhnf10
            (Succ (Succ (Succ (Succ Zero))))
            (PApp (PApp (PApp (expandOnePointOpen TierBCI HC) (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero))
            (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))
            Refl
        )

-- Primitive pure-WHNF laws for affine kappa (I, K, B, C).
kI_lam0 :: PWhnfToLam (expandOnePointOpen TierBCK HI)
kI_lam0 = reduceWhnf10ToLam (Succ (Succ (Succ Zero))) (expandOnePointOpen TierBCK HI) Refl

kI_step :: foreach (x :: PTerm) -> PWhnfStepsTo (PApp (expandOnePointOpen TierBCK HI) x) x
kI_step x =
    instP_I
        (expandOnePointOpen TierBCK HI)
        x
        (expandBetaClosed BasisKappa (basisCombTree BC_Kappa_I))
        ( reduceWhnf10
            (Succ (Succ (Succ Zero)))
            (PApp (expandOnePointOpen TierBCK HI) (PVar Zero))
            (PVar Zero)
            Refl
        )

kK_lam0 :: PWhnfToLam (expandOnePointOpen TierBCK HK)
kK_lam0 = reduceWhnf10ToLam (Succ (Succ Zero)) (expandOnePointOpen TierBCK HK) Refl

kK_lam1 :: foreach (x :: PTerm) -> PWhnfToLam (PApp (expandOnePointOpen TierBCK HK) x)
kK_lam1 x =
    instLamP1
        (expandOnePointOpen TierBCK HK)
        x
        (expandBetaClosed BasisKappa (basisCombTree BC_Kappa_K))
        (reduceWhnf10ToLam (Succ (Succ Zero)) (PApp (expandOnePointOpen TierBCK HK) (PVar Zero)) Refl)

kK_step :: foreach (x :: PTerm) (y :: PTerm) -> PWhnfStepsTo (PApp (PApp (expandOnePointOpen TierBCK HK) x) y) x
kK_step x y =
    instP_K
        (expandOnePointOpen TierBCK HK)
        x
        y
        (expandBetaClosed BasisKappa (basisCombTree BC_Kappa_K))
        ( reduceWhnf10
            (Succ (Succ (Succ (Succ Zero))))
            (PApp (PApp (expandOnePointOpen TierBCK HK) (PVar (Succ Zero))) (PVar Zero))
            (PVar (Succ Zero))
            Refl
        )

kB_lam0 :: PWhnfToLam (expandOnePointOpen TierBCK HB)
kB_lam0 = reduceWhnf10ToLam (Succ (Succ Zero)) (expandOnePointOpen TierBCK HB) Refl

kB_lam1 :: foreach (f :: PTerm) -> PWhnfToLam (PApp (expandOnePointOpen TierBCK HB) f)
kB_lam1 f =
    instLamP1
        (expandOnePointOpen TierBCK HB)
        f
        (expandBetaClosed BasisKappa (basisCombTree BC_Kappa_B))
        (reduceWhnf10ToLam (Succ (Succ Zero)) (PApp (expandOnePointOpen TierBCK HB) (PVar Zero)) Refl)

kB_lam2 :: foreach (f :: PTerm) (g :: PTerm) -> PWhnfToLam (PApp (PApp (expandOnePointOpen TierBCK HB) f) g)
kB_lam2 f g =
    instLamP2
        (expandOnePointOpen TierBCK HB)
        f
        g
        (expandBetaClosed BasisKappa (basisCombTree BC_Kappa_B))
        (reduceWhnf10ToLam (Succ (Succ (Succ (Succ Zero)))) (PApp (PApp (expandOnePointOpen TierBCK HB) (PVar (Succ Zero))) (PVar Zero)) Refl)

kB_step ::
    foreach (f :: PTerm) (g :: PTerm) (x :: PTerm) ->
    PWhnfStepsTo (PApp (PApp (PApp (expandOnePointOpen TierBCK HB) f) g) x) (PApp f (PApp g x))
kB_step f g x =
    instP_B
        (expandOnePointOpen TierBCK HB)
        f
        g
        x
        (expandBetaClosed BasisKappa (basisCombTree BC_Kappa_B))
        ( reduceWhnf10
            (Succ (Succ (Succ (Succ (Succ Zero)))))
            (PApp (PApp (PApp (expandOnePointOpen TierBCK HB) (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero))
            (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))
            Refl
        )

kC_lam0 :: PWhnfToLam (expandOnePointOpen TierBCK HC)
kC_lam0 = reduceWhnf10ToLam (Succ (Succ (Succ Zero))) (expandOnePointOpen TierBCK HC) Refl

kC_lam1 :: foreach (f :: PTerm) -> PWhnfToLam (PApp (expandOnePointOpen TierBCK HC) f)
kC_lam1 f =
    instLamP1
        (expandOnePointOpen TierBCK HC)
        f
        (expandBetaClosed BasisKappa (basisCombTree BC_Kappa_C))
        (reduceWhnf10ToLam (Succ (Succ (Succ Zero))) (PApp (expandOnePointOpen TierBCK HC) (PVar Zero)) Refl)

kC_lam2 :: foreach (f :: PTerm) (x :: PTerm) -> PWhnfToLam (PApp (PApp (expandOnePointOpen TierBCK HC) f) x)
kC_lam2 f x =
    instLamP2
        (expandOnePointOpen TierBCK HC)
        f
        x
        (expandBetaClosed BasisKappa (basisCombTree BC_Kappa_C))
        (reduceWhnf10ToLam (Succ (Succ (Succ Zero))) (PApp (PApp (expandOnePointOpen TierBCK HC) (PVar (Succ Zero))) (PVar Zero)) Refl)

kC_step ::
    foreach (f :: PTerm) (x :: PTerm) (y :: PTerm) ->
    PWhnfStepsTo (PApp (PApp (PApp (expandOnePointOpen TierBCK HC) f) x) y) (PApp (PApp f y) x)
kC_step f x y =
    instP_C
        (expandOnePointOpen TierBCK HC)
        f
        x
        y
        (expandBetaClosed BasisKappa (basisCombTree BC_Kappa_C))
        ( reduceWhnf10
            (Succ (Succ (Succ Zero)))
            (PApp (PApp (PApp (expandOnePointOpen TierBCK HC) (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero))
            (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))
            Refl
        )

-- Primitive pure-WHNF laws for relevant Rosser rho (T, Q, I, J) and compositional R, C, B, W.
rT_step ::
    foreach (x :: PTerm) (y :: PTerm) ->
    PWhnfStepsTo (PApp (PApp (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)) x) y) (PApp y x)
rT_step x y =
    instP_T
        (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T))
        x
        y
        (expandBetaClosed BasisRho (rhoPrimTree RP_T))
        ( reduceWhnf10
            (Succ (Succ (Succ Zero)))
            (PApp (PApp (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)) (PVar (Succ Zero))) (PVar Zero))
            (PApp (PVar Zero) (PVar (Succ Zero)))
            Refl
        )

rQ_step ::
    foreach (a :: PTerm) (b :: PTerm) (c :: PTerm) ->
    PWhnfStepsTo
        (PApp (PApp (PApp (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_Q)) a) b) c)
        (PApp a (PApp (PApp (PLam (PVar Zero)) c) b))
rQ_step a b c =
    instP_Q
        (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_Q))
        a
        b
        c
        (expandBetaClosed BasisRho (rhoPrimTree RP_Q))
        ( reduceWhnf10
            (Succ (Succ (Succ (Succ Zero))))
            (PApp (PApp (PApp (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_Q)) (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero))
            (PApp (PVar (Succ (Succ Zero))) (PApp (PApp (PLam (PVar Zero)) (PVar Zero)) (PVar (Succ Zero))))
            Refl
        )

rI_lam0 :: PWhnfToLam (expandOnePointOpen TierBCIW HI)
rI_lam0 =
    reduceWhnf10ToLam
        (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
        (expandOnePointOpen TierBCIW HI)
        Refl

rI_step :: foreach (x :: PTerm) -> PWhnfStepsTo (PApp (expandOnePointOpen TierBCIW HI) x) x
rI_step x =
    instP_I
        (expandOnePointOpen TierBCIW HI)
        x
        (expandBetaClosed BasisRho (rhoPrimTree RP_I))
        ( reduceWhnf10
            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            (PApp (expandOnePointOpen TierBCIW HI) (PVar Zero))
            (PVar Zero)
            Refl
        )

rJ_lam1 ::
    foreach (a :: PTerm) ->
    PWhnfToLam (PApp (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J)) a)
rJ_lam1 a =
    instLamP1
        (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J))
        a
        (expandBetaClosed BasisRho (rhoPrimTree RP_J))
        ( reduceWhnf10ToLam
            (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
            (PApp (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J)) (PVar Zero))
            Refl
        )

rJ_lam2 ::
    foreach (a :: PTerm) (b :: PTerm) ->
    PWhnfToLam (PApp (PApp (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J)) a) b)
rJ_lam2 a b =
    instLamP2
        (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J))
        a
        b
        (expandBetaClosed BasisRho (rhoPrimTree RP_J))
        ( reduceWhnf10ToLam
            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            (PApp (PApp (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J)) (PVar (Succ Zero))) (PVar Zero))
            Refl
        )

rJ_lam3 ::
    foreach (a :: PTerm) (b :: PTerm) (c :: PTerm) ->
    PWhnfToLam (PApp (PApp (PApp (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J)) a) b) c)
rJ_lam3 a b c =
    instLamP3
        (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J))
        a
        b
        c
        (expandBetaClosed BasisRho (rhoPrimTree RP_J))
        ( reduceWhnf10ToLam
            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            (PApp (PApp (PApp (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J)) (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero))
            Refl
        )

rJ_step ::
    foreach (a :: PTerm) (b :: PTerm) (c :: PTerm) (d :: PTerm) ->
    PWhnfStepsTo
        (PApp (PApp (PApp (PApp (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J)) a) b) c) d)
        (PApp (PApp a b) (PApp (PApp a d) c))
rJ_step a b c d =
    instP_J
        (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J))
        a
        b
        c
        d
        (expandBetaClosed BasisRho (rhoPrimTree RP_J))
        ( reduceWhnf10
            (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
            (PApp (PApp (PApp (PApp (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J)) (PVar (Succ (Succ (Succ Zero))))) (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero))
            (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar (Succ (Succ Zero)))) (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar Zero)) (PVar (Succ Zero))))
            Refl
        )

-- Compositional pure-WHNF laws for Rosser R = J T, C = R R R, B = R (Q T) (J R), W = B (R T) (B (R I) (C (B J T))).
rR_lam2 ::
    foreach (a :: PTerm) (b :: PTerm) ->
    PWhnfToLam (PApp (PApp (expandBetaTree (basisLeaf BasisRho) (rhoRTree RR_R)) a) b)
rR_lam2 a b = rJ_lam3 (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)) a b

rR_step ::
    foreach (a :: PTerm) (b :: PTerm) (c :: PTerm) ->
    PWhnfStepsTo
        (PApp (PApp (PApp (expandBetaTree (basisLeaf BasisRho) (rhoRTree RR_R)) a) b) c)
        (PApp (PApp b c) a)
rR_step a b c =
    let rT = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)
     in starTrans
            (rJ_step rT a b c)
            ( starTrans
                (rT_step a (PApp (PApp rT c) b))
                (pWhnfStepsAppL (rT_step c b))
            )

rC_lam0 :: PWhnfToLam (expandOnePointOpen TierBCIW HC)
rC_lam0 =
    let rR = expandBetaTree (basisLeaf BasisRho) (rhoRTree RR_R)
     in rR_lam2 rR rR

rC_lam1 :: foreach (f :: PTerm) -> PWhnfToLam (PApp (expandOnePointOpen TierBCIW HC) f)
rC_lam1 f =
    let rR = expandBetaTree (basisLeaf BasisRho) (rhoRTree RR_R)
     in pWhnfToLamPre (rR_step rR rR f) (rR_lam2 f rR)

rC_lam2 :: foreach (f :: PTerm) (x :: PTerm) -> PWhnfToLam (PApp (PApp (expandOnePointOpen TierBCIW HC) f) x)
rC_lam2 f x =
    let rR = expandBetaTree (basisLeaf BasisRho) (rhoRTree RR_R)
     in pWhnfToLamPre
            (starTrans (pWhnfStepsAppL (rR_step rR rR f)) (rR_step f rR x))
            (rR_lam2 x f)

rC_step ::
    foreach (f :: PTerm) (x :: PTerm) (y :: PTerm) ->
    PWhnfStepsTo (PApp (PApp (PApp (expandOnePointOpen TierBCIW HC) f) x) y) (PApp (PApp f y) x)
rC_step f x y =
    let rR = expandBetaTree (basisLeaf BasisRho) (rhoRTree RR_R)
     in starTrans
            (pWhnfStepsAppL (pWhnfStepsAppL (rR_step rR rR f)))
            (starTrans (pWhnfStepsAppL (rR_step f rR x)) (rR_step x f y))

rB_lam0 :: PWhnfToLam (expandOnePointOpen TierBCIW HB)
rB_lam0 =
    let rT = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)
        rQ = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_Q)
        rJ = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J)
        rR = expandBetaTree (basisLeaf BasisRho) (rhoRTree RR_R)
     in rR_lam2 (PApp rQ rT) (PApp rJ rR)

rB_lam1 :: foreach (f :: PTerm) -> PWhnfToLam (PApp (expandOnePointOpen TierBCIW HB) f)
rB_lam1 f =
    let rT = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)
        rQ = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_Q)
        rJ = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J)
        rR = expandBetaTree (basisLeaf BasisRho) (rhoRTree RR_R)
     in pWhnfToLamPre (rR_step (PApp rQ rT) (PApp rJ rR) f) (rJ_lam3 rR f (PApp rQ rT))

rB_lam2 :: foreach (f :: PTerm) (g :: PTerm) -> PWhnfToLam (PApp (PApp (expandOnePointOpen TierBCIW HB) f) g)
rB_lam2 f g =
    let rT = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)
        rQ = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_Q)
        rJ = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J)
        rR = expandBetaTree (basisLeaf BasisRho) (rhoRTree RR_R)
     in pWhnfToLamPre
            (starTrans (pWhnfStepsAppL (rR_step (PApp rQ rT) (PApp rJ rR) f)) (rJ_step rR f (PApp rQ rT) g))
            (rR_lam2 f (PApp (PApp rR g) (PApp rQ rT)))

rB_step ::
    foreach (f :: PTerm) (g :: PTerm) (x :: PTerm) ->
    PWhnfStepsTo
        (PApp (PApp (PApp (expandOnePointOpen TierBCIW HB) f) g) x)
        (PApp f (PApp (PApp (PLam (PVar Zero)) g) x))
rB_step f g x =
    let rT = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)
        rQ = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_Q)
        rJ = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J)
        rR = expandBetaTree (basisLeaf BasisRho) (rhoRTree RR_R)
     in starTrans
            (pWhnfStepsAppL (pWhnfStepsAppL (rR_step (PApp rQ rT) (PApp rJ rR) f)))
            ( starTrans
                (pWhnfStepsAppL (rJ_step rR f (PApp rQ rT) g))
                ( starTrans
                    (rR_step f (PApp (PApp rR g) (PApp rQ rT)) x)
                    ( starTrans
                        (pWhnfStepsAppL (rR_step g (PApp rQ rT) x))
                        ( starTrans
                            (pWhnfStepsAppL (rQ_step rT x g))
                            (rT_step (PApp (PApp (PLam (PVar Zero)) g) x) f)
                        )
                    )
                )
            )

rW_lam0 :: PWhnfToLam (expandOnePointOpen TierBCIW HW)
rW_lam0 =
    let rT = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)
        rI = expandOnePointOpen TierBCIW HI
        rJ = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J)
        rR = expandBetaTree (basisLeaf BasisRho) (rhoRTree RR_R)
        rC = expandOnePointOpen TierBCIW HC
        rB = expandOnePointOpen TierBCIW HB
     in rB_lam2 (PApp rR rT) (PApp (PApp rB (PApp rR rI)) (PApp rC (PApp (PApp rB rJ) rT)))

rW_lam1 :: foreach (f :: PTerm) -> PWhnfToLam (PApp (expandOnePointOpen TierBCIW HW) f)
rW_lam1 f =
    let rT = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)
        rI = expandOnePointOpen TierBCIW HI
        rJ = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J)
        rR = expandBetaTree (basisLeaf BasisRho) (rhoRTree RR_R)
        rC = expandOnePointOpen TierBCIW HC
        rB = expandOnePointOpen TierBCIW HB
        m1 = PApp (PApp rB (PApp rR rI)) (PApp rC (PApp (PApp rB rJ) rT))
     in pWhnfToLamPre
            (rB_step (PApp rR rT) m1 f)
            (rR_lam2 rT (PApp (PApp (PLam (PVar Zero)) m1) f))

rW_step ::
    foreach (f :: PTerm) (x :: PTerm) ->
    PWhnfStepsTo
        (PApp (PApp (expandOnePointOpen TierBCIW HW) f) x)
        ( PApp
            (PApp f x)
            ( PApp
                (PApp (PApp (PApp (PLam (PVar Zero)) (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T))) x) (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)))
                (expandOnePointOpen TierBCIW HI)
            )
        )
rW_step f x =
    let rT = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)
        rI = expandOnePointOpen TierBCIW HI
        rJ = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_J)
        rR = expandBetaTree (basisLeaf BasisRho) (rhoRTree RR_R)
        rC = expandOnePointOpen TierBCIW HC
        rB = expandOnePointOpen TierBCIW HB
        m2 = PApp rC (PApp (PApp rB rJ) rT)
        m1 = PApp (PApp rB (PApp rR rI)) m2
        itx = PApp (PApp (PLam (PVar Zero)) rT) x
     in starTrans
            (pWhnfStepsAppL (rB_step (PApp rR rT) m1 f))
            ( starTrans
                (rR_step rT (PApp (PApp (PLam (PVar Zero)) m1) f) x)
                ( starTrans
                    (pWhnfStepsAppL (pWhnfStepsAppL (pWhnfStepsAppL (starSingle PWhnfBeta))))
                    ( starTrans
                        (pWhnfStepsAppL (pWhnfStepsAppL (rB_step (PApp rR rI) m2 f)))
                        ( starTrans
                            (pWhnfStepsAppL (rR_step rI (PApp (PApp (PLam (PVar Zero)) m2) f) x))
                            ( starTrans
                                (pWhnfStepsAppL (pWhnfStepsAppL (pWhnfStepsAppL (pWhnfStepsAppL (starSingle PWhnfBeta)))))
                                ( starTrans
                                    (pWhnfStepsAppL (pWhnfStepsAppL (rC_step (PApp (PApp rB rJ) rT) f x)))
                                    ( starTrans
                                        (pWhnfStepsAppL (pWhnfStepsAppL (pWhnfStepsAppL (rB_step rJ rT x))))
                                        ( starTrans
                                            (rJ_step itx f rI rT)
                                            (pWhnfStepsAppL (starTrans (pWhnfStepsAppL (pWhnfStepsAppL (starSingle PWhnfBeta))) (rT_step x f)))
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )

rWArgToX ::
    foreach (x :: PTerm) ->
    PWhnfStepsTo
        ( PApp
            (PApp (PApp (PApp (PLam (PVar Zero)) (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T))) x) (expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)))
            (expandOnePointOpen TierBCIW HI)
        )
        x
rWArgToX x =
    let rT = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)
        rI = expandOnePointOpen TierBCIW HI
     in starTrans
            (pWhnfStepsAppL (pWhnfStepsAppL (pWhnfStepsAppL (starSingle PWhnfBeta))))
            ( starTrans
                (pWhnfStepsAppL (rT_step x rT))
                (starTrans (rT_step x rI) (rI_step x))
            )

-- Primitive pure-WHNF laws for Barker iota (I, K, S) and compositional B, C, W.
iI_lam0 :: PWhnfToLam (expandOnePointOpen TierSK HI)
iI_lam0 = reduceWhnf10ToLam (Succ Zero) (expandOnePointOpen TierSK HI) Refl

iI_step :: foreach (x :: PTerm) -> PWhnfStepsTo (PApp (expandOnePointOpen TierSK HI) x) x
iI_step x =
    instP_I
        (expandOnePointOpen TierSK HI)
        x
        (expandBetaClosed BasisIota (iotaPrimTree IP_I))
        (reduceWhnf10 (Succ Zero) (PApp (expandOnePointOpen TierSK HI) (PVar Zero)) (PVar Zero) Refl)

iK_lam0 :: PWhnfToLam (expandOnePointOpen TierSK HK)
iK_lam0 = reduceWhnf10ToLam (Succ (Succ Zero)) (expandOnePointOpen TierSK HK) Refl

iK_lam1 :: foreach (x :: PTerm) -> PWhnfToLam (PApp (expandOnePointOpen TierSK HK) x)
iK_lam1 x =
    instLamP1
        (expandOnePointOpen TierSK HK)
        x
        (expandBetaClosed BasisIota (iotaPrimTree IP_K))
        (reduceWhnf10ToLam (Succ (Succ Zero)) (PApp (expandOnePointOpen TierSK HK) (PVar Zero)) Refl)

iK_step :: foreach (x :: PTerm) (y :: PTerm) -> PWhnfStepsTo (PApp (PApp (expandOnePointOpen TierSK HK) x) y) x
iK_step x y =
    instP_K
        (expandOnePointOpen TierSK HK)
        x
        y
        (expandBetaClosed BasisIota (iotaPrimTree IP_K))
        ( reduceWhnf10
            (Succ (Succ Zero))
            (PApp (PApp (expandOnePointOpen TierSK HK) (PVar (Succ Zero))) (PVar Zero))
            (PVar (Succ Zero))
            Refl
        )

iS_lam0 :: PWhnfToLam (expandOnePointOpen TierSK HS)
iS_lam0 = reduceWhnf10ToLam (Succ (Succ Zero)) (expandOnePointOpen TierSK HS) Refl

iS_lam1 :: foreach (f :: PTerm) -> PWhnfToLam (PApp (expandOnePointOpen TierSK HS) f)
iS_lam1 f =
    instLamP1
        (expandOnePointOpen TierSK HS)
        f
        (expandBetaClosed BasisIota (iotaPrimTree IP_S))
        (reduceWhnf10ToLam (Succ (Succ (Succ Zero))) (PApp (expandOnePointOpen TierSK HS) (PVar Zero)) Refl)

iS_lam2 :: foreach (f :: PTerm) (g :: PTerm) -> PWhnfToLam (PApp (PApp (expandOnePointOpen TierSK HS) f) g)
iS_lam2 f g =
    instLamP2
        (expandOnePointOpen TierSK HS)
        f
        g
        (expandBetaClosed BasisIota (iotaPrimTree IP_S))
        (reduceWhnf10ToLam (Succ (Succ (Succ Zero))) (PApp (PApp (expandOnePointOpen TierSK HS) (PVar (Succ Zero))) (PVar Zero)) Refl)

iS_step ::
    foreach (f :: PTerm) (g :: PTerm) (x :: PTerm) ->
    PWhnfStepsTo (PApp (PApp (PApp (expandOnePointOpen TierSK HS) f) g) x) (PApp (PApp f x) (PApp g x))
iS_step f g x =
    instP_S
        (expandOnePointOpen TierSK HS)
        f
        g
        x
        (expandBetaClosed BasisIota (iotaPrimTree IP_S))
        ( reduceWhnf10
            (Succ (Succ (Succ Zero)))
            (PApp (PApp (PApp (expandOnePointOpen TierSK HS) (PVar (Succ (Succ Zero)))) (PVar (Succ Zero))) (PVar Zero))
            (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PApp (PVar (Succ Zero)) (PVar Zero)))
            Refl
        )

iB_lam0 :: PWhnfToLam (expandOnePointOpen TierSK HB)
iB_lam0 =
    let iS = expandOnePointOpen TierSK HS
        iK = expandOnePointOpen TierSK HK
     in iS_lam2 (PApp iK iS) iK

iB_lam1 :: foreach (f :: PTerm) -> PWhnfToLam (PApp (expandOnePointOpen TierSK HB) f)
iB_lam1 f =
    let iS = expandOnePointOpen TierSK HS
        iK = expandOnePointOpen TierSK HK
     in pWhnfToLamPre
            (starTrans (iS_step (PApp iK iS) iK f) (pWhnfStepsAppL (iK_step iS f)))
            (iS_lam1 (PApp iK f))

iB_lam2 :: foreach (f :: PTerm) (g :: PTerm) -> PWhnfToLam (PApp (PApp (expandOnePointOpen TierSK HB) f) g)
iB_lam2 f g =
    let iS = expandOnePointOpen TierSK HS
        iK = expandOnePointOpen TierSK HK
     in pWhnfToLamPre
            (pWhnfStepsAppL (starTrans (iS_step (PApp iK iS) iK f) (pWhnfStepsAppL (iK_step iS f))))
            (iS_lam2 (PApp iK f) g)

iB_step ::
    foreach (f :: PTerm) (g :: PTerm) (x :: PTerm) ->
    PWhnfStepsTo (PApp (PApp (PApp (expandOnePointOpen TierSK HB) f) g) x) (PApp f (PApp g x))
iB_step f g x =
    let iS = expandOnePointOpen TierSK HS
        iK = expandOnePointOpen TierSK HK
     in starTrans
            (pWhnfStepsAppL (pWhnfStepsAppL (starTrans (iS_step (PApp iK iS) iK f) (pWhnfStepsAppL (iK_step iS f)))))
            (starTrans (iS_step (PApp iK f) g x) (pWhnfStepsAppL (iK_step f x)))

iC_lam0 :: PWhnfToLam (expandOnePointOpen TierSK HC)
iC_lam0 =
    let iS = expandOnePointOpen TierSK HS
        iK = expandOnePointOpen TierSK HK
        iB = expandOnePointOpen TierSK HB
     in iS_lam2 (PApp (PApp iB iB) iS) (PApp iK iK)

iC_lam1 :: foreach (f :: PTerm) -> PWhnfToLam (PApp (expandOnePointOpen TierSK HC) f)
iC_lam1 f =
    let iS = expandOnePointOpen TierSK HS
        iK = expandOnePointOpen TierSK HK
        iB = expandOnePointOpen TierSK HB
     in pWhnfToLamPre
            (starTrans (iS_step (PApp (PApp iB iB) iS) (PApp iK iK) f) (pWhnfStepsAppL (iB_step iB iS f)))
            (iB_lam2 (PApp iS f) (PApp (PApp iK iK) f))

iC_lam2 :: foreach (f :: PTerm) (x :: PTerm) -> PWhnfToLam (PApp (PApp (expandOnePointOpen TierSK HC) f) x)
iC_lam2 f x =
    let iS = expandOnePointOpen TierSK HS
        iK = expandOnePointOpen TierSK HK
        iB = expandOnePointOpen TierSK HB
     in pWhnfToLamPre
            ( starTrans
                (pWhnfStepsAppL (starTrans (iS_step (PApp (PApp iB iB) iS) (PApp iK iK) f) (pWhnfStepsAppL (iB_step iB iS f))))
                (iB_step (PApp iS f) (PApp (PApp iK iK) f) x)
            )
            (iS_lam2 f (PApp (PApp (PApp iK iK) f) x))

iC_step ::
    foreach (f :: PTerm) (x :: PTerm) (y :: PTerm) ->
    PWhnfStepsTo
        (PApp (PApp (PApp (expandOnePointOpen TierSK HC) f) x) y)
        (PApp (PApp f y) (PApp (PApp (PApp (PApp (expandOnePointOpen TierSK HK) (expandOnePointOpen TierSK HK)) f) x) y))
iC_step f x y =
    let iS = expandOnePointOpen TierSK HS
        iK = expandOnePointOpen TierSK HK
        iB = expandOnePointOpen TierSK HB
     in starTrans
            (pWhnfStepsAppL (pWhnfStepsAppL (starTrans (iS_step (PApp (PApp iB iB) iS) (PApp iK iK) f) (pWhnfStepsAppL (iB_step iB iS f)))))
            (starTrans (pWhnfStepsAppL (iB_step (PApp iS f) (PApp (PApp iK iK) f) x)) (iS_step f (PApp (PApp (PApp iK iK) f) x) y))

iCArgToX ::
    foreach (f :: PTerm) (x :: PTerm) (y :: PTerm) ->
    PWhnfStepsTo
        (PApp (PApp (PApp (PApp (expandOnePointOpen TierSK HK) (expandOnePointOpen TierSK HK)) f) x) y)
        x
iCArgToX f x y =
    let iK = expandOnePointOpen TierSK HK
     in starTrans (pWhnfStepsAppL (pWhnfStepsAppL (iK_step iK f))) (iK_step x y)

iW_lam0 :: PWhnfToLam (expandOnePointOpen TierSK HW)
iW_lam0 =
    let iS = expandOnePointOpen TierSK HS
        iK = expandOnePointOpen TierSK HK
        iI = expandOnePointOpen TierSK HI
     in iS_lam2 iS (PApp iK iI)

iW_lam1 :: foreach (f :: PTerm) -> PWhnfToLam (PApp (expandOnePointOpen TierSK HW) f)
iW_lam1 f =
    let iS = expandOnePointOpen TierSK HS
        iK = expandOnePointOpen TierSK HK
        iI = expandOnePointOpen TierSK HI
     in pWhnfToLamPre (iS_step iS (PApp iK iI) f) (iS_lam2 f (PApp (PApp iK iI) f))

iW_step ::
    foreach (f :: PTerm) (x :: PTerm) ->
    PWhnfStepsTo
        (PApp (PApp (expandOnePointOpen TierSK HW) f) x)
        (PApp (PApp f x) (PApp (PApp (PApp (expandOnePointOpen TierSK HK) (expandOnePointOpen TierSK HI)) f) x))
iW_step f x =
    let iS = expandOnePointOpen TierSK HS
        iK = expandOnePointOpen TierSK HK
        iI = expandOnePointOpen TierSK HI
     in starTrans (pWhnfStepsAppL (iS_step iS (PApp iK iI) f)) (iS_step f (PApp (PApp iK iI) f) x)

iWArgToX ::
    foreach (f :: PTerm) (x :: PTerm) ->
    PWhnfStepsTo (PApp (PApp (PApp (expandOnePointOpen TierSK HK) (expandOnePointOpen TierSK HI)) f) x) x
iWArgToX f x =
    let _iK = expandOnePointOpen TierSK HK
        iI = expandOnePointOpen TierSK HI
     in starTrans (pWhnfStepsAppL (iK_step iI f)) (iI_step x)

-- | Forward weak-head simulation from 'HTerm' to expanded one-point 'PTerm'.
type PSim :: Tier -> HTerm -> PTerm -> Type
data PSim tier h p where
    PSVar :: PSim tier (HVar x) (PVar x)
    PSComb :: CombInTier tier h -> PSim tier h (expandOnePointOpen tier h)
    PSApp :: PSim tier hf pf -> PSim tier ha pa -> PSim tier (HApp hf ha) (PApp pf pa)
    PSWhnf :: Is p2 -> PWhnfStepsTo p1 p2 -> PSim tier h p2 -> PSim tier h p1

-- | Every basis-clean 'HTerm' simulates its own one-point expansion under 'PSim'.
compileOnePointPSim ::
    foreach (tier :: Tier) (h :: HTerm) ->
    InHBasis tier h ->
    PSim tier h (expandOnePointOpen tier h)
compileOnePointPSim _ (HVar _) IHVar = PSVar
compileOnePointPSim _ _ (IHComb c) = PSComb c
compileOnePointPSim tier (HApp f a) (IHApp df da) =
    PSApp (compileOnePointPSim tier f df) (compileOnePointPSim tier a da)

-- | Inert head-variable probe preservation along 'PSim'.
psimVar :: PSim tier (HVar x) p -> PWhnfStepsTo p (PVar x)
psimVar PSVar = StarRefl
psimVar (PSComb c) = case c of {}
psimVar (PSWhnf _ st s) = starTrans st (psimVar s)

type PSimCombInv :: Tier -> HTerm -> PTerm -> Type
data PSimCombInv tier h p where
    MkPSimCombInv ::
        CombInTier tier h ->
        PWhnfStepsTo p (expandOnePointOpen tier h) ->
        PSimCombInv tier h p

psimToI :: PSim tier HI p -> PWhnfStepsTo p (expandOnePointOpen tier HI)
psimToI (PSComb _) = StarRefl
psimToI (PSWhnf _ st s) = starTrans st (psimToI s)

psimToB :: PSim tier HB p -> PWhnfStepsTo p (expandOnePointOpen tier HB)
psimToB (PSComb _) = StarRefl
psimToB (PSWhnf _ st s) = starTrans st (psimToB s)

psimToC :: PSim tier HC p -> PWhnfStepsTo p (expandOnePointOpen tier HC)
psimToC (PSComb _) = StarRefl
psimToC (PSWhnf _ st s) = starTrans st (psimToC s)

psimToK :: PSim tier HK p -> PSimCombInv tier HK p
psimToK (PSComb c) = MkPSimCombInv c StarRefl
psimToK (PSWhnf _ st s) = case psimToK s of
    MkPSimCombInv c st2 -> MkPSimCombInv c (starTrans st st2)

psimToW :: PSim tier HW p -> PSimCombInv tier HW p
psimToW (PSComb c) = MkPSimCombInv c StarRefl
psimToW (PSWhnf _ st s) = case psimToW s of
    MkPSimCombInv c st2 -> MkPSimCombInv c (starTrans st st2)

psimToS :: PSim tier HS p -> PSimCombInv tier HS p
psimToS (PSComb c) = MkPSimCombInv c StarRefl
psimToS (PSWhnf _ st s) = case psimToS s of
    MkPSimCombInv c st2 -> MkPSimCombInv c (starTrans st st2)

type PSimAppInv :: Tier -> HTerm -> HTerm -> PTerm -> Type
data PSimAppInv tier hf ha p where
    MkPSimAppInv ::
        foreach (pf :: PTerm) (pa :: PTerm) ->
        PWhnfStepsTo p (PApp pf pa) ->
        PSim tier hf pf ->
        PSim tier ha pa ->
        PSimAppInv tier hf ha p

psimAppInv :: foreach (p :: PTerm) -> PSim tier (HApp hf ha) p -> PSimAppInv tier hf ha p
psimAppInv p s = case s of
    PSApp sf sa -> case p of
        PApp pf pa -> MkPSimAppInv pf pa StarRefl sf sa
    PSComb c -> case c of {}
    PSWhnf (Is p2) st s2 -> case psimAppInv p2 s2 of
        MkPSimAppInv pf pa st2 sf sa -> MkPSimAppInv pf pa (starTrans st st2) sf sa

tierIStep :: foreach (tier :: Tier) (x :: PTerm) -> PWhnfStepsTo (PApp (expandOnePointOpen tier HI) x) x
tierIStep TierBCI x = zI_step x
tierIStep TierBCK x = kI_step x
tierIStep TierBCIW x = rI_step x
tierIStep TierSK x = iI_step x

tierBStep ::
    foreach (tier :: Tier) (pf :: PTerm) (pg :: PTerm) (px :: PTerm) ->
    PSim tier f pf ->
    PSim tier g pg ->
    PSim tier x px ->
    PSim tier (HApp f (HApp g x)) (PApp (PApp (PApp (expandOnePointOpen tier HB) pf) pg) px)
tierBStep TierBCI pf pg px sf sg sx =
    PSWhnf (Is (PApp pf (PApp pg px))) (zB_step pf pg px) (PSApp sf (PSApp sg sx))
tierBStep TierBCK pf pg px sf sg sx =
    PSWhnf (Is (PApp pf (PApp pg px))) (kB_step pf pg px) (PSApp sf (PSApp sg sx))
tierBStep TierBCIW pf pg px sf sg sx =
    PSWhnf
        (Is (PApp pf (PApp (PApp (PLam (PVar Zero)) pg) px)))
        (rB_step pf pg px)
        (PSApp sf (PSWhnf (Is (PApp pg px)) (starSingle (PWhnfAppL PWhnfBeta)) (PSApp sg sx)))
tierBStep TierSK pf pg px sf sg sx =
    PSWhnf (Is (PApp pf (PApp pg px))) (iB_step pf pg px) (PSApp sf (PSApp sg sx))

tierCStep ::
    foreach (tier :: Tier) (pf :: PTerm) (px :: PTerm) (py :: PTerm) ->
    PSim tier f pf ->
    PSim tier x px ->
    PSim tier y py ->
    PSim tier (HApp (HApp f y) x) (PApp (PApp (PApp (expandOnePointOpen tier HC) pf) px) py)
tierCStep TierBCI pf px py sf sx sy =
    PSWhnf (Is (PApp (PApp pf py) px)) (zC_step pf px py) (PSApp (PSApp sf sy) sx)
tierCStep TierBCK pf px py sf sx sy =
    PSWhnf (Is (PApp (PApp pf py) px)) (kC_step pf px py) (PSApp (PSApp sf sy) sx)
tierCStep TierBCIW pf px py sf sx sy =
    PSWhnf (Is (PApp (PApp pf py) px)) (rC_step pf px py) (PSApp (PSApp sf sy) sx)
tierCStep TierSK pf px py sf sx sy =
    let iK = expandOnePointOpen TierSK HK
        argTail = PApp (PApp (PApp (PApp iK iK) pf) px) py
     in PSWhnf
            (Is (PApp (PApp pf py) argTail))
            (iC_step pf px py)
            (PSApp (PSApp sf sy) (PSWhnf (Is px) (iCArgToX pf px py) sx))

tierILam0 :: foreach (tier :: Tier) -> PWhnfToLam (expandOnePointOpen tier HI)
tierILam0 TierBCI = zI_lam0
tierILam0 TierBCK = kI_lam0
tierILam0 TierBCIW = rI_lam0
tierILam0 TierSK = iI_lam0

tierBLam0 :: foreach (tier :: Tier) -> PWhnfToLam (expandOnePointOpen tier HB)
tierBLam0 TierBCI = zB_lam0
tierBLam0 TierBCK = kB_lam0
tierBLam0 TierBCIW = rB_lam0
tierBLam0 TierSK = iB_lam0

tierBLam1 :: foreach (tier :: Tier) (pf :: PTerm) -> PWhnfToLam (PApp (expandOnePointOpen tier HB) pf)
tierBLam1 TierBCI pf = zB_lam1 pf
tierBLam1 TierBCK pf = kB_lam1 pf
tierBLam1 TierBCIW pf = rB_lam1 pf
tierBLam1 TierSK pf = iB_lam1 pf

tierBLam2 :: foreach (tier :: Tier) (pf :: PTerm) (pg :: PTerm) -> PWhnfToLam (PApp (PApp (expandOnePointOpen tier HB) pf) pg)
tierBLam2 TierBCI pf pg = zB_lam2 pf pg
tierBLam2 TierBCK pf pg = kB_lam2 pf pg
tierBLam2 TierBCIW pf pg = rB_lam2 pf pg
tierBLam2 TierSK pf pg = iB_lam2 pf pg

tierCLam0 :: foreach (tier :: Tier) -> PWhnfToLam (expandOnePointOpen tier HC)
tierCLam0 TierBCI = zC_lam0
tierCLam0 TierBCK = kC_lam0
tierCLam0 TierBCIW = rC_lam0
tierCLam0 TierSK = iC_lam0

tierCLam1 :: foreach (tier :: Tier) (pf :: PTerm) -> PWhnfToLam (PApp (expandOnePointOpen tier HC) pf)
tierCLam1 TierBCI pf = zC_lam1 pf
tierCLam1 TierBCK pf = kC_lam1 pf
tierCLam1 TierBCIW pf = rC_lam1 pf
tierCLam1 TierSK pf = iC_lam1 pf

tierCLam2 :: foreach (tier :: Tier) (pf :: PTerm) (px :: PTerm) -> PWhnfToLam (PApp (PApp (expandOnePointOpen tier HC) pf) px)
tierCLam2 TierBCI pf px = zC_lam2 pf px
tierCLam2 TierBCK pf px = kC_lam2 pf px
tierCLam2 TierBCIW pf px = rC_lam2 pf px
tierCLam2 TierSK pf px = iC_lam2 pf px

-- | Single-step forward combinator head simulation into one-point pure-WHNF reduction.
psimStep ::
    foreach (tier :: Tier) (h1 :: HTerm) (p1 :: PTerm) ->
    HHeadStep h1 h2 ->
    PSim tier h1 p1 ->
    PSim tier h2 p1
psimStep tier (HApp HI _) p1 HHeadI s = case psimAppInv p1 s of
    MkPSimAppInv _ px st1 sI sx ->
        PSWhnf (Is px) (starTrans st1 (starTrans (pWhnfStepsAppL (psimToI sI)) (tierIStep tier px))) sx
psimStep _ (HApp (HApp HK _) _) p1 HHeadK s = case psimAppInv p1 s of
    MkPSimAppInv pkx py st1 skx _ -> case psimAppInv pkx skx of
        MkPSimAppInv _ px st2 sK sx -> case psimToK sK of
            MkPSimCombInv CIT_K_BCK stK ->
                PSWhnf
                    (Is px)
                    (starTrans st1 (starTrans (pWhnfStepsAppL (starTrans st2 (pWhnfStepsAppL stK))) (kK_step px py)))
                    sx
            MkPSimCombInv CIT_K_SK stK ->
                PSWhnf
                    (Is px)
                    (starTrans st1 (starTrans (pWhnfStepsAppL (starTrans st2 (pWhnfStepsAppL stK))) (iK_step px py)))
                    sx
psimStep tier (HApp (HApp (HApp HB _) _) _) p1 HHeadB s = case psimAppInv p1 s of
    MkPSimAppInv pbfg px st1 sbfg sx -> case psimAppInv pbfg sbfg of
        MkPSimAppInv pbf pg st2 sbf sg -> case psimAppInv pbf sbf of
            MkPSimAppInv _ pf st3 sB sf ->
                let stLead =
                        starTrans
                            st1
                            (pWhnfStepsAppL (starTrans st2 (pWhnfStepsAppL (starTrans st3 (pWhnfStepsAppL (psimToB sB))))))
                 in PSWhnf
                        (Is (PApp (PApp (PApp (expandOnePointOpen tier HB) pf) pg) px))
                        stLead
                        (tierBStep tier pf pg px sf sg sx)
psimStep tier (HApp (HApp (HApp HC _) _) _) p1 HHeadC s = case psimAppInv p1 s of
    MkPSimAppInv pcfx py st1 scfx sy -> case psimAppInv pcfx scfx of
        MkPSimAppInv pcf px st2 scf sx -> case psimAppInv pcf scf of
            MkPSimAppInv _ pf st3 sC sf ->
                let stLead =
                        starTrans
                            st1
                            (pWhnfStepsAppL (starTrans st2 (pWhnfStepsAppL (starTrans st3 (pWhnfStepsAppL (psimToC sC))))))
                 in PSWhnf
                        (Is (PApp (PApp (PApp (expandOnePointOpen tier HC) pf) px) py))
                        stLead
                        (tierCStep tier pf px py sf sx sy)
psimStep _ (HApp (HApp HW _) _) p1 HHeadW s = case psimAppInv p1 s of
    MkPSimAppInv pwf px st1 swf sx -> case psimAppInv pwf swf of
        MkPSimAppInv _ pf st2 sW sf -> case psimToW sW of
            MkPSimCombInv CIT_W_BCIW stW ->
                let rT = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)
                    rI = expandOnePointOpen TierBCIW HI
                    argTail = PApp (PApp (PApp (PApp (PLam (PVar Zero)) rT) px) rT) rI
                 in PSWhnf
                        (Is (PApp (PApp pf px) argTail))
                        (starTrans st1 (starTrans (pWhnfStepsAppL (starTrans st2 (pWhnfStepsAppL stW))) (rW_step pf px)))
                        (PSApp (PSApp sf sx) (PSWhnf (Is px) (rWArgToX px) sx))
            MkPSimCombInv CIT_W_SK stW ->
                let iK = expandOnePointOpen TierSK HK
                    iI = expandOnePointOpen TierSK HI
                    argTail = PApp (PApp (PApp iK iI) pf) px
                 in PSWhnf
                        (Is (PApp (PApp pf px) argTail))
                        (starTrans st1 (starTrans (pWhnfStepsAppL (starTrans st2 (pWhnfStepsAppL stW))) (iW_step pf px)))
                        (PSApp (PSApp sf sx) (PSWhnf (Is px) (iWArgToX pf px) sx))
psimStep _ (HApp (HApp (HApp HS _) _) _) p1 HHeadS s = case psimAppInv p1 s of
    MkPSimAppInv psfg px st1 ssfg sx -> case psimAppInv psfg ssfg of
        MkPSimAppInv psf pg st2 ssf sg -> case psimAppInv psf ssf of
            MkPSimAppInv _ pf st3 sS sf -> case psimToS sS of
                MkPSimCombInv CIT_S_SK stS ->
                    let stLead =
                            starTrans
                                st1
                                (pWhnfStepsAppL (starTrans st2 (pWhnfStepsAppL (starTrans st3 (pWhnfStepsAppL stS)))))
                     in PSWhnf
                            (Is (PApp (PApp pf px) (PApp pg px)))
                            (starTrans stLead (iS_step pf pg px))
                            (PSApp (PSApp sf sx) (PSApp sg sx))
psimStep tier (HApp f _) p1 (HHeadAppL sf') s = case psimAppInv p1 s of
    MkPSimAppInv pf pa st1 sf sa ->
        PSWhnf (Is (PApp pf pa)) st1 (PSApp (psimStep tier f pf sf' sf) sa)

-- | Multi-step forward combinator head simulation into one-point pure-WHNF reduction.
psimSteps ::
    foreach (tier :: Tier) (h1 :: HTerm) (p1 :: PTerm) ->
    HHeadStepsTo h1 h2 ->
    PSim tier h1 p1 ->
    PSim tier h2 p1
psimSteps _ _ _ StarRefl s = s
psimSteps tier h1 p1 (StarStep st rest) s = case hHeadStepTarget h1 st of
    Reveal mid Refl -> psimSteps tier mid p1 rest (psimStep tier h1 p1 st s)

-- | Every combinator WHNF under 'PSim' weak-head reduces to a lambda WHNF in the one-point tree.
psimWhnf :: foreach (tier :: Tier) (h :: HTerm) (p :: PTerm) -> PSim tier h p -> HWhnf h -> PWhnfToLam p
psimWhnf tier HI _ s HW_I0 = pWhnfToLamPre (psimToI s) (tierILam0 tier)
psimWhnf _ HK _ s HW_K0 = case psimToK s of
    MkPSimCombInv CIT_K_BCK st -> pWhnfToLamPre st kK_lam0
    MkPSimCombInv CIT_K_SK st -> pWhnfToLamPre st iK_lam0
psimWhnf _ (HApp HK _) p s HW_K1 = case psimAppInv p s of
    MkPSimAppInv _ px st1 sK _ -> case psimToK sK of
        MkPSimCombInv CIT_K_BCK stK -> pWhnfToLamPre (starTrans st1 (pWhnfStepsAppL stK)) (kK_lam1 px)
        MkPSimCombInv CIT_K_SK stK -> pWhnfToLamPre (starTrans st1 (pWhnfStepsAppL stK)) (iK_lam1 px)
psimWhnf tier HB _ s HW_B0 = pWhnfToLamPre (psimToB s) (tierBLam0 tier)
psimWhnf tier (HApp HB _) p s HW_B1 = case psimAppInv p s of
    MkPSimAppInv _ pf st1 sB _ ->
        pWhnfToLamPre (starTrans st1 (pWhnfStepsAppL (psimToB sB))) (tierBLam1 tier pf)
psimWhnf tier (HApp (HApp HB _) _) p s HW_B2 = case psimAppInv p s of
    MkPSimAppInv pbf pg st1 sbf _ -> case psimAppInv pbf sbf of
        MkPSimAppInv _ pf st2 sB _ ->
            pWhnfToLamPre (starTrans st1 (pWhnfStepsAppL (starTrans st2 (pWhnfStepsAppL (psimToB sB))))) (tierBLam2 tier pf pg)
psimWhnf tier HC _ s HW_C0 = pWhnfToLamPre (psimToC s) (tierCLam0 tier)
psimWhnf tier (HApp HC _) p s HW_C1 = case psimAppInv p s of
    MkPSimAppInv _ pf st1 sC _ ->
        pWhnfToLamPre (starTrans st1 (pWhnfStepsAppL (psimToC sC))) (tierCLam1 tier pf)
psimWhnf tier (HApp (HApp HC _) _) p s HW_C2 = case psimAppInv p s of
    MkPSimAppInv pcf px st1 scf _ -> case psimAppInv pcf scf of
        MkPSimAppInv _ pf st2 sC _ ->
            pWhnfToLamPre (starTrans st1 (pWhnfStepsAppL (starTrans st2 (pWhnfStepsAppL (psimToC sC))))) (tierCLam2 tier pf px)
psimWhnf _ HW _ s HW_W0 = case psimToW s of
    MkPSimCombInv CIT_W_BCIW st -> pWhnfToLamPre st rW_lam0
    MkPSimCombInv CIT_W_SK st -> pWhnfToLamPre st iW_lam0
psimWhnf _ (HApp HW _) p s HW_W1 = case psimAppInv p s of
    MkPSimAppInv _ pf st1 sW _ -> case psimToW sW of
        MkPSimCombInv CIT_W_BCIW stW -> pWhnfToLamPre (starTrans st1 (pWhnfStepsAppL stW)) (rW_lam1 pf)
        MkPSimCombInv CIT_W_SK stW -> pWhnfToLamPre (starTrans st1 (pWhnfStepsAppL stW)) (iW_lam1 pf)
psimWhnf _ HS _ s HW_S0 = case psimToS s of
    MkPSimCombInv CIT_S_SK st -> pWhnfToLamPre st iS_lam0
psimWhnf _ (HApp HS _) p s HW_S1 = case psimAppInv p s of
    MkPSimAppInv _ pf st1 sS _ -> case psimToS sS of
        MkPSimCombInv CIT_S_SK stS -> pWhnfToLamPre (starTrans st1 (pWhnfStepsAppL stS)) (iS_lam1 pf)
psimWhnf _ (HApp (HApp HS _) _) p s HW_S2 = case psimAppInv p s of
    MkPSimAppInv psf pg st1 ssf _ -> case psimAppInv psf ssf of
        MkPSimAppInv _ pf st2 sS _ -> case psimToS sS of
            MkPSimCombInv CIT_S_SK stS ->
                pWhnfToLamPre (starTrans st1 (pWhnfStepsAppL (starTrans st2 (pWhnfStepsAppL stS)))) (iS_lam2 pf pg)

expandOnePointClosed ::
    foreach (tier :: Tier) (h :: HTerm) ->
    ClosedH h ->
    expandOnePointOpen tier h :~: expandBetaTree (basisLeaf (tierBasis tier)) (compileOnePoint tier h)
expandOnePointClosed _ (HVar _) (VBHVar lt) = case lt of {}
expandOnePointClosed _ HB _ = Refl
expandOnePointClosed _ HC _ = Refl
expandOnePointClosed _ HI _ = Refl
expandOnePointClosed _ HK _ = Refl
expandOnePointClosed _ HW _ = Refl
expandOnePointClosed _ HS _ = Refl
expandOnePointClosed tier (HApp f a) (VBHApp df da) = case tier of
    TierBCI -> case expandOnePointClosed TierBCI f df of
        Refl -> case expandOnePointClosed TierBCI a da of Refl -> Refl
    TierBCK -> case expandOnePointClosed TierBCK f df of
        Refl -> case expandOnePointClosed TierBCK a da of Refl -> Refl
    TierBCIW -> case expandOnePointClosed TierBCIW f df of
        Refl -> case expandOnePointClosed TierBCIW a da of Refl -> Refl
    TierSK -> case expandOnePointClosed TierSK f df of
        Refl -> case expandOnePointClosed TierSK a da of Refl -> Refl

expandOnePointAppVarsAcc ::
    foreach (tier :: Tier) (h :: HTerm) (k :: Nat) (n :: Nat) ->
    expandOnePointOpen tier (appSpineH h (varListH k n))
        :~: appSpineP (expandOnePointOpen tier h) (varListP k n)
expandOnePointAppVarsAcc _ _ _ Zero = Refl
expandOnePointAppVarsAcc tier h k (Succ n) =
    expandOnePointAppVarsAcc tier (HApp h (HVar k)) (Succ k) n

expandOnePointAppVars ::
    foreach (tier :: Tier) (h :: HTerm) (n :: Nat) ->
    expandOnePointOpen tier (appVarsH h n) :~: appVarsP (expandOnePointOpen tier h) n
expandOnePointAppVars tier h n = expandOnePointAppVarsAcc tier h Zero n

inHBasisAppVarsAcc ::
    foreach (tier :: Tier) (h :: HTerm) (k :: Nat) (n :: Nat) ->
    InHBasis tier h ->
    InHBasis tier (appSpineH h (varListH k n))
inHBasisAppVarsAcc _ _ _ Zero bh = bh
inHBasisAppVarsAcc tier h k (Succ n) bh =
    inHBasisAppVarsAcc tier (HApp h (HVar k)) (Succ k) n (IHApp bh IHVar)

inHBasisAppVars ::
    foreach (tier :: Tier) (h :: HTerm) (n :: Nat) ->
    InHBasis tier h ->
    InHBasis tier (appVarsH h n)
inHBasisAppVars tier h n bh = inHBasisAppVarsAcc tier h Zero n bh

{- | Layer 2 WHNF-preserving simulation: every closed basis-clean 'HTerm' that
head-reduces to a combinator WHNF compiles to a one-point 'BetaTree' whose
expansion weak-head reduces to a lambda WHNF.
-}
compileOnePointWhnfSim ::
    foreach (tier :: Tier) (h :: HTerm) ->
    ClosedH h ->
    InHBasis tier h ->
    HWhnfResult h ->
    PWhnfToLam (expandBetaTree (basisLeaf (tierBasis tier)) (compileOnePoint tier h))
compileOnePointWhnfSim tier h ch bh (MkHWhnfResult v st wv) =
    case expandOnePointClosed tier h ch of
        Refl ->
            psimWhnf
                tier
                v
                (expandOnePointOpen tier h)
                (psimSteps tier h (expandOnePointOpen tier h) st (compileOnePointPSim tier h bh))
                wv

{- | Layer 2 observable Scott-probe adequacy: if @appVarsH h n@ deterministically
head-reduces to probe @HVar i@, then the expanded one-point tree applied to @n@
probes deterministically weak-head reduces to @PVar i@.
-}
compileOnePointProbeSim ::
    foreach (tier :: Tier) (h :: HTerm) (n :: Nat) ->
    ClosedH h ->
    InHBasis tier h ->
    HHeadStepsTo (appVarsH h n) (HVar i) ->
    PWhnfStepsTo (appVarsP (expandBetaTree (basisLeaf (tierBasis tier)) (compileOnePoint tier h)) n) (PVar i)
compileOnePointProbeSim tier h n ch bh st =
    case expandOnePointClosed tier h ch of
        Refl -> case expandOnePointAppVars tier h n of
            Refl ->
                psimVar
                    ( psimSteps
                        tier
                        (appVarsH h n)
                        (expandOnePointOpen tier (appVarsH h n))
                        st
                        (compileOnePointPSim tier (appVarsH h n) (inHBasisAppVars tier h n bh))
                    )

-- Exact pure-beta normal-form reductions for Barker iota {I, K, S, B, C, W}.

-- | Barker @I = iota iota@ pure-beta reduces to @\x. x@.
iotaIRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisIota) (iotaPrimTree IP_I)) (combPTerm CN_I)
iotaIRed =
    reduceByPath
        ( RHere
            : RAppL RHere
            : RAppL (RAppL RHere)
            : RAppL RHere
            : RHere
            : RAppL RHere
            : RHere
            : RLam (RAppL RHere)
            : RLam RHere
            : []
        )
        (expandBetaTree (basisLeaf BasisIota) (iotaPrimTree IP_I))
        (combPTerm CN_I)
        Refl

-- | Barker @K = iota (iota (iota iota))@ pure-beta reduces to @\x y. x@.
iotaKRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisIota) (iotaPrimTree IP_K)) (combPTerm CN_K)
iotaKRed =
    pBetaStepsTrans
        (pBetaStepsAppR (pBetaStepsAppR iotaIRed))
        ( reduceByPath
            ( RHere
                : RAppL (RAppL RHere)
                : RAppL (RAppL (RAppL RHere))
                : RAppL (RAppL RHere)
                : RAppL RHere
                : RHere
                : RAppL RHere
                : RHere
                : []
            )
            (PApp (basisLeaf BasisIota) (PApp (basisLeaf BasisIota) (combPTerm CN_I)))
            (combPTerm CN_K)
            Refl
        )

-- | Barker @S = iota (iota (iota (iota iota)))@ pure-beta reduces to @\x y z. x z (y z)@.
iotaSRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisIota) (iotaPrimTree IP_S)) (combPTerm CN_S)
iotaSRed =
    pBetaStepsTrans
        (pBetaStepsAppR iotaKRed)
        ( reduceByPath
            (RHere : RAppL RHere : RHere : [])
            (PApp (basisLeaf BasisIota) (combPTerm CN_K))
            (combPTerm CN_S)
            Refl
        )

-- | Barker @B = S (K S) K@ pure-beta reduces to @\f g x. f (g x)@.
iotaBRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisIota) (iotaBTree IB_B)) (combPTerm CN_B)
iotaBRed =
    pBetaStepsTrans
        (pBetaStepsApp (pBetaStepsApp iotaSRed (pBetaStepsApp iotaKRed iotaSRed)) iotaKRed)
        ( reduceByPath
            ( RAppL RHere
                : RHere
                : RLam (RAppL (RAppL RHere))
                : RLam (RAppL RHere)
                : RLam RHere
                : RLam (RLam (RLam (RAppL (RAppL RHere))))
                : RLam (RLam (RLam (RAppL RHere)))
                : []
            )
            (PApp (PApp (combPTerm CN_S) (PApp (combPTerm CN_K) (combPTerm CN_S))) (combPTerm CN_K))
            (combPTerm CN_B)
            Refl
        )

-- | Barker @C = S (B B S) (K K)@ pure-beta reduces to @\f x y. f y x@.
iotaCRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisIota) (iotaCombTree IC_C)) (combPTerm CN_C)
iotaCRed =
    pBetaStepsTrans
        (pBetaStepsApp (pBetaStepsApp iotaSRed (pBetaStepsApp (pBetaStepsApp iotaBRed iotaBRed) iotaSRed)) (pBetaStepsApp iotaKRed iotaKRed))
        ( reduceByPath
            ( RAppL RHere
                : RHere
                : RLam (RAppL (RAppL (RAppL RHere)))
                : RLam (RAppL (RAppL RHere))
                : RLam (RAppL RHere)
                : RLam (RAppL RHere)
                : RLam RHere
                : RLam (RLam (RAppL RHere))
                : RLam (RLam RHere)
                : RLam (RLam (RLam (RAppR (RAppL (RAppL (RAppL RHere))))))
                : RLam (RLam (RLam (RAppR (RAppL (RAppL RHere)))))
                : RLam (RLam (RLam (RAppR (RAppL RHere))))
                : RLam (RLam (RLam (RAppR RHere)))
                : []
            )
            (PApp (PApp (combPTerm CN_S) (PApp (PApp (combPTerm CN_B) (combPTerm CN_B)) (combPTerm CN_S))) (PApp (combPTerm CN_K) (combPTerm CN_K)))
            (combPTerm CN_C)
            Refl
        )

-- | Barker @W = S S (K I)@ pure-beta reduces to @\f x. f x x@.
iotaWRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisIota) (iotaCombTree IC_W)) (combPTerm CN_W)
iotaWRed =
    pBetaStepsTrans
        (pBetaStepsApp (pBetaStepsApp iotaSRed iotaSRed) (pBetaStepsApp iotaKRed iotaIRed))
        ( reduceByPath
            ( RAppL RHere
                : RHere
                : RLam (RAppL RHere)
                : RLam RHere
                : RLam (RLam (RAppR (RAppL (RAppL RHere))))
                : RLam (RLam (RAppR (RAppL RHere)))
                : RLam (RLam (RAppR RHere))
                : []
            )
            (PApp (PApp (combPTerm CN_S) (combPTerm CN_S)) (PApp (combPTerm CN_K) (combPTerm CN_I)))
            (combPTerm CN_W)
            Refl
        )

{- | Untyped pure-beta compilation simulation across all four one-point corners
(@zeta@, @kappa@, Rosser @rho@, Barker @iota@) for any closed basis-clean 'HTerm'.
-}
compileOnePointBetaSim ::
    foreach (tier :: Tier) (h :: HTerm) ->
    ClosedH h ->
    InHBasis tier h ->
    PBetaStepsTo (expandBetaTree (basisLeaf (tierBasis tier)) (compileOnePoint tier h)) (htermToPTerm h)
compileOnePointBetaSim _ (HVar _) (VBHVar lt) _ = case lt of {}
compileOnePointBetaSim tier HB _ (IHComb CIT_B) = case tier of
    TierBCI -> zetaBRed
    TierBCK -> kappaBRed
    TierBCIW -> rhoBRed
    TierSK -> iotaBRed
compileOnePointBetaSim tier HC _ (IHComb CIT_C) = case tier of
    TierBCI -> zetaCRed
    TierBCK -> kappaCRed
    TierBCIW -> rhoCRed
    TierSK -> iotaCRed
compileOnePointBetaSim tier HI _ (IHComb CIT_I) = case tier of
    TierBCI -> zetaIRed
    TierBCK -> kappaIRed
    TierBCIW -> rhoIRed
    TierSK -> iotaIRed
compileOnePointBetaSim _ HK _ (IHComb CIT_K_BCK) = kappaKRed
compileOnePointBetaSim _ HK _ (IHComb CIT_K_SK) = iotaKRed
compileOnePointBetaSim _ HW _ (IHComb CIT_W_BCIW) = rhoWRed
compileOnePointBetaSim _ HW _ (IHComb CIT_W_SK) = iotaWRed
compileOnePointBetaSim _ HS _ (IHComb CIT_S_SK) = iotaSRed
compileOnePointBetaSim _ (HApp _ _) _ (IHComb c) = case c of {}
compileOnePointBetaSim tier (HApp f a) (VBHApp df da) (IHApp bf ba) = case tier of
    TierBCI -> pBetaStepsApp (compileOnePointBetaSim TierBCI f df bf) (compileOnePointBetaSim TierBCI a da ba)
    TierBCK -> pBetaStepsApp (compileOnePointBetaSim TierBCK f df bf) (compileOnePointBetaSim TierBCK a da ba)
    TierBCIW -> pBetaStepsApp (compileOnePointBetaSim TierBCIW f df bf) (compileOnePointBetaSim TierBCIW a da ba)
    TierSK -> pBetaStepsApp (compileOnePointBetaSim TierSK f df bf) (compileOnePointBetaSim TierSK a da ba)

{- | End-to-end WHNF-preserving one-point lowering theorem across all four corners
(@zeta@, @kappa@, Rosser @rho@, Barker @iota@): if closed pure lambda term @e@
weak-head reduces to a lambda WHNF, then its compiled one-point tree expansion
weak-head reduces to a lambda WHNF.
-}
lowerOnePointWhnfSim ::
    foreach (tier :: Tier) (e :: PTerm) (tree :: BetaTree) ->
    ClosedP e ->
    lowerPTermToOnePoint tier e :~: Just tree ->
    PWhnfStepsTo e (PLam b) ->
    PWhnfToLam (expandBetaTree (basisLeaf (tierBasis tier)) tree)
lowerOnePointWhnfSim tier e _ ce eq steps = case reveal (abstractPTerm tier e) of
    Reveal Nothing eqA -> case eqA of Refl -> case eq of {}
    Reveal (Just ht) eqA -> case eqA of
        Refl -> case eq of
            Refl ->
                compileOnePointWhnfSim
                    tier
                    ht
                    (abstractPTermClosed tier e ht ce eqA)
                    (abstractPTermInBasis tier e ht eqA)
                    (abstractWhnfSim tier e ht eqA steps)

{- | End-to-end observable Scott-probe adequacy across all four one-point corners
(@zeta@, @kappa@, Rosser @rho@, Barker @iota@): if closed @e@ applied to @n@
distinct probes weak-head reduces to probe @PVar i@, then its expanded one-point
tree applied to @n@ probes deterministically weak-head reduces to @PVar i@.
-}
lowerOnePointProbeSim ::
    foreach (tier :: Tier) (e :: PTerm) (tree :: BetaTree) (n :: Nat) ->
    ClosedP e ->
    lowerPTermToOnePoint tier e :~: Just tree ->
    PWhnfStepsTo (appVarsP e n) (PVar i) ->
    PWhnfStepsTo (appVarsP (expandBetaTree (basisLeaf (tierBasis tier)) tree) n) (PVar i)
lowerOnePointProbeSim tier e _ n ce eq steps = case reveal (abstractPTerm tier e) of
    Reveal Nothing eqA -> case eqA of Refl -> case eq of {}
    Reveal (Just ht) eqA -> case eqA of
        Refl -> case eq of
            Refl ->
                compileOnePointProbeSim
                    tier
                    ht
                    n
                    (abstractPTermClosed tier e ht ce eqA)
                    (abstractPTermInBasis tier e ht eqA)
                    (abstractProbeSim tier e ht n eqA steps)

-- | End-to-end prefix-free bit-code round-trip for 'lowerPTermToOnePointBits'.
lowerOnePointBitsRoundTrip ::
    foreach (tier :: Tier) (e :: PTerm) (tree :: BetaTree) (bs :: List Bit) ->
    lowerPTermToOnePoint tier e :~: Just tree ->
    lowerPTermToOnePointBits tier e :~: Just bs ->
    decodeBetaBits bs :~: Just tree
lowerOnePointBitsRoundTrip tier e _ _ eqT eqB = case reveal (abstractPTerm tier e) of
    Reveal Nothing eqA -> case eqA of Refl -> case eqT of {}
    Reveal (Just ht) eqA -> case eqA of
        Refl -> case eqT of
            Refl -> case eqB of
                Refl -> betaBitsRoundTrip (compileOnePoint tier ht)

--------------------------------------------------------------------------------
-- Mixed-basis application simulation
--------------------------------------------------------------------------------

-- | Layer 2 with the basis retained at each primitive.
type MixedPSim :: HTerm -> PTerm -> Type
data MixedPSim h p where
    MPVar :: MixedPSim (HVar x) (PVar x)
    MPComb :: foreach (tier :: Tier) -> CombInTier tier h -> MixedPSim h (expandOnePointOpen tier h)
    MPApp :: MixedPSim f pf -> MixedPSim a pa -> MixedPSim (HApp f a) (PApp pf pa)
    MPWhnf :: foreach (q :: PTerm) -> PWhnfStepsTo p q -> MixedPSim h q -> MixedPSim h p

-- | A homogeneous group keeps its own primitive representations when linked.
liftPSim :: foreach (tier :: Tier) -> PSim tier h p -> MixedPSim h p
liftPSim _ PSVar = MPVar
liftPSim tier (PSComb c) = MPComb tier c
liftPSim tier (PSApp f a) = MPApp (liftPSim tier f) (liftPSim tier a)
liftPSim tier (PSWhnf (Is q) st s) = MPWhnf q st (liftPSim tier s)

-- | Locate a known primitive through its left application spine.
type PrimitiveHead :: Nat -> HTerm -> Type
data PrimitiveHead n h where
    AtPrim :: CombInTier tier h -> PrimitiveHead Zero h
    AtApp :: PrimitiveHead n f -> PrimitiveHead (Succ n) (HApp f a)

-- | The head's expansion and its still-lazy arguments.
type MixedSpine :: Nat -> HTerm -> PTerm -> Type
data MixedSpine n h p where
    MSPrim :: foreach (tier :: Tier) -> CombInTier tier h -> MixedSpine Zero h (expandOnePointOpen tier h)
    MSArg :: foreach (a :: PTerm) -> MixedSpine n f pf -> MixedPSim ha a -> MixedSpine (Succ n) (HApp f ha) (PApp pf a)

-- | The weak-head prefix needed to expose the primitive spine.
type ExposedSpine :: Nat -> HTerm -> PTerm -> Type
data ExposedSpine n h p where
    ExposedSpine :: foreach (q :: PTerm) -> PWhnfStepsTo p q -> MixedSpine n h q -> ExposedSpine n h p

-- | An application cannot be an atomic combinator.
impossibleAppComb :: CombInTier tier (HApp f a) -> value
impossibleAppComb c = case c of {}

-- | A variable cannot be an atomic combinator.
impossibleVarComb :: CombInTier tier (HVar x) -> value
impossibleVarComb c = case c of {}

exposeMixedSpine :: foreach (p :: PTerm) -> PrimitiveHead n h -> MixedPSim h p -> ExposedSpine n h p
exposeMixedSpine p headH related = case related of
    MPVar -> case headH of AtPrim c -> impossibleVarComb c
    MPComb tier c -> case headH of
        AtPrim _ -> ExposedSpine p StarRefl (MSPrim tier c)
        AtApp _ -> impossibleAppComb c
    MPApp sf sa -> case headH of
        AtPrim c -> impossibleAppComb c
        AtApp headF -> case p of
            PApp f a -> case exposeMixedSpine f headF sf of
                ExposedSpine q steps spine -> ExposedSpine (PApp q a) (pWhnfStepsAppL steps) (MSArg a spine sa)
    MPWhnf q steps rest -> case exposeMixedSpine q headH rest of
        ExposedSpine end restSteps spine -> ExposedSpine end (starTrans steps restSteps) spine

-- | Lift one head step through primitive encodings drawn from different bases.
mixedPSimStep ::
    foreach (h :: HTerm) (p :: PTerm) ->
    HHeadStep h h' ->
    MixedPSim h p ->
    MixedPSim h' p
mixedPSimStep (HApp HI _) p HHeadI s =
    case exposeMixedSpine p (AtApp (AtPrim (CIT_I :: CombInTier TierBCI HI))) s of
        ExposedSpine _ prefix (MSArg x (MSPrim tier _) sx) ->
            MPWhnf x (starTrans prefix (tierIStep tier x)) sx
mixedPSimStep (HApp (HApp HK _) _) p HHeadK s =
    case exposeMixedSpine p (AtApp (AtApp (AtPrim CIT_K_BCK))) s of
        ExposedSpine _ prefix (MSArg y (MSArg x (MSPrim _ c) sx) _) -> case c of
            CIT_K_BCK -> MPWhnf x (starTrans prefix (kK_step x y)) sx
            CIT_K_SK -> MPWhnf x (starTrans prefix (iK_step x y)) sx
mixedPSimStep (HApp (HApp (HApp HB _) _) _) p HHeadB s =
    case exposeMixedSpine p (AtApp (AtApp (AtApp (AtPrim (CIT_B :: CombInTier TierBCI HB))))) s of
        ExposedSpine _ prefix (MSArg x (MSArg g (MSArg f (MSPrim tier _) sf) sg) sx) ->
            case tier of
                TierBCI -> MPWhnf (PApp f (PApp g x)) (starTrans prefix (zB_step f g x)) (MPApp sf (MPApp sg sx))
                TierBCK -> MPWhnf (PApp f (PApp g x)) (starTrans prefix (kB_step f g x)) (MPApp sf (MPApp sg sx))
                TierBCIW ->
                    MPWhnf
                        (PApp f (PApp (PApp (PLam (PVar Zero)) g) x))
                        (starTrans prefix (rB_step f g x))
                        (MPApp sf (MPWhnf (PApp g x) (starSingle (PWhnfAppL PWhnfBeta)) (MPApp sg sx)))
                TierSK -> MPWhnf (PApp f (PApp g x)) (starTrans prefix (iB_step f g x)) (MPApp sf (MPApp sg sx))
mixedPSimStep (HApp (HApp (HApp HC _) _) _) p HHeadC s =
    case exposeMixedSpine p (AtApp (AtApp (AtApp (AtPrim (CIT_C :: CombInTier TierBCI HC))))) s of
        ExposedSpine _ prefix (MSArg y (MSArg x (MSArg f (MSPrim tier _) sf) sx) sy) ->
            case tier of
                TierBCI -> MPWhnf (PApp (PApp f y) x) (starTrans prefix (zC_step f x y)) (MPApp (MPApp sf sy) sx)
                TierBCK -> MPWhnf (PApp (PApp f y) x) (starTrans prefix (kC_step f x y)) (MPApp (MPApp sf sy) sx)
                TierBCIW -> MPWhnf (PApp (PApp f y) x) (starTrans prefix (rC_step f x y)) (MPApp (MPApp sf sy) sx)
                TierSK ->
                    let k = expandOnePointOpen TierSK HK
                        delayed = PApp (PApp (PApp (PApp k k) f) x) y
                     in MPWhnf
                            (PApp (PApp f y) delayed)
                            (starTrans prefix (iC_step f x y))
                            (MPApp (MPApp sf sy) (MPWhnf x (iCArgToX f x y) sx))
mixedPSimStep (HApp (HApp HW _) _) p HHeadW s =
    case exposeMixedSpine p (AtApp (AtApp (AtPrim CIT_W_BCIW))) s of
        ExposedSpine _ prefix (MSArg x (MSArg f (MSPrim _ c) sf) sx) -> case c of
            CIT_W_BCIW ->
                let t = expandBetaTree (basisLeaf BasisRho) (rhoPrimTree RP_T)
                    i = expandOnePointOpen TierBCIW HI
                    delayed = PApp (PApp (PApp (PApp (PLam (PVar Zero)) t) x) t) i
                 in MPWhnf
                        (PApp (PApp f x) delayed)
                        (starTrans prefix (rW_step f x))
                        (MPApp (MPApp sf sx) (MPWhnf x (rWArgToX x) sx))
            CIT_W_SK ->
                let k = expandOnePointOpen TierSK HK
                    i = expandOnePointOpen TierSK HI
                    delayed = PApp (PApp (PApp k i) f) x
                 in MPWhnf
                        (PApp (PApp f x) delayed)
                        (starTrans prefix (iW_step f x))
                        (MPApp (MPApp sf sx) (MPWhnf x (iWArgToX f x) sx))
mixedPSimStep (HApp (HApp (HApp HS _) _) _) p HHeadS s =
    case exposeMixedSpine p (AtApp (AtApp (AtApp (AtPrim CIT_S_SK)))) s of
        ExposedSpine _ prefix (MSArg x (MSArg g (MSArg f (MSPrim _ CIT_S_SK) sf) sg) sx) ->
            MPWhnf (PApp (PApp f x) (PApp g x)) (starTrans prefix (iS_step f g x)) (MPApp (MPApp sf sx) (MPApp sg sx))
mixedPSimStep (HApp f a) p (HHeadAppL step) s = mixedPSimAppStep f a p step s

-- | Simulate a function step without evaluating its argument.
mixedPSimAppStep ::
    foreach (f :: HTerm) (a :: HTerm) (p :: PTerm) ->
    HHeadStep f f' ->
    MixedPSim (HApp f a) p ->
    MixedPSim (HApp f' a) p
mixedPSimAppStep _ _ _ _ (MPComb _ c) = case c of {}
mixedPSimAppStep f _ (PApp pf _) step (MPApp sf sa) = MPApp (mixedPSimStep f pf step sf) sa
mixedPSimAppStep f a _ step (MPWhnf q steps s) = MPWhnf q steps (mixedPSimAppStep f a q step s)

-- | Lift a head trace while preserving the original decoded term.
mixedPSimSteps ::
    foreach (h :: HTerm) (p :: PTerm) ->
    HHeadStepsTo h h' ->
    MixedPSim h p ->
    MixedPSim h' p
mixedPSimSteps _ _ StarRefl s = s
mixedPSimSteps h p (StarStep step rest) s = case hHeadStepTarget h step of
    Reveal mid Refl -> mixedPSimSteps mid p rest (mixedPSimStep h p step s)

-- | A mixed simulation of a variable reaches that same variable.
mixedPSimVar :: MixedPSim (HVar x) p -> PWhnfStepsTo p (PVar x)
mixedPSimVar MPVar = StarRefl
mixedPSimVar (MPComb _ c) = case c of {}
mixedPSimVar (MPWhnf _ steps s) = starTrans steps (mixedPSimVar s)

-- | A mixed simulation of a combinator value reaches a lambda WHNF.
mixedPSimWhnf :: foreach (h :: HTerm) (p :: PTerm) -> MixedPSim h p -> HWhnf h -> PWhnfToLam p
mixedPSimWhnf HI p s HW_I0 = case exposeMixedSpine p (AtPrim (CIT_I :: CombInTier TierBCI HI)) s of
    ExposedSpine _ steps (MSPrim tier _) -> pWhnfToLamPre steps (tierILam0 tier)
mixedPSimWhnf HK p s HW_K0 = case exposeMixedSpine p (AtPrim CIT_K_BCK) s of
    ExposedSpine _ steps (MSPrim _ c) -> case c of
        CIT_K_BCK -> pWhnfToLamPre steps kK_lam0
        CIT_K_SK -> pWhnfToLamPre steps iK_lam0
mixedPSimWhnf (HApp HK _) p s HW_K1 = case exposeMixedSpine p (AtApp (AtPrim CIT_K_BCK)) s of
    ExposedSpine _ steps (MSArg x (MSPrim _ c) _) -> case c of
        CIT_K_BCK -> pWhnfToLamPre steps (kK_lam1 x)
        CIT_K_SK -> pWhnfToLamPre steps (iK_lam1 x)
mixedPSimWhnf HB p s HW_B0 = case exposeMixedSpine p (AtPrim (CIT_B :: CombInTier TierBCI HB)) s of
    ExposedSpine _ steps (MSPrim tier _) -> pWhnfToLamPre steps (tierBLam0 tier)
mixedPSimWhnf (HApp HB _) p s HW_B1 = case exposeMixedSpine p (AtApp (AtPrim (CIT_B :: CombInTier TierBCI HB))) s of
    ExposedSpine _ steps (MSArg f (MSPrim tier _) _) -> pWhnfToLamPre steps (tierBLam1 tier f)
mixedPSimWhnf (HApp (HApp HB _) _) p s HW_B2 = case exposeMixedSpine p (AtApp (AtApp (AtPrim (CIT_B :: CombInTier TierBCI HB)))) s of
    ExposedSpine _ steps (MSArg g (MSArg f (MSPrim tier _) _) _) -> pWhnfToLamPre steps (tierBLam2 tier f g)
mixedPSimWhnf HC p s HW_C0 = case exposeMixedSpine p (AtPrim (CIT_C :: CombInTier TierBCI HC)) s of
    ExposedSpine _ steps (MSPrim tier _) -> pWhnfToLamPre steps (tierCLam0 tier)
mixedPSimWhnf (HApp HC _) p s HW_C1 = case exposeMixedSpine p (AtApp (AtPrim (CIT_C :: CombInTier TierBCI HC))) s of
    ExposedSpine _ steps (MSArg f (MSPrim tier _) _) -> pWhnfToLamPre steps (tierCLam1 tier f)
mixedPSimWhnf (HApp (HApp HC _) _) p s HW_C2 = case exposeMixedSpine p (AtApp (AtApp (AtPrim (CIT_C :: CombInTier TierBCI HC)))) s of
    ExposedSpine _ steps (MSArg x (MSArg f (MSPrim tier _) _) _) -> pWhnfToLamPre steps (tierCLam2 tier f x)
mixedPSimWhnf HW p s HW_W0 = case exposeMixedSpine p (AtPrim CIT_W_BCIW) s of
    ExposedSpine _ steps (MSPrim _ c) -> case c of
        CIT_W_BCIW -> pWhnfToLamPre steps rW_lam0
        CIT_W_SK -> pWhnfToLamPre steps iW_lam0
mixedPSimWhnf (HApp HW _) p s HW_W1 = case exposeMixedSpine p (AtApp (AtPrim CIT_W_BCIW)) s of
    ExposedSpine _ steps (MSArg f (MSPrim _ c) _) -> case c of
        CIT_W_BCIW -> pWhnfToLamPre steps (rW_lam1 f)
        CIT_W_SK -> pWhnfToLamPre steps (iW_lam1 f)
mixedPSimWhnf HS p s HW_S0 = case exposeMixedSpine p (AtPrim CIT_S_SK) s of
    ExposedSpine _ steps (MSPrim _ CIT_S_SK) -> pWhnfToLamPre steps iS_lam0
mixedPSimWhnf (HApp HS _) p s HW_S1 = case exposeMixedSpine p (AtApp (AtPrim CIT_S_SK)) s of
    ExposedSpine _ steps (MSArg f (MSPrim _ CIT_S_SK) _) -> pWhnfToLamPre steps (iS_lam1 f)
mixedPSimWhnf (HApp (HApp HS _) _) p s HW_S2 = case exposeMixedSpine p (AtApp (AtApp (AtPrim CIT_S_SK))) s of
    ExposedSpine _ steps (MSArg g (MSArg f (MSPrim _ CIT_S_SK) _) _) -> pWhnfToLamPre steps (iS_lam2 f g)

mixedPSimAppVarsAcc ::
    forall h p.
    foreach (k :: Nat) (n :: Nat) ->
    MixedPSim h p ->
    MixedPSim (appSpineH h (varListH k n)) (appSpineP p (varListP k n))
mixedPSimAppVarsAcc _ Zero s = s
mixedPSimAppVarsAcc k (Succ n) s =
    mixedPSimAppVarsAcc @(HApp h (HVar k)) @(PApp p (PVar k)) (Succ k) n (MPApp s MPVar)

{- | A source term and the corresponding separately lowered groups.
A leaf retains the exact tree and canonical bitstream for its own basis.
The bit round-trip theorem identifies the decoder's tree with this leaf.
A let records the substituted source. Its decoded caller takes the predecessor
as an argument and evaluates it only when the caller uses its value.
-}
type MixedBatch :: PTerm -> PTerm -> Type
data MixedBatch source decoded where
    MixedPart ::
        foreach (tier :: Tier) (source :: PTerm) (tree :: BetaTree) (bits :: List Bit) ->
        ClosedP source ->
        lowerPTermToOnePoint tier source :~: Just tree ->
        lowerPTermToOnePointBits tier source :~: Just bits ->
        MixedBatch source (expandBetaTree (basisLeaf (tierBasis tier)) tree)
    MixedApply ::
        MixedBatch f df ->
        MixedBatch a da ->
        MixedBatch (PApp f a) (PApp df da)
    MixedLet ::
        foreach (tier :: Tier) (body :: PTerm) (tree :: BetaTree) (bits :: List Bit) (previous :: PTerm) ->
        ClosedP (PLam body) ->
        lowerPTermToOnePoint tier (PLam body) :~: Just tree ->
        lowerPTermToOnePointBits tier (PLam body) :~: Just bits ->
        MixedBatch previous decodedPrevious ->
        MixedBatch (substP Zero previous body) (PApp (expandBetaTree (basisLeaf (tierBasis tier)) tree) decodedPrevious)

-- | Retain a caller's original basis through its exact compiled tree.
mixedCompiledPart ::
    foreach (tier :: Tier) (source :: PTerm) (h :: HTerm) ->
    ClosedP source ->
    abstractPTerm tier source :~: Just h ->
    MixedPSim h (expandBetaTree (basisLeaf (tierBasis tier)) (compileOnePoint tier h))
mixedCompiledPart tier source h closed eq =
    case expandOnePointClosed tier h (abstractPTermClosed tier source h closed eq) of
        Refl -> liftPSim tier (compileOnePointPSim tier h (abstractPTermInBasis tier source h eq))

-- | Relate the substituted caller body to an application of the Hilbert caller.
mixedLetHSim ::
    foreach (tier :: Tier) (body :: PTerm) (hBody :: HTerm) (hCaller :: HTerm) (previous :: PTerm) (hPrevious :: HTerm) ->
    abstractPTerm tier body :~: Just hBody ->
    elimVarH tier Zero hBody :~: Just hCaller ->
    HSim previous hPrevious ->
    HSim (substP Zero previous body) (HApp hCaller hPrevious)
mixedLetHSim tier body hBody hCaller previous hPrevious abstractBody abstractCaller fromPrevious =
    case psubstPNil (Succ Zero) body of
        Refl -> case psubstPCons Zero previous [] body of
            Refl -> case psubstHNil hCaller of
                Refl ->
                    HSRef
                        (Is (psubstH [hPrevious] hBody))
                        (elimVarRef tier [] hBody hCaller hPrevious abstractCaller)
                        (HSClos (Is tier) (Is [previous]) (Is [hPrevious]) (Is body) (Is hBody) (ACons2 fromPrevious ANil2) abstractBody)

-- | Both layers of forward simulation through the same intermediate term.
type MixedSimulation :: PTerm -> PTerm -> Type
data MixedSimulation source decoded where
    MixedSimulation ::
        foreach (h :: HTerm) -> HSim source h -> MixedPSim h decoded -> MixedSimulation source decoded

mixedBatchSimulation :: MixedBatch source decoded -> MixedSimulation source decoded
mixedBatchSimulation (MixedPart tier source _ _ closed lower _) = case reveal (abstractPTerm tier source) of
    Reveal Nothing eq -> case eq of Refl -> case lower of {}
    Reveal (Just h) eq -> case eq of
        Refl -> case lower of
            Refl -> MixedSimulation h (hsimInit tier source h eq) (mixedCompiledPart tier source h closed eq)
mixedBatchSimulation (MixedApply f a) = case (mixedBatchSimulation f, mixedBatchSimulation a) of
    (MixedSimulation hf sf df, MixedSimulation ha sa da) ->
        MixedSimulation (HApp hf ha) (HSApp sf sa) (MPApp df da)
mixedBatchSimulation (MixedLet tier body _ _ previous closed lower _ predecessor) =
    case reveal (abstractPTerm tier body) of
        Reveal Nothing eqBody -> case eqBody of Refl -> case lower of {}
        Reveal (Just hBody) eqBody -> case eqBody of
            Refl -> case reveal (elimVarH tier Zero hBody) of
                Reveal Nothing eqCaller -> case eqCaller of Refl -> case lower of {}
                Reveal (Just hCaller) eqCaller -> case eqCaller of
                    Refl -> case lower of
                        Refl -> case mixedBatchSimulation predecessor of
                            MixedSimulation hPrevious fromPrevious decodedPrevious ->
                                MixedSimulation
                                    (HApp hCaller hPrevious)
                                    (mixedLetHSim tier body hBody hCaller previous hPrevious eqBody eqCaller fromPrevious)
                                    (MPApp (mixedCompiledPart tier (PLam body) hCaller closed Refl) decodedPrevious)

-- | Preserve termination to a lambda WHNF after linking groups in different bases.
mixedBatchWhnf ::
    foreach (source :: PTerm) (decoded :: PTerm) ->
    MixedBatch source decoded ->
    PWhnfStepsTo source (PLam body) ->
    PWhnfToLam decoded
mixedBatchWhnf source decoded batch steps = case mixedBatchSimulation batch of
    MixedSimulation h fromSource fromTree ->
        case hsimLamWhnf h (hsimSteps source h steps fromSource) of
            MkHWhnfResult v trace whnf ->
                mixedPSimWhnf v decoded (mixedPSimSteps h decoded trace fromTree) whnf

-- | The decoded application selects the same inert probe as the source.
mixedBatchProbe ::
    foreach (source :: PTerm) (decoded :: PTerm) (n :: Nat) ->
    MixedBatch source decoded ->
    PWhnfStepsTo (appVarsP source n) (PVar i) ->
    PWhnfStepsTo (appVarsP decoded n) (PVar i)
mixedBatchProbe source decoded n batch steps = case mixedBatchSimulation batch of
    MixedSimulation h fromSource fromTree ->
        let probedH = appVarsH h n
            probedP = appVarsP decoded n
            trace = hsimVar probedH (hsimSteps (appVarsP source n) probedH steps (hsimAppVars n fromSource))
         in mixedPSimVar (mixedPSimSteps probedH probedP trace (mixedPSimAppVarsAcc Zero n fromTree))

--------------------------------------------------------------------------------
-- Part 5: Lossless bridge with Data.Lambda.Binary.Properties.Dependent (PureLam <-> PTerm)
--------------------------------------------------------------------------------

-- | 'ltermToPTerm' and 'ptermToLTerm' round-trip losslessly on every 'PureLam' term.
ltermToPTermRoundTrip :: foreach (t :: LTerm) -> PureLam t -> ptermToLTerm (ltermToPTerm t) :~: t
ltermToPTermRoundTrip (LVar _) PLVar = Refl
ltermToPTermRoundTrip (LLam b) (PLLam pb) = cong LLam (ltermToPTermRoundTrip b pb)
ltermToPTermRoundTrip (LApp f a) (PLApp pf pa) = case ltermToPTermRoundTrip f pf of
    Refl -> case ltermToPTermRoundTrip a pa of Refl -> Refl

-- | Every weak-head beta step on 'PTerm' embeds directly into 'LamStep' on 'LTerm'.
pWhnfStepToLamStep :: foreach (e1 :: PTerm) -> PWhnfStep e1 e2 -> LamStep (ptermToLTerm e1) (ptermToLTerm e2)
pWhnfStepToLamStep (PApp (PLam body) arg) PWhnfBeta =
    case ptermToLTermSubst Zero arg body of
        Refl -> LBeta
pWhnfStepToLamStep (PApp f _) (PWhnfAppL sf) = LAppL (pWhnfStepToLamStep f sf)

-- | Multi-step embedding of 'PWhnfStepsTo' into "Data.Combinator.Scott.LamStepsTo".
pWhnfStepsToLamSteps :: foreach (e1 :: PTerm) -> PWhnfStepsTo e1 e2 -> LamStepsTo (ptermToLTerm e1) (ptermToLTerm e2)
pWhnfStepsToLamSteps _ StarRefl = StarRefl
pWhnfStepsToLamSteps e1 (StarStep st rest) = case pWhnfStepTarget e1 st of
    Reveal mid Refl -> StarStep (pWhnfStepToLamStep e1 st) (pWhnfStepsToLamSteps mid rest)

ltermToPTermShift ::
    foreach (c :: Nat) (t :: LTerm) ->
    PureLam t ->
    ltermToPTerm (shiftL c t) :~: shiftP c (ltermToPTerm t)
ltermToPTermShift _ (LVar _) PLVar = Refl
ltermToPTermShift c (LLam b) (PLLam pb) = cong PLam (ltermToPTermShift (Succ c) b pb)
ltermToPTermShift c (LApp f a) (PLApp pf pa) = case ltermToPTermShift c f pf of
    Refl -> case ltermToPTermShift c a pa of Refl -> Refl

ltermToPTermSubst ::
    foreach (c :: Nat) (s :: LTerm) (t :: LTerm) ->
    PureLam s ->
    PureLam t ->
    ltermToPTerm (substL c s t) :~: substP c (ltermToPTerm s) (ltermToPTerm t)
ltermToPTermSubst c _ (LVar x) _ PLVar = case reveal (thick c x) of
    Reveal Nothing eq -> case eq of Refl -> Refl
    Reveal (Just _) eq -> case eq of Refl -> Refl
ltermToPTermSubst c s (LLam b) ps (PLLam pb) = case ltermToPTermShift Zero s ps of
    Refl -> cong PLam (ltermToPTermSubst (Succ c) (shiftL Zero s) b (pureLamShift Zero s ps) pb)
ltermToPTermSubst c s (LApp f a) ps (PLApp pf pa) = case ltermToPTermSubst c s f ps pf of
    Refl -> case ltermToPTermSubst c s a ps pa of Refl -> Refl

lamStepPure :: foreach (t1 :: LTerm) -> PureLam t1 -> LamStep t1 t2 -> PureLam t2
lamStepPure (LApp (LLam b) a) (PLApp (PLLam pb) pa) LBeta = pureLamSubst Zero a b pa pb
lamStepPure (LApp f _) (PLApp pf pa) (LAppL sf) = PLApp (lamStepPure f pf sf) pa
lamStepPure (LApp LY _) (PLApp pf _) LFix = case pf of {}

-- | Every weak call-by-name 'LamStep' on a 'PureLam' term translates directly to 'PWhnfStep'.
lamStepToPWhnf :: foreach (t1 :: LTerm) -> PureLam t1 -> LamStep t1 t2 -> PWhnfStep (ltermToPTerm t1) (ltermToPTerm t2)
lamStepToPWhnf (LApp (LLam b) a) (PLApp (PLLam pb) pa) LBeta =
    case ltermToPTermSubst Zero a b pa pb of
        Refl -> PWhnfBeta
lamStepToPWhnf (LApp f _) (PLApp pf _) (LAppL sf) = PWhnfAppL (lamStepToPWhnf f pf sf)
lamStepToPWhnf (LApp LY _) (PLApp pf _) LFix = case pf of {}

-- | Multi-step translation of 'LamStepsTo' on a 'PureLam' term into 'PWhnfStepsTo'.
lamStepsToPWhnf :: foreach (t1 :: LTerm) -> PureLam t1 -> LamStepsTo t1 t2 -> PWhnfStepsTo (ltermToPTerm t1) (ltermToPTerm t2)
lamStepsToPWhnf _ _ StarRefl = StarRefl
lamStepsToPWhnf t1 pt1 (StarStep st rest) = case lamStepTarget t1 st of
    Reveal mid Refl ->
        StarStep
            (lamStepToPWhnf t1 pt1 st)
            (lamStepsToPWhnf mid (lamStepPure t1 pt1 st) rest)
