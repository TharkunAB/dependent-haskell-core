{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Stage 3 of verified combinator compilation: Chris Barker's single-combinator
Iota calculus, forward simulation from @{S, K, I}@ and @{S, K}@ combinators
under both deterministic head reduction ('IotaHeadStep') and full reduction
('IotaStep'), and Takahashi confluence ('iotaConfluentR') with normal-form
uniqueness ('iotaNFUnique').

See Note [Barker Iota simulation and confluence].
-}
module DHCore.Dep.Comb.Iota (
    -- * Pure Iota invariant (zero transient S/K/I in compiled output)
    PureIota (..),
    ClosedPureIota (..),
    closedPureToPure,
    iotaOpClosedPure,
    iotaSIIClosedPure,
    iotaOmegaClosedPure,
    wrapIotaHaltClosedPure,
    wrapIotaTotalClosedPure,
    substProbes2IClosed,
    skiToIotaPure,
    skToIotaPure,
    pureIotaAppProbes,
    skiToIotaAppProbes,

    -- * Deterministic 1-rule head reduction and full reduction
    IotaHeadStep (..),
    IotaHeadStepsTo,
    IotaStep (..),
    IotaStepsTo,
    IotaJoin,
    IotaNF,
    iotaStepIotaNF,
    iotaStepKNF,
    iotaNFIota,
    iotaNFK,
    iotaHeadStepsAppL,
    iotaHeadStepToIota,
    iotaHeadStepsToIota,
    iotaHeadStepProbe,
    iotaHeadStepUnique,
    iotaStepTarget,
    iotaStepsAppL,
    iotaStepsAppR,
    iotaStepsApp,
    iotaStepProbe,
    iotaStepSubst2,
    iotaStepsSubst2,
    iotaHeadStepSubst2,
    iotaHeadStepsSubst2,
    probe2ToApply,
    probe2HeadToApply,

    -- * Barker Iota derivations of I, K, S and Stage 3 simulation
    iotaIHeadRed,
    iotaKHeadRed,
    iotaSHeadRed,
    iotaIRed,
    iotaKRed,
    iotaSRed,
    skiHeadStepToIota,
    skiHeadStepsToIota,
    skiStepToIota,
    skiStepsToIota,
    skHeadStepsToIota,
    skStepsToIota,

    -- * Takahashi confluence and unique probe normal forms for Iota
    ParIota (..),
    parIotaTarget,
    iotaStepToPar,
    parIotaToStar,
    parIotaDev,
    parIotaTriangle,
    iotaConfluentR,
    iotaJoinToProbe,
    iotaJoinProbesEq,
    iotaNFUnique,

    -- * Single-iota halt wrapper, total wrapper, and divergence of Omega
    BetaStep (..),
    BetaStepsTo,
    ParBeta (..),
    betaConfluentR,
    iotaStepToBeta,
    iotaStepsToBeta,
    iotaOmegaDiverges,
    iotaOmegaNotIota,
    iotaHaltTrueHead,
    iotaHaltIff,
    iotaHaltFalseDiverges,
    iotaTotalTrueHead,
    iotaTotalFalseHead,
    iotaTotalIff,
) where

import DHCore.Dep.Comb.Confluence (CombHeadStep (..), CombHeadStepsTo, CombStep (..), CombStepsTo)
import DHCore.Dep.Comb.Elim (
    BasisSK,
    BasisSKI,
    InBasis (..),
    MemOp (..),
    combHeadStepInBasis,
    combStepInBasis,
 )
import DHCore.Dep.Comb.IotaSyntax (
    IotaTerm (..),
    appProbesI (..),
    appSpineI (..),
    devBeta (..),
    devBetaApp (..),
    devIota (..),
    iotaOp (..),
    iotaSIIOf (..),
    iotaToLam (..),
    probeListI (..),
    skToIota (..),
    skiToIota (..),
    substProbeNat (..),
    substProbeNatSucc (..),
    substProbes2I (..),
    wrapIotaHalt (..),
    wrapIotaTotal (..),
 )
import DHCore.Dep.Comb.Lambda (LTerm (..), shiftL (..), substL (..))
import DHCore.Dep.Comb.Scott (shiftShiftL, shiftSubstL, substShiftL, substSubstL)
import DHCore.Dep.Comb.Syntax (
    CombOp (..),
    CombTerm (..),
    appProbesC (..),
    appSpine (..),
    probeListC (..),
 )
import Data.Decision (Iff (..), Void, absurd)
import Data.Kind (Type)
import Data.List.Thinning.Dependent (thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (..), LTNat)
import Data.Relation.Rewriting.Dependent (
    ConfluentR,
    Join (..),
    Star (..),
    StepTarget,
    sandwichedConfluentR,
    starSingle,
    starTrans,
    triangleToConfluentR,
 )
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Barker Iota simulation and confluence]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In Barker's Iota calculus, every compiled program is 'PureIota' (built strictly
from 'IIota', 'IProbe', and 'IApp', with zero 'IS', 'IK', or 'II' leaves).
During reduction, firing @ι x -> x S K@ creates transient 'IS' and 'IK' nodes:

  * @(ι ι) x ->^5 x@ ('iotaIHeadRed')
  * @ι (ι (ι ι)) ->^9 K@ ('iotaKHeadRed', reusing 'iotaIHeadRed')
  * @ι (ι (ι (ι ι))) ->^11 S@ ('iotaSHeadRed', reusing 'iotaKHeadRed')

All three derivations consist strictly of deterministic leftmost-outermost
head steps ('IotaHeadStep'), so Stage 3 simulates both 'CombHeadStepsTo' into
'IotaHeadStepsTo' and 'CombStepsTo' into 'IotaStepsTo'. Orthogonal 4-rule
parallel reduction ('ParIota') satisfies Takahashi's triangle property
('parIotaTriangle'), yielding 'iotaConfluentR' and 'iotaNFUnique'.
-}

--------------------------------------------------------------------------------
-- Part 1: Pure Iota invariant and probe distribution
--------------------------------------------------------------------------------

-- | Pure Barker Iota binary tree containing only 'IIota', 'IProbe', and 'IApp' (no 'IS', 'IK', or 'II').
type PureIota :: IotaTerm -> Type
data PureIota t where
    PIIota :: PureIota IIota
    PIProbe :: PureIota (IProbe k)
    PIApp :: PureIota f -> PureIota a -> PureIota (IApp f a)

pureIotaOp :: foreach (op :: CombOp) -> PureIota (iotaOp op)
pureIotaOp CI = PIApp PIIota PIIota
pureIotaOp CK = PIApp PIIota (PIApp PIIota (PIApp PIIota PIIota))
pureIotaOp CS = PIApp PIIota (PIApp PIIota (PIApp PIIota (PIApp PIIota PIIota)))
pureIotaOp CB = PIApp PIIota PIIota
pureIotaOp CC = PIApp PIIota PIIota
pureIotaOp CS' = PIApp PIIota PIIota
pureIotaOp CB' = PIApp PIIota PIIota
pureIotaOp CC' = PIApp PIIota PIIota
pureIotaOp CC'B = PIApp PIIota PIIota
pureIotaOp CA = PIApp PIIota PIIota
pureIotaOp CU = PIApp PIIota PIIota
pureIotaOp CZ = PIApp PIIota PIIota
pureIotaOp CP = PIApp PIIota PIIota
pureIotaOp CR = PIApp PIIota PIIota
pureIotaOp CO = PIApp PIIota PIIota
pureIotaOp CJ = PIApp PIIota PIIota
pureIotaOp CK2 = PIApp PIIota PIIota
pureIotaOp CK3 = PIApp PIIota PIIota
pureIotaOp CK4 = PIApp PIIota PIIota
pureIotaOp CY = PIApp PIIota PIIota

-- | Every term emitted by 'skiToIota' is a pure 'IIota' binary tree.
skiToIotaPure :: foreach (t :: CombTerm) -> PureIota (skiToIota t)
skiToIotaPure (CComb op) = pureIotaOp op
skiToIotaPure (CProbe _) = PIProbe
skiToIotaPure (CApp f a) = PIApp (skiToIotaPure f) (skiToIotaPure a)
skiToIotaPure (CVar _) = PIApp PIIota PIIota

-- | Every term emitted by 'skToIota' is a pure 'IIota' binary tree.
skToIotaPure :: foreach (t :: CombTerm) -> PureIota (skToIota t)
skToIotaPure t = skiToIotaPure t

pureIotaAppSpine ::
    forall f.
    foreach (k :: Nat) (n :: Nat) ->
    PureIota f ->
    PureIota (appSpineI f (probeListI k n))
pureIotaAppSpine _ Zero pf = pf
pureIotaAppSpine k (Succ n) pf = pureIotaAppSpine @(IApp f (IProbe k)) (Succ k) n (PIApp pf PIProbe)

-- | Applying observation probes preserves 'PureIota'.
pureIotaAppProbes :: foreach (n :: Nat) -> PureIota t -> PureIota (appProbesI t n)
pureIotaAppProbes n pt = pureIotaAppSpine Zero n pt

skiToIotaAppSpineProbes ::
    foreach (f :: CombTerm) (k :: Nat) (n :: Nat) ->
    skiToIota (appSpine f (probeListC k n)) :~: appSpineI (skiToIota f) (probeListI k n)
skiToIotaAppSpineProbes _ _ Zero = Refl
skiToIotaAppSpineProbes f k (Succ n) = skiToIotaAppSpineProbes (CApp f (CProbe k)) (Succ k) n

-- | 'skiToIota' commutes with observation probing.
skiToIotaAppProbes ::
    foreach (t :: CombTerm) (n :: Nat) ->
    skiToIota (appProbesC t n) :~: appProbesI (skiToIota t) n
skiToIotaAppProbes t n = skiToIotaAppSpineProbes t Zero n

--------------------------------------------------------------------------------
-- Part 2: Deterministic head reduction and full reduction for Barker Iota
--------------------------------------------------------------------------------

-- | Deterministic leftmost-outermost head reduction for Barker Iota.
type IotaHeadStep :: IotaTerm -> IotaTerm -> Type
data IotaHeadStep a b where
    IHIota :: IotaHeadStep (IApp IIota x) (IApp (IApp x IS) IK)
    IHS :: IotaHeadStep (IApp (IApp (IApp IS x) y) z) (IApp (IApp x z) (IApp y z))
    IHK :: IotaHeadStep (IApp (IApp IK x) y) x
    IHI :: IotaHeadStep (IApp II x) x
    IHAppL :: IotaHeadStep f f' -> IotaHeadStep (IApp f a) (IApp f' a)

-- | Multi-step deterministic head reduction for Barker Iota.
type IotaHeadStepsTo = Star IotaHeadStep

-- | Full single-step reduction for Barker Iota (with both application congruences).
type IotaStep :: IotaTerm -> IotaTerm -> Type
data IotaStep a b where
    IStepIota :: IotaStep (IApp IIota x) (IApp (IApp x IS) IK)
    IStepS :: IotaStep (IApp (IApp (IApp IS x) y) z) (IApp (IApp x z) (IApp y z))
    IStepK :: IotaStep (IApp (IApp IK x) y) x
    IStepI :: IotaStep (IApp II x) x
    IAppL :: IotaStep f f' -> IotaStep (IApp f a) (IApp f' a)
    IAppR :: IotaStep a a' -> IotaStep (IApp f a) (IApp f a')

-- | Multi-step full reduction for Barker Iota.
type IotaStepsTo = Star IotaStep

-- | Joinability under full Barker Iota reduction.
type IotaJoin = Join IotaStep

-- | Lift 'IotaHeadStepsTo' into left application position.
iotaHeadStepsAppL :: IotaHeadStepsTo f f' -> IotaHeadStepsTo (IApp f a) (IApp f' a)
iotaHeadStepsAppL StarRefl = StarRefl
iotaHeadStepsAppL (StarStep h rest) = StarStep (IHAppL h) (iotaHeadStepsAppL rest)

-- | Every head Iota step is a full 'IotaStep'.
iotaHeadStepToIota :: IotaHeadStep a b -> IotaStep a b
iotaHeadStepToIota IHIota = IStepIota
iotaHeadStepToIota IHS = IStepS
iotaHeadStepToIota IHK = IStepK
iotaHeadStepToIota IHI = IStepI
iotaHeadStepToIota (IHAppL h) = IAppL (iotaHeadStepToIota h)

-- | Every multi-step head Iota trace embeds into 'IotaStepsTo'.
iotaHeadStepsToIota :: IotaHeadStepsTo a b -> IotaStepsTo a b
iotaHeadStepsToIota StarRefl = StarRefl
iotaHeadStepsToIota (StarStep h rest) = StarStep (iotaHeadStepToIota h) (iotaHeadStepsToIota rest)

-- | Observation probes cannot take an Iota head step.
iotaHeadStepProbe :: IotaHeadStep (IProbe i) b -> r
iotaHeadStepProbe h = case h of {}

-- | Determinism of 'IotaHeadStep'.
iotaHeadStepUnique :: IotaHeadStep a b -> IotaHeadStep a c -> b :~: c
iotaHeadStepUnique IHIota h2 = case h2 of
    IHIota -> Refl
    IHAppL hf -> case hf of {}
iotaHeadStepUnique IHI h2 = case h2 of
    IHI -> Refl
    IHAppL hf -> case hf of {}
iotaHeadStepUnique IHK h2 = case h2 of
    IHK -> Refl
    IHAppL hf -> case hf of IHAppL hf2 -> case hf2 of {}
iotaHeadStepUnique IHS h2 = case h2 of
    IHS -> Refl
    IHAppL hf -> case hf of IHAppL hf2 -> case hf2 of IHAppL hf3 -> case hf3 of {}
iotaHeadStepUnique (IHAppL hf1) h2 = case h2 of
    IHAppL hf2 -> case iotaHeadStepUnique hf1 hf2 of Refl -> Refl
    IHIota -> case hf1 of {}
    IHI -> case hf1 of {}
    IHK -> case hf1 of IHAppL hf -> case hf of {}
    IHS -> case hf1 of IHAppL hf -> case hf of IHAppL hf' -> case hf' of {}

-- | Recover the retained right endpoint of an 'IotaStep'.
iotaStepTarget :: StepTarget IotaStep
iotaStepTarget a st = case st of
    IStepIota -> case a of IApp _ x -> Reveal (IApp (IApp x IS) IK) Refl
    IStepS -> case a of IApp f z -> case f of IApp f2 y -> case f2 of IApp _ x -> Reveal (IApp (IApp x z) (IApp y z)) Refl
    IStepK -> case a of IApp f _ -> case f of IApp _ x -> Reveal x Refl
    IStepI -> case a of IApp _ x -> Reveal x Refl
    IAppL sf -> case a of
        IApp f arg -> case iotaStepTarget f sf of
            Reveal f' Refl -> Reveal (IApp f' arg) Refl
    IAppR sa -> case a of
        IApp f arg -> case iotaStepTarget arg sa of
            Reveal arg' Refl -> Reveal (IApp f arg') Refl

-- | Lift 'IotaStepsTo' into left application position.
iotaStepsAppL :: IotaStepsTo f f' -> IotaStepsTo (IApp f a) (IApp f' a)
iotaStepsAppL StarRefl = StarRefl
iotaStepsAppL (StarStep st rest) = StarStep (IAppL st) (iotaStepsAppL rest)

-- | Lift 'IotaStepsTo' into right application position.
iotaStepsAppR :: IotaStepsTo a a' -> IotaStepsTo (IApp f a) (IApp f a')
iotaStepsAppR StarRefl = StarRefl
iotaStepsAppR (StarStep st rest) = StarStep (IAppR st) (iotaStepsAppR rest)

-- | Binary congruence of 'IotaStepsTo' for 'IApp'.
iotaStepsApp :: IotaStepsTo f f' -> IotaStepsTo a a' -> IotaStepsTo (IApp f a) (IApp f' a')
iotaStepsApp sf sa = starTrans (iotaStepsAppL sf) (iotaStepsAppR sa)

-- | Observation probes are normal forms under 'IotaStep'.
iotaStepProbe :: IotaStep (IProbe i) b -> r
iotaStepProbe st = case st of {}

--------------------------------------------------------------------------------
-- Part 3: Barker Iota derivations of I, K, S and Stage 3 simulation
--------------------------------------------------------------------------------

-- | @(ι ι) x ->^5 x@ under deterministic Iota head reduction.
iotaIHeadRed :: IotaHeadStepsTo (IApp (iotaOp CI) x) x
iotaIHeadRed =
    StarStep
        (IHAppL IHIota)
        ( StarStep
            (IHAppL (IHAppL IHIota))
            (StarStep (IHAppL IHS) (StarStep IHS (starSingle IHK)))
        )

-- | @ι (ι (ι ι)) ->^9 K@ under deterministic Iota head reduction.
iotaKHeadRed :: IotaHeadStepsTo (iotaOp CK) IK
iotaKHeadRed =
    StarStep
        IHIota
        ( StarStep
            (IHAppL (IHAppL IHIota))
            ( starTrans
                (iotaHeadStepsAppL (iotaHeadStepsAppL (iotaHeadStepsAppL iotaIHeadRed)))
                (StarStep IHS (starSingle IHK))
            )
        )

-- | @ι (ι (ι (ι ι))) ->^11 S@ under deterministic Iota head reduction.
iotaSHeadRed :: IotaHeadStepsTo (iotaOp CS) IS
iotaSHeadRed =
    StarStep
        IHIota
        (starTrans (iotaHeadStepsAppL (iotaHeadStepsAppL iotaKHeadRed)) (starSingle IHK))

-- | Full-reduction version of @(ι ι) x ->^5 x@.
iotaIRed :: IotaStepsTo (IApp (iotaOp CI) x) x
iotaIRed = iotaHeadStepsToIota iotaIHeadRed

-- | Full-reduction version of @ι (ι (ι ι)) ->^9 K@.
iotaKRed :: IotaStepsTo (iotaOp CK) IK
iotaKRed = iotaHeadStepsToIota iotaKHeadRed

-- | Full-reduction version of @ι (ι (ι (ι ι))) ->^11 S@.
iotaSRed :: IotaStepsTo (iotaOp CS) IS
iotaSRed = iotaHeadStepsToIota iotaSHeadRed

absurdNotInSKI :: MemOp op BasisSKI -> (op :~: CI -> r) -> (op :~: CS -> r) -> (op :~: CK -> r) -> r
absurdNotInSKI MemHere fI _ _ = fI Refl
absurdNotInSKI (MemThere MemHere) _ fS _ = fS Refl
absurdNotInSKI (MemThere (MemThere MemHere)) _ _ fK = fK Refl
absurdNotInSKI (MemThere (MemThere (MemThere m))) _ _ _ = case m of {}

inSKToSKI :: InBasis BasisSK t -> InBasis BasisSKI t
inSKToSKI IBVar = IBVar
inSKToSKI IBProbe = IBProbe
inSKToSKI (IBApp f a) = IBApp (inSKToSKI f) (inSKToSKI a)
inSKToSKI (IBComb MemHere) = IBComb (MemThere MemHere)
inSKToSKI (IBComb (MemThere MemHere)) = IBComb (MemThere (MemThere MemHere))
inSKToSKI (IBComb (MemThere (MemThere m))) = case m of {}

-- | Single-step deterministic head simulation from @{S, K, I}@ into Barker Iota.
skiHeadStepToIota ::
    InBasis BasisSKI a ->
    CombHeadStep a b ->
    IotaHeadStepsTo (skiToIota a) (skiToIota b)
skiHeadStepToIota ib h = case h of
    CHI -> iotaIHeadRed
    CHK -> starTrans (iotaHeadStepsAppL (iotaHeadStepsAppL iotaKHeadRed)) (starSingle IHK)
    CHS -> starTrans (iotaHeadStepsAppL (iotaHeadStepsAppL (iotaHeadStepsAppL iotaSHeadRed))) (starSingle IHS)
    CHAppL hf -> case ib of IBApp ibf _ -> iotaHeadStepsAppL (skiHeadStepToIota ibf hf)
    CHY -> case ib of IBApp (IBComb m) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHA -> case ib of IBApp (IBApp (IBComb m) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHU -> case ib of IBApp (IBApp (IBComb m) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHB -> case ib of IBApp (IBApp (IBApp (IBComb m) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHC -> case ib of IBApp (IBApp (IBApp (IBComb m) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHZ -> case ib of IBApp (IBApp (IBApp (IBComb m) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHP -> case ib of IBApp (IBApp (IBApp (IBComb m) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHR -> case ib of IBApp (IBApp (IBApp (IBComb m) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHJ -> case ib of IBApp (IBApp (IBApp (IBComb m) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHK2 -> case ib of IBApp (IBApp (IBApp (IBComb m) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHS' -> case ib of IBApp (IBApp (IBApp (IBApp (IBComb m) _) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHB' -> case ib of IBApp (IBApp (IBApp (IBApp (IBComb m) _) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHC' -> case ib of IBApp (IBApp (IBApp (IBApp (IBComb m) _) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHC'B -> case ib of IBApp (IBApp (IBApp (IBApp (IBComb m) _) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHO -> case ib of IBApp (IBApp (IBApp (IBApp (IBComb m) _) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHK3 -> case ib of IBApp (IBApp (IBApp (IBApp (IBComb m) _) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CHK4 -> case ib of IBApp (IBApp (IBApp (IBApp (IBApp (IBComb m) _) _) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})

-- | Multi-step deterministic head simulation from @{S, K, I}@ into Barker Iota.
skiHeadStepsToIota ::
    InBasis BasisSKI a ->
    CombHeadStepsTo a b ->
    IotaHeadStepsTo (skiToIota a) (skiToIota b)
skiHeadStepsToIota _ StarRefl = StarRefl
skiHeadStepsToIota ib (StarStep h rest) =
    starTrans (skiHeadStepToIota ib h) (skiHeadStepsToIota (combHeadStepInBasis ib h) rest)

-- | Single-step full simulation from @{S, K, I}@ into Barker Iota.
skiStepToIota ::
    InBasis BasisSKI a ->
    CombStep a b ->
    IotaStepsTo (skiToIota a) (skiToIota b)
skiStepToIota ib st = case st of
    CStepI -> iotaIRed
    CStepK -> starTrans (iotaStepsAppL (iotaStepsAppL iotaKRed)) (starSingle IStepK)
    CStepS -> starTrans (iotaStepsAppL (iotaStepsAppL (iotaStepsAppL iotaSRed))) (starSingle IStepS)
    CAppL sf -> case ib of IBApp ibf _ -> iotaStepsAppL (skiStepToIota ibf sf)
    CAppR sa -> case ib of IBApp _ iba -> iotaStepsAppR (skiStepToIota iba sa)
    CStepY -> case ib of IBApp (IBComb m) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepA -> case ib of IBApp (IBApp (IBComb m) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepU -> case ib of IBApp (IBApp (IBComb m) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepB -> case ib of IBApp (IBApp (IBApp (IBComb m) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepC -> case ib of IBApp (IBApp (IBApp (IBComb m) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepZ -> case ib of IBApp (IBApp (IBApp (IBComb m) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepP -> case ib of IBApp (IBApp (IBApp (IBComb m) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepR -> case ib of IBApp (IBApp (IBApp (IBComb m) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepJ -> case ib of IBApp (IBApp (IBApp (IBComb m) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepK2 -> case ib of IBApp (IBApp (IBApp (IBComb m) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepS' -> case ib of IBApp (IBApp (IBApp (IBApp (IBComb m) _) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepB' -> case ib of IBApp (IBApp (IBApp (IBApp (IBComb m) _) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepC' -> case ib of IBApp (IBApp (IBApp (IBApp (IBComb m) _) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepC'B -> case ib of IBApp (IBApp (IBApp (IBApp (IBComb m) _) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepO -> case ib of IBApp (IBApp (IBApp (IBApp (IBComb m) _) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepK3 -> case ib of IBApp (IBApp (IBApp (IBApp (IBComb m) _) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})
    CStepK4 -> case ib of IBApp (IBApp (IBApp (IBApp (IBApp (IBComb m) _) _) _) _) _ -> absurdNotInSKI m (\eq -> case eq of {}) (\eq -> case eq of {}) (\eq -> case eq of {})

-- | Multi-step full simulation from @{S, K, I}@ into Barker Iota.
skiStepsToIota ::
    InBasis BasisSKI a ->
    CombStepsTo a b ->
    IotaStepsTo (skiToIota a) (skiToIota b)
skiStepsToIota _ StarRefl = StarRefl
skiStepsToIota ib (StarStep st rest) =
    starTrans (skiStepToIota ib st) (skiStepsToIota (combStepInBasis ib st) rest)

-- | Multi-step deterministic head simulation from pure @{S, K}@ into Barker Iota.
skHeadStepsToIota ::
    InBasis BasisSK a ->
    CombHeadStepsTo a b ->
    IotaHeadStepsTo (skToIota a) (skToIota b)
skHeadStepsToIota ib hs = skiHeadStepsToIota (inSKToSKI ib) hs

-- | Multi-step full simulation from pure @{S, K}@ into Barker Iota.
skStepsToIota ::
    InBasis BasisSK a ->
    CombStepsTo a b ->
    IotaStepsTo (skToIota a) (skToIota b)
skStepsToIota ib st = skiStepsToIota (inSKToSKI ib) st

--------------------------------------------------------------------------------
-- Part 4: Takahashi confluence and unique probe normal forms for Iota
--------------------------------------------------------------------------------

-- | Simultaneous parallel reduction for Barker Iota.
type ParIota :: IotaTerm -> IotaTerm -> Type
data ParIota a b where
    PIRefl :: ParIota a a
    PIAppP :: ParIota f f' -> ParIota a a' -> ParIota (IApp f a) (IApp f' a')
    PIIotaStep :: ParIota x x' -> ParIota (IApp IIota x) (IApp (IApp x' IS) IK)
    PII :: ParIota x x' -> ParIota (IApp II x) x'
    PIK :: ParIota x x' -> ParIota (IApp (IApp IK x) y) x'
    PIS :: ParIota x x' -> ParIota y y' -> ParIota z z' -> ParIota (IApp (IApp (IApp IS x) y) z) (IApp (IApp x' z') (IApp y' z'))

-- | Recover the retained right endpoint of a 'ParIota' derivation.
parIotaTarget :: StepTarget ParIota
parIotaTarget a p = case p of
    PIRefl -> Reveal a Refl
    PIAppP pf pa -> case a of
        IApp f arg -> case parIotaTarget f pf of
            Reveal f' Refl -> case parIotaTarget arg pa of
                Reveal arg' Refl -> Reveal (IApp f' arg') Refl
    PIIotaStep px -> case a of
        IApp _ x -> case parIotaTarget x px of
            Reveal x' Refl -> Reveal (IApp (IApp x' IS) IK) Refl
    PII px -> case a of IApp _ x -> parIotaTarget x px
    PIK px -> case a of IApp f _ -> case f of IApp _ x -> parIotaTarget x px
    PIS px py pz -> case a of
        IApp f z -> case f of
            IApp f2 y -> case f2 of
                IApp _ x -> case parIotaTarget x px of
                    Reveal x' Refl -> case parIotaTarget y py of
                        Reveal y' Refl -> case parIotaTarget z pz of
                            Reveal z' Refl -> Reveal (IApp (IApp x' z') (IApp y' z')) Refl

-- | Embed a single 'IotaStep' into 'ParIota'.
iotaStepToPar :: IotaStep a b -> ParIota a b
iotaStepToPar IStepIota = PIIotaStep PIRefl
iotaStepToPar IStepS = PIS PIRefl PIRefl PIRefl
iotaStepToPar IStepK = PIK PIRefl
iotaStepToPar IStepI = PII PIRefl
iotaStepToPar (IAppL st) = PIAppP (iotaStepToPar st) PIRefl
iotaStepToPar (IAppR st) = PIAppP PIRefl (iotaStepToPar st)

-- | Expand a parallel Iota step into a multi-step 'IotaStepsTo' derivation.
parIotaToStar :: ParIota a b -> IotaStepsTo a b
parIotaToStar PIRefl = StarRefl
parIotaToStar (PIAppP pf pa) = iotaStepsApp (parIotaToStar pf) (parIotaToStar pa)
parIotaToStar (PIIotaStep px) = StarStep IStepIota (iotaStepsAppL (iotaStepsAppL (parIotaToStar px)))
parIotaToStar (PII px) = StarStep IStepI (parIotaToStar px)
parIotaToStar (PIK px) = StarStep IStepK (parIotaToStar px)
parIotaToStar (PIS px py pz) =
    let sx = parIotaToStar px
        sy = parIotaToStar py
        sz = parIotaToStar pz
     in StarStep IStepS (iotaStepsApp (iotaStepsApp sx sz) (iotaStepsApp sy sz))

-- | Every Iota term reduces in one parallel step to its complete development 'devIota'.
parIotaDev :: foreach (a :: IotaTerm) -> ParIota a (devIota a)
parIotaDev IIota = PIRefl
parIotaDev IS = PIRefl
parIotaDev IK = PIRefl
parIotaDev II = PIRefl
parIotaDev (IProbe _) = PIRefl
parIotaDev (IApp f arg) = devIotaApp1 f arg

devIotaApp1 :: foreach (f :: IotaTerm) (arg :: IotaTerm) -> ParIota (IApp f arg) (devIota (IApp f arg))
devIotaApp1 IIota arg = PIIotaStep (parIotaDev arg)
devIotaApp1 II arg = PII (parIotaDev arg)
devIotaApp1 IS arg = PIAppP PIRefl (parIotaDev arg)
devIotaApp1 IK arg = PIAppP PIRefl (parIotaDev arg)
devIotaApp1 (IProbe _) arg = PIAppP PIRefl (parIotaDev arg)
devIotaApp1 f@(IApp f1 a1) arg = devIotaApp2 f f1 a1 arg Refl

devIotaApp2 ::
    foreach (origF :: IotaTerm) (f1 :: IotaTerm) (a1 :: IotaTerm) (arg :: IotaTerm) ->
    origF :~: IApp f1 a1 ->
    ParIota (IApp origF arg) (devIota (IApp origF arg))
devIotaApp2 _ IK a1 _ Refl = PIK (parIotaDev a1)
devIotaApp2 origF IIota _ arg Refl = PIAppP (parIotaDev origF) (parIotaDev arg)
devIotaApp2 origF II _ arg Refl = PIAppP (parIotaDev origF) (parIotaDev arg)
devIotaApp2 origF IS _ arg Refl = PIAppP (parIotaDev origF) (parIotaDev arg)
devIotaApp2 origF (IProbe _) _ arg Refl = PIAppP (parIotaDev origF) (parIotaDev arg)
devIotaApp2 origF (IApp f2 a2) a1 arg Refl = devIotaApp3 origF f2 a2 a1 arg Refl

devIotaApp3 ::
    foreach (origF :: IotaTerm) (f2 :: IotaTerm) (a2 :: IotaTerm) (a1 :: IotaTerm) (arg :: IotaTerm) ->
    origF :~: IApp (IApp f2 a2) a1 ->
    ParIota (IApp origF arg) (devIota (IApp origF arg))
devIotaApp3 _ IS a2 a1 arg Refl = PIS (parIotaDev a2) (parIotaDev a1) (parIotaDev arg)
devIotaApp3 origF IIota _ _ arg Refl = PIAppP (parIotaDev origF) (parIotaDev arg)
devIotaApp3 origF II _ _ arg Refl = PIAppP (parIotaDev origF) (parIotaDev arg)
devIotaApp3 origF IK _ _ arg Refl = PIAppP (parIotaDev origF) (parIotaDev arg)
devIotaApp3 origF (IProbe _) _ _ arg Refl = PIAppP (parIotaDev origF) (parIotaDev arg)
devIotaApp3 origF (IApp _ _) _ _ arg Refl = PIAppP (parIotaDev origF) (parIotaDev arg)

-- | Takahashi triangle property for 'ParIota' and 'devIota'.
parIotaTriangle :: forall {b}. foreach (a :: IotaTerm) -> ParIota a b -> ParIota b (devIota a)
parIotaTriangle a p = case p of
    PIRefl -> parIotaDev a
    PIAppP pf pa -> case a of IApp f arg -> triIota1 f arg pf pa
    PIIotaStep px -> case a of IApp _ x -> PIAppP (PIAppP (parIotaTriangle x px) PIRefl) PIRefl
    PII px -> case a of IApp _ x -> parIotaTriangle x px
    PIK px -> case a of IApp f _ -> case f of IApp _ x -> parIotaTriangle x px
    PIS px py pz -> case a of
        IApp f z -> case f of
            IApp f2 y -> case f2 of
                IApp _ x ->
                    let dx = parIotaTriangle x px
                        dy = parIotaTriangle y py
                        dz = parIotaTriangle z pz
                     in PIAppP (PIAppP dx dz) (PIAppP dy dz)

triIota1 ::
    forall {f'} {arg'}.
    foreach (f :: IotaTerm) (arg :: IotaTerm) ->
    ParIota f f' ->
    ParIota arg arg' ->
    ParIota (IApp f' arg') (devIota (IApp f arg))
triIota1 IIota arg pf pa = case pf of PIRefl -> PIIotaStep (parIotaTriangle arg pa)
triIota1 II arg pf pa = case pf of PIRefl -> PII (parIotaTriangle arg pa)
triIota1 IS arg pf pa = case pf of PIRefl -> PIAppP PIRefl (parIotaTriangle arg pa)
triIota1 IK arg pf pa = case pf of PIRefl -> PIAppP PIRefl (parIotaTriangle arg pa)
triIota1 (IProbe _) arg pf pa = case pf of PIRefl -> PIAppP PIRefl (parIotaTriangle arg pa)
triIota1 origF@(IApp f1 a1) arg pf pa = triIota2 origF f1 a1 arg Refl pf pa

triIota2 ::
    forall {f'} {arg'}.
    foreach (origF :: IotaTerm) (f1 :: IotaTerm) (a1 :: IotaTerm) (arg :: IotaTerm) ->
    origF :~: IApp f1 a1 ->
    ParIota origF f' ->
    ParIota arg arg' ->
    ParIota (IApp f' arg') (devIota (IApp origF arg))
triIota2 _ IK a1 _ Refl pf _ = case pf of
    PIRefl -> PIK (parIotaDev a1)
    PIAppP ph pa1 -> case ph of PIRefl -> PIK (parIotaTriangle a1 pa1)
triIota2 origF IIota _ arg Refl pf pa = PIAppP (parIotaTriangle origF pf) (parIotaTriangle arg pa)
triIota2 origF II _ arg Refl pf pa = PIAppP (parIotaTriangle origF pf) (parIotaTriangle arg pa)
triIota2 origF IS _ arg Refl pf pa = PIAppP (parIotaTriangle origF pf) (parIotaTriangle arg pa)
triIota2 origF (IProbe _) _ arg Refl pf pa = PIAppP (parIotaTriangle origF pf) (parIotaTriangle arg pa)
triIota2 origF (IApp f2 a2) a1 arg Refl pf pa = triIota3 origF f2 a2 a1 arg Refl pf pa

triIota3 ::
    forall {f'} {arg'}.
    foreach (origF :: IotaTerm) (f2 :: IotaTerm) (a2 :: IotaTerm) (a1 :: IotaTerm) (arg :: IotaTerm) ->
    origF :~: IApp (IApp f2 a2) a1 ->
    ParIota origF f' ->
    ParIota arg arg' ->
    ParIota (IApp f' arg') (devIota (IApp origF arg))
triIota3 _ IS a2 a1 arg Refl pf pa = case pf of
    PIRefl -> PIS (parIotaDev a2) (parIotaDev a1) (parIotaTriangle arg pa)
    PIAppP pf1 pa1 -> case pf1 of
        PIRefl -> PIS (parIotaDev a2) (parIotaTriangle a1 pa1) (parIotaTriangle arg pa)
        PIAppP ph pa2 -> case ph of PIRefl -> PIS (parIotaTriangle a2 pa2) (parIotaTriangle a1 pa1) (parIotaTriangle arg pa)
triIota3 origF IIota _ _ arg Refl pf pa = PIAppP (parIotaTriangle origF pf) (parIotaTriangle arg pa)
triIota3 origF II _ _ arg Refl pf pa = PIAppP (parIotaTriangle origF pf) (parIotaTriangle arg pa)
triIota3 origF IK _ _ arg Refl pf pa = PIAppP (parIotaTriangle origF pf) (parIotaTriangle arg pa)
triIota3 origF (IProbe _) _ _ arg Refl pf pa = PIAppP (parIotaTriangle origF pf) (parIotaTriangle arg pa)
triIota3 origF (IApp _ _) _ _ arg Refl pf pa = PIAppP (parIotaTriangle origF pf) (parIotaTriangle arg pa)

-- | Confluence of Barker Iota via Takahashi's complete development.
iotaConfluentR :: ConfluentR IotaStep
iotaConfluentR =
    sandwichedConfluentR
        iotaStepToPar
        parIotaToStar
        (triangleToConfluentR @devIota parIotaTarget parIotaTriangle)

-- | Joinability to an Iota observation probe collapses to forward reduction.
iotaJoinToProbe :: IotaJoin a (IProbe i) -> IotaStepsTo a (IProbe i)
iotaJoinToProbe (MkJoin aw StarRefl) = aw
iotaJoinToProbe (MkJoin _ (StarStep st _)) = iotaStepProbe st

-- | Two joinable Iota observation probes have equal indices.
iotaJoinProbesEq :: IotaJoin (IProbe i) (IProbe j) -> i :~: j
iotaJoinProbesEq (MkJoin StarRefl StarRefl) = Refl
iotaJoinProbesEq (MkJoin (StarStep st _) _) = iotaStepProbe st
iotaJoinProbesEq (MkJoin StarRefl (StarStep st _)) = iotaStepProbe st

-- | Uniqueness of observable probe normal forms in Barker Iota.
iotaNFUnique ::
    foreach (a :: IotaTerm) ->
    IotaStepsTo a (IProbe i) ->
    IotaStepsTo a (IProbe j) ->
    i :~: j
iotaNFUnique a ai aj = iotaJoinProbesEq (iotaConfluentR a ai aj)

--------------------------------------------------------------------------------
-- Part 5: Closed pure Iota, probe substitution, and normal-form predicates
--------------------------------------------------------------------------------

-- | Closed pure Barker Iota trees built strictly from 'IIota' and 'IApp' (no 'IProbe' and no transient @S@/@K@/@I@).
type ClosedPureIota :: IotaTerm -> Type
data ClosedPureIota t where
    CPIIota :: ClosedPureIota IIota
    CPIApp :: ClosedPureIota f -> ClosedPureIota a -> ClosedPureIota (IApp f a)

-- | Every closed pure Iota tree is 'PureIota'.
closedPureToPure :: ClosedPureIota t -> PureIota t
closedPureToPure CPIIota = PIIota
closedPureToPure (CPIApp f a) = PIApp (closedPureToPure f) (closedPureToPure a)

-- | Every 'iotaOp' expansion is closed pure Iota.
iotaOpClosedPure :: foreach (op :: CombOp) -> ClosedPureIota (iotaOp op)
iotaOpClosedPure CI = CPIApp CPIIota CPIIota
iotaOpClosedPure CK = CPIApp CPIIota (CPIApp CPIIota (CPIApp CPIIota CPIIota))
iotaOpClosedPure CS = CPIApp CPIIota (CPIApp CPIIota (CPIApp CPIIota (CPIApp CPIIota CPIIota)))
iotaOpClosedPure CB = CPIApp CPIIota CPIIota
iotaOpClosedPure CC = CPIApp CPIIota CPIIota
iotaOpClosedPure CS' = CPIApp CPIIota CPIIota
iotaOpClosedPure CB' = CPIApp CPIIota CPIIota
iotaOpClosedPure CC' = CPIApp CPIIota CPIIota
iotaOpClosedPure CC'B = CPIApp CPIIota CPIIota
iotaOpClosedPure CA = CPIApp CPIIota CPIIota
iotaOpClosedPure CU = CPIApp CPIIota CPIIota
iotaOpClosedPure CZ = CPIApp CPIIota CPIIota
iotaOpClosedPure CP = CPIApp CPIIota CPIIota
iotaOpClosedPure CR = CPIApp CPIIota CPIIota
iotaOpClosedPure CO = CPIApp CPIIota CPIIota
iotaOpClosedPure CJ = CPIApp CPIIota CPIIota
iotaOpClosedPure CK2 = CPIApp CPIIota CPIIota
iotaOpClosedPure CK3 = CPIApp CPIIota CPIIota
iotaOpClosedPure CK4 = CPIApp CPIIota CPIIota
iotaOpClosedPure CY = CPIApp CPIIota CPIIota

-- | @S I I@ in Barker Iota is closed pure Iota.
iotaSIIClosedPure :: foreach (op :: CombOp) -> ClosedPureIota (iotaSIIOf op)
iotaSIIClosedPure op = CPIApp (CPIApp (iotaOpClosedPure op) (iotaOpClosedPure CI)) (iotaOpClosedPure CI)

-- | @Ω = (S I I)(S I I)@ in Barker Iota is closed pure Iota (18 @ι@ leaves).
iotaOmegaClosedPure :: ClosedPureIota (IApp (iotaSIIOf CS) (iotaSIIOf CS))
iotaOmegaClosedPure = CPIApp (iotaSIIClosedPure CS) (iotaSIIClosedPure CS)

-- | Wrapping a closed pure Iota term with 'wrapIotaHalt' preserves 'ClosedPureIota'.
wrapIotaHaltClosedPure :: ClosedPureIota b -> ClosedPureIota (wrapIotaHalt b)
wrapIotaHaltClosedPure cb = CPIApp (CPIApp cb iotaOmegaClosedPure) CPIIota

-- | Wrapping a closed pure Iota term with 'wrapIotaTotal' preserves 'ClosedPureIota'.
wrapIotaTotalClosedPure :: ClosedPureIota b -> ClosedPureIota (wrapIotaTotal b)
wrapIotaTotalClosedPure cb = CPIApp (CPIApp cb (iotaOpClosedPure CK)) CPIIota

-- | Substituting probes 0 and 1 leaves any 'ClosedPureIota' tree unchanged.
substProbes2IClosed ::
    foreach (p0 :: IotaTerm) (p1 :: IotaTerm) (t :: IotaTerm) ->
    ClosedPureIota t ->
    substProbes2I p0 p1 t :~: t
substProbes2IClosed _ _ _ CPIIota = Refl
substProbes2IClosed p0 p1 (IApp f a) (CPIApp cf ca) =
    case substProbes2IClosed p0 p1 f cf of
        Refl -> case substProbes2IClosed p0 p1 a ca of Refl -> Refl

-- | Single-step preservation of 'IotaStep' under probe substitution.
iotaStepSubst2 ::
    foreach (p0 :: IotaTerm) (p1 :: IotaTerm) ->
    IotaStep a b ->
    IotaStep (substProbes2I p0 p1 a) (substProbes2I p0 p1 b)
iotaStepSubst2 _ _ IStepIota = IStepIota
iotaStepSubst2 _ _ IStepS = IStepS
iotaStepSubst2 _ _ IStepK = IStepK
iotaStepSubst2 _ _ IStepI = IStepI
iotaStepSubst2 p0 p1 (IAppL st) = IAppL (iotaStepSubst2 p0 p1 st)
iotaStepSubst2 p0 p1 (IAppR st) = IAppR (iotaStepSubst2 p0 p1 st)

-- | Multi-step preservation of 'IotaStepsTo' under probe substitution.
iotaStepsSubst2 ::
    foreach (p0 :: IotaTerm) (p1 :: IotaTerm) ->
    IotaStepsTo a b ->
    IotaStepsTo (substProbes2I p0 p1 a) (substProbes2I p0 p1 b)
iotaStepsSubst2 _ _ StarRefl = StarRefl
iotaStepsSubst2 p0 p1 (StarStep st rest) = StarStep (iotaStepSubst2 p0 p1 st) (iotaStepsSubst2 p0 p1 rest)

-- | Single-step preservation of 'IotaHeadStep' under probe substitution.
iotaHeadStepSubst2 ::
    foreach (p0 :: IotaTerm) (p1 :: IotaTerm) ->
    IotaHeadStep a b ->
    IotaHeadStep (substProbes2I p0 p1 a) (substProbes2I p0 p1 b)
iotaHeadStepSubst2 _ _ IHIota = IHIota
iotaHeadStepSubst2 _ _ IHS = IHS
iotaHeadStepSubst2 _ _ IHK = IHK
iotaHeadStepSubst2 _ _ IHI = IHI
iotaHeadStepSubst2 p0 p1 (IHAppL st) = IHAppL (iotaHeadStepSubst2 p0 p1 st)

-- | Multi-step preservation of 'IotaHeadStepsTo' under probe substitution.
iotaHeadStepsSubst2 ::
    foreach (p0 :: IotaTerm) (p1 :: IotaTerm) ->
    IotaHeadStepsTo a b ->
    IotaHeadStepsTo (substProbes2I p0 p1 a) (substProbes2I p0 p1 b)
iotaHeadStepsSubst2 _ _ StarRefl = StarRefl
iotaHeadStepsSubst2 p0 p1 (StarStep st rest) = StarStep (iotaHeadStepSubst2 p0 p1 st) (iotaHeadStepsSubst2 p0 p1 rest)

-- | Instantiate a 2-probe full Iota reduction @(b p0 p1) ->* target@ on any arguments @p0, p1@.
probe2ToApply ::
    foreach (b :: IotaTerm) (p0 :: IotaTerm) (p1 :: IotaTerm) ->
    ClosedPureIota b ->
    IotaStepsTo (appProbesI b (Succ (Succ Zero))) res ->
    IotaStepsTo (IApp (IApp b p0) p1) (substProbes2I p0 p1 res)
probe2ToApply b p0 p1 cb steps = case substProbes2IClosed p0 p1 b cb of
    Refl -> iotaStepsSubst2 p0 p1 steps

-- | Instantiate a 2-probe deterministic head Iota reduction on any arguments @p0, p1@.
probe2HeadToApply ::
    foreach (b :: IotaTerm) (p0 :: IotaTerm) (p1 :: IotaTerm) ->
    ClosedPureIota b ->
    IotaHeadStepsTo (appProbesI b (Succ (Succ Zero))) res ->
    IotaHeadStepsTo (IApp (IApp b p0) p1) (substProbes2I p0 p1 res)
probe2HeadToApply b p0 p1 cb steps = case substProbes2IClosed p0 p1 b cb of
    Refl -> iotaHeadStepsSubst2 p0 p1 steps

-- | Normal form predicate for full Barker Iota reduction ('IotaStep').
type IotaNF (t :: IotaTerm) = forall u. IotaStep t u -> Void

-- | Single leaf 'IIota' has no outgoing 'IotaStep'.
iotaStepIotaNF :: IotaStep IIota u -> r
iotaStepIotaNF st = case st of {}

-- | Atomic 'IK' has no outgoing 'IotaStep'.
iotaStepKNF :: IotaStep IK u -> r
iotaStepKNF st = case st of {}

-- | 'IIota' is a normal form.
iotaNFIota :: IotaNF IIota
iotaNFIota = iotaStepIotaNF

-- | 'IK' is a normal form.
iotaNFK :: IotaNF IK
iotaNFK = iotaStepKNF

--------------------------------------------------------------------------------
-- Part 6: Full beta confluence and divergence of Omega = (S I I)(S I I)
--------------------------------------------------------------------------------

{- Note [Single-iota halt wrapper and divergence of Omega]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
To prove constructively (100% total, zero axioms) that
@Ω = (S I I)(S I I)@ (18 @ι@ leaves) never reaches any normal form under full
Barker Iota reduction ('IotaStep'):

  1. Define full beta reduction 'BetaStep' on 'LTerm' and prove Takahashi
     confluence ('betaConfluentR') via 'ParBeta' and 'devBeta', reusing the
     de Bruijn shift/subst laws already proved in "DHCore.Dep.Comb.Scott".
  2. Interpret every 'IotaTerm' in 'LTerm' via 'iotaToLam' and prove
     'iotaStepToBeta': every 'IotaStep' maps to 1-3 'BetaStep's.
  3. Prove 'iotaOmegaToOmegaLam': @iotaToLam Ω ->β* (λx. x x)(λx. x x)@
     (@OmegaLam@), and prove 'omegaLamOnlySelf': every beta reduct of
     @OmegaLam@ is identically @OmegaLam@.
  4. Prove 'iotaNFNoOmega': every 'IotaNF' either has a probe head
     (@appList (LProbe k) _@) or reduces in 0-2 beta steps to a 'LLam', neither
     of which can ever beta-reduce to @OmegaLam@. By 'betaConfluentR',
     @iotaToLam Ω@ can never join @iotaToLam nf@ ('iotaOmegaDiverges').
  5. Combining 'iotaOmegaDiverges', 'probe2ToApply', and 'iotaConfluentR'
     yields 'iotaHaltIff', 'iotaHaltFalseDiverges', and 'iotaTotalIff'.
-}

-- | Full untyped beta reduction on de Bruijn 'LTerm'.
type BetaStep :: LTerm -> LTerm -> Type
data BetaStep a b where
    BetaRoot :: BetaStep (LApp (LLam b) a) (substL Zero a b)
    BetaLam :: BetaStep b b' -> BetaStep (LLam b) (LLam b')
    BetaAppL :: BetaStep f f' -> BetaStep (LApp f a) (LApp f' a)
    BetaAppR :: BetaStep a a' -> BetaStep (LApp f a) (LApp f a')

-- | Reflexive-transitive closure of full beta reduction.
type BetaStepsTo = Star BetaStep

betaStepsLam :: BetaStepsTo b b' -> BetaStepsTo (LLam b) (LLam b')
betaStepsLam StarRefl = StarRefl
betaStepsLam (StarStep st rest) = StarStep (BetaLam st) (betaStepsLam rest)

betaStepsAppL :: BetaStepsTo f f' -> BetaStepsTo (LApp f a) (LApp f' a)
betaStepsAppL StarRefl = StarRefl
betaStepsAppL (StarStep st rest) = StarStep (BetaAppL st) (betaStepsAppL rest)

betaStepsAppR :: BetaStepsTo a a' -> BetaStepsTo (LApp f a) (LApp f a')
betaStepsAppR StarRefl = StarRefl
betaStepsAppR (StarStep st rest) = StarStep (BetaAppR st) (betaStepsAppR rest)

betaStepsApp :: BetaStepsTo f f' -> BetaStepsTo a a' -> BetaStepsTo (LApp f a) (LApp f' a')
betaStepsApp sf sa = starTrans (betaStepsAppL sf) (betaStepsAppR sa)

-- | Parallel beta reduction on 'LTerm' for Takahashi confluence.
type ParBeta :: LTerm -> LTerm -> Type
data ParBeta a b where
    PBRefl :: ParBeta a a
    PBLam :: ParBeta b b' -> ParBeta (LLam b) (LLam b')
    PBApp :: ParBeta f f' -> ParBeta a a' -> ParBeta (LApp f a) (LApp f' a')
    PBBeta :: ParBeta b b' -> ParBeta a a' -> ParBeta (LApp (LLam b) a) (substL Zero a' b')

parBetaTarget :: StepTarget ParBeta
parBetaTarget a p = case p of
    PBRefl -> Reveal a Refl
    PBLam pb -> case a of
        LLam b -> case parBetaTarget b pb of
            Reveal b' Refl -> Reveal (LLam b') Refl
    PBApp pf pa -> case a of
        LApp f arg -> case parBetaTarget f pf of
            Reveal f' Refl -> case parBetaTarget arg pa of
                Reveal arg' Refl -> Reveal (LApp f' arg') Refl
    PBBeta pb pa -> case a of
        LApp lf arg -> case lf of
            LLam b -> case parBetaTarget b pb of
                Reveal b' Refl -> case parBetaTarget arg pa of
                    Reveal arg' Refl -> Reveal (substL Zero arg' b') Refl

betaStepToPar :: BetaStep a b -> ParBeta a b
betaStepToPar BetaRoot = PBBeta PBRefl PBRefl
betaStepToPar (BetaLam st) = PBLam (betaStepToPar st)
betaStepToPar (BetaAppL st) = PBApp (betaStepToPar st) PBRefl
betaStepToPar (BetaAppR st) = PBApp PBRefl (betaStepToPar st)

parBetaToStar :: ParBeta a b -> BetaStepsTo a b
parBetaToStar PBRefl = StarRefl
parBetaToStar (PBLam pb) = betaStepsLam (parBetaToStar pb)
parBetaToStar (PBApp pf pa) = betaStepsApp (parBetaToStar pf) (parBetaToStar pa)
parBetaToStar (PBBeta pb pa) =
    starTrans
        (betaStepsApp (betaStepsLam (parBetaToStar pb)) (parBetaToStar pa))
        (starSingle BetaRoot)

parBetaShift ::
    forall a b.
    foreach (c :: Nat) (a :: LTerm) ->
    ParBeta a b ->
    ParBeta (shiftL c a) (shiftL c b)
parBetaShift _ _ PBRefl = PBRefl
parBetaShift c (LLam b0) (PBLam pb) = PBLam (parBetaShift (Succ c) b0 pb)
parBetaShift c (LApp f0 a0) (PBApp pf pa) = PBApp (parBetaShift c f0 pf) (parBetaShift c a0 pa)
parBetaShift c (LApp lf a0) (PBBeta pb pa) = case lf of
    LLam b0 -> case parBetaTarget b0 pb of
        Reveal b' Refl -> case parBetaTarget a0 pa of
            Reveal a' Refl -> case shiftSubstL Zero c LEZero a' b' of
                Refl -> PBBeta (parBetaShift (Succ c) b0 pb) (parBetaShift c a0 pa)

parBetaSubst ::
    forall t t' s s'.
    foreach (c :: Nat) (s :: LTerm) (t :: LTerm) ->
    ParBeta s s' ->
    ParBeta t t' ->
    ParBeta (substL c s t) (substL c s' t')
parBetaSubst c s t ps pt = case pt of
    PBRefl -> parBetaSubstRefl c s t ps
    PBLam pb -> case t of
        LLam b0 -> PBLam (parBetaSubst (Succ c) (shiftL Zero s) b0 (parBetaShift Zero s ps) pb)
    PBApp pf pa -> case t of
        LApp f0 a0 -> PBApp (parBetaSubst c s f0 ps pf) (parBetaSubst c s a0 ps pa)
    PBBeta pb pa -> case t of
        LApp lf a0 -> case lf of
            LLam b0 -> case parBetaTarget s ps of
                Reveal s' Refl -> case parBetaTarget b0 pb of
                    Reveal b' Refl -> case parBetaTarget a0 pa of
                        Reveal a' Refl -> case substSubstL Zero c LEZero s' a' b' of
                            Refl ->
                                PBBeta
                                    (parBetaSubst (Succ c) (shiftL Zero s) b0 (parBetaShift Zero s ps) pb)
                                    (parBetaSubst c s a0 ps pa)

parBetaSubstRefl ::
    forall s s'.
    foreach (c :: Nat) (s :: LTerm) (t :: LTerm) ->
    ParBeta s s' ->
    ParBeta (substL c s t) (substL c s' t)
parBetaSubstRefl c _ (LVar x) ps = case thick c x of
    Nothing -> ps
    Just _ -> PBRefl
parBetaSubstRefl c s (LLam b) ps = PBLam (parBetaSubstRefl (Succ c) (shiftL Zero s) b (parBetaShift Zero s ps))
parBetaSubstRefl c s (LApp f a) ps = PBApp (parBetaSubstRefl c s f ps) (parBetaSubstRefl c s a ps)
parBetaSubstRefl _ _ LY _ = PBRefl
parBetaSubstRefl _ _ (LProbe _) _ = PBRefl

parBetaDev :: foreach (a :: LTerm) -> ParBeta a (devBeta a)
parBetaDev (LVar _) = PBRefl
parBetaDev (LLam b) = PBLam (parBetaDev b)
parBetaDev (LApp f a) = parBetaDevApp f a
parBetaDev LY = PBRefl
parBetaDev (LProbe _) = PBRefl

parBetaDevApp :: foreach (f :: LTerm) (a :: LTerm) -> ParBeta (LApp f a) (devBetaApp f a)
parBetaDevApp (LLam b) a = PBBeta (parBetaDev b) (parBetaDev a)
parBetaDevApp (LVar _) a = PBApp PBRefl (parBetaDev a)
parBetaDevApp (LApp f1 f2) a = PBApp (parBetaDevApp f1 f2) (parBetaDev a)
parBetaDevApp LY a = PBApp PBRefl (parBetaDev a)
parBetaDevApp (LProbe _) a = PBApp PBRefl (parBetaDev a)

parBetaTriangle :: forall {b}. foreach (a :: LTerm) -> ParBeta a b -> ParBeta b (devBeta a)
parBetaTriangle a p = case p of
    PBRefl -> parBetaDev a
    PBLam pb -> case a of LLam b0 -> PBLam (parBetaTriangle b0 pb)
    PBApp pf pa -> case a of LApp f0 a0 -> triBetaApp f0 a0 pf pa
    PBBeta pb pa -> case a of
        LApp lf a0 -> case lf of
            LLam b0 -> case parBetaTarget b0 pb of
                Reveal b' Refl -> case parBetaTarget a0 pa of
                    Reveal a' Refl -> parBetaSubst Zero a' b' (parBetaTriangle a0 pa) (parBetaTriangle b0 pb)

triBetaApp ::
    forall {f'} {a'}.
    foreach (f :: LTerm) (a :: LTerm) ->
    ParBeta f f' ->
    ParBeta a a' ->
    ParBeta (LApp f' a') (devBetaApp f a)
triBetaApp (LLam b) a pf pa = case pf of
    PBRefl -> PBBeta (parBetaDev b) (parBetaTriangle a pa)
    PBLam pb -> PBBeta (parBetaTriangle b pb) (parBetaTriangle a pa)
triBetaApp (LVar _) a pf pa = case pf of
    PBRefl -> PBApp PBRefl (parBetaTriangle a pa)
triBetaApp (LApp f1 f2) a pf pa = PBApp (parBetaTriangle (LApp f1 f2) pf) (parBetaTriangle a pa)
triBetaApp LY a pf pa = case pf of
    PBRefl -> PBApp PBRefl (parBetaTriangle a pa)
triBetaApp (LProbe _) a pf pa = case pf of
    PBRefl -> PBApp PBRefl (parBetaTriangle a pa)

-- | Confluence of full beta reduction on 'LTerm'.
betaConfluentR :: ConfluentR BetaStep
betaConfluentR =
    sandwichedConfluentR
        betaStepToPar
        parBetaToStar
        (triangleToConfluentR @devBeta parBetaTarget parBetaTriangle)

-- | Single-step translation from Barker Iota reduction to full beta reduction.
iotaStepToBeta :: foreach (a :: IotaTerm) -> IotaStep a b -> BetaStepsTo (iotaToLam a) (iotaToLam b)
iotaStepToBeta a st = case st of
    IStepIota -> starSingle BetaRoot
    IStepI -> starSingle BetaRoot
    IStepK -> case a of
        IApp f y -> case f of
            IApp _ x -> case substShiftL Zero (iotaToLam y) (iotaToLam x) of
                Refl -> StarStep (BetaAppL BetaRoot) (starSingle BetaRoot)
    IStepS -> case a of
        IApp f1 z -> case f1 of
            IApp f2 y -> case f2 of
                IApp _ x ->
                    let lx = iotaToLam x
                        ly = iotaToLam y
                        lz = iotaToLam z
                     in case shiftShiftL Zero Zero LEZero lx of
                            Refl -> case substShiftL (Succ Zero) (shiftL Zero ly) (shiftL Zero lx) of
                                Refl -> case substShiftL Zero lz lx of
                                    Refl -> case substShiftL Zero lz ly of
                                        Refl ->
                                            StarStep
                                                (BetaAppL (BetaAppL BetaRoot))
                                                (StarStep (BetaAppL BetaRoot) (starSingle BetaRoot))
    IAppL stF -> case a of IApp f _ -> betaStepsAppL (iotaStepToBeta f stF)
    IAppR stA -> case a of IApp _ arg -> betaStepsAppR (iotaStepToBeta arg stA)

-- | Multi-step translation from Barker Iota reduction to full beta reduction.
iotaStepsToBeta :: foreach (a :: IotaTerm) -> IotaStepsTo a b -> BetaStepsTo (iotaToLam a) (iotaToLam b)
iotaStepsToBeta _ StarRefl = StarRefl
iotaStepsToBeta a (StarStep st rest) = case iotaStepTarget a st of
    Reveal mid Refl -> starTrans (iotaStepToBeta a st) (iotaStepsToBeta mid rest)

type OmegaLam = LApp (LLam (LApp (LVar Zero) (LVar Zero))) (LLam (LApp (LVar Zero) (LVar Zero)))

-- | @iotaToLam (iotaOp CI) ->β* λx. x@.
iotaIToLamI :: BetaStepsTo (iotaToLam (iotaOp CI)) (LLam (LVar Zero))
iotaIToLamI =
    StarStep
        BetaRoot
        ( StarStep
            (BetaAppL BetaRoot)
            ( StarStep
                (BetaAppL (BetaAppL BetaRoot))
                ( StarStep
                    (BetaAppL BetaRoot)
                    ( StarStep
                        BetaRoot
                        ( StarStep
                            (BetaAppL BetaRoot)
                            ( StarStep
                                BetaRoot
                                ( StarStep
                                    (BetaLam (BetaAppL BetaRoot))
                                    (starSingle (BetaLam BetaRoot))
                                )
                            )
                        )
                    )
                )
            )
        )

-- | @iotaToLam (iotaSIIOf CS) ->β* λz. z z@.
iotaSIIToLamW :: BetaStepsTo (iotaToLam (iotaSIIOf CS)) (LLam (LApp (LVar Zero) (LVar Zero)))
iotaSIIToLamW =
    starTrans
        ( betaStepsApp
            (betaStepsApp (iotaStepsToBeta (iotaOp CS) (iotaHeadStepsToIota iotaSHeadRed)) iotaIToLamI)
            iotaIToLamI
        )
        ( StarStep
            (BetaAppL BetaRoot)
            ( StarStep
                BetaRoot
                ( StarStep
                    (BetaLam (BetaAppL BetaRoot))
                    (starSingle (BetaLam (BetaAppR BetaRoot)))
                )
            )
        )

-- | @iotaToLam Ω ->β* (λx. x x)(λx. x x)@.
iotaOmegaToOmegaLam :: BetaStepsTo (iotaToLam (IApp (iotaSIIOf CS) (iotaSIIOf CS))) OmegaLam
iotaOmegaToOmegaLam = betaStepsApp iotaSIIToLamW iotaSIIToLamW

-- | Every full beta reduct of @(λx. x x)(λx. x x)@ is itself.
omegaLamOnlySelf :: BetaStepsTo OmegaLam w -> w :~: OmegaLam
omegaLamOnlySelf StarRefl = Refl
omegaLamOnlySelf (StarStep st rest) = case st of
    BetaRoot -> omegaLamOnlySelf rest
    BetaAppL (BetaLam (BetaAppL bad)) -> case bad of {}
    BetaAppL (BetaLam (BetaAppR bad)) -> case bad of {}
    BetaAppR (BetaLam (BetaAppL bad)) -> case bad of {}
    BetaAppR (BetaLam (BetaAppR bad)) -> case bad of {}

betaStepNotLamToApp :: BetaStepsTo (LLam b) (LApp f a) -> Void
betaStepNotLamToApp (StarStep (BetaLam _) rest) = betaStepNotLamToApp rest

-- | A lambda term whose leftmost application spine head is an inert 'LProbe'.
type ProbeHead :: LTerm -> Type
data ProbeHead t where
    PHRoot :: ProbeHead (LProbe k)
    PHApp :: ProbeHead f -> ProbeHead (LApp f a)

probeHeadNotLamApp :: ProbeHead (LApp (LLam f) a) -> Void
probeHeadNotLamApp (PHApp ph) = case ph of {}

probeHeadStep :: ProbeHead t -> BetaStep t u -> ProbeHead u
probeHeadStep PHRoot st = case st of {}
probeHeadStep (PHApp ph) BetaRoot = case ph of {}
probeHeadStep (PHApp ph) (BetaAppL stF) = PHApp (probeHeadStep ph stF)
probeHeadStep (PHApp ph) (BetaAppR _) = PHApp ph

probeHeadSteps :: ProbeHead t -> BetaStepsTo t u -> ProbeHead u
probeHeadSteps ph StarRefl = ph
probeHeadSteps ph (StarStep st rest) = probeHeadSteps (probeHeadStep ph st) rest

probeHeadNotOmega :: ProbeHead t -> BetaStepsTo t OmegaLam -> Void
probeHeadNotOmega ph steps = probeHeadNotLamApp (probeHeadSteps ph steps)

nfThreeArgsProbe ::
    forall a2 a1 a.
    foreach (f :: IotaTerm) ->
    IotaNF (IApp (IApp (IApp f a2) a1) a) ->
    ProbeHead (iotaToLam f)
nfThreeArgsProbe IIota nf = absurd (nf (IAppL (IAppL IStepIota)))
nfThreeArgsProbe II nf = absurd (nf (IAppL (IAppL IStepI)))
nfThreeArgsProbe IK nf = absurd (nf (IAppL IStepK))
nfThreeArgsProbe IS nf = absurd (nf IStepS)
nfThreeArgsProbe (IProbe _) _ = PHRoot
nfThreeArgsProbe (IApp f' _) nf = PHApp (nfThreeArgsProbe f' (\st -> nf (IAppL st)))

data SpineNFView (t :: IotaTerm) where
    SNFLam ::
        forall b t.
        BetaStepsTo (iotaToLam t) (LLam b) ->
        SpineNFView t
    SNFProbe ::
        ProbeHead (iotaToLam t) ->
        SpineNFView t

-- | Classify any normal-form Iota term @t@ as either beta-reducing to a lambda or having a probe head.
classifyIotaNF :: foreach (t :: IotaTerm) -> IotaNF t -> SpineNFView t
classifyIotaNF IIota _ = SNFLam StarRefl
classifyIotaNF II _ = SNFLam StarRefl
classifyIotaNF IK _ = SNFLam StarRefl
classifyIotaNF IS _ = SNFLam StarRefl
classifyIotaNF (IProbe _) _ = SNFProbe PHRoot
classifyIotaNF (IApp f a) nf = classifyIotaNF1 f a nf

classifyIotaNF1 :: foreach (f :: IotaTerm) (a :: IotaTerm) -> IotaNF (IApp f a) -> SpineNFView (IApp f a)
classifyIotaNF1 IIota _ nf = absurd (nf IStepIota)
classifyIotaNF1 II _ nf = absurd (nf IStepI)
classifyIotaNF1 IK _ _ = SNFLam (starSingle BetaRoot)
classifyIotaNF1 IS _ _ = SNFLam (starSingle BetaRoot)
classifyIotaNF1 (IProbe _) _ _ = SNFProbe (PHApp PHRoot)
classifyIotaNF1 (IApp f1 a1) a nf = classifyIotaNF2 f1 a1 a nf

classifyIotaNF2 ::
    foreach (f1 :: IotaTerm) (a1 :: IotaTerm) (a :: IotaTerm) ->
    IotaNF (IApp (IApp f1 a1) a) ->
    SpineNFView (IApp (IApp f1 a1) a)
classifyIotaNF2 IIota _ _ nf = absurd (nf (IAppL IStepIota))
classifyIotaNF2 II _ _ nf = absurd (nf (IAppL IStepI))
classifyIotaNF2 IK _ _ nf = absurd (nf IStepK)
classifyIotaNF2 IS _ _ _ = SNFLam (StarStep (BetaAppL BetaRoot) (starSingle BetaRoot))
classifyIotaNF2 (IProbe _) _ _ _ = SNFProbe (PHApp (PHApp PHRoot))
classifyIotaNF2 (IApp f2 a2) a1 a nf =
    SNFProbe (PHApp (PHApp (PHApp (nfThreeArgsProbe f2 nf))))

-- | @Ω = (S I I)(S I I)@ never reaches any normal form under full Barker Iota reduction.
iotaOmegaDiverges ::
    foreach (nf :: IotaTerm) ->
    IotaStepsTo (IApp (iotaSIIOf CS) (iotaSIIOf CS)) nf ->
    IotaNF nf ->
    Void
iotaOmegaDiverges nf steps nfProof =
    case betaConfluentR
        (iotaToLam (IApp (iotaSIIOf CS) (iotaSIIOf CS)))
        (iotaStepsToBeta (IApp (iotaSIIOf CS) (iotaSIIOf CS)) steps)
        iotaOmegaToOmegaLam of
        MkJoin nfToW omToW -> case omegaLamOnlySelf omToW of
            Refl -> case classifyIotaNF nf nfProof of
                SNFLam toLam -> case betaConfluentR (iotaToLam nf) toLam nfToW of
                    MkJoin lamToW2 omToW2 -> case omegaLamOnlySelf omToW2 of
                        Refl -> betaStepNotLamToApp lamToW2
                SNFProbe ph -> probeHeadNotOmega ph nfToW

-- | @Ω = (S I I)(S I I)@ never reduces to the single leaf @ι@.
iotaOmegaNotIota :: IotaStepsTo (IApp (iotaSIIOf CS) (iotaSIIOf CS)) IIota -> Void
iotaOmegaNotIota steps = iotaOmegaDiverges IIota steps iotaNFIota

--------------------------------------------------------------------------------
-- Part 7: Single-iota halt wrapper (iotaHaltIff) and total wrapper (iotaTotalIff)
--------------------------------------------------------------------------------

-- | Deterministic head reduction of 'wrapIotaHalt' to @ι@ on Scott @True@.
iotaHaltTrueHead ::
    foreach (b :: IotaTerm) ->
    ClosedPureIota b ->
    IotaHeadStepsTo (appProbesI b (Succ (Succ Zero))) (IProbe (Succ Zero)) ->
    IotaHeadStepsTo (wrapIotaHalt b) IIota
iotaHaltTrueHead b cb hs =
    probe2HeadToApply b (IApp (iotaSIIOf CS) (iotaSIIOf CS)) IIota cb hs

-- | On Scott @False@, 'wrapIotaHalt' never reaches any normal form under full Iota reduction.
iotaHaltFalseDiverges ::
    foreach (b :: IotaTerm) (nf :: IotaTerm) ->
    ClosedPureIota b ->
    IotaStepsTo (appProbesI b (Succ (Succ Zero))) (IProbe Zero) ->
    IotaStepsTo (wrapIotaHalt b) nf ->
    IotaNF nf ->
    Void
iotaHaltFalseDiverges b nf cb isFalse toNF nfProof =
    let toOmega = probe2ToApply b (IApp (iotaSIIOf CS) (iotaSIIOf CS)) IIota cb isFalse
     in case iotaConfluentR (wrapIotaHalt b) toOmega toNF of
            MkJoin omToW nfToW -> case nfToW of
                StarRefl -> iotaOmegaDiverges nf omToW nfProof
                StarStep bad _ -> nfProof bad

-- | Single-@ι@ halt adequacy: @wrapIotaHalt b ->* ι@ iff @b@ evaluates to Scott @True@ (@j = 1@).
iotaHaltIff ::
    foreach (b :: IotaTerm) (j :: Nat) ->
    ClosedPureIota b ->
    IotaStepsTo (appProbesI b (Succ (Succ Zero))) (IProbe j) ->
    LTNat j (Succ (Succ Zero)) ->
    Iff (j :~: Succ Zero) (IotaStepsTo (wrapIotaHalt b) IIota)
iotaHaltIff b Zero cb isFalse _ =
    Iff
        (\eq -> case eq of {})
        (\toIota -> absurd (iotaHaltFalseDiverges b IIota cb isFalse toIota iotaNFIota))
iotaHaltIff b (Succ j') cb isStep lt = case j' of
    Zero ->
        Iff
            (\Refl -> probe2ToApply b (IApp (iotaSIIOf CS) (iotaSIIOf CS)) IIota cb isStep)
            (\_ -> Refl)
    Succ _ -> case lt of
        LESucc (LESucc bad) -> case bad of {}

-- | Deterministic head reduction of 'wrapIotaTotal' to @ι@ on Scott @True@.
iotaTotalTrueHead ::
    foreach (b :: IotaTerm) ->
    ClosedPureIota b ->
    IotaHeadStepsTo (appProbesI b (Succ (Succ Zero))) (IProbe (Succ Zero)) ->
    IotaHeadStepsTo (wrapIotaTotal b) IIota
iotaTotalTrueHead b cb hs = probe2HeadToApply b (iotaOp CK) IIota cb hs

-- | Deterministic head reduction of 'wrapIotaTotal' to @K@ on Scott @False@.
iotaTotalFalseHead ::
    foreach (b :: IotaTerm) ->
    ClosedPureIota b ->
    IotaHeadStepsTo (appProbesI b (Succ (Succ Zero))) (IProbe Zero) ->
    IotaHeadStepsTo (wrapIotaTotal b) IK
iotaTotalFalseHead b cb hs = starTrans (probe2HeadToApply b (iotaOp CK) IIota cb hs) iotaKHeadRed

-- | Total two-normal-form adequacy: @wrapIotaTotal b@ reduces to @ι@ iff Scott @True@ and to @K@ iff Scott @False@.
iotaTotalIff ::
    foreach (b :: IotaTerm) (j :: Nat) ->
    ClosedPureIota b ->
    IotaStepsTo (appProbesI b (Succ (Succ Zero))) (IProbe j) ->
    LTNat j (Succ (Succ Zero)) ->
    Tuple2
        (Iff (j :~: Succ Zero) (IotaStepsTo (wrapIotaTotal b) IIota))
        (Iff (j :~: Zero) (IotaStepsTo (wrapIotaTotal b) IK))
iotaTotalIff b Zero cb isFalse _ =
    let toK = starTrans (probe2ToApply b (iotaOp CK) IIota cb isFalse) iotaKRed
     in ( Iff
            (\eq -> case eq of {})
            ( \toIota -> case iotaConfluentR (wrapIotaTotal b) toK toIota of
                MkJoin (StarStep bad _) _ -> iotaStepKNF bad
                MkJoin _ (StarStep bad _) -> iotaStepIotaNF bad
            )
        , Iff (\Refl -> toK) (\_ -> Refl)
        )
iotaTotalIff b (Succ j') cb isStep lt = case j' of
    Zero ->
        let toIota = probe2ToApply b (iotaOp CK) IIota cb isStep
         in ( Iff (\Refl -> toIota) (\_ -> Refl)
            , Iff
                (\eq -> case eq of {})
                ( \toK -> case iotaConfluentR (wrapIotaTotal b) toIota toK of
                    MkJoin (StarStep bad _) _ -> iotaStepIotaNF bad
                    MkJoin _ (StarStep bad _) -> iotaStepKNF bad
                )
            )
    Succ _ -> case lt of
        LESucc (LESucc bad) -> case bad of {}
