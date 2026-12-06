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
    devIota (..),
    iotaOp (..),
    probeListI (..),
    skToIota (..),
    skiToIota (..),
 )
import DHCore.Dep.Comb.Syntax (
    CombOp (..),
    CombTerm (..),
    appProbesC (..),
    appSpine (..),
    probeListC (..),
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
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
