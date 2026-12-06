{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | End-to-end verified compilation from closed well-typed Dependent Core
('Expr') and call-by-need runtime traces ('NeedStepsTo') through Scott encoding
("DHCore.Dep.Comb.Scott"), Turner / MicroHs bracket abstraction
("DHCore.Dep.Comb.Bracket"), 18 CakeML-style one-by-one combinator elimination
passes ("DHCore.Dep.Comb.Elim"), and Chris Barker's single-combinator Iota
calculus ("DHCore.Dep.Comb.Iota").

See Note [End-to-end CakeML-style verified combinator pipeline].
-}
module DHCore.Dep.Comb (
    -- * Verified compiler entry points
    compileMhs (..),
    compileSKIY (..),
    compileSKI (..),
    compileSK (..),
    compileIota (..),
    compileIotaViaSK (..),

    -- * Output invariants
    compileMhsBasis,
    compileSKIYBasis,
    compileSKIBasis,
    compileSKBasis,
    compileIotaPure,
    compileIotaViaSKPure,

    -- * End-to-end MicroHs target theorems
    typedToMhsCon,
    needToMhsCon,
    mhsConUnique,
    mhsConIff,
    mhsBoolIff,

    -- * End-to-end Barker Iota target theorems
    typedToIotaCon,
    typedToIotaViaSKCon,
    needToIotaCon,
    iotaConUnique,
    iotaConIff,
    iotaBoolIff,

    -- * End-to-end recursive Scott Peano Nat readback in Barker Iota
    ScottNatValue (..),
    IotaNat (..),
    iotaNatStep,
    iotaNatUnique,
    iotaNatReadback,
) where

import DHCore.Arith (LTNat)
import DHCore.Dep.Comb.Bracket (
    Sim (..),
    SimProbeAppResult (..),
    lamProbeToMhs,
    lamProbeToSK,
    lamProbeToSKI,
    lamProbeToSKIY,
    simAppProbes,
    simCompileOpt,
    simProbe,
    simProbeApp,
    simSteps,
 )
import DHCore.Dep.Comb.Confluence (
    CombHeadStepsTo,
    CombStep (..),
    CombStepsTo,
    combChurchRosser,
    combConfluentR,
    combConvSym,
    combConvToProbe,
    combHeadStepsToComb,
    combJoinProbesEq,
    combStarToConv,
    combStepProbe,
    combStepTarget,
 )
import DHCore.Dep.Comb.Elim (
    BasisMhs,
    BasisSK,
    BasisSKI,
    BasisSKIBCY,
    BasisSKIY,
    InBasis (..),
    OpElimSpec (..),
    OpForwardSpec (..),
    OpJoinSpec (..),
    combStepInBasis,
    elimOpAppProbes,
    elimOpBasis,
    elimOpForward,
    elimOpForwardStar,
    elimOpStarJoin,
    inBasisAllMhs,
    inBasisAppProbes,
    lowerToSKBasis,
    lowerToSKIBCYBasis,
    lowerToSKIBasis,
    lowerToSKIYBasis,
    specB,
    specC,
    specY,
 )
import DHCore.Dep.Comb.Iota (
    IotaHeadStepsTo,
    IotaStep (..),
    IotaStepsTo,
    PureIota,
    iotaConfluentR,
    iotaHeadStepsToIota,
    iotaJoinProbesEq,
    iotaJoinToProbe,
    iotaNFUnique,
    iotaStepProbe,
    iotaStepTarget,
    iotaStepsAppL,
    skHeadStepsToIota,
    skToIotaPure,
    skiHeadStepsToIota,
    skiStepsToIota,
    skiToIotaAppProbes,
    skiToIotaPure,
 )
import DHCore.Dep.Comb.IotaSyntax (
    IotaTerm (..),
    appProbesI (..),
    compileIota (..),
    compileIotaViaSK (..),
    compileMhs (..),
    compileSK (..),
    compileSKI (..),
    compileSKIY (..),
    skToIota (..),
    skiToIota (..),
 )
import DHCore.Dep.Comb.Lambda (LTerm (..), appProbesL (..), conCount (..), probeListL (..), rtermToLam (..))
import DHCore.Dep.Comb.Scott (
    LamStepsTo,
    PureRTerm,
    lamStepsAppList,
    scottConArgsProbe,
    scottConProbe,
    typedStepsToLam,
 )
import DHCore.Dep.Comb.Syntax (
    CombOp (..),
    CombTerm (..),
    appProbesC (..),
    defOf (..),
    elimB (..),
    elimC (..),
    elimY (..),
    lowerToSKIBCY (..),
 )
import DHCore.Dep.EraseThm (ReflectSteps (..), eraseTerm (..), reflectSteps)
import DHCore.Dep.EraseThm.CallByNeed (Answer, NeedStepsTo, SameHead (..))
import DHCore.Dep.EraseThm.CallByNeed.Adequacy (NeedSoundRStepResult (..), needSoundRStep)
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Step (StepsTo)
import DHCore.Dep.Syntax (Expr, SlotTag (..))
import DHCore.Dep.Typing (HasType, WfSig)
import Data.Decision (Iff (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))

{- Note [End-to-end CakeML-style verified combinator pipeline]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module wires every verified pass into one machine-checked chain:

  1. Dependent Core ('Expr', 'StepsTo') <-> Type-erased 'RTerm' ('RStepsTo')
     via "DHCore.Dep.EraseThm" ('eraseSteps', 'reflectSteps').
  2. Call-by-need 'NeedStepsTo' <-> Call-by-name 'RStepsTo' via
     "DHCore.Dep.EraseThm.CallByNeed.Adequacy" ('needSoundRStep',
     'needComplete').
  3. Stage 1 ('rtermToLam'): pure 'RTerm' -> untyped 'LTerm' via Scott
     encoding ("DHCore.Dep.Comb.Scott").
  4. Stage 2 ('compileOpt'): 'LTerm' -> 20-combinator MicroHs 'CombTerm',
     verified in @{S, K, I, B, C, Y}@ and reflected backward across 14
     one-by-one elimination passes ('lowerToSKIBCYReflect').
  5. CakeML lowering passes 2..19: @MhsComb -> ... -> SKIBCY -> SKIBY -> SKIY
     -> SKI -> SK@ ("DHCore.Dep.Comb.Elim").
  6. Stage 3 ('skiToIota' / 'skToIota'): @{S, K, I}@ or @{S, K}@ -> pure
     1-combinator Barker Iota trees ('PureIota') under both deterministic
     head reduction ('IotaHeadStepsTo') and confluent full reduction
     ('iotaConfluentR', 'iotaNFUnique').
-}

--------------------------------------------------------------------------------
-- Part 1: Verified compiler output invariants
--------------------------------------------------------------------------------

-- | 'compileMhs' lands inside the 20-combinator MicroHs basis.
compileMhsBasis :: foreach (sig :: Sig) (e :: Expr) -> InBasis BasisMhs (compileMhs sig e)
compileMhsBasis sig e = inBasisAllMhs (compileMhs sig e)

-- | 'compileSKIY' lands inside @{S, K, I, Y}@.
compileSKIYBasis :: foreach (sig :: Sig) (e :: Expr) -> InBasis BasisSKIY (compileSKIY sig e)
compileSKIYBasis sig e = lowerToSKIYBasis (compileMhs sig e)

-- | 'compileSKI' lands inside @{S, K, I}@.
compileSKIBasis :: foreach (sig :: Sig) (e :: Expr) -> InBasis BasisSKI (compileSKI sig e)
compileSKIBasis sig e = lowerToSKIBasis (compileMhs sig e)

-- | 'compileSK' lands inside pure @{S, K}@.
compileSKBasis :: foreach (sig :: Sig) (e :: Expr) -> InBasis BasisSK (compileSK sig e)
compileSKBasis sig e = lowerToSKBasis (compileMhs sig e)

-- | 'compileIota' emits a pure Barker Iota tree with zero transient @S@/@K@/@I@ leaves.
compileIotaPure :: foreach (sig :: Sig) (e :: Expr) -> PureIota (compileIota sig e)
compileIotaPure sig e = skiToIotaPure (compileSKI sig e)

-- | 'compileIotaViaSK' emits a pure Barker Iota tree with zero transient @S@/@K@/@I@ leaves.
compileIotaViaSKPure :: foreach (sig :: Sig) (e :: Expr) -> PureIota (compileIotaViaSK sig e)
compileIotaViaSKPure sig e = skToIotaPure (compileSK sig e)

--------------------------------------------------------------------------------
-- Part 2: Shared Stage 1 and Call-by-Need lifting helpers
--------------------------------------------------------------------------------

typedToLamCon ::
    forall a es.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) (d :: Nat) (i :: Nat) (n' :: Nat) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig e v ->
    eraseTerm v :~: RCon d i [] es ->
    conCount sig d :~: Succ n' ->
    LTNat i (Succ n') ->
    LamStepsTo (appProbesL (rtermToLam sig (eraseTerm e)) (Succ n')) (LProbe i)
typedToLamCon sig ws e v d i n' ht pe steps eqV eqCnt lt =
    let lamEval = typedStepsToLam sig ws e v ht pe steps
     in case eqV of
            Refl -> case eqCnt of
                Refl ->
                    starTrans
                        (lamStepsAppList (probeListL Zero (Succ n')) lamEval)
                        (scottConProbe n' i lt)

data IsNullaryCon (d :: Nat) (i :: Nat) (v :: RTerm) where
    MkNullaryCon :: IsNullaryCon d i (RCon d i [] es)

sameHeadConNullary ::
    SameHead ans (RCon d i [] es0) ->
    SameHead ans v ->
    IsNullaryCon d i v
sameHeadConNullary SHCon SHCon = MkNullaryCon
sameHeadConNullary (SHLet sh1) (SHLet sh2) = sameHeadConNullary sh1 sh2

--------------------------------------------------------------------------------
-- Part 3: End-to-end MicroHs target theorems
--------------------------------------------------------------------------------

-- | End-to-end typed Core -> full 20-combinator MicroHs head reduction on nullary constructors.
typedToMhsCon ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) (d :: Nat) (i :: Nat) (n' :: Nat) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig e v ->
    eraseTerm v :~: RCon d i [] [] ->
    conCount sig d :~: Succ n' ->
    LTNat i (Succ n') ->
    CombHeadStepsTo (appProbesC (compileMhs sig e) (Succ n')) (CProbe i)
typedToMhsCon sig ws e v d i n' ht pe steps eqV eqCnt lt =
    lamProbeToMhs
        (rtermToLam sig (eraseTerm e))
        (Succ n')
        (typedToLamCon sig ws e v d i n' ht pe steps eqV eqCnt lt)

-- | End-to-end call-by-need -> full 20-combinator MicroHs head reduction (composing Milestone 5a + 5b).
needToMhsCon ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (ans :: RTerm) (d :: Nat) (i :: Nat) (n' :: Nat) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    NeedStepsTo (eraseTerm e) ans ->
    Answer ans ->
    SameHead ans (RCon d i [] []) ->
    conCount sig d :~: Succ n' ->
    LTNat i (Succ n') ->
    CombHeadStepsTo (appProbesC (compileMhs sig e) (Succ n')) (CProbe i)
needToMhsCon sig ws e ans d i n' ht pe nsteps isAns shCon eqCnt lt =
    case needSoundRStep (eraseTerm e) ans nsteps isAns of
        NeedSoundRStepResult (Is _) rsteps _ _ shV ->
            case sameHeadConNullary shCon shV of
                MkNullaryCon -> case reflectSteps sig ws e ht rsteps of
                    ReflectSteps e' stepsE eqE ->
                        lamProbeToMhs
                            (rtermToLam sig (eraseTerm e))
                            (Succ n')
                            (typedToLamCon sig ws e e' d i n' ht pe stepsE eqE eqCnt lt)

-- | Observable constructor tags read back from MicroHs combinators are unique.
mhsConUnique ::
    foreach (sig :: Sig) (e :: Expr) (n :: Nat) ->
    CombHeadStepsTo (appProbesC (compileMhs sig e) n) (CProbe i) ->
    CombHeadStepsTo (appProbesC (compileMhs sig e) n) (CProbe j) ->
    i :~: j
mhsConUnique sig e n hi hj =
    combJoinProbesEq
        ( combConfluentR
            (appProbesC (compileMhs sig e) n)
            (combHeadStepsToComb hi)
            (combHeadStepsToComb hj)
        )

-- | Exact two-way observable readback at the full MicroHs combinator layer for any terminating nullary constructor.
mhsConIff ::
    forall a i.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) (d :: Nat) (j :: Nat) (n' :: Nat) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig e v ->
    eraseTerm v :~: RCon d j [] [] ->
    conCount sig d :~: Succ n' ->
    LTNat j (Succ n') ->
    Iff (i :~: j) (CombHeadStepsTo (appProbesC (compileMhs sig e) (Succ n')) (CProbe i))
mhsConIff sig ws e v d j n' ht pe steps eqV eqCnt lt =
    let toJ = typedToMhsCon sig ws e v d j n' ht pe steps eqV eqCnt lt
     in Iff
            (\Refl -> toJ)
            (\toI -> mhsConUnique sig e (Succ n') toI toJ)

-- | Specialized two-way Boolean readback at the full MicroHs combinator layer.
mhsBoolIff ::
    forall a i.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) (d :: Nat) (j :: Nat) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig e v ->
    eraseTerm v :~: RCon d j [] [] ->
    conCount sig d :~: Succ (Succ Zero) ->
    LTNat j (Succ (Succ Zero)) ->
    Iff (i :~: j) (CombHeadStepsTo (appProbesC (compileMhs sig e) (Succ (Succ Zero))) (CProbe i))
mhsBoolIff sig ws e v d j ht pe steps eqV eqCnt lt =
    mhsConIff sig ws e v d j (Succ Zero) ht pe steps eqV eqCnt lt

--------------------------------------------------------------------------------
-- Part 4: End-to-end Barker Iota target theorems
--------------------------------------------------------------------------------

-- | End-to-end typed Core -> deterministic 1-rule Barker Iota head reduction (via @{S, K, I}@).
typedToIotaCon ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) (d :: Nat) (i :: Nat) (n' :: Nat) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig e v ->
    eraseTerm v :~: RCon d i [] [] ->
    conCount sig d :~: Succ n' ->
    LTNat i (Succ n') ->
    IotaHeadStepsTo (appProbesI (compileIota sig e) (Succ n')) (IProbe i)
typedToIotaCon sig ws e v d i n' ht pe steps eqV eqCnt lt =
    let skiHs =
            lamProbeToSKI
                (rtermToLam sig (eraseTerm e))
                (Succ n')
                (typedToLamCon sig ws e v d i n' ht pe steps eqV eqCnt lt)
        ib = inBasisAppProbes (Succ n') (compileSKIBasis sig e)
     in case skiToIotaAppProbes (compileSKI sig e) (Succ n') of
            Refl -> skiHeadStepsToIota ib skiHs

-- | End-to-end typed Core -> deterministic 1-rule Barker Iota head reduction via pure @{S, K}@ (all 19 passes).
typedToIotaViaSKCon ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) (d :: Nat) (i :: Nat) (n' :: Nat) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig e v ->
    eraseTerm v :~: RCon d i [] [] ->
    conCount sig d :~: Succ n' ->
    LTNat i (Succ n') ->
    IotaHeadStepsTo (appProbesI (compileIotaViaSK sig e) (Succ n')) (IProbe i)
typedToIotaViaSKCon sig ws e v d i n' ht pe steps eqV eqCnt lt =
    let skHs =
            lamProbeToSK
                (rtermToLam sig (eraseTerm e))
                (Succ n')
                (typedToLamCon sig ws e v d i n' ht pe steps eqV eqCnt lt)
        ib = inBasisAppProbes (Succ n') (compileSKBasis sig e)
     in case skiToIotaAppProbes (compileSK sig e) (Succ n') of
            Refl -> skHeadStepsToIota ib skHs

-- | End-to-end call-by-need -> deterministic 1-rule Barker Iota head reduction (composing Milestone 5a + 5b).
needToIotaCon ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (ans :: RTerm) (d :: Nat) (i :: Nat) (n' :: Nat) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    NeedStepsTo (eraseTerm e) ans ->
    Answer ans ->
    SameHead ans (RCon d i [] []) ->
    conCount sig d :~: Succ n' ->
    LTNat i (Succ n') ->
    IotaHeadStepsTo (appProbesI (compileIota sig e) (Succ n')) (IProbe i)
needToIotaCon sig ws e ans d i n' ht pe nsteps isAns shCon eqCnt lt =
    case needSoundRStep (eraseTerm e) ans nsteps isAns of
        NeedSoundRStepResult (Is _) rsteps _ _ shV ->
            case sameHeadConNullary shCon shV of
                MkNullaryCon -> case reflectSteps sig ws e ht rsteps of
                    ReflectSteps e' stepsE eqE ->
                        let skiHs =
                                lamProbeToSKI
                                    (rtermToLam sig (eraseTerm e))
                                    (Succ n')
                                    (typedToLamCon sig ws e e' d i n' ht pe stepsE eqE eqCnt lt)
                            ib = inBasisAppProbes (Succ n') (compileSKIBasis sig e)
                         in case skiToIotaAppProbes (compileSKI sig e) (Succ n') of
                                Refl -> skiHeadStepsToIota ib skiHs

-- | Observable constructor tags read back from Barker Iota are unique.
iotaConUnique ::
    foreach (sig :: Sig) (e :: Expr) (n :: Nat) ->
    IotaStepsTo (appProbesI (compileIota sig e) n) (IProbe i) ->
    IotaStepsTo (appProbesI (compileIota sig e) n) (IProbe j) ->
    i :~: j
iotaConUnique sig e n si sj = iotaNFUnique (appProbesI (compileIota sig e) n) si sj

-- | Exact two-way observable readback in Barker Iota for any terminating nullary constructor.
iotaConIff ::
    forall a i.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) (d :: Nat) (j :: Nat) (n' :: Nat) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig e v ->
    eraseTerm v :~: RCon d j [] [] ->
    conCount sig d :~: Succ n' ->
    LTNat j (Succ n') ->
    Iff (i :~: j) (IotaStepsTo (appProbesI (compileIota sig e) (Succ n')) (IProbe i))
iotaConIff sig ws e v d j n' ht pe steps eqV eqCnt lt =
    let toJ = iotaHeadStepsToIota (typedToIotaCon sig ws e v d j n' ht pe steps eqV eqCnt lt)
     in Iff
            (\Refl -> toJ)
            (\toI -> iotaConUnique sig e (Succ n') toI toJ)

-- | Specialized two-way Boolean readback in Barker Iota.
iotaBoolIff ::
    forall a i.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) (d :: Nat) (j :: Nat) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig e v ->
    eraseTerm v :~: RCon d j [] [] ->
    conCount sig d :~: Succ (Succ Zero) ->
    LTNat j (Succ (Succ Zero)) ->
    Iff (i :~: j) (IotaStepsTo (appProbesI (compileIota sig e) (Succ (Succ Zero))) (IProbe i))
iotaBoolIff sig ws e v d j ht pe steps eqV eqCnt lt =
    iotaConIff sig ws e v d j (Succ Zero) ht pe steps eqV eqCnt lt

--------------------------------------------------------------------------------
-- Part 5: End-to-end recursive Scott Peano Nat readback in Barker Iota
--------------------------------------------------------------------------------

-- | Recursive witness that closed well-typed pure expression @e@ evaluates to Peano numeral @k@ of datatype @d@.
type ScottNatValue :: Sig -> Nat -> Nat -> Expr -> Type
data ScottNatValue sig d k e where
    SNVZero ::
        HasType sig [] e a ->
        PureRTerm (eraseTerm e) ->
        Is v ->
        StepsTo sig e v ->
        eraseTerm v :~: RCon d Zero [] [] ->
        ScottNatValue sig d Zero e
    SNVSucc ::
        HasType sig [] e a ->
        PureRTerm (eraseTerm e) ->
        Is v ->
        Is m ->
        StepsTo sig e v ->
        eraseTerm v :~: RCon d (Succ Zero) [TagTm] [eraseTerm m] ->
        ScottNatValue sig d k m ->
        ScottNatValue sig d (Succ k) e

-- | Recursive observable Scott Peano numeral readback in Barker Iota.
type IotaNat :: Nat -> IotaTerm -> Type
data IotaNat k t where
    INZero ::
        IotaStepsTo (appProbesI t (Succ (Succ Zero))) (IProbe Zero) ->
        IotaNat Zero t
    INSucc ::
        Is u ->
        IotaStepsTo (appProbesI t (Succ (Succ Zero))) (IApp (IProbe (Succ Zero)) u) ->
        IotaNat k u ->
        IotaNat (Succ k) t

data CombProbeAppStar k a w where
    MkCombProbeAppStar :: Is a' -> CombStepsTo a a' -> w :~: CApp (CProbe k) a' -> CombProbeAppStar k a w

combProbeAppStar ::
    foreach (a :: CombTerm) ->
    CombStepsTo (CApp (CProbe k) a) w ->
    CombProbeAppStar k a w
combProbeAppStar a StarRefl = MkCombProbeAppStar (Is a) StarRefl Refl
combProbeAppStar _ (StarStep (CAppL st) _) = combStepProbe st
combProbeAppStar a (StarStep (CAppR st) rest) = case combStepTarget a st of
    Reveal a1 Refl -> case combProbeAppStar a1 rest of
        MkCombProbeAppStar a' rest' eq -> MkCombProbeAppStar a' (StarStep st rest') eq

data IotaProbeAppStar k a w where
    MkIotaProbeAppStar :: Is a' -> IotaStepsTo a a' -> w :~: IApp (IProbe k) a' -> IotaProbeAppStar k a w

iotaProbeAppStar ::
    foreach (a :: IotaTerm) ->
    IotaStepsTo (IApp (IProbe k) a) w ->
    IotaProbeAppStar k a w
iotaProbeAppStar a StarRefl = MkIotaProbeAppStar (Is a) StarRefl Refl
iotaProbeAppStar _ (StarStep (IAppL st) _) = iotaStepProbe st
iotaProbeAppStar a (StarStep (IAppR st) rest) = case iotaStepTarget a st of
    Reveal a1 Refl -> case iotaProbeAppStar a1 rest of
        MkIotaProbeAppStar a' rest' eq -> MkIotaProbeAppStar a' (StarStep st rest') eq

-- | 'IotaNat' readback is preserved under forward Iota reduction.
iotaNatStep ::
    foreach (t1 :: IotaTerm) (t2 :: IotaTerm) ->
    IotaStepsTo t1 t2 ->
    IotaNat k t1 ->
    IotaNat k t2
iotaNatStep t1 _ st (INZero toZ) =
    INZero
        ( iotaJoinToProbe
            ( case iotaConfluentR (appProbesI t1 (Succ (Succ Zero))) (iotaStepsAppL (iotaStepsAppL st)) toZ of
                MkJoin t2w zw -> MkJoin t2w zw
            )
        )
iotaNatStep t1 _ st (INSucc (Is u) toS natU) =
    case iotaConfluentR (appProbesI t1 (Succ (Succ Zero))) (iotaStepsAppL (iotaStepsAppL st)) toS of
        MkJoin t2w suw -> case iotaProbeAppStar u suw of
            MkIotaProbeAppStar (Is u') uu' Refl ->
                INSucc (Is u') t2w (iotaNatStep u u' uu' natU)

iotaNatFuel :: IotaNat m t -> Is m
iotaNatFuel (INZero _) = Is Zero
iotaNatFuel (INSucc _ _ rest) = case iotaNatFuel rest of Is m -> Is (Succ m)

iotaNatUniqueAt ::
    foreach (m :: Nat) (t :: IotaTerm) ->
    IotaNat m t ->
    IotaNat n t ->
    m :~: n
iotaNatUniqueAt Zero _ (INZero _) (INZero _) = Refl
iotaNatUniqueAt Zero t (INZero z1) (INSucc (Is u) s2 _) =
    case iotaConfluentR (appProbesI t (Succ (Succ Zero))) z1 s2 of
        MkJoin zw suw -> case zw of
            StarStep bad _ -> iotaStepProbe bad
            StarRefl -> case iotaProbeAppStar u suw of
                MkIotaProbeAppStar _ _ eq -> case eq of {}
iotaNatUniqueAt (Succ _) t (INSucc (Is u) s1 _) (INZero z2) =
    case iotaConfluentR (appProbesI t (Succ (Succ Zero))) s1 z2 of
        MkJoin suw zw -> case zw of
            StarStep bad _ -> iotaStepProbe bad
            StarRefl -> case iotaProbeAppStar u suw of
                MkIotaProbeAppStar _ _ eq -> case eq of {}
iotaNatUniqueAt (Succ m') t (INSucc (Is u1) s1 n1) (INSucc (Is u2) s2 n2) =
    case iotaConfluentR (appProbesI t (Succ (Succ Zero))) s1 s2 of
        MkJoin w1 w2 -> case iotaProbeAppStar u1 w1 of
            MkIotaProbeAppStar (Is v1) u1v1 Refl -> case iotaProbeAppStar u2 w2 of
                MkIotaProbeAppStar (Is v2) u2v2 eq -> case eq of
                    Refl -> case iotaNatUniqueAt m' v1 (iotaNatStep u1 v1 u1v1 n1) (iotaNatStep u2 v1 u2v2 n2) of
                        Refl -> Refl

-- | Observable Peano numeral readback in Barker Iota is unique.
iotaNatUnique ::
    foreach (t :: IotaTerm) ->
    IotaNat m t ->
    IotaNat n t ->
    m :~: n
iotaNatUnique t nm nn = case iotaNatFuel nm of
    Is m -> iotaNatUniqueAt m t nm nn

skibcyToSkiAppProbes ::
    foreach (c :: CombTerm) (n :: Nat) ->
    elimY (elimB (elimC (appProbesC c n))) :~: appProbesC (elimY (elimB (elimC c))) n
skibcyToSkiAppProbes c n =
    case elimOpAppProbes CC (defOf CC) c n of
        Refl -> case elimOpAppProbes CB (defOf CB) (elimC c) n of
            Refl -> elimOpAppProbes CY (defOf CY) (elimB (elimC c)) n

skibcyToSkiBasis :: foreach (c :: CombTerm) -> InBasis BasisSKIBCY c -> InBasis BasisSKI (elimY (elimB (elimC c)))
skibcyToSkiBasis c ib =
    elimOpBasis
        CY
        (defOf CY)
        (elimB (elimC c))
        (ojsBasis specY)
        ( elimOpBasis
            CB
            (defOf CB)
            (elimC c)
            (oesBasis specB)
            (elimOpBasis CC (defOf CC) c (ofsBasis specC) ib)
        )

simNatToIota ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (d :: Nat) ->
    conCount sig d :~: Succ (Succ Zero) ->
    foreach (e :: Expr) (c :: CombTerm) ->
    InBasis BasisSKIBCY c ->
    Sim (rtermToLam sig (eraseTerm e)) c ->
    ScottNatValue sig d k e ->
    IotaNat k (skiToIota (elimY (elimB (elimC c))))
simNatToIota sig ws d eqCnt e c ibC simE natVal = case natVal of
    SNVZero ht pe (Is v) steps eqV ->
        let lamSteps = typedToLamCon sig ws e v d Zero (Succ Zero) ht pe steps eqV eqCnt (LESucc LEZero)
            sEnd =
                simSteps
                    (appProbesL (rtermToLam sig (eraseTerm e)) (Succ (Succ Zero)))
                    (appProbesC c (Succ (Succ Zero)))
                    lamSteps
                    (simAppProbes (Succ (Succ Zero)) simE)
            toZ = combConvToProbe (simProbe sEnd)
            toZ_skib = elimOpForward CB (defOf CB) specB (elimOpForwardStar CC (defOf CC) specC toZ)
            jSki = elimOpStarJoin CY (defOf CY) specY (elimB (elimC (appProbesC c (Succ (Succ Zero))))) toZ_skib
            toZ_ski = case jSki of
                MkJoin aw bw -> case bw of
                    StarRefl -> aw
                    StarStep bad _ -> combStepProbe bad
         in case skibcyToSkiAppProbes c (Succ (Succ Zero)) of
                Refl -> case skiToIotaAppProbes (elimY (elimB (elimC c))) (Succ (Succ Zero)) of
                    Refl ->
                        INZero
                            ( skiStepsToIota
                                (inBasisAppProbes (Succ (Succ Zero)) (skibcyToSkiBasis c ibC))
                                toZ_ski
                            )
    SNVSucc ht pe (Is v) (Is m) steps eqV natM ->
        let lamEval = typedStepsToLam sig ws e v ht pe steps
         in case eqV of
                Refl -> case eqCnt of
                    Refl ->
                        let lamProbe =
                                starTrans
                                    (lamStepsAppList (probeListL Zero (Succ (Succ Zero))) lamEval)
                                    (scottConArgsProbe (Succ Zero) (Succ Zero) [rtermToLam sig (eraseTerm m)] (LESucc (LESucc LEZero)))
                            sEnd =
                                simSteps
                                    (appProbesL (rtermToLam sig (eraseTerm e)) (Succ (Succ Zero)))
                                    (appProbesC c (Succ (Succ Zero)))
                                    lamProbe
                                    (simAppProbes (Succ (Succ Zero)) simE)
                         in case simProbeApp (appProbesC c (Succ (Succ Zero))) sEnd of
                                MkSimProbeApp (Is cu) convCu simM ->
                                    case combChurchRosser convCu of
                                        MkJoin cToW pcuToW -> case combProbeAppStar cu pcuToW of
                                            MkCombProbeAppStar (Is cu') cuToCu' Refl ->
                                                let ibApp = inBasisAppProbes (Succ (Succ Zero)) ibC
                                                    ibW = combStepsInBasis ibApp cToW
                                                    ibCu' = case ibW of IBApp _ ibR -> ibR
                                                    cToW_skib = elimOpForward CB (defOf CB) specB (elimOpForwardStar CC (defOf CC) specC cToW)
                                                    jSki = elimOpStarJoin CY (defOf CY) specY (elimB (elimC (appProbesC c (Succ (Succ Zero))))) cToW_skib
                                                 in case skibcyToSkiAppProbes c (Succ (Succ Zero)) of
                                                        Refl -> case jSki of
                                                            MkJoin skiToW2 pcuSkiToW2 -> case combProbeAppStar (elimY (elimB (elimC cu'))) pcuSkiToW2 of
                                                                MkCombProbeAppStar (Is uSki) cuSkiToUSki Refl ->
                                                                    let ibCu'Ski = skibcyToSkiBasis cu' ibCu'
                                                                        simM' =
                                                                            SimConv
                                                                                (Is cu)
                                                                                (combConvSym cu (combStarToConv cu cuToCu'))
                                                                                simM
                                                                        natCu' = simNatToIota sig ws d eqCnt m cu' ibCu' simM' natM
                                                                        iotaStepU = skiStepsToIota ibCu'Ski cuSkiToUSki
                                                                        natUSki = iotaNatStep (skiToIota (elimY (elimB (elimC cu')))) (skiToIota uSki) iotaStepU natCu'
                                                                     in case skiToIotaAppProbes (elimY (elimB (elimC c))) (Succ (Succ Zero)) of
                                                                            Refl ->
                                                                                INSucc
                                                                                    (Is (skiToIota uSki))
                                                                                    (skiStepsToIota (inBasisAppProbes (Succ (Succ Zero)) (skibcyToSkiBasis c ibC)) skiToW2)
                                                                                    natUSki

combStepsInBasis :: InBasis ops a -> CombStepsTo a b -> InBasis ops b
combStepsInBasis ib StarRefl = ib
combStepsInBasis ib (StarStep st rest) = combStepsInBasis (combStepInBasis ib st) rest

-- | End-to-end recursive Scott Peano numeral readback in Barker Iota.
iotaNatReadback ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (d :: Nat) ->
    conCount sig d :~: Succ (Succ Zero) ->
    foreach (e :: Expr) ->
    ScottNatValue sig d k e ->
    IotaNat k (compileIota sig e)
iotaNatReadback sig ws d eqCnt e natVal =
    simNatToIota
        sig
        ws
        d
        eqCnt
        e
        (lowerToSKIBCY (compileMhs sig e))
        (lowerToSKIBCYBasis (compileMhs sig e))
        (simCompileOpt (rtermToLam sig (eraseTerm e)))
        natVal
