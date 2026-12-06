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
    compileIotaHalt (..),
    compileIotaTotal (..),

    -- * Output invariants and pure-fragment decision procedure
    compileMhsBasis,
    compileSKIYBasis,
    compileSKIBasis,
    compileSKBasis,
    compileIotaPure,
    compileIotaViaSKPure,
    compileIotaClosedPure,
    compileIotaHaltClosedPure,
    compileIotaTotalClosedPure,
    decidePureRTerm,

    -- * End-to-end MicroHs target theorems
    typedToMhsCon,
    needToMhsCon,
    mhsConUnique,
    mhsConIff,
    mhsBoolIff,

    -- * End-to-end Barker Iota target theorems (raw, single-iota halt, and total)
    typedToIotaCon,
    typedToIotaViaSKCon,
    needToIotaCon,
    iotaConUnique,
    iotaConIff,
    iotaBoolIff,
    typedToIotaHaltTrueHead,
    typedToIotaHaltIff,
    typedToIotaHaltFalseDiverges,
    typedToIotaTotalIff,

    -- * End-to-end recursive Scott Peano Nat readback in Barker Iota
    ScottNatValue (..),
    IotaNat (..),
    iotaNatStep,
    iotaNatUnique,
    iotaNatReadback,

    -- * Verified CheckedDefs (.ohs) to MicroHs and Barker Iota bridge
    CoreSteps,
    VerifiedMhs (..),
    VerifiedIota (..),
    VerifiedIotaHalt (..),
    VerifiedIotaTotal (..),
    compileCheckedMhs,
    compileCheckedIota,
    compileCheckedIotaHalt,
    compileCheckedIotaTotal,
    verifiedMhsCon,
    verifiedMhsBoolIff,
    verifiedIotaCon,
    verifiedIotaHaltIff,
    verifiedIotaHaltFalseDiverges,
    verifiedIotaTotalIff,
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
    ClosedPureIota (..),
    IotaHeadStepsTo,
    IotaNF,
    IotaStep (..),
    IotaStepsTo,
    PureIota,
    iotaConfluentR,
    iotaHaltFalseDiverges,
    iotaHaltIff,
    iotaHaltTrueHead,
    iotaHeadStepsToIota,
    iotaJoinProbesEq,
    iotaJoinToProbe,
    iotaNFUnique,
    iotaOpClosedPure,
    iotaStepProbe,
    iotaStepTarget,
    iotaStepsAppL,
    iotaTotalIff,
    skHeadStepsToIota,
    skToIotaPure,
    skiHeadStepsToIota,
    skiStepsToIota,
    skiToIotaAppProbes,
    skiToIotaPure,
    wrapIotaHaltClosedPure,
    wrapIotaTotalClosedPure,
 )
import DHCore.Dep.Comb.IotaSyntax (
    IotaTerm (..),
    appProbesI (..),
    compileIota (..),
    compileIotaHalt (..),
    compileIotaTotal (..),
    compileIotaViaSK (..),
    compileMhs (..),
    compileSK (..),
    compileSKI (..),
    compileSKIY (..),
    skToIota (..),
    skiToIota (..),
    wrapIotaHalt (..),
    wrapIotaTotal (..),
 )
import DHCore.Dep.Comb.Lambda (
    LTerm (..),
    appList (..),
    appProbesL (..),
    conCount (..),
    lowerArgs (..),
    probeListL (..),
    rtermToLam (..),
    rtermsToLam (..),
    scottCon (..),
    shiftL (..),
    shiftLN (..),
    shiftLNList (..),
    subNat (..),
    wrapLams (..),
 )
import DHCore.Dep.Comb.Scott (
    LamStepsTo,
    PureRTerm (..),
    PureRTerms (..),
    PureSlots (..),
    lamStepsAppList,
    scottConArgsProbe,
    scottConProbe,
    typedStepsToLam,
 )
import DHCore.Dep.Comb.Syntax (
    CombOp (..),
    CombTerm (..),
    aB (..),
    aBAfterO (..),
    aBAfterY (..),
    aC (..),
    aCApp (..),
    aS (..),
    aSAfterK (..),
    aSCheckB (..),
    aSK (..),
    aSNonK1 (..),
    abstract0 (..),
    andBool (..),
    appProbesC (..),
    chooseComb (..),
    chooseMaybe (..),
    compileOpen (..),
    compileOpt (..),
    defOf (..),
    elimA (..),
    elimB (..),
    elimB' (..),
    elimC (..),
    elimC' (..),
    elimC'B (..),
    elimJ (..),
    elimK2 (..),
    elimK3 (..),
    elimK4 (..),
    elimO (..),
    elimOp (..),
    elimP (..),
    elimR (..),
    elimS' (..),
    elimU (..),
    elimY (..),
    elimZ (..),
    eqCombOp (..),
    fromMaybeComb (..),
    improveT (..),
    improveTApp (..),
    improveTKApp (..),
    improveTKApp2 (..),
    improveTKApp3 (..),
    improveTOp (..),
    isComb (..),
    isOpOp (..),
    lowerToSKI (..),
    lowerToSKIBCY (..),
    matchOpApp (..),
    matchOpAppHead (..),
    matchOpOpApp (..),
 )
import DHCore.Dep.Env (CheckedDefs, ClosedTerm (..), EnvMode (..), closeCheckedDefs)
import DHCore.Dep.EraseThm (ReflectSteps (..), eraseTerm (..), reflectSteps)
import DHCore.Dep.EraseThm.CallByNeed (Answer, NeedStepsTo, SameHead (..))
import DHCore.Dep.EraseThm.CallByNeed.Adequacy (NeedSoundRStepResult (..), needSoundRStep)
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Step (StepsTo)
import DHCore.Dep.StrictFields (ErasedSlot (..))
import DHCore.Dep.Syntax (Expr, SlotTag (..), Ty)
import DHCore.Dep.Typing (Entry, HasType, WfSig)
import Data.Decision (Iff (..), Void)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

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
    StepsTo sig [] e v ->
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
    StepsTo sig [] e v ->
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
    StepsTo sig [] e v ->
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
    StepsTo sig [] e v ->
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
    StepsTo sig [] e v ->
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
    StepsTo sig [] e v ->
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
    StepsTo sig [] e v ->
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
    StepsTo sig [] e v ->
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
        StepsTo sig [] e v ->
        eraseTerm v :~: RCon d Zero [] [] ->
        ScottNatValue sig d Zero e
    SNVSucc ::
        HasType sig [] e a ->
        PureRTerm (eraseTerm e) ->
        Is v ->
        Is m ->
        StepsTo sig [] e v ->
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

--------------------------------------------------------------------------------
-- Part 6: Probe-free closed pure Iota invariants and PureRTerm decision
--------------------------------------------------------------------------------

-- | Lambda terms free of observation probes ('LProbe').
type NoProbesL :: LTerm -> Type
data NoProbesL t where
    NPLVar :: NoProbesL (LVar x)
    NPLLam :: NoProbesL b -> NoProbesL (LLam b)
    NPLApp :: NoProbesL f -> NoProbesL a -> NoProbesL (LApp f a)
    NPLY :: NoProbesL LY

type NoProbesLs :: List LTerm -> Type
data NoProbesLs ts where
    NPLsNil :: NoProbesLs []
    NPLsCons :: NoProbesL t -> NoProbesLs ts -> NoProbesLs (t : ts)

shiftLNoProbes :: foreach (c :: Nat) (t :: LTerm) -> NoProbesL t -> NoProbesL (shiftL c t)
shiftLNoProbes _ (LVar _) NPLVar = NPLVar
shiftLNoProbes c (LLam b) (NPLLam pb) = NPLLam (shiftLNoProbes (Succ c) b pb)
shiftLNoProbes c (LApp f a) (NPLApp pf pa) = NPLApp (shiftLNoProbes c f pf) (shiftLNoProbes c a pa)
shiftLNoProbes _ LY NPLY = NPLY

shiftLNNoProbes :: foreach (k :: Nat) (t :: LTerm) -> NoProbesL t -> NoProbesL (shiftLN k t)
shiftLNNoProbes Zero _ pt = pt
shiftLNNoProbes (Succ k) t pt = shiftLNoProbes Zero (shiftLN k t) (shiftLNNoProbes k t pt)

shiftLNListNoProbes :: foreach (k :: Nat) (ts :: List LTerm) -> NoProbesLs ts -> NoProbesLs (shiftLNList k ts)
shiftLNListNoProbes _ [] NPLsNil = NPLsNil
shiftLNListNoProbes k (t : ts) (NPLsCons pt pts) =
    NPLsCons (shiftLNNoProbes k t pt) (shiftLNListNoProbes k ts pts)

appListNoProbes :: foreach (f :: LTerm) (as :: List LTerm) -> NoProbesL f -> NoProbesLs as -> NoProbesL (appList f as)
appListNoProbes _ [] pf NPLsNil = pf
appListNoProbes f (a : as) pf (NPLsCons pa pas) = appListNoProbes (LApp f a) as (NPLApp pf pa) pas

wrapLamsNoProbes :: foreach (n :: Nat) (b :: LTerm) -> NoProbesL b -> NoProbesL (wrapLams n b)
wrapLamsNoProbes Zero _ pb = pb
wrapLamsNoProbes (Succ n) b pb = NPLLam (wrapLamsNoProbes n b pb)

scottConNoProbes :: foreach (n :: Nat) (i :: Nat) (args :: List LTerm) -> NoProbesLs args -> NoProbesL (scottCon n i args)
scottConNoProbes Zero _ _ _ = NPLLam NPLVar
scottConNoProbes (Succ n') i args pargs =
    wrapLamsNoProbes
        (Succ n')
        (appList (LVar (subNat n' i)) (shiftLNList (Succ n') args))
        (appListNoProbes (LVar (subNat n' i)) (shiftLNList (Succ n') args) NPLVar (shiftLNListNoProbes (Succ n') args pargs))

lowerArgsNoProbes :: foreach (sig :: Sig) (ord :: List SlotTag) (es :: List RTerm) -> NoProbesLs (lowerArgs sig ord es)
lowerArgsNoProbes _ [] _ = NPLsNil
lowerArgsNoProbes sig (TagTy : ord) es = NPLsCons (NPLLam NPLVar) (lowerArgsNoProbes sig ord es)
lowerArgsNoProbes sig (TagTyK : ord) es = NPLsCons (NPLLam NPLVar) (lowerArgsNoProbes sig ord es)
lowerArgsNoProbes sig (TagTyArr : ord) es = NPLsCons (NPLLam NPLVar) (lowerArgsNoProbes sig ord es)
lowerArgsNoProbes sig (TagCo : ord) es = NPLsCons (NPLLam NPLVar) (lowerArgsNoProbes sig ord es)
lowerArgsNoProbes _ (TagPrim : _) [] = NPLsNil
lowerArgsNoProbes sig (TagPrim : ord) (e : es) =
    NPLsCons (NPLLam (shiftLNoProbes Zero (rtermToLam sig e) (rtermToLamNoProbes sig e))) (lowerArgsNoProbes sig ord es)
lowerArgsNoProbes _ (TagTm : _) [] = NPLsNil
lowerArgsNoProbes sig (TagTm : ord) (e : es) =
    NPLsCons (rtermToLamNoProbes sig e) (lowerArgsNoProbes sig ord es)
lowerArgsNoProbes _ (TagRet : _) [] = NPLsNil
lowerArgsNoProbes sig (TagRet : ord) (e : es) =
    NPLsCons (rtermToLamNoProbes sig e) (lowerArgsNoProbes sig ord es)

rtermsToLamNoProbes :: foreach (sig :: Sig) (es :: List RTerm) -> NoProbesLs (rtermsToLam sig es)
rtermsToLamNoProbes _ [] = NPLsNil
rtermsToLamNoProbes sig (e : es) = NPLsCons (rtermToLamNoProbes sig e) (rtermsToLamNoProbes sig es)

rtermToLamNoProbes :: foreach (sig :: Sig) (r :: RTerm) -> NoProbesL (rtermToLam sig r)
rtermToLamNoProbes _ (RVar _) = NPLVar
rtermToLamNoProbes sig (RLam b) = NPLLam (rtermToLamNoProbes sig b)
rtermToLamNoProbes sig (RApp f a) = NPLApp (rtermToLamNoProbes sig f) (rtermToLamNoProbes sig a)
rtermToLamNoProbes sig (RBox b) = NPLLam (rtermToLamNoProbes sig b)
rtermToLamNoProbes sig (RUnbox e) = NPLApp (rtermToLamNoProbes sig e) (NPLLam NPLVar)
rtermToLamNoProbes sig (RCoLam b) = NPLLam (rtermToLamNoProbes sig b)
rtermToLamNoProbes sig (RCoApp e) = NPLApp (rtermToLamNoProbes sig e) (NPLLam NPLVar)
rtermToLamNoProbes sig (RCon d i ord es) = scottConNoProbes (conCount sig d) i (lowerArgs sig ord es) (lowerArgsNoProbes sig ord es)
rtermToLamNoProbes sig (RCase e alts) =
    appListNoProbes (rtermToLam sig e) (rtermsToLam sig alts) (rtermToLamNoProbes sig e) (rtermsToLamNoProbes sig alts)
rtermToLamNoProbes sig (RCaseR e alts) =
    NPLApp
        (appListNoProbes (rtermToLam sig e) (rtermsToLam sig alts) (rtermToLamNoProbes sig e) (rtermsToLamNoProbes sig alts))
        (NPLLam NPLVar)
rtermToLamNoProbes sig (RLet e b) = NPLApp (NPLLam (rtermToLamNoProbes sig b)) (rtermToLamNoProbes sig e)
rtermToLamNoProbes sig (RFix b) = NPLApp NPLY (NPLLam (rtermToLamNoProbes sig b))
rtermToLamNoProbes _ (RCaseLit _ _ _ _) = NPLLam NPLVar
rtermToLamNoProbes _ (RLit _) = NPLLam NPLVar
rtermToLamNoProbes _ RAbsurd = NPLLam NPLVar

-- | Combinator terms free of observation probes ('CProbe').
type NoProbesC :: CombTerm -> Type
data NoProbesC t where
    NPCVar :: NoProbesC (CVar x)
    NPCComb :: NoProbesC (CComb op)
    NPCApp :: NoProbesC f -> NoProbesC a -> NoProbesC (CApp f a)

type MaybeNoProbesC :: Maybe CombTerm -> Type
data MaybeNoProbesC m where
    MNPCNothing :: MaybeNoProbesC Nothing
    MNPCJust :: NoProbesC t -> MaybeNoProbesC (Just t)

chooseCombNoProbes ::
    foreach (b :: Bool) (t :: CombTerm) (f :: CombTerm) ->
    NoProbesC t ->
    NoProbesC f ->
    NoProbesC (chooseComb b t f)
chooseCombNoProbes True _ _ pt _ = pt
chooseCombNoProbes False _ _ _ pf = pf

fromMaybeCombNoProbes ::
    foreach (d :: CombTerm) (m :: Maybe CombTerm) ->
    NoProbesC d ->
    MaybeNoProbesC m ->
    NoProbesC (fromMaybeComb d m)
fromMaybeCombNoProbes _ (Just _) _ (MNPCJust pe) = pe
fromMaybeCombNoProbes _ Nothing pd MNPCNothing = pd

chooseMaybeNoProbes ::
    foreach (b :: Bool) (e :: CombTerm) ->
    NoProbesC e ->
    MaybeNoProbesC (chooseMaybe b e)
chooseMaybeNoProbes True _ pe = MNPCJust pe
chooseMaybeNoProbes False _ _ = MNPCNothing

matchOpAppHeadNoProbes ::
    foreach (c :: CombOp) (f :: CombTerm) (e :: CombTerm) ->
    NoProbesC f ->
    NoProbesC e ->
    MaybeNoProbesC (matchOpAppHead c f e)
matchOpAppHeadNoProbes c (CComb op) e NPCComb pe = chooseMaybeNoProbes (eqCombOp op c) e pe
matchOpAppHeadNoProbes _ (CVar _) _ NPCVar _ = MNPCNothing
matchOpAppHeadNoProbes _ (CApp _ _) _ (NPCApp _ _) _ = MNPCNothing

matchOpAppNoProbes ::
    foreach (c :: CombOp) (t :: CombTerm) ->
    NoProbesC t ->
    MaybeNoProbesC (matchOpApp c t)
matchOpAppNoProbes c (CApp f e) (NPCApp pf pe) = matchOpAppHeadNoProbes c f e pf pe
matchOpAppNoProbes _ (CVar _) NPCVar = MNPCNothing
matchOpAppNoProbes _ (CComb _) NPCComb = MNPCNothing

matchOpOpAppNoProbes ::
    foreach (c1 :: CombOp) (c2 :: CombOp) (t :: CombTerm) ->
    NoProbesC t ->
    MaybeNoProbesC (matchOpOpApp c1 c2 t)
matchOpOpAppNoProbes c1 c2 (CApp f e) (NPCApp _ pe) = chooseMaybeNoProbes (isOpOp c1 c2 f) e pe
matchOpOpAppNoProbes _ _ (CVar _) NPCVar = MNPCNothing
matchOpOpAppNoProbes _ _ (CComb _) NPCComb = MNPCNothing

aBNoProbes :: foreach (a1 :: CombTerm) (a2 :: CombTerm) -> NoProbesC a1 -> NoProbesC a2 -> NoProbesC (aB a1 a2)
aBNoProbes a1 a2 p1 p2 =
    let defB = NPCApp (NPCApp NPCComb p1) p2
        afterY =
            chooseCombNoProbes
                (andBool (isComb CC a1) (isOpOp CC CI a2))
                (CComb CP)
                (chooseComb (isComb CI a1) a2 (CApp (CApp (CComb CB) a1) a2))
                NPCComb
                (chooseCombNoProbes (isComb CI a1) a2 (CApp (CApp (CComb CB) a1) a2) p2 defB)
        afterO =
            chooseCombNoProbes
                (isComb CY a1)
                (fromMaybeComb (CApp (CApp (CComb CB) a1) a2) (matchOpOpApp CB CK a2))
                (aBAfterY a1 a2)
                (fromMaybeCombNoProbes (CApp (CApp (CComb CB) a1) a2) (matchOpOpApp CB CK a2) defB (matchOpOpAppNoProbes CB CK a2 p2))
                afterY
     in chooseCombNoProbes (andBool (isOpOp CB CK a1) (isComb CP a2)) (CComb CO) (aBAfterO a1 a2) NPCComb afterO

aCAppNoProbes ::
    foreach (f :: CombTerm) (e2 :: CombTerm) (e3 :: CombTerm) (m :: Maybe CombTerm) ->
    NoProbesC f ->
    NoProbesC e2 ->
    NoProbesC e3 ->
    MaybeNoProbesC m ->
    NoProbesC (aCApp f e2 e3 m)
aCAppNoProbes _ _ _ (Just _) _ pe2 pe3 (MNPCJust pe1) = NPCApp (NPCApp (NPCApp NPCComb pe1) pe2) pe3
aCAppNoProbes f e2 e3 Nothing pf pe2 pe3 MNPCNothing =
    chooseCombNoProbes
        (isOpOp CC CI f)
        (CApp (CApp (CComb CP) e2) e3)
        (CApp (CApp (CComb CC) (CApp f e2)) e3)
        (NPCApp (NPCApp NPCComb pe2) pe3)
        (NPCApp (NPCApp NPCComb (NPCApp pf pe2)) pe3)

aCNoProbes :: foreach (a1 :: CombTerm) (a2 :: CombTerm) -> NoProbesC a1 -> NoProbesC a2 -> NoProbesC (aC a1 a2)
aCNoProbes (CApp f e2) e3 (NPCApp pf pe2) pe3 =
    aCAppNoProbes f e2 e3 (matchOpApp CB f) pf pe2 pe3 (matchOpAppNoProbes CB f pf)
aCNoProbes (CVar _) _ NPCVar pe3 = NPCApp (NPCApp NPCComb NPCVar) pe3
aCNoProbes (CComb _) _ NPCComb pe3 = NPCApp (NPCApp NPCComb NPCComb) pe3

aSCheckBNoProbes ::
    foreach (f :: CombTerm) (e2 :: CombTerm) (a2 :: CombTerm) (m :: Maybe CombTerm) ->
    NoProbesC f ->
    NoProbesC e2 ->
    NoProbesC a2 ->
    MaybeNoProbesC m ->
    NoProbesC (aSCheckB f e2 a2 m)
aSCheckBNoProbes _ _ _ (Just _) _ pe2 pa2 (MNPCJust pe1) = NPCApp (NPCApp (NPCApp NPCComb pe1) pe2) pa2
aSCheckBNoProbes _ _ _ Nothing pf pe2 pa2 MNPCNothing = NPCApp (NPCApp NPCComb (NPCApp pf pe2)) pa2

aSNonK1NoProbes ::
    foreach (a1 :: CombTerm) (a2 :: CombTerm) (m :: Maybe CombTerm) ->
    NoProbesC a1 ->
    NoProbesC a2 ->
    MaybeNoProbesC m ->
    NoProbesC (aSNonK1 a1 a2 m)
aSNonK1NoProbes a1 a2 m pa1 pa2 mm =
    case m of
        Just e2 ->
            case mm of
                MNPCJust pe2 -> aCNoProbes a1 e2 pa1 pe2
        Nothing ->
            case mm of
                MNPCNothing ->
                    case a1 of
                        CApp f e2 ->
                            case pa1 of
                                NPCApp pf pe2 ->
                                    aSCheckBNoProbes f e2 a2 (matchOpApp CB f) pf pe2 pa2 (matchOpAppNoProbes CB f pf)
                        CVar _ ->
                            case pa1 of
                                NPCVar -> NPCApp (NPCApp NPCComb NPCVar) pa2
                        CComb _ ->
                            case pa1 of
                                NPCComb -> NPCApp (NPCApp NPCComb NPCComb) pa2
                        CProbe _ ->
                            case pa1 of {}

aSKNoProbes ::
    foreach (e1 :: CombTerm) (a2 :: CombTerm) (m :: Maybe CombTerm) ->
    NoProbesC e1 ->
    NoProbesC a2 ->
    MaybeNoProbesC m ->
    NoProbesC (aSK e1 a2 m)
aSKNoProbes _ _ (Just _) pe1 _ (MNPCJust pe2) = NPCApp NPCComb (NPCApp pe1 pe2)
aSKNoProbes e1 a2 Nothing pe1 pa2 MNPCNothing =
    chooseCombNoProbes (isComb CI a2) e1 (aB e1 a2) pe1 (aBNoProbes e1 a2 pe1 pa2)

aSAfterKNoProbes ::
    foreach (a1 :: CombTerm) (a2 :: CombTerm) (m :: Maybe CombTerm) ->
    NoProbesC a1 ->
    NoProbesC a2 ->
    MaybeNoProbesC m ->
    NoProbesC (aSAfterK a1 a2 m)
aSAfterKNoProbes _ a2 (Just e1) _ pa2 (MNPCJust pe1) =
    aSKNoProbes e1 a2 (matchOpApp CK a2) pe1 pa2 (matchOpAppNoProbes CK a2 pa2)
aSAfterKNoProbes a1 a2 Nothing pa1 pa2 MNPCNothing =
    aSNonK1NoProbes a1 a2 (matchOpApp CK a2) pa1 pa2 (matchOpAppNoProbes CK a2 pa2)

aSNoProbes :: foreach (a1 :: CombTerm) (a2 :: CombTerm) -> NoProbesC a1 -> NoProbesC a2 -> NoProbesC (aS a1 a2)
aSNoProbes a1 a2 pa1 pa2 =
    chooseCombNoProbes
        (isComb CK a1)
        (CComb CI)
        (aSAfterK a1 a2 (matchOpApp CK a1))
        NPCComb
        (aSAfterKNoProbes a1 a2 (matchOpApp CK a1) pa1 pa2 (matchOpAppNoProbes CK a1 pa1))

abstract0NoProbes :: foreach (t :: CombTerm) -> NoProbesC t -> NoProbesC (abstract0 t)
abstract0NoProbes (CVar Zero) NPCVar = NPCComb
abstract0NoProbes (CVar (Succ _)) NPCVar = NPCApp NPCComb NPCVar
abstract0NoProbes (CComb _) NPCComb = NPCApp NPCComb NPCComb
abstract0NoProbes (CApp f a) (NPCApp pf pa) =
    aSNoProbes (abstract0 f) (abstract0 a) (abstract0NoProbes f pf) (abstract0NoProbes a pa)

compileOpenNoProbes :: foreach (e :: LTerm) -> NoProbesL e -> NoProbesC (compileOpen e)
compileOpenNoProbes (LVar _) NPLVar = NPCVar
compileOpenNoProbes (LLam b) (NPLLam pb) = abstract0NoProbes (compileOpen b) (compileOpenNoProbes b pb)
compileOpenNoProbes (LApp f a) (NPLApp pf pa) = NPCApp (compileOpenNoProbes f pf) (compileOpenNoProbes a pa)
compileOpenNoProbes LY NPLY = NPCComb

improveTKApp3NoProbes :: foreach (a :: CombTerm) (m :: Maybe CombTerm) -> NoProbesC a -> MaybeNoProbesC m -> NoProbesC (improveTKApp3 a m)
improveTKApp3NoProbes _ (Just _) _ (MNPCJust px) = NPCApp NPCComb px
improveTKApp3NoProbes _ Nothing pa MNPCNothing = NPCApp NPCComb pa

improveTKApp2NoProbes :: foreach (a :: CombTerm) (m :: Maybe CombTerm) -> NoProbesC a -> MaybeNoProbesC m -> NoProbesC (improveTKApp2 a m)
improveTKApp2NoProbes _ (Just _) _ (MNPCJust px) = NPCApp NPCComb px
improveTKApp2NoProbes a Nothing pa MNPCNothing = improveTKApp3NoProbes a (matchOpApp CK3 a) pa (matchOpAppNoProbes CK3 a pa)

improveTKAppNoProbes :: foreach (a :: CombTerm) (m :: Maybe CombTerm) -> NoProbesC a -> MaybeNoProbesC m -> NoProbesC (improveTKApp a m)
improveTKAppNoProbes _ (Just _) _ (MNPCJust px) = NPCApp NPCComb px
improveTKAppNoProbes a Nothing pa MNPCNothing = improveTKApp2NoProbes a (matchOpApp CK2 a) pa (matchOpAppNoProbes CK2 a pa)

improveTOpNoProbes :: foreach (op :: CombOp) (a :: CombTerm) -> NoProbesC a -> NoProbesC (improveTOp op a)
improveTOpNoProbes CK a pa =
    chooseCombNoProbes
        (isComb CI a)
        (CComb CA)
        (improveTKApp a (matchOpApp CK a))
        NPCComb
        (improveTKAppNoProbes a (matchOpApp CK a) pa (matchOpAppNoProbes CK a pa))
improveTOpNoProbes CB a pa =
    chooseCombNoProbes
        (isComb CK a)
        (CComb CZ)
        (chooseComb (isComb CB a) (CComb CB') (CApp (CComb CB) a))
        NPCComb
        (chooseCombNoProbes (isComb CB a) (CComb CB') (CApp (CComb CB) a) NPCComb (NPCApp NPCComb pa))
improveTOpNoProbes CC a pa =
    chooseCombNoProbes
        (isComb CI a)
        (CComb CU)
        (chooseComb (isComb CC a) (CComb CR) (CApp (CComb CC) a))
        NPCComb
        (chooseCombNoProbes (isComb CC a) (CComb CR) (CApp (CComb CC) a) NPCComb (NPCApp NPCComb pa))
improveTOpNoProbes CC' a pa =
    chooseCombNoProbes (isComb CB a) (CComb CC'B) (CApp (CComb CC') a) NPCComb (NPCApp NPCComb pa)
improveTOpNoProbes CZ a pa =
    chooseCombNoProbes
        (isComb CK a)
        (CComb CK2)
        ( chooseComb
            (isComb CU a)
            (CComb CJ)
            ( chooseComb
                (isComb CK2 a)
                (CComb CK3)
                (chooseComb (isComb CK3 a) (CComb CK4) (CApp (CComb CZ) a))
            )
        )
        NPCComb
        ( chooseCombNoProbes
            (isComb CU a)
            (CComb CJ)
            ( chooseComb
                (isComb CK2 a)
                (CComb CK3)
                (chooseComb (isComb CK3 a) (CComb CK4) (CApp (CComb CZ) a))
            )
            NPCComb
            ( chooseCombNoProbes
                (isComb CK2 a)
                (CComb CK3)
                (chooseComb (isComb CK3 a) (CComb CK4) (CApp (CComb CZ) a))
                NPCComb
                (chooseCombNoProbes (isComb CK3 a) (CComb CK4) (CApp (CComb CZ) a) NPCComb (NPCApp NPCComb pa))
            )
        )
improveTOpNoProbes CY a pa =
    fromMaybeCombNoProbes (CApp (CComb CY) a) (matchOpApp CK a) (NPCApp NPCComb pa) (matchOpAppNoProbes CK a pa)
improveTOpNoProbes CS _ pa = NPCApp NPCComb pa
improveTOpNoProbes CI _ pa = NPCApp NPCComb pa
improveTOpNoProbes CS' _ pa = NPCApp NPCComb pa
improveTOpNoProbes CB' _ pa = NPCApp NPCComb pa
improveTOpNoProbes CC'B _ pa = NPCApp NPCComb pa
improveTOpNoProbes CA _ pa = NPCApp NPCComb pa
improveTOpNoProbes CU _ pa = NPCApp NPCComb pa
improveTOpNoProbes CP _ pa = NPCApp NPCComb pa
improveTOpNoProbes CR _ pa = NPCApp NPCComb pa
improveTOpNoProbes CO _ pa = NPCApp NPCComb pa
improveTOpNoProbes CJ _ pa = NPCApp NPCComb pa
improveTOpNoProbes CK2 _ pa = NPCApp NPCComb pa
improveTOpNoProbes CK3 _ pa = NPCApp NPCComb pa
improveTOpNoProbes CK4 _ pa = NPCApp NPCComb pa

improveTAppNoProbes :: foreach (f :: CombTerm) (a :: CombTerm) -> NoProbesC f -> NoProbesC a -> NoProbesC (improveTApp f a)
improveTAppNoProbes (CComb op) a NPCComb pa = improveTOpNoProbes op a pa
improveTAppNoProbes (CVar _) _ NPCVar pa = NPCApp NPCVar pa
improveTAppNoProbes (CApp _ _) _ pf pa = NPCApp pf pa

improveTNoProbes :: foreach (t :: CombTerm) -> NoProbesC t -> NoProbesC (improveT t)
improveTNoProbes (CVar _) NPCVar = NPCVar
improveTNoProbes (CComb _) NPCComb = NPCComb
improveTNoProbes (CApp f a) (NPCApp pf pa) =
    improveTAppNoProbes (improveT f) (improveT a) (improveTNoProbes f pf) (improveTNoProbes a pa)

elimOpNoProbes ::
    foreach (c :: CombOp) (def :: CombTerm) (t :: CombTerm) ->
    NoProbesC def ->
    NoProbesC t ->
    NoProbesC (elimOp c def t)
elimOpNoProbes _ _ (CVar _) _ NPCVar = NPCVar
elimOpNoProbes c def (CComb op) pdef NPCComb = chooseCombNoProbes (eqCombOp op c) def (CComb op) pdef NPCComb
elimOpNoProbes c def (CApp f a) pdef (NPCApp pf pa) =
    NPCApp (elimOpNoProbes c def f pdef pf) (elimOpNoProbes c def a pdef pa)

defOfNoProbes :: foreach (op :: CombOp) -> NoProbesC (defOf op)
defOfNoProbes CS = NPCComb
defOfNoProbes CK = NPCComb
defOfNoProbes CI = NPCApp (NPCApp NPCComb NPCComb) NPCComb
defOfNoProbes CB = NPCApp (NPCApp NPCComb (NPCApp NPCComb NPCComb)) NPCComb
defOfNoProbes CC = NPCApp (NPCApp NPCComb (NPCApp (NPCApp NPCComb NPCComb) NPCComb)) (NPCApp NPCComb NPCComb)
defOfNoProbes CS' = NPCApp (NPCApp NPCComb (NPCApp NPCComb NPCComb)) NPCComb
defOfNoProbes CB' = NPCApp NPCComb NPCComb
defOfNoProbes CC' = NPCApp (NPCApp NPCComb (NPCApp NPCComb NPCComb)) NPCComb
defOfNoProbes CC'B = NPCApp NPCComb NPCComb
defOfNoProbes CA = NPCApp NPCComb NPCComb
defOfNoProbes CU = NPCApp NPCComb NPCComb
defOfNoProbes CZ = NPCApp NPCComb NPCComb
defOfNoProbes CP = NPCApp (NPCApp NPCComb NPCComb) NPCComb
defOfNoProbes CR = NPCApp NPCComb NPCComb
defOfNoProbes CO = NPCApp (NPCApp NPCComb (NPCApp NPCComb NPCComb)) NPCComb
defOfNoProbes CJ = NPCApp NPCComb NPCComb
defOfNoProbes CK2 = NPCApp NPCComb NPCComb
defOfNoProbes CK3 = NPCApp NPCComb NPCComb
defOfNoProbes CK4 = NPCApp NPCComb NPCComb
defOfNoProbes CY =
    NPCApp
        (NPCApp (NPCApp (NPCApp NPCComb (NPCApp NPCComb NPCComb)) NPCComb) (NPCApp (NPCApp NPCComb NPCComb) NPCComb))
        ( NPCApp
            ( NPCApp
                ( NPCApp
                    (NPCApp NPCComb (NPCApp (NPCApp (NPCApp (NPCApp NPCComb (NPCApp NPCComb NPCComb)) NPCComb) (NPCApp (NPCApp NPCComb (NPCApp NPCComb NPCComb)) NPCComb)) NPCComb))
                    (NPCApp NPCComb NPCComb)
                )
                (NPCApp (NPCApp NPCComb (NPCApp NPCComb NPCComb)) NPCComb)
            )
            (NPCApp (NPCApp NPCComb NPCComb) NPCComb)
        )

lowerToSKINoProbes :: foreach (t :: CombTerm) -> NoProbesC t -> NoProbesC (lowerToSKI t)
lowerToSKINoProbes t pt =
    let p1 = elimOpNoProbes CK4 (defOf CK4) t (defOfNoProbes CK4) pt
        p2 = elimOpNoProbes CK3 (defOf CK3) (elimK4 t) (defOfNoProbes CK3) p1
        p3 = elimOpNoProbes CK2 (defOf CK2) (elimK3 (elimK4 t)) (defOfNoProbes CK2) p2
        p4 = elimOpNoProbes CO (defOf CO) (elimK2 (elimK3 (elimK4 t))) (defOfNoProbes CO) p3
        p5 = elimOpNoProbes CJ (defOf CJ) (elimO (elimK2 (elimK3 (elimK4 t)))) (defOfNoProbes CJ) p4
        p6 = elimOpNoProbes CR (defOf CR) (elimJ (elimO (elimK2 (elimK3 (elimK4 t))))) (defOfNoProbes CR) p5
        p7 = elimOpNoProbes CP (defOf CP) (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t)))))) (defOfNoProbes CP) p6
        p8 = elimOpNoProbes CZ (defOf CZ) (elimP (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t))))))) (defOfNoProbes CZ) p7
        p9 = elimOpNoProbes CU (defOf CU) (elimZ (elimP (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t)))))))) (defOfNoProbes CU) p8
        p10 = elimOpNoProbes CA (defOf CA) (elimU (elimZ (elimP (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t))))))))) (defOfNoProbes CA) p9
        p11 = elimOpNoProbes CC'B (defOf CC'B) (elimA (elimU (elimZ (elimP (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t)))))))))) (defOfNoProbes CC'B) p10
        p12 = elimOpNoProbes CC' (defOf CC') (elimC'B (elimA (elimU (elimZ (elimP (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t))))))))))) (defOfNoProbes CC') p11
        p13 = elimOpNoProbes CB' (defOf CB') (elimC' (elimC'B (elimA (elimU (elimZ (elimP (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t)))))))))))) (defOfNoProbes CB') p12
        p14 = elimOpNoProbes CS' (defOf CS') (elimB' (elimC' (elimC'B (elimA (elimU (elimZ (elimP (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t))))))))))))) (defOfNoProbes CS') p13
        p15 = elimOpNoProbes CC (defOf CC) (lowerToSKIBCY t) (defOfNoProbes CC) p14
        p16 = elimOpNoProbes CB (defOf CB) (elimC (lowerToSKIBCY t)) (defOfNoProbes CB) p15
     in elimOpNoProbes CY (defOf CY) (elimB (elimC (lowerToSKIBCY t))) (defOfNoProbes CY) p16

skiToIotaClosedPure :: foreach (t :: CombTerm) -> NoProbesC t -> ClosedPureIota (skiToIota t)
skiToIotaClosedPure (CComb op) NPCComb = iotaOpClosedPure op
skiToIotaClosedPure (CVar _) NPCVar = CPIApp CPIIota CPIIota
skiToIotaClosedPure (CApp f a) (NPCApp pf pa) = CPIApp (skiToIotaClosedPure f pf) (skiToIotaClosedPure a pa)

-- | 'compileIota' emits a closed pure Barker Iota tree (only 'IIota' and 'IApp', zero probes or transient @S@/@K@/@I@).
compileIotaClosedPure :: foreach (sig :: Sig) (e :: Expr) -> ClosedPureIota (compileIota sig e)
compileIotaClosedPure sig e =
    skiToIotaClosedPure
        (compileSKI sig e)
        ( lowerToSKINoProbes
            (compileMhs sig e)
            (improveTNoProbes (compileOpen (rtermToLam sig (eraseTerm e))) (compileOpenNoProbes (rtermToLam sig (eraseTerm e)) (rtermToLamNoProbes sig (eraseTerm e))))
        )

-- | 'compileIotaHalt' emits a closed pure Barker Iota tree.
compileIotaHaltClosedPure :: foreach (sig :: Sig) (e :: Expr) -> ClosedPureIota (compileIotaHalt sig e)
compileIotaHaltClosedPure sig e = wrapIotaHaltClosedPure (compileIotaClosedPure sig e)

-- | 'compileIotaTotal' emits a closed pure Barker Iota tree.
compileIotaTotalClosedPure :: foreach (sig :: Sig) (e :: Expr) -> ClosedPureIota (compileIotaTotal sig e)
compileIotaTotalClosedPure sig e = wrapIotaTotalClosedPure (compileIotaClosedPure sig e)

-- | Total decision procedure for the verified literal-free 'PureRTerm' fragment.
decidePureRTerm :: foreach (r :: RTerm) -> Maybe (PureRTerm r)
decidePureRTerm (RVar _) = Just PRTVar
decidePureRTerm (RLam b) = case decidePureRTerm b of
    Just pb -> Just (PRTLam pb)
    Nothing -> Nothing
decidePureRTerm (RApp f a) = case decidePureRTerm f of
    Just pf -> case decidePureRTerm a of
        Just pa -> Just (PRTApp pf pa)
        Nothing -> Nothing
    Nothing -> Nothing
decidePureRTerm (RBox b) = case decidePureRTerm b of
    Just pb -> Just (PRTBox pb)
    Nothing -> Nothing
decidePureRTerm (RUnbox e) = case decidePureRTerm e of
    Just pe -> Just (PRTUnbox pe)
    Nothing -> Nothing
decidePureRTerm (RCoLam b) = case decidePureRTerm b of
    Just pb -> Just (PRTCoLam pb)
    Nothing -> Nothing
decidePureRTerm (RCoApp e) = case decidePureRTerm e of
    Just pe -> Just (PRTCoApp pe)
    Nothing -> Nothing
decidePureRTerm (RCon _ _ ord es) = case decidePureSlots ord es of
    Just ps -> Just (PRTCon ps)
    Nothing -> Nothing
decidePureRTerm (RCase e alts) = case decidePureRTerm e of
    Just pe -> case decidePureRTerms alts of
        Just pa -> Just (PRTCase pe pa)
        Nothing -> Nothing
    Nothing -> Nothing
decidePureRTerm (RCaseR e alts) = case decidePureRTerm e of
    Just pe -> case decidePureRTerms alts of
        Just pa -> Just (PRTCaseR pe pa)
        Nothing -> Nothing
    Nothing -> Nothing
decidePureRTerm (RLet e b) = case decidePureRTerm e of
    Just pe -> case decidePureRTerm b of
        Just pb -> Just (PRTLet pe pb)
        Nothing -> Nothing
    Nothing -> Nothing
decidePureRTerm (RFix e) = case decidePureRTerm e of
    Just pe -> Just (PRTFix pe)
    Nothing -> Nothing
decidePureRTerm RAbsurd = Just PRTAbsurd
decidePureRTerm (RLit _) = Nothing
decidePureRTerm (RCaseLit _ _ _ _) = Nothing

decidePureRTerms :: foreach (es :: List RTerm) -> Maybe (PureRTerms es)
decidePureRTerms [] = Just PRTsNil
decidePureRTerms (e : es) = case decidePureRTerm e of
    Just pe -> case decidePureRTerms es of
        Just pes -> Just (PRTsCons pe pes)
        Nothing -> Nothing
    Nothing -> Nothing

decidePureSlots :: foreach (ord :: List SlotTag) (es :: List RTerm) -> Maybe (PureSlots ord es)
decidePureSlots [] [] = Just PSEnd
decidePureSlots [] (_ : _) = Nothing
decidePureSlots (TagTy : ord) es = case decidePureSlots ord es of
    Just rest -> Just (PSErased EraseTy rest)
    Nothing -> Nothing
decidePureSlots (TagTyK : ord) es = case decidePureSlots ord es of
    Just rest -> Just (PSErased EraseTyK rest)
    Nothing -> Nothing
decidePureSlots (TagTyArr : ord) es = case decidePureSlots ord es of
    Just rest -> Just (PSErased EraseTyArr rest)
    Nothing -> Nothing
decidePureSlots (TagCo : ord) es = case decidePureSlots ord es of
    Just rest -> Just (PSErased EraseCo rest)
    Nothing -> Nothing
decidePureSlots (TagPrim : _) _ = Nothing
decidePureSlots (TagTm : _) [] = Nothing
decidePureSlots (TagTm : ord) (e : es) = case decidePureRTerm e of
    Just pe -> case decidePureSlots ord es of
        Just rest -> Just (PSTm pe rest)
        Nothing -> Nothing
    Nothing -> Nothing
decidePureSlots (TagRet : _) [] = Nothing
decidePureSlots (TagRet : ord) (e : es) = case decidePureRTerm e of
    Just pe -> case decidePureSlots ord es of
        Just rest -> Just (PSRet pe rest)
        Nothing -> Nothing
    Nothing -> Nothing

--------------------------------------------------------------------------------
-- Part 7: Single-iota halt & total wrappers on typed Core and CheckedDefs (.ohs)
--------------------------------------------------------------------------------

-- | Local alias for closed Dependent Core multi-step reduction.
type CoreSteps sig = StepsTo sig []

-- | End-to-end typed Core -> deterministic head reduction to single leaf @ι@ for @True@.
typedToIotaHaltTrueHead ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) (d :: Nat) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    CoreSteps sig e v ->
    eraseTerm v :~: RCon d (Succ Zero) [] [] ->
    conCount sig d :~: Succ (Succ Zero) ->
    IotaHeadStepsTo (compileIotaHalt sig e) IIota
typedToIotaHaltTrueHead sig ws e v d ht pe steps eqV eqCnt =
    iotaHaltTrueHead
        (compileIota sig e)
        (compileIotaClosedPure sig e)
        (typedToIotaCon sig ws e v d (Succ Zero) (Succ Zero) ht pe steps eqV eqCnt (LESucc (LESucc LEZero)))

-- | End-to-end single-@ι@ halt adequacy: @compileIotaHalt sig e ->* ι@ iff @e@ evaluates to Scott @True@ (@j = 1@).
typedToIotaHaltIff ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) (d :: Nat) (j :: Nat) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    CoreSteps sig e v ->
    eraseTerm v :~: RCon d j [] [] ->
    conCount sig d :~: Succ (Succ Zero) ->
    LTNat j (Succ (Succ Zero)) ->
    Iff (j :~: Succ Zero) (IotaStepsTo (compileIotaHalt sig e) IIota)
typedToIotaHaltIff sig ws e v d j ht pe steps eqV eqCnt lt =
    iotaHaltIff
        (compileIota sig e)
        j
        (compileIotaClosedPure sig e)
        (iotaHeadStepsToIota (typedToIotaCon sig ws e v d j (Succ Zero) ht pe steps eqV eqCnt lt))
        lt

-- | End-to-end divergence of 'compileIotaHalt' when @e@ evaluates to Scott @False@ (@j = 0@).
typedToIotaHaltFalseDiverges ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) (d :: Nat) (nf :: IotaTerm) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    CoreSteps sig e v ->
    eraseTerm v :~: RCon d Zero [] [] ->
    conCount sig d :~: Succ (Succ Zero) ->
    IotaStepsTo (compileIotaHalt sig e) nf ->
    IotaNF nf ->
    Void
typedToIotaHaltFalseDiverges sig ws e v d nf ht pe steps eqV eqCnt toNF nfProof =
    iotaHaltFalseDiverges
        (compileIota sig e)
        nf
        (compileIotaClosedPure sig e)
        (iotaHeadStepsToIota (typedToIotaCon sig ws e v d Zero (Succ Zero) ht pe steps eqV eqCnt (LESucc LEZero)))
        toNF
        nfProof

-- | End-to-end total two-normal-form adequacy: @compileIotaTotal sig e@ reduces to @ι@ iff @True@ and to @K@ iff @False@.
typedToIotaTotalIff ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) (d :: Nat) (j :: Nat) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    CoreSteps sig e v ->
    eraseTerm v :~: RCon d j [] [] ->
    conCount sig d :~: Succ (Succ Zero) ->
    LTNat j (Succ (Succ Zero)) ->
    Tuple2
        (Iff (j :~: Succ Zero) (IotaStepsTo (compileIotaTotal sig e) IIota))
        (Iff (j :~: Zero) (IotaStepsTo (compileIotaTotal sig e) IK))
typedToIotaTotalIff sig ws e v d j ht pe steps eqV eqCnt lt =
    iotaTotalIff
        (compileIota sig e)
        j
        (compileIotaClosedPure sig e)
        (iotaHeadStepsToIota (typedToIotaCon sig ws e v d j (Succ Zero) ht pe steps eqV eqCnt lt))
        lt

-- | Verified compilation output from an assumption-free 'CheckedDefs' environment to the full 20-combinator MicroHs basis.
type VerifiedMhs :: Sig -> Type
data VerifiedMhs sig where
    MkVerifiedMhs ::
        Is (closedE :: Expr) ->
        Is (closedA :: Ty) ->
        HasType sig [] closedE closedA ->
        InBasis BasisMhs (compileMhs sig closedE) ->
        VerifiedMhs sig

-- | Verified compilation output from 'CheckedDefs' to a closed pure Barker Iota tree.
type VerifiedIota :: Sig -> Type
data VerifiedIota sig where
    MkVerifiedIota ::
        Is (closedE :: Expr) ->
        Is (closedA :: Ty) ->
        HasType sig [] closedE closedA ->
        ClosedPureIota (compileIota sig closedE) ->
        VerifiedIota sig

-- | Verified compilation output from 'CheckedDefs' to a single-@ι@ halt-wrapped Barker Iota tree.
type VerifiedIotaHalt :: Sig -> Type
data VerifiedIotaHalt sig where
    MkVerifiedIotaHalt ::
        Is (closedE :: Expr) ->
        Is (closedA :: Ty) ->
        HasType sig [] closedE closedA ->
        ClosedPureIota (compileIotaHalt sig closedE) ->
        VerifiedIotaHalt sig

-- | Verified compilation output from 'CheckedDefs' to a total two-normal-form Barker Iota tree.
type VerifiedIotaTotal :: Sig -> Type
data VerifiedIotaTotal sig where
    MkVerifiedIotaTotal ::
        Is (closedE :: Expr) ->
        Is (closedA :: Ty) ->
        HasType sig [] closedE closedA ->
        ClosedPureIota (compileIotaTotal sig closedE) ->
        VerifiedIotaTotal sig

-- | Close and compile a binding in an assumption-free 'CheckedDefs' environment to the full 20-combinator MicroHs basis.
compileCheckedMhs ::
    foreach (sig :: Sig) (g :: List Entry) ->
    CheckedDefs Complete sig g ->
    foreach (body :: Expr) (r :: Ty) ->
    HasType sig g body r ->
    VerifiedMhs sig
compileCheckedMhs sig g defs body r ht = case closeCheckedDefs sig g defs body r ht of
    ClosedTerm (Is closedE) (Is closedA) closedHt ->
        MkVerifiedMhs (Is closedE) (Is closedA) closedHt (compileMhsBasis sig closedE)

-- | Close and compile a binding in an assumption-free 'CheckedDefs' environment to a closed pure Barker Iota tree.
compileCheckedIota ::
    foreach (sig :: Sig) (g :: List Entry) ->
    CheckedDefs Complete sig g ->
    foreach (body :: Expr) (r :: Ty) ->
    HasType sig g body r ->
    VerifiedIota sig
compileCheckedIota sig g defs body r ht = case closeCheckedDefs sig g defs body r ht of
    ClosedTerm (Is closedE) (Is closedA) closedHt ->
        MkVerifiedIota (Is closedE) (Is closedA) closedHt (compileIotaClosedPure sig closedE)

-- | Close and compile a binding in an assumption-free 'CheckedDefs' environment to a single-@ι@ halt-wrapped Barker Iota tree.
compileCheckedIotaHalt ::
    foreach (sig :: Sig) (g :: List Entry) ->
    CheckedDefs Complete sig g ->
    foreach (body :: Expr) (r :: Ty) ->
    HasType sig g body r ->
    VerifiedIotaHalt sig
compileCheckedIotaHalt sig g defs body r ht = case closeCheckedDefs sig g defs body r ht of
    ClosedTerm (Is closedE) (Is closedA) closedHt ->
        MkVerifiedIotaHalt (Is closedE) (Is closedA) closedHt (compileIotaHaltClosedPure sig closedE)

-- | Close and compile a binding in an assumption-free 'CheckedDefs' environment to a total two-normal-form Barker Iota tree.
compileCheckedIotaTotal ::
    foreach (sig :: Sig) (g :: List Entry) ->
    CheckedDefs Complete sig g ->
    foreach (body :: Expr) (r :: Ty) ->
    HasType sig g body r ->
    VerifiedIotaTotal sig
compileCheckedIotaTotal sig g defs body r ht = case closeCheckedDefs sig g defs body r ht of
    ClosedTerm (Is closedE) (Is closedA) closedHt ->
        MkVerifiedIotaTotal (Is closedE) (Is closedA) closedHt (compileIotaTotalClosedPure sig closedE)

-- | End-to-end MicroHs head-reduction adequacy directly on a 'VerifiedMhs' artifact.
verifiedMhsCon ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (closedE :: Expr) (v :: Expr) (d :: Nat) (i :: Nat) (n' :: Nat) ->
    HasType sig [] closedE a ->
    PureRTerm (eraseTerm closedE) ->
    CoreSteps sig closedE v ->
    eraseTerm v :~: RCon d i [] [] ->
    conCount sig d :~: Succ n' ->
    LTNat i (Succ n') ->
    CombHeadStepsTo (appProbesC (compileMhs sig closedE) (Succ n')) (CProbe i)
verifiedMhsCon = typedToMhsCon

-- | End-to-end two-way MicroHs Boolean readback directly on a 'VerifiedMhs' artifact.
verifiedMhsBoolIff ::
    forall a i.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (closedE :: Expr) (v :: Expr) (d :: Nat) (j :: Nat) ->
    HasType sig [] closedE a ->
    PureRTerm (eraseTerm closedE) ->
    CoreSteps sig closedE v ->
    eraseTerm v :~: RCon d j [] [] ->
    conCount sig d :~: Succ (Succ Zero) ->
    LTNat j (Succ (Succ Zero)) ->
    Iff (i :~: j) (CombHeadStepsTo (appProbesC (compileMhs sig closedE) (Succ (Succ Zero))) (CProbe i))
verifiedMhsBoolIff = mhsBoolIff

-- | End-to-end Barker Iota head-reduction adequacy directly on a 'VerifiedIota' artifact.
verifiedIotaCon ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (closedE :: Expr) (v :: Expr) (d :: Nat) (i :: Nat) (n' :: Nat) ->
    HasType sig [] closedE a ->
    PureRTerm (eraseTerm closedE) ->
    CoreSteps sig closedE v ->
    eraseTerm v :~: RCon d i [] [] ->
    conCount sig d :~: Succ n' ->
    LTNat i (Succ n') ->
    IotaHeadStepsTo (appProbesI (compileIota sig closedE) (Succ n')) (IProbe i)
verifiedIotaCon = typedToIotaCon

-- | End-to-end single-@ι@ halt adequacy directly on a 'VerifiedIotaHalt' artifact.
verifiedIotaHaltIff ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (closedE :: Expr) (v :: Expr) (d :: Nat) (j :: Nat) ->
    HasType sig [] closedE a ->
    PureRTerm (eraseTerm closedE) ->
    CoreSteps sig closedE v ->
    eraseTerm v :~: RCon d j [] [] ->
    conCount sig d :~: Succ (Succ Zero) ->
    LTNat j (Succ (Succ Zero)) ->
    Iff (j :~: Succ Zero) (IotaStepsTo (compileIotaHalt sig closedE) IIota)
verifiedIotaHaltIff = typedToIotaHaltIff

-- | End-to-end divergence of 'VerifiedIotaHalt' on Scott @False@.
verifiedIotaHaltFalseDiverges ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (closedE :: Expr) (v :: Expr) (d :: Nat) (nf :: IotaTerm) ->
    HasType sig [] closedE a ->
    PureRTerm (eraseTerm closedE) ->
    CoreSteps sig closedE v ->
    eraseTerm v :~: RCon d Zero [] [] ->
    conCount sig d :~: Succ (Succ Zero) ->
    IotaStepsTo (compileIotaHalt sig closedE) nf ->
    IotaNF nf ->
    Void
verifiedIotaHaltFalseDiverges = typedToIotaHaltFalseDiverges

-- | End-to-end total two-normal-form adequacy directly on a 'VerifiedIotaTotal' artifact.
verifiedIotaTotalIff ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (closedE :: Expr) (v :: Expr) (d :: Nat) (j :: Nat) ->
    HasType sig [] closedE a ->
    PureRTerm (eraseTerm closedE) ->
    CoreSteps sig closedE v ->
    eraseTerm v :~: RCon d j [] [] ->
    conCount sig d :~: Succ (Succ Zero) ->
    LTNat j (Succ (Succ Zero)) ->
    Tuple2
        (Iff (j :~: Succ Zero) (IotaStepsTo (compileIotaTotal sig closedE) IIota))
        (Iff (j :~: Zero) (IotaStepsTo (compileIotaTotal sig closedE) IK))
verifiedIotaTotalIff = typedToIotaTotalIff
