{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Graded linearity for scoped existential selectors: closing suspended
package frames ("DHCore.Dep.ScopedSelector.Closing.closeFrames"), plugging
observers under private binders ("DHCore.Dep.ScopedSelector.Scope.Plug" and
"DHCore.Dep.ScopedSelector.Runtime.plugErasure"), and refuting linear
aliasing in 'EObservedCase'.

See Note [Linearity of scoped existential selectors].
-}
module DHCore.Dep.Linear.ScopedSelector (
    -- * Closing suspended existential package frames
    FramesUsageOk (..),
    closeFramesUsageOk,

    -- * Graded observer plugging and runtime agreement
    PlugUsageResult (..),
    plugUsageOk,
    plugErasureUsageOk,

    -- * Refuting linear aliasing in EObservedCase
    NonZeroUsage (..),
    linearObservedAliasReject,
) where

import DHCore.Dep.EraseThm.Runtime (RTerm (..), substRTerm (..))
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Linear.CallByNeed
import DHCore.Dep.Linear.Mult
import DHCore.Dep.Linear.Preserve
import DHCore.Dep.Linear.Usage
import DHCore.Dep.ScopedSelector.Closing (closeFrames (..))
import DHCore.Dep.ScopedSelector.Runtime (plugErasure)
import DHCore.Dep.ScopedSelector.Scope (ClosedR, Plug)
import DHCore.Dep.Sig (Is (..), Lookup (..))
import DHCore.Dep.Syntax (Expr (..), termRepl (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

{- Note [Linearity of scoped existential selectors]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Existential packages in Dependent Core ("DHCore.Dep.ScopedSelector") unpack
into two lexical binders: an erased witness type at index 1 and a runtime
payload at index 0. Three graded linearity properties bridge these selectors
to the runtime calculus:

  1. 'closeFramesUsageOk': closing a stack of suspended existential packages
     via 'closeFrames' (substituting 'RAbsurd' for each erased witness and
     @eraseTerm p@ for each payload) preserves 'NeedUsageOk' monotonically.
     Each witness binder must have usage @<= UZero@ and each payload binder
     is bounded by the frame multiplicity @q@.
  2. 'plugUsageOk' and 'plugErasureUsageOk': moving a one-hole observer
     @frame@ beneath the private witness and payload via 'Plug' scales the
     producer's usages by the observer's hole usage @df0@, and agrees at
     erasure with 'plugErasure' (@ClosedR p (Plug e frame)@).
  3. 'linearObservedAliasReject': an 'EObservedCase' that aliases a linear
     package variable as both @orig@ and @p@ while consuming @orig@ charges
     @UMult MMany@ on that variable and therefore cannot be bound at @MOne@.
-}

-- ---------------------------------------------------------------------------
-- Closing arbitrary-depth suspended existential package frames
-- ---------------------------------------------------------------------------

{- | Telescopic graded typing for a stack of suspended existential package frames,
ordered from innermost binder pair to outermost pair (matching 'closeFrames').
-}
type FramesUsageOk :: LinSig -> LEnv -> LEnv -> List Expr -> UsageCtx -> UsageCtx -> Type
data FramesUsageOk lsig envInner envOuter ps deltaInner deltaOut where
    FramesNil ::
        SameLen env delta ->
        FramesUsageOk lsig env env [] delta delta
    FramesCons ::
        Is q ->
        UsageOk lsig envMid p (LExists b) dp ->
        SubUsage d0 (UMult q) ->
        SubUsage d1 UZero ->
        FramesUsageOk lsig envMid envOuter ps (addCtx dTail (scaleCtx q dp)) deltaOut ->
        FramesUsageOk lsig (LETerm b : LEIrrel : envMid) envOuter (p : ps) (d0 : d1 : dTail) deltaOut

{- | Closing a stack of suspended existential package frames preserves
'NeedUsageOk' monotonically under 'closeFrames'.
-}
closeFramesUsageOk ::
    foreach (lsig :: LinSig) (ps :: List Expr) ->
    FramesUsageOk lsig envInner envOuter ps deltaInner deltaOut ->
    NeedUsageOk (eraseLinSig lsig) (eraseLEnv envInner) body r deltaBody ->
    SubCtx deltaBody deltaInner ->
    NeedStepResult (eraseLinSig lsig) (eraseLEnv envOuter) (closeFrames ps body) r deltaOut
closeFramesUsageOk _ [] (FramesNil _) dBody sub =
    case sameLenR (needUsageOkLen dBody) of
        Is dB -> NeedStepResult dB dBody sub
closeFramesUsageOk lsig (p : ps) (FramesCons (Is q) dp sub0 _ rest) dBody (SCCons _ d0 subH0 (SCCons _ _ _ subTail)) =
    case (eraseUsageOk lsig p dp, sameLenR (usageOkLen dp)) of
        (EraseUsageResult _ dpD subP, Is dpCtx) ->
            case needUsageSubstIrrel (Succ Zero) RAbsurd (LThere LHere) dBody of
                NeedSubstResult _ d1 (SCCons d0' d0Body h0' subTail1) ->
                    case needUsageOkBF d1 of
                        BFCCons _ bf0' _ ->
                            case needUsageSubstTerm Zero (eraseTerm p) LHere dpD d1 of
                                NeedSubstResult _ d2 subSubst -> case scaleUCtxMultEq q dpCtx of
                                    Refl ->
                                        let subD0ToQ = subUsageTrans d0 (subUsageTrans d0Body h0' subH0) sub0
                                            subScale = subCtxScaleUBF d0' (UMult q) bf0' (needUsageOkBF dpD) subD0ToQ subP
                                            subStep = subCtxTrans subSubst (subCtxAdd (subCtxTrans subTail1 subTail) subScale)
                                         in closeFramesUsageOk lsig ps rest d2 subStep

-- ---------------------------------------------------------------------------
-- Graded observer plugging (Plug and plugErasure)
-- ---------------------------------------------------------------------------

-- | Result of plugging a one-hole observer beneath two private existential binders.
data PlugUsageResult lsig env b e frame r bound where
    PlugUsageResult ::
        foreach (delta :: UsageCtx) ->
        UsageOk lsig (LETerm b : LEIrrel : env) (Plug e frame) r delta ->
        SubCtx delta bound ->
        PlugUsageResult lsig env b e frame r bound

{- | Graded version of "DHCore.Dep.ScopedSelector.Scope.plug": plugging a one-hole
observer @frame@ (with hole usage @df0@) onto a scoped producer @e@ scales all
usages of @e@ (including the private payload @b@) by @df0@.
-}
plugUsageOk ::
    foreach (e :: Expr) (frame :: Expr) ->
    UsageOk lsig (LETerm b : LEIrrel : env) e a (de0 : de1 : dE) ->
    UsageOk lsig (LETerm a : env) frame r (df0 : dFrame) ->
    PlugUsageResult
        lsig
        env
        b
        e
        frame
        r
        (uScaleU df0 de0 : uScaleU df0 de1 : addCtx dFrame (scaleUCtx df0 dE))
plugUsageOk e frame de dframe =
    case (usageOkLen de, usageOkLen dframe) of
        (SameLenCons (LETerm b) de0 (SameLenCons LEIrrel de1 _), SameLenCons _ df0 _) ->
            let f1 = usageShift (Succ Zero) LEIrrel dframe
                f2 = usageShift (Succ Zero) (LETerm b) f1
             in case usageSubstTerm Zero (termRepl e) LHere de f2 of
                    UsageSubstResult dPlug dPlugDer subPlug ->
                        case (uAddZeroL (uScaleU df0 de0), uAddZeroL (uScaleU df0 de1)) of
                            (Refl, Refl) -> PlugUsageResult dPlug dPlugDer subPlug

{- | Erasure agreement for graded observer plugging via 'plugErasure':
closing the plugged observer @ClosedR p (Plug e frame)@ satisfies 'NeedUsageOk'
with the exact same graded bound as closing @p@ around @e@ first and passing
it to @eraseTerm frame@.
-}
plugErasureUsageOk ::
    foreach (lsig :: LinSig) (p :: Expr) (e :: Expr) (frame :: Expr) ->
    foreach (q :: Mult) ->
    UsageOk lsig env p (LExists b) dp ->
    UsageOk lsig (LETerm b : LEIrrel : env) e a (de0 : de1 : dE) ->
    SubUsage de0 (UMult q) ->
    SubUsage de1 UZero ->
    UsageOk lsig (LETerm a : env) frame r (df0 : dFrame) ->
    NeedStepResult
        (eraseLinSig lsig)
        (eraseLEnv env)
        (ClosedR p (Plug e frame))
        (eraseLTy r)
        (addCtx dFrame (scaleUCtx df0 (addCtx dE (scaleCtx q dp))))
plugErasureUsageOk lsig p e frame q dp de sub0 _ dframe =
    case (eraseUsageOk lsig p dp, sameLenR (usageOkLen dp), eraseUsageOk lsig e de, eraseUsageOk lsig frame dframe) of
        (EraseUsageResult _ dpD subP, Is dpCtx, EraseUsageResult _ deD subE, EraseUsageResult _ dframeD (SCCons df0' df0 subDf0 subFrame)) ->
            case (needUsageOkBF dframeD, subE) of
                (BFCCons _ bfDf0' _, SCCons _ de0 subE0 (SCCons _ _ _ subETail)) ->
                    case needUsageSubstIrrel (Succ Zero) RAbsurd (LThere LHere) deD of
                        NeedSubstResult _ de1D (SCCons de0' de0E h0E subTail1) ->
                            case needUsageOkBF de1D of
                                BFCCons _ bfDe0' _ ->
                                    case needUsageSubstTerm Zero (eraseTerm p) LHere dpD de1D of
                                        NeedSubstResult _ dClosedE subClosedE -> case scaleUCtxMultEq q dpCtx of
                                            Refl ->
                                                let subDe0ToQ = subUsageTrans de0 (subUsageTrans de0E h0E subE0) sub0
                                                    subScaleP = subCtxScaleUBF de0' (UMult q) bfDe0' (needUsageOkBF dpD) subDe0ToQ subP
                                                    subClosedBound = subCtxTrans subClosedE (subCtxAdd (subCtxTrans subTail1 subETail) subScaleP)
                                                 in case needUsageSubstTerm Zero (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm e))) LHere dClosedE dframeD of
                                                        NeedSubstResult dOut dOutDer subOut ->
                                                            let subTotal =
                                                                    subCtxTrans
                                                                        subOut
                                                                        (subCtxAdd subFrame (subCtxScaleUBF df0' df0 bfDf0' (needUsageOkBF dClosedE) subDf0 subClosedBound))
                                                             in case plugErasure p e frame of
                                                                    Refl -> NeedStepResult dOut dOutDer subTotal

-- ---------------------------------------------------------------------------
-- Refuting linear aliasing in EObservedCase
-- ---------------------------------------------------------------------------

-- | Witness that a 'Usage' is strictly non-zero (@UMult m@).
type NonZeroUsage :: Usage -> Type
data NonZeroUsage u where
    NZMult :: foreach (m :: Mult) -> NonZeroUsage (UMult m)

-- | Helper: adding a non-zero usage to any 'BotFree' usage yields a 'NonZeroUsage'.
addRightNonZero :: foreach (u :: Usage) (m :: Mult) -> BotFree u -> NonZeroUsage (uAdd u (UMult m))
addRightNonZero UZero m BFZero = NZMult m
addRightNonZero (UMult _) _ (BFMult _) = NZMult MMany

-- | Helper: @uScale p (UMult MOne) == UMult p@.
uScaleMultOne :: foreach (p :: Mult) -> uScale p (UMult MOne) :~: UMult p
uScaleMultOne MOne = Refl
uScaleMultOne MMany = Refl
uScaleMultOne (MVar _) = Refl
uScaleMultOne (MMul _ _) = Refl

{- | Refutation: an 'EObservedCase' that aliases the head linear variable @EVar Zero@
as both @orig@ and @p@ while using @orig@ at any non-zero grade @d0@ charges
@UMult MMany@ on that variable, contradicting @SubUsage dHead (UMult MOne)@.
-}
linearObservedAliasReject ::
    foreach (q :: Mult) (d0 :: Usage) ->
    NonZeroUsage d0 ->
    UsageOk lsig (LETerm (LExists (LCon d)) : env) (EVar Zero) (LExists (LCon d)) dorig ->
    UsageOk lsig (LETerm (LExists (LCon d)) : env) (EVar Zero) (LExists (LCon d)) dp ->
    AltsUsageOk lsig (LETerm (LCon d) : LEIrrel : LETerm (LExists (LCon d)) : env) q cs arms r (d0 : d1 : uA : da) ->
    SubUsage (uAdd (uScale q (UMult MOne)) (uAdd uA (uScaleU d0 (UMult MOne)))) (UMult MOne) ->
    Void
linearObservedAliasReject q (UMult m0) (NZMult _) _ _ da subOne =
    case altsUsageOkBF da of
        BFCCons _ _ (BFCCons _ _ (BFCCons uA bfUA _)) ->
            case (uScaleMultOne q, uScaleMultOne m0) of
                (Refl, Refl) -> case addRightNonZero uA m0 bfUA of
                    NZMult _ -> case subOne of
                        SUMult subManyOne -> notManyLeOne subManyOne
