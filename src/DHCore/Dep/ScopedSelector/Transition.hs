{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Connect runtime demand decomposition, exhaustive source occurrence
recovery, arbitrary-depth frame release, well-founded silent descent, and
converse erasure simulation across all 17 evaluation contexts.
-}
module DHCore.Dep.ScopedSelector.Transition (
    SingleTransition (..),
    stepSingleFrame,
    CursorTransition (..),
    stepFocusCursor,
    QuietTrace (..),
    quietTraceUnchanged,
    NestedTransition (..),
    stepNestedOutermost,
    DrainedNested (..),
    drainOutermost,
    ActiveFocus (..),
    MachineState (..),
    MachineTransition (..),
    RStepOut (..),
    MachineProgress (..),
    releaseAnyHead,
    reflectMachineStep,
    reflectMachineSteps,
    reflectNestedStep,
    reflectNestedSteps,
    progressNested,
    progressMachine,
) where

import DHCore.Arith (LE, ltLeTrans)
import DHCore.Dep.Context (typeOfD)
import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.EraseThm (ReflectSteps (..), reflectStep)
import DHCore.Dep.EraseThm.Step (
    RStep,
    RStepsTo,
    RTerm,
    SimStepW (..),
    eraseStepW,
    eraseTerm (..),
    eraseValue,
    headCastWeight (..),
    rStepUnique,
 )
import DHCore.Dep.Eval (Progress (..), progress)
import DHCore.Dep.Par (ParNom)
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Preserve.Open (openVisible)
import DHCore.Dep.ScopedSelector.Closing (closeFrames (..))
import DHCore.Dep.ScopedSelector.Demand (First (..), ObservedPackage (..), PackageAt (..), first)
import DHCore.Dep.ScopedSelector.Descent (
    Quiet (..),
    State (..),
    accessible,
    release,
    runtime (..),
    unchanged,
 )
import DHCore.Dep.ScopedSelector.Focus (
    AdvancedFocus (..),
    AdvancedFocusSteps (..),
    Context,
    EnteredFocus (..),
    FocusCursor (..),
    ReleasedFocus (..),
    advance,
    advanceSteps,
    fill (..),
    finish,
    fromActive,
    initialRuntime,
    runtimeAt (..),
    runtimeStep,
 )
import DHCore.Dep.ScopedSelector.MultiFocus (
    ActiveFocus (..),
    MachineProgress (..),
    MachineState (..),
    MachineTransition (..),
    RStepOut (..),
    progressMachine,
    progressNested,
    reflectMachineStep,
    reflectMachineSteps,
    releaseAnyHead,
 )
import DHCore.Dep.ScopedSelector.Nesting (Frames (..), Nested (..))
import DHCore.Dep.ScopedSelector.Observation (WitnessAt (..), observeHead)
import DHCore.Dep.ScopedSelector.Occurrence (Active, active)
import DHCore.Dep.ScopedSelector.Origin (FieldFrame (..), Origin (..), origin)
import DHCore.Dep.ScopedSelector.Release (
    ReleasedFrame (..),
    WitnessKind (..),
    releaseClosed,
    witnessKind,
 )
import DHCore.Dep.ScopedSelector.Scope (ClosedR, Scope (..))
import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Step (StepsTo, stepTarget)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (leRefl, ltSuccToLe, notLtZero)
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Relation.WellFounded.Dependent (Acc (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Lexical transition and silent drainage]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A single closed runtime step @RStep (closeFrames ps (eraseTerm e)) out@ is
first decomposed by 'Demand.first' into either an open 'BodyStep' or a
'FirstDemand' pointing at one suspended package.

For a single lexical frame, 'stepSingleFrame' lifts every demanded cursor step
through 'Occurrence.active' and 'Focus.fromActive' into a 'FocusCursor' across
all 17 evaluation contexts, and reflects value observations by releasing the
frame silently via 'Descent.release' and running 'EraseThm.reflectStep'.

Once inside a 'FocusCursor', 'stepFocusCursor' handles every subsequent runtime
step by bounded induction on 'headCastWeight': silent casts advance the cursor,
real steps match @out@ via 'rStepUnique', and terminal values release the whole
context via 'Focus.finish' before reflecting @out@.

For arbitrary nested frame stacks, 'stepNestedOutermost' pops any demanded
outermost value package from beneath arbitrarily many inner frames using
'Release.releaseClosed' and 'Descent.releaseFrame'. 'drainOutermost' iterates
that silent pop along the well-founded accessibility proof 'Descent.accessible'.

For full multi-frame closure without stuck residuals, 'MultiFocus' combines
general open 'BodyStep' reflection ('OpenReflect.reflectOpenStep'), universal
non-outermost 'Head' release ('releaseAnyHead'), and arbitrary-depth cursor
chains ('ActiveFocus') into total multi-frame progress ('progressNested',
'progressMachine') and converse erasure simulation ('reflectNestedStep',
'reflectNestedSteps', 'reflectMachineStep', 'reflectMachineSteps').
-}

-- | Multi-step type preservation for closed expressions.
preserveSteps ::
    foreach (sig :: Sig) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    HasType sig [] e a ->
    StepsTo sig [] e e' ->
    HasType sig [] e' a
preserveSteps _ _ _ _ d StarRefl = d
preserveSteps sig e e' ws d (StarStep st rest) = case stepTarget sig [] e st of
    Is mid -> preserveSteps sig mid e' ws (preserve sig ws e d st) rest

-- | Typed transition for one closed runtime step of a single-frame lexical scope.
data SingleTransition sig p e r out where
    -- | The open body takes the runtime step directly.
    SingleBody ::
        RStep (eraseTerm e) next ->
        out :~: closeFrames [p] next ->
        SingleTransition sig p e r out
    -- | A demanded package occurrence enters 'FocusCursor' and matches @out@.
    SingleFocused ::
        Is f ->
        Is k ->
        Is a ->
        Is q ->
        Is cur ->
        Active sig [ETerm a, EType k] e (shiftTy Zero (shiftTy Zero r)) Zero ->
        FocusCursor sig f k a r p cur q ->
        StepsTo sig [] p cur ->
        fill q (EVar Zero) :~: e ->
        runtimeAt p q (eraseTerm cur) :~: out ->
        SingleTransition sig p e r out
    -- | The package is already a runtime value: release silently and reflect @out@.
    SingleReleased ::
        Is f ->
        Is k ->
        Is a ->
        Is eOpen ->
        Is eNext ->
        Active sig [ETerm a, EType k] e (shiftTy Zero (shiftTy Zero r)) Zero ->
        Quiet sig [] r (At [] eOpen) (At [p] e) ->
        HasType sig [] eOpen r ->
        StepsTo sig [] eOpen eNext ->
        HasType sig [] eNext r ->
        eraseTerm eNext :~: out ->
        SingleTransition sig p e r out

-- | Advance one closed runtime step of a single lexical frame.
stepSingleFrame ::
    foreach (sig :: Sig) (p :: Expr) (e :: Expr) (r :: Ty) ->
    WfSig sig ->
    Scope sig [] p e r ->
    RStep (ClosedR p e) out ->
    SingleTransition sig p e r out
stepSingleFrame sig p e r ws (Scope (Is k) (Is a) dp de) rs =
    case first [p] (eraseTerm e) rs of
        BodyStep local eq -> SingleBody local eq
        FirstDemand path obs -> case obs of
            Cursor at rp -> case at of
                Enclosing at' -> case at' of {}
                Innermost -> case typeOfD sig [] p dp of
                    Is (TExists f _ _) ->
                        let act = active sig e de path
                         in case fromActive sig e dp de act :: EnteredFocus sig f k a r p e of
                                EnteredFocus (Is q) cursor@(FocusCursor _ _ _ _ rq) Refl ->
                                    case reflectStep sig ws p dp rp of
                                        ReflectSteps cur steps eqCur ->
                                            case advanceSteps sig p p cur q ws cursor steps of
                                                AdvancedFocusSteps nextCursor _ ->
                                                    case initialRuntime p q of
                                                        Refl ->
                                                            let rstep1 = runtimeStep p q rq rp
                                                             in case eqCur of
                                                                    Refl -> case rStepUnique rstep1 rs of
                                                                        Refl ->
                                                                            SingleFocused
                                                                                (Is f)
                                                                                (Is k)
                                                                                (Is a)
                                                                                (Is q)
                                                                                (Is cur)
                                                                                act
                                                                                nextCursor
                                                                                steps
                                                                                Refl
                                                                                Refl
            Head at rv -> case at of
                Enclosing at' -> case at' of {}
                Innermost -> case typeOfD sig [] p dp of
                    Is (TExists f _ _) ->
                        let act = active sig e de path
                         in case observeHead sig ws f k a p dp rv of
                                WitnessAt terminal steps dt witness _ ->
                                    case witnessKind sig f k a terminal ws dt witness of
                                        WitnessKind (Is w) kw ->
                                            let schema = TExists f k a
                                                obsField = EObservedField schema p terminal
                                                eOpen = openPackBody w obsField e
                                                qStep = release sig [] f k a p terminal w e r Base witness steps dp dt kw de
                                                dOpen = openVisible sig [] k a w obsField e r kw (TyObservedField witness dp dt steps) de
                                             in case unchanged (At [] eOpen) (At [p] e) qStep of
                                                    Refl -> case reflectStep sig ws eOpen dOpen rs of
                                                        ReflectSteps eNext stepsNext eqNext ->
                                                            SingleReleased
                                                                (Is f)
                                                                (Is k)
                                                                (Is a)
                                                                (Is eOpen)
                                                                (Is eNext)
                                                                act
                                                                qStep
                                                                dOpen
                                                                stepsNext
                                                                (preserveSteps sig eOpen eNext ws dOpen stepsNext)
                                                                eqNext

-- | Typed transition for one closed runtime step of an active 'FocusCursor'.
data CursorTransition sig f k a r p cur q out where
    -- | The active package advances while inactive sibling copies stay at @p@.
    CursorAdvanced ::
        Is cur' ->
        FocusCursor sig f k a r p cur' q ->
        StepsTo sig [] cur cur' ->
        runtimeAt p q (eraseTerm cur') :~: out ->
        CursorTransition sig f k a r p cur q out
    -- | The active package reaches a checked witness, releases via 'Focus.finish', and reflects @out@.
    CursorReleased ::
        Is terminal ->
        Is eOpen ->
        Is eNext ->
        Is w ->
        StepsTo sig [] cur terminal ->
        HasType sig [] eOpen r ->
        HasType sig [] eNext r ->
        StepsTo sig [] eOpen eNext ->
        runtimeAt p q (eraseTerm cur) :~: eraseTerm eOpen ->
        eraseTerm eNext :~: out ->
        Star (ParNom sig) (eraseE (openPackBody w (EObservedField (TExists f k a) p terminal) (fill q (EVar Zero)))) (eraseE eOpen) ->
        CursorTransition sig f k a r p cur q out

-- | Weight-bounded transition for an active 'FocusCursor'.
stepFocusBound ::
    foreach (sig :: Sig) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (r :: Ty) (p :: Expr) (cur :: Expr) (q :: Context) ->
    WfSig sig ->
    foreach (n :: Nat) ->
    LE (headCastWeight cur) n ->
    FocusCursor sig f k a r p cur q ->
    RStep (runtimeAt p q (eraseTerm cur)) out ->
    CursorTransition sig f k a r p cur q out
stepFocusBound sig f k a r p cur q ws n bound cursor@(FocusCursor _ dcur _ _ rq) rs =
    case progress sig ws cur dcur of
        Done v -> case observeHead sig ws f k a cur dcur (eraseValue v) of
            WitnessAt terminal stepsT _ witness eqTerm ->
                case advanceSteps sig p cur terminal q ws cursor stepsT of
                    AdvancedFocusSteps termCursor _ ->
                        case finish sig f k a r p terminal q ws termCursor witness of
                            ReleasedFocus (Is eOpen) (Is w) dOpen eqOpen par ->
                                case eqTerm of
                                    Refl -> case eqOpen of
                                        Refl -> case reflectStep sig ws eOpen dOpen rs of
                                            ReflectSteps eNext stepsNext eqNext ->
                                                CursorReleased
                                                    (Is terminal)
                                                    (Is eOpen)
                                                    (Is eNext)
                                                    (Is w)
                                                    stepsT
                                                    dOpen
                                                    (preserveSteps sig eOpen eNext ws dOpen stepsNext)
                                                    stepsNext
                                                    Refl
                                                    eqNext
                                                    par
        Next cur1 st -> case eraseStepW sig cur dcur st of
            SimOneW r1 -> case advance sig p cur cur1 q ws cursor st of
                AdvancedFocus nextCursor _ ->
                    case rStepUnique (runtimeStep p q rq r1) rs of
                        Refl -> CursorAdvanced (Is cur1) nextCursor (StarStep st StarRefl) Refl
            SimZeroW eq lt -> case n of
                Zero -> case notLtZero (ltLeTrans lt bound) of {}
                Succ n' -> case advance sig p cur cur1 q ws cursor st of
                    AdvancedFocus nextCursor _ ->
                        case eq of
                            Refl -> case stepFocusBound sig f k a r p cur1 q ws n' (ltSuccToLe (ltLeTrans lt bound)) nextCursor rs of
                                CursorAdvanced cur2 finalCursor steps2 eq2 ->
                                    CursorAdvanced cur2 finalCursor (StarStep st steps2) eq2
                                CursorReleased term eOpen eNext w stepsT dOpen dNext stepsNext eqOpen eqNext par ->
                                    CursorReleased term eOpen eNext w (StarStep st stepsT) dOpen dNext stepsNext eqOpen eqNext par

-- | Advance one closed runtime step of any active 'FocusCursor' across all 17 contexts.
stepFocusCursor ::
    foreach (sig :: Sig) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (r :: Ty) (p :: Expr) (cur :: Expr) (q :: Context) ->
    WfSig sig ->
    FocusCursor sig f k a r p cur q ->
    RStep (runtimeAt p q (eraseTerm cur)) out ->
    CursorTransition sig f k a r p cur q out
stepFocusCursor sig f k a r p cur q ws =
    stepFocusBound sig f k a r p cur q ws (headCastWeight cur) (leRefl (headCastWeight cur))

-- | Finite sequence of well-founded silent lexical transitions from @start@ to @end@.
data QuietTrace sig g r (start :: State) (end :: State) where
    QTRefl :: QuietTrace sig g r s s
    QTStep ::
        Is mid ->
        Quiet sig g r mid start ->
        QuietTrace sig g r mid end ->
        QuietTrace sig g r start end

-- | Every silent lexical trace leaves the closed runtime term unchanged.
quietTraceUnchanged :: foreach (s :: State) (t :: State) -> QuietTrace sig g r s t -> runtime s :~: runtime t
quietTraceUnchanged _ _ QTRefl = Refl
quietTraceUnchanged s t (QTStep (Is mid) step rest) =
    case unchanged mid s step of
        Refl -> quietTraceUnchanged mid t rest

-- | One-step classification of a closed runtime step under an arbitrary frame stack.
data NestedTransition sig r ps e out where
    -- | The open body takes the step directly.
    NestedBody ::
        RStep (eraseTerm e) next ->
        out :~: closeFrames ps next ->
        NestedTransition sig r ps e out
    -- | An outermost package at arbitrary depth is a runtime value and pops silently via 'Release.releaseClosed'.
    NestedReleased ::
        Is i ->
        Is ps' ->
        Is e' ->
        Active sig local e t i ->
        Origin sig [] r ps i val ->
        Nested sig [] r ps' e' ->
        Quiet sig [] r (At ps' e') (At ps e) ->
        closeFrames ps (eraseTerm e) :~: closeFrames ps' (eraseTerm e') ->
        NestedTransition sig r ps e out
    -- | A package cursor or non-outermost package is demanded.
    NestedDemanded ::
        Is i ->
        Active sig local e t i ->
        Origin sig [] r ps i val ->
        ObservedPackage ps i ->
        NestedTransition sig r ps e out

-- | Classify one runtime step of a nested lexical configuration and pop any demanded outermost value package.
stepNestedOutermost ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (e :: Expr) ->
    WfSig sig ->
    Nested sig [] r ps e ->
    RStep (closeFrames ps (eraseTerm e)) out ->
    NestedTransition sig r ps e out
stepNestedOutermost sig r ps e ws nested@(Nested frames de) rs =
    case first ps (eraseTerm e) rs of
        BodyStep local eq -> NestedBody local eq
        FirstDemand path obs -> case obs of
            Cursor at rp -> case origin ps frames at of
                orig@(Origin _ _ sel _ _) ->
                    NestedDemanded (fieldIndex sel) (active sig e de path) orig (Cursor at rp)
            Head at rv -> case origin ps frames at of
                orig@(Origin (Is parents) (Is p) sel _ _) -> case parents of
                    [] ->
                        case releaseClosed sig r ps e p ws frames sel de rv of
                            ReleasedFrame (Is ps') (Is e') rem' next eq ->
                                NestedReleased
                                    (fieldIndex sel)
                                    (Is ps')
                                    (Is e')
                                    (active sig e de path)
                                    orig
                                    next
                                    (PopAt (Is ps') (Is e') rem' nested next eq)
                                    eq
                    _ : _ ->
                        NestedDemanded (fieldIndex sel) (active sig e de path) orig (Head at rv)
  where
    fieldIndex :: FieldFrame ps' i p' parents' -> Is i
    fieldIndex ThisField = Is Zero
    fieldIndex (OuterField rest) = case fieldIndex rest of
        Is idx -> Is (Succ (Succ idx))

-- | Result of draining all demanded outermost value packages along 'Descent.accessible'.
data DrainedNested sig r ps e out where
    -- | All frames released and the closed body reflects @out@.
    DrainedClosed ::
        Is eOpen ->
        Is eNext ->
        QuietTrace sig [] r (At ps e) (At [] eOpen) ->
        HasType sig [] eOpen r ->
        StepsTo sig [] eOpen eNext ->
        HasType sig [] eNext r ->
        eraseTerm eNext :~: out ->
        DrainedNested sig r ps e out
    -- | After silent releases, a single frame remains and its package enters 'FocusCursor'.
    DrainedFocused ::
        Is p ->
        Is e1 ->
        Is f ->
        Is k ->
        Is a ->
        Is q ->
        Is cur ->
        QuietTrace sig [] r (At ps e) (At [p] e1) ->
        Active sig [ETerm a, EType k] e1 (shiftTy Zero (shiftTy Zero r)) Zero ->
        FocusCursor sig f k a r p cur q ->
        StepsTo sig [] p cur ->
        fill q (EVar Zero) :~: e1 ->
        runtimeAt p q (eraseTerm cur) :~: out ->
        DrainedNested sig r ps e out
    -- | After silent releases, the open body takes a local step under remaining frames.
    DrainedBody ::
        Is ps1 ->
        Is e1 ->
        QuietTrace sig [] r (At ps e) (At ps1 e1) ->
        Nested sig [] r ps1 e1 ->
        RStep (eraseTerm e1) next ->
        out :~: closeFrames ps1 next ->
        DrainedNested sig r ps e out
    -- | After silent releases, a multi-frame cursor or non-outermost package is demanded.
    DrainedDemanded ::
        Is ps1 ->
        Is e1 ->
        Is i ->
        QuietTrace sig [] r (At ps e) (At ps1 e1) ->
        Nested sig [] r ps1 e1 ->
        Active sig local e1 t i ->
        Origin sig [] r ps1 i val ->
        ObservedPackage ps1 i ->
        DrainedNested sig r ps e out

-- | Prepend one silent step to a 'DrainedNested' outcome.
prependQuiet ::
    Is (At ps' e') ->
    Quiet sig [] r (At ps' e') (At ps e) ->
    DrainedNested sig r ps' e' out ->
    DrainedNested sig r ps e out
prependQuiet mid qStep (DrainedClosed eOpen eNext tr dOpen steps dNext eq) =
    DrainedClosed eOpen eNext (QTStep mid qStep tr) dOpen steps dNext eq
prependQuiet mid qStep (DrainedFocused p e1 f k a q cur tr act cursor steps eqFill eqOut) =
    DrainedFocused p e1 f k a q cur (QTStep mid qStep tr) act cursor steps eqFill eqOut
prependQuiet mid qStep (DrainedBody ps1 e1 tr nested local eq) =
    DrainedBody ps1 e1 (QTStep mid qStep tr) nested local eq
prependQuiet mid qStep (DrainedDemanded ps1 e1 i tr nested act orig obs) =
    DrainedDemanded ps1 e1 i (QTStep mid qStep tr) nested act orig obs

-- | Accessibility-guided loop draining outermost value packages.
drainAcc ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (e :: Expr) ->
    WfSig sig ->
    Acc (Quiet sig [] r) (At ps e) ->
    Nested sig [] r ps e ->
    RStep (closeFrames ps (eraseTerm e)) out ->
    DrainedNested sig r ps e out
drainAcc sig r [] e ws _ (Nested Base de) rs =
    case reflectStep sig ws e de rs of
        ReflectSteps eNext stepsNext eqNext ->
            DrainedClosed
                (Is e)
                (Is eNext)
                QTRefl
                de
                stepsNext
                (preserveSteps sig e eNext ws de stepsNext)
                eqNext
drainAcc sig r (p : ps0) e ws (Acc stepAcc) nested@(Nested frames de) rs =
    case stepNestedOutermost sig r (p : ps0) e ws nested rs of
        NestedBody local eq -> DrainedBody (Is (p : ps0)) (Is e) QTRefl nested local eq
        NestedReleased _ (Is ps') (Is e') _ _ next qStep eq ->
            case eq of
                Refl -> prependQuiet (Is (At ps' e')) qStep (drainAcc sig r ps' e' ws (stepAcc qStep) next rs)
        NestedDemanded i act orig obs -> case ps0 of
            [] -> case frames of
                Push dp Base -> case typeOfD sig [] p dp of
                    Is (TExists _ k a) -> case stepSingleFrame sig p e r ws (Scope (Is k) (Is a) dp de) rs of
                        SingleBody local eq -> DrainedBody (Is [p]) (Is e) QTRefl nested local eq
                        SingleFocused f k1 a1 q cur act1 cursor steps eqFill eqOut ->
                            DrainedFocused (Is p) (Is e) f k1 a1 q cur QTRefl act1 cursor steps eqFill eqOut
                        SingleReleased _ _ _ (Is eOpen) eNext _ qStep dOpen stepsNext dNext eqNext ->
                            DrainedClosed (Is eOpen) eNext (QTStep (Is (At [] eOpen)) qStep QTRefl) dOpen stepsNext dNext eqNext
            _ : _ -> DrainedDemanded (Is (p : ps0)) (Is e) i QTRefl nested act orig obs

-- | Drain all demanded outermost value packages using 'Descent.accessible'. See Note [Lexical transition and silent drainage].
drainOutermost ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (e :: Expr) ->
    WfSig sig ->
    Nested sig [] r ps e ->
    RStep (closeFrames ps (eraseTerm e)) out ->
    DrainedNested sig r ps e out
drainOutermost sig r ps e ws = drainAcc sig r ps e ws (accessible ps e)

-- | Reflect one closed runtime step of any nested lexical configuration into the multi-frame machine.
reflectNestedStep ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (e :: Expr) ->
    WfSig sig ->
    Nested sig [] r ps e ->
    RStep (closeFrames ps (eraseTerm e)) out ->
    MachineTransition sig r (closeFrames ps (eraseTerm e)) out
reflectNestedStep sig r ps e ws nested =
    reflectMachineStep sig r (closeFrames ps (eraseTerm e)) ws (Plain (Is ps) (Is e) nested)

-- | Reflect any finite multi-step runtime trace of a nested lexical configuration.
reflectNestedSteps ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (e :: Expr) (out :: RTerm) ->
    WfSig sig ->
    Nested sig [] r ps e ->
    RStepsTo (closeFrames ps (eraseTerm e)) out ->
    MachineTransition sig r (closeFrames ps (eraseTerm e)) out
reflectNestedSteps sig r ps e out ws nested =
    reflectMachineSteps sig r (closeFrames ps (eraseTerm e)) out ws (Plain (Is ps) (Is e) nested)
