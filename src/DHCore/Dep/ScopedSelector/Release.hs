{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Release an authenticated existential package at any depth in a nested
frame stack, preserving typing and closed runtime erasure.
-}
module DHCore.Dep.ScopedSelector.Release (
    CloseAt,
    composeAt,
    OpenExprAt,
    OpenTyAt,
    OpenAt (..),
    openUnder,
    openUnderPair,
    OpenedExpr (..),
    applyOpen,
    openTrace,
    FrameInfo (..),
    frameInfo,
    Removed (..),
    AuthenticatedAt (..),
    StackOpened (..),
    releaseStack,
    composeFieldFrame,
    FrameSplit (..),
    SplitAt (..),
    splitFrames,
    rejoinFrames,
    splitToFieldFrame,
    LiftedStackOpened (..),
    liftStackOpened,
    FocusStackOpened (..),
    releaseFocusStack,
    ReleasedFrame (..),
    WitnessKind (..),
    witnessKind,
    releaseAt,
    releaseClosed,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (Insert (InsZ), typeOfD)
import DHCore.Dep.EraseThm.RuntimeLemmas (shiftShiftRTerm, substShiftRTerms, substSubstRTerm)
import DHCore.Dep.EraseThm.Step (
    AtIrrel (..),
    RTerm (..),
    RValue,
    eraseShift,
    eraseSubst,
    eraseTerm (..),
    irrelSubst,
    shiftRTerm (..),
    substRTerm (..),
 )
import DHCore.Dep.Lemmas (shiftSubstTy, substShiftTy)
import DHCore.Dep.Preserve.Package (pushedPackageTyping)
import DHCore.Dep.Reflect (shiftCohEvidence, shiftCohRepl)
import DHCore.Dep.ScopedSelector.Closing (closeFrames (..))
import DHCore.Dep.ScopedSelector.Nesting (CloseRTerm, Frames (..), Nested (..))
import DHCore.Dep.ScopedSelector.Observation (WitnessAt (..), observeHead)
import DHCore.Dep.ScopedSelector.Origin (FieldFrame (..))
import DHCore.Dep.Step (PackedWitness (..), Step (..), StepsTo, stepTarget)
import DHCore.Dep.Subst (Hit (..), SubstAt (..), tySubst, under)
import DHCore.Dep.Syntax
import DHCore.Dep.Trace (traceSubst)
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (stepWk)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Releasing a package under inner frames]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In our extension of Pico (Eisenberg 2016, Ch. 5) and System DC
(Weirich et al. 2017, ICFP) with lazy erased existentials, a demanded field
can belong to an outer existential frame that sits beneath several inner
frames. Once that outer package reaches a checked witness in its parent scope,
substitute the witness and 'EObservedField' through every inner package and
through the innermost body.

Each inner frame shifts both substitutions by two indices (for its own type
and term binders). At runtime, 'composeAt' commutes the depth-@c@ substitution
past each inner frame closure (where erased witnesses occupy 'RAbsurd'), so
'closeFrames' stays identical while the frame stack becomes one frame shorter.
-}

-- | Close a runtime term at depth @c@ with term @p@ and erased witness 'RAbsurd'.
type CloseAt c p b = substRTerm c p (substRTerm (Succ c) RAbsurd b)

-- | Commute a depth-@c@ frame opening past an inner depth-0 frame closure.
composeAt ::
    foreach (c :: Nat) (p :: RTerm) (q :: RTerm) (b :: RTerm) ->
    CloseAt c p (CloseRTerm q b)
        :~: CloseRTerm (CloseAt c p q) (CloseAt (Succ (Succ c)) (shiftRTerm (Succ Zero) (shiftRTerm Zero p)) b)
composeAt c p q b =
    case substSubstRTerm Zero (Succ c) LEZero RAbsurd q (substRTerm (Succ Zero) RAbsurd b) of
        Refl -> case substSubstRTerm (Succ Zero) (Succ (Succ c)) (LESucc LEZero) RAbsurd RAbsurd b of
            Refl -> case substSubstRTerm
                Zero
                c
                LEZero
                p
                (substRTerm (Succ c) RAbsurd q)
                (substRTerm (Succ Zero) RAbsurd (substRTerm (Succ (Succ (Succ c))) RAbsurd b)) of
                Refl -> case substSubstRTerm
                    (Succ Zero)
                    (Succ c)
                    (LESucc LEZero)
                    (shiftRTerm Zero p)
                    RAbsurd
                    (substRTerm (Succ (Succ (Succ c))) RAbsurd b) of
                    Refl -> Refl

-- | Substitute witness replacement @rW@ at @Succ c@, then field replacement @rO@ at @c@.
type OpenExprAt c rW rO e = substE c rO (substE (Succ c) rW e)

-- | Type-level counterpart of 'OpenExprAt'.
type OpenTyAt c rW rO t = substTy c rO (substTy (Succ c) rW t)

-- | Simultaneous opening substitution at depth @c@ (witness at @Succ c@, field at @c@).
data OpenAt sig (c :: Nat) (src :: List Entry) (dst :: List Entry) (rW :: Repl) (rO :: Repl) (rObs :: RTerm) where
    OpenAt ::
        Is mid ->
        Is kW ->
        Is eW ->
        Is kO ->
        Is eO ->
        SubstAt sig (Succ c) src mid kW eW hW ->
        cohEvidence kW eW :~: rW ->
        AtIrrel src (Succ c) ->
        SubstAt sig c mid dst kO eO hO ->
        cohEvidence kO eO :~: rO ->
        eraseTerm eO :~: rObs ->
        OpenAt sig c src dst rW rO rObs

-- | Advance an irrelevance witness under one additional binder.
atIrrelStep :: AtIrrel g c -> AtIrrel (ent : g) (Succ c)
atIrrelStep (AtIrrelType l) = AtIrrelType (EThere l)
atIrrelStep (AtIrrelCoer l) = AtIrrelCoer (EThere l)
atIrrelStep (AtIrrelRep l) = AtIrrelRep (EThere l)

-- | Shift a depth-@c@ opening beneath one context entry.
openUnder ::
    foreach (b :: Entry) (sig :: Sig) (c :: Nat) (dst :: List Entry) ->
    OpenAt sig c src dst rW rO rObs ->
    OpenAt
        sig
        (Succ c)
        (b : src)
        (substEntry c rO (substEntry (Succ c) rW b) : dst)
        (shiftRepl Zero rW)
        (shiftRepl Zero rO)
        (shiftRTerm Zero rObs)
openUnder b sig c dst (OpenAt (Is mid) (Is kW) (Is eW) (Is kO) (Is eO) subW eqW ai subO eqO eqR) =
    case eqW of
        Refl -> case eqO of
            Refl -> case shiftCohEvidence Zero kW eW of
                Refl -> case shiftCohEvidence Zero kO eO of
                    Refl -> case eraseShift Zero eO of
                        Refl -> case eqR of
                            Refl ->
                                OpenAt
                                    (Is (substEntry (Succ c) (cohEvidence kW eW) b : mid))
                                    (Is (shiftRArg Zero kW))
                                    (Is (shiftE Zero eW))
                                    (Is (shiftRArg Zero kO))
                                    (Is (shiftE Zero eO))
                                    (under @b sig (Succ c) mid subW)
                                    Refl
                                    (atIrrelStep ai)
                                    (under @(substEntry (Succ c) (cohEvidence kW eW) b) sig c dst subO)
                                    Refl
                                    Refl

-- | Shift a depth-@c@ opening beneath the two entries of an inner existential frame.
openUnderPair ::
    foreach (k :: Kind) (a :: Ty) (sig :: Sig) (c :: Nat) (dst :: List Entry) (rW :: Repl) (rO :: Repl) ->
    OpenAt sig c src dst rW rO rObs ->
    OpenAt
        sig
        (Succ (Succ c))
        (ETerm a : EType k : src)
        ( ETerm (OpenTyAt (Succ c) (shiftRepl Zero rW) (shiftRepl Zero rO) a)
            : EType (substKind c rO (substKind (Succ c) rW k))
            : dst
        )
        (shiftRepl Zero (shiftRepl Zero rW))
        (shiftRepl Zero (shiftRepl Zero rO))
        (shiftRTerm Zero (shiftRTerm Zero rObs))
openUnderPair k a sig c dst rW rO op =
    openUnder (ETerm a) sig (Succ c) (EType (substKind c rO (substKind (Succ c) rW k)) : dst) (openUnder (EType k) sig c dst op)

-- | Result of applying an 'OpenAt' substitution to a typed expression.
data OpenedExpr sig dst (c :: Nat) (rW :: Repl) (rO :: Repl) (rObs :: RTerm) (e :: Expr) (t :: Ty) where
    OpenedExpr ::
        HasType sig dst (OpenExprAt c rW rO e) (OpenTyAt c rW rO t) ->
        eraseTerm (OpenExprAt c rW rO e) :~: CloseAt c rObs (eraseTerm e) ->
        OpenedExpr sig dst c rW rO rObs e t

-- | Apply a depth-@c@ opening to a typed expression and compute its runtime erasure.
applyOpen ::
    foreach (sig :: Sig) (c :: Nat) (src :: List Entry) (dst :: List Entry) (rW :: Repl) (rO :: Repl) (rObs :: RTerm) (e :: Expr) ->
    OpenAt sig c src dst rW rO rObs ->
    HasType sig src e t ->
    OpenedExpr sig dst c rW rO rObs e t
applyOpen sig c src dst rW rO rObs e (OpenAt (Is mid) (Is kW) (Is eW) (Is kO) (Is eO) subW eqW ai subO eqO eqR) de =
    case eqW of
        Refl -> case eqO of
            Refl ->
                let dMid = tySubst sig (Succ c) src mid kW eW e subW de
                    dDst = tySubst sig c mid dst kO eO (substE (Succ c) (cohEvidence kW eW) e) subO dMid
                 in case eraseSubst c (cohEvidence kO eO) (substE (Succ c) (cohEvidence kW eW) e) of
                        Refl -> case eraseSubst (Succ c) (cohEvidence kW eW) e of
                            Refl -> case irrelSubst (Succ c) (eraseTerm eW) e ai de of
                                Refl -> case eqR of
                                    Refl -> OpenedExpr dDst Refl

-- | Apply a depth-@c@ opening substitution to every step of a typed reduction trace.
openTrace ::
    foreach (sig :: Sig) (c :: Nat) (src :: List Entry) (dst :: List Entry) (rW :: Repl) (rO :: Repl) (rObs :: RTerm) (a :: Expr) (b :: Expr) ->
    OpenAt sig c src dst rW rO rObs ->
    StepsTo sig src a b ->
    StepsTo sig dst (OpenExprAt c rW rO a) (OpenExprAt c rW rO b)
openTrace sig c src dst _ _ _ a _ (OpenAt (Is mid) (Is kW) (Is eW) (Is kO) (Is eO) subW eqW _ subO eqO _) steps =
    case eqW of
        Refl -> case eqO of
            Refl ->
                traceSubst
                    sig
                    c
                    mid
                    dst
                    kO
                    eO
                    (substE (Succ c) (cohEvidence kW eW) a)
                    subO
                    (traceSubst sig (Succ c) src mid kW eW a subW steps)

-- | Opening commutes with the double lift carried by each inner frame result type.
openShiftTwo ::
    foreach (c :: Nat) (rW :: Repl) (rO :: Repl) (t :: Ty) ->
    OpenTyAt (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero rW)) (shiftRepl Zero (shiftRepl Zero rO)) (shiftTy Zero (shiftTy Zero t))
        :~: shiftTy Zero (shiftTy Zero (OpenTyAt c rW rO t))
openShiftTwo c rW rO t =
    case shiftSubstTy Zero (Succ (Succ c)) LEZero (shiftRepl Zero rW) (shiftTy Zero t) of
        Refl -> case shiftSubstTy Zero (Succ c) LEZero rW t of
            Refl -> case shiftSubstTy Zero (Succ c) LEZero (shiftRepl Zero rO) (shiftTy Zero (substTy (Succ c) rW t)) of
                Refl -> case shiftSubstTy Zero c LEZero rO (substTy (Succ c) rW t) of
                    Refl -> Refl

-- | Recover the local context and result type from a frame stack.
data FrameInfo local t where
    FrameInfo :: Is local -> Is t -> FrameInfo local t

frameInfo ::
    foreach (sig :: Sig) (g :: List Entry) (r :: Ty) (ps :: List Expr) ->
    Frames sig g r ps local t ->
    FrameInfo local t
frameInfo _ g r [] Base = FrameInfo (Is g) (Is r)
frameInfo sig g r (p : ps) (Push dp frames) = case frameInfo sig g r ps frames of
    FrameInfo (Is local) (Is t) -> case typeOfD sig local p dp of
        Is (TExists _ k a) -> FrameInfo (Is (ETerm a : EType k : local)) (Is (shiftTy Zero (shiftTy Zero t)))

-- | Witness that removing one frame strictly shortens the package list.
data Removed (ps :: List Expr) (ps' :: List Expr) where
    DropHere :: Removed (p : ps) ps
    DropThere :: Removed ps ps' -> Removed (q : ps) (q' : ps')

-- | The stack after releasing one package at any depth, with exact runtime erasure.
data ReleasedFrame sig g r ps e where
    ReleasedFrame ::
        Is ps' ->
        Is e' ->
        Removed ps ps' ->
        Nested sig g r ps' e' ->
        closeFrames ps (eraseTerm e) :~: closeFrames ps' (eraseTerm e') ->
        ReleasedFrame sig g r ps e

-- | Checked witness data at the selected package's parent scope.
data AuthenticatedAt sig local p schema where
    AuthenticatedAt ::
        Is terminal ->
        Is w ->
        PackedWitness sig local terminal (TExists f k a) w ->
        StepsTo sig local p terminal ->
        HasType sig local terminal (TExists f k a) ->
        HasKind sig local w k ->
        AuthenticatedAt sig local p (TExists f k a)

-- | Intermediate result of releasing frame @i@ inside a stack.
data StackOpened sig g r ps local t (i :: Nat) where
    StackOpened ::
        Is ps' ->
        Is local' ->
        Is rW ->
        Is rO ->
        Is rObs ->
        Removed ps ps' ->
        Frames sig g r ps' local' (OpenTyAt i rW rO t) ->
        OpenAt sig i local local' rW rO rObs ->
        (foreach (b :: RTerm) -> closeFrames ps b :~: closeFrames ps' (CloseAt i rObs b)) ->
        StackOpened sig g r ps local t i

-- | Compose two nested 'FieldFrame' selections into one selection from the top stack.
composeFieldFrame ::
    FieldFrame ps i p parents ->
    FieldFrame parents j q grand ->
    FieldFrame ps (addNat (Succ (Succ i)) j) q grand
composeFieldFrame ThisField sub = OuterField sub
composeFieldFrame (OuterField sel) sub = OuterField (composeFieldFrame sel sub)

-- | Typed prefix of 'Frames' above a selected package @p@ of type @schema@ in @parents@.
data FrameSplit (sig :: Sig) (g :: List Entry) (r :: Ty) (ps :: List Expr) (local :: List Entry) (t :: Ty) (i :: Nat) (p :: Expr) (schema :: Ty) (parents :: List Expr) (parentLocal :: List Entry) (t0 :: Ty) where
    SplitHere ::
        HasType sig parentLocal p (TExists f k a) ->
        FrameSplit sig g r (p : parents) (ETerm a : EType k : parentLocal) (shiftTy Zero (shiftTy Zero t0)) Zero p (TExists f k a) parents parentLocal t0
    SplitOuter ::
        HasType sig local0 q (TExists fq kq aq) ->
        FrameSplit sig g r ps0 local0 t0' i p schema parents parentLocal t0 ->
        FrameSplit sig g r (q : ps0) (ETerm aq : EType kq : local0) (shiftTy Zero (shiftTy Zero t0')) (Succ (Succ i)) p schema parents parentLocal t0

-- | Result of splitting 'Frames' along a 'FieldFrame'.
data SplitAt sig g r ps local t i p parents where
    SplitAt ::
        Is parentLocal ->
        Is t0 ->
        Is f ->
        Is k ->
        Is a ->
        HasType sig parentLocal p (TExists f k a) ->
        FrameSplit sig g r ps local t i p (TExists f k a) parents parentLocal t0 ->
        Frames sig g r parents parentLocal t0 ->
        SplitAt sig g r ps local t i p parents

-- | Split 'Frames' at the package selected by 'FieldFrame'.
splitFrames ::
    foreach (sig :: Sig) (g :: List Entry) (r :: Ty) (ps :: List Expr) ->
    Frames sig g r ps local t ->
    FieldFrame ps i p parents ->
    SplitAt sig g r ps local t i p parents
splitFrames sig g r (p0 : ps0) (Push dp rest) ThisField =
    case frameInfo sig g r ps0 rest of
        FrameInfo (Is parentLocal) (Is t0) -> case typeOfD sig parentLocal p0 dp of
            Is (TExists f k a) -> SplitAt (Is parentLocal) (Is t0) (Is f) (Is k) (Is a) dp (SplitHere dp) rest
splitFrames sig g r (_ : ps0) (Push dq rest) (OuterField sel) =
    case splitFrames sig g r ps0 rest sel of
        SplitAt parentLocal t0 f k a dp sp parentFrames -> SplitAt parentLocal t0 f k a dp (SplitOuter dq sp) parentFrames

-- | Recombine a 'FrameSplit' with its tail 'Frames'.
rejoinFrames ::
    FrameSplit sig g r ps local t i p schema parents parentLocal t0 ->
    Frames sig g r parents parentLocal t0 ->
    Frames sig g r ps local t
rejoinFrames (SplitHere dp) parentFrames = Push dp parentFrames
rejoinFrames (SplitOuter dq sp) parentFrames = Push dq (rejoinFrames sp parentFrames)

-- | Project a 'FrameSplit' back to an untyped 'FieldFrame'.
splitToFieldFrame ::
    FrameSplit sig g r ps local t i p schema parents parentLocal t0 ->
    FieldFrame ps i p parents
splitToFieldFrame (SplitHere _) = ThisField
splitToFieldFrame (SplitOuter _ sp) = OuterField (splitToFieldFrame sp)

-- | Result of lifting a release inside @parents@ upward through enclosing frames @ps@.
data LiftedStackOpened sig g r ps local t (i :: Nat) p schema parents parents' parentLocal' t0' (j :: Nat) rW0 rO0 where
    LiftedStackOpened ::
        Is ps' ->
        Is local' ->
        Is rW ->
        Is rO ->
        Is rObs ->
        Removed ps ps' ->
        Frames sig g r ps' local' (OpenTyAt (addNat (Succ (Succ i)) j) rW rO t) ->
        OpenAt sig (addNat (Succ (Succ i)) j) local local' rW rO rObs ->
        (foreach (b :: RTerm) -> closeFrames ps b :~: closeFrames ps' (CloseAt (addNat (Succ (Succ i)) j) rObs b)) ->
        FrameSplit sig g r ps' local' (OpenTyAt (addNat (Succ (Succ i)) j) rW rO t) i (OpenExprAt j rW0 rO0 p) (OpenTyAt j rW0 rO0 schema) parents' parentLocal' t0' ->
        LiftedStackOpened sig g r ps local t i p schema parents parents' parentLocal' t0' j rW0 rO0

-- | Lift a 'StackOpened' release of @parents@ upward through a 'FrameSplit'.
liftStackOpened ::
    foreach (sig :: Sig) (g :: List Entry) (r :: Ty) (ps :: List Expr) (i :: Nat) (p :: Expr) (parents :: List Expr) (parents' :: List Expr) (parentLocal :: List Entry) (parentLocal' :: List Entry) (j :: Nat) (rW0 :: Repl) (rO0 :: Repl) (rObs0 :: RTerm) ->
    FrameSplit sig g r ps local t i p schema parents parentLocal t0 ->
    Frames sig g r parents parentLocal t0 ->
    Removed parents parents' ->
    Frames sig g r parents' parentLocal' (OpenTyAt j rW0 rO0 t0) ->
    OpenAt sig j parentLocal parentLocal' rW0 rO0 rObs0 ->
    (foreach (b :: RTerm) -> closeFrames parents b :~: closeFrames parents' (CloseAt j rObs0 b)) ->
    LiftedStackOpened sig g r ps local t i p schema parents parents' parentLocal' (OpenTyAt j rW0 rO0 t0) j rW0 rO0
liftStackOpened sig g r (p0 : ps0) Zero _ _ parents' parentLocal parentLocal' j rW0 rO0 rObs0 (SplitHere dp) parentFrames remP framesP' opP eqCloseP =
    case frameInfo sig g r ps0 parentFrames of
        FrameInfo (Is _) (Is t0) -> case typeOfD sig parentLocal p0 dp of
            Is (TExists _ kp ap) -> case applyOpen sig j parentLocal parentLocal' rW0 rO0 rObs0 p0 opP dp of
                OpenedExpr dp' eqP ->
                    let op' = openUnderPair kp ap sig j parentLocal' rW0 rO0 opP
                        p0' = substE j rO0 (substE (Succ j) rW0 p0)
                        closeNext ::
                            foreach (b :: RTerm) ->
                            closeFrames (p0 : ps0) b
                                :~: closeFrames (OpenExprAt j rW0 rO0 p0 : parents') (CloseAt (Succ (Succ j)) (shiftRTerm Zero (shiftRTerm Zero rObs0)) b)
                        closeNext b =
                            case eqCloseP (substRTerm Zero (eraseTerm p0) (substRTerm (Succ Zero) RAbsurd b)) of
                                Refl -> case composeAt j rObs0 (eraseTerm p0) b of
                                    Refl -> case shiftShiftRTerm @Zero @Zero LEZero rObs0 of
                                        Refl -> case eqP of
                                            Refl -> Refl
                     in case openShiftTwo j rW0 rO0 t0 of
                            Refl ->
                                LiftedStackOpened
                                    (Is (p0' : parents'))
                                    ( Is
                                        ( ETerm (substTy (Succ j) (shiftRepl Zero rO0) (substTy (Succ (Succ j)) (shiftRepl Zero rW0) ap))
                                            : EType (substKind j rO0 (substKind (Succ j) rW0 kp))
                                            : parentLocal'
                                        )
                                    )
                                    (Is (shiftRepl Zero (shiftRepl Zero rW0)))
                                    (Is (shiftRepl Zero (shiftRepl Zero rO0)))
                                    (Is (shiftRTerm Zero (shiftRTerm Zero rObs0)))
                                    (DropThere remP)
                                    (Push dp' framesP')
                                    op'
                                    closeNext
                                    (SplitHere dp')
liftStackOpened sig g r (q : ps0) (Succ (Succ i0)) p parents parents' parentLocal parentLocal' j rW0 rO0 rObs0 (SplitOuter dq sp) parentFrames remP framesP' opP eqCloseP =
    case frameInfo sig g r ps0 (rejoinFrames sp parentFrames) of
        FrameInfo (Is local0) (Is t0') -> case typeOfD sig local0 q dq of
            Is (TExists _ kq aq) ->
                case liftStackOpened sig g r ps0 i0 p parents parents' parentLocal parentLocal' j rW0 rO0 rObs0 sp parentFrames remP framesP' opP eqCloseP of
                    LiftedStackOpened (Is ps0') (Is local0') (Is rW1) (Is rO1) (Is rObs1) rem1 frames1 op1 eqClose1 sp' ->
                        let c1 = addNat (Succ (Succ i0)) j
                         in case applyOpen sig c1 local0 local0' rW1 rO1 rObs1 q op1 dq of
                                OpenedExpr dq' eqQ ->
                                    let op' = openUnderPair kq aq sig c1 local0' rW1 rO1 op1
                                        q' = substE c1 rO1 (substE (Succ c1) rW1 q)
                                        closeNext ::
                                            foreach (b :: RTerm) ->
                                            closeFrames (q : ps0) b
                                                :~: closeFrames (OpenExprAt (addNat (Succ (Succ i0)) j) rW1 rO1 q : ps0') (CloseAt (Succ (Succ (addNat (Succ (Succ i0)) j))) (shiftRTerm Zero (shiftRTerm Zero rObs1)) b)
                                        closeNext b =
                                            case eqClose1 (substRTerm Zero (eraseTerm q) (substRTerm (Succ Zero) RAbsurd b)) of
                                                Refl -> case composeAt c1 rObs1 (eraseTerm q) b of
                                                    Refl -> case shiftShiftRTerm @Zero @Zero LEZero rObs1 of
                                                        Refl -> case eqQ of
                                                            Refl -> Refl
                                     in case openShiftTwo c1 rW1 rO1 t0' of
                                            Refl ->
                                                LiftedStackOpened
                                                    (Is (q' : ps0'))
                                                    ( Is
                                                        ( ETerm (substTy (Succ c1) (shiftRepl Zero rO1) (substTy (Succ (Succ c1)) (shiftRepl Zero rW1) aq))
                                                            : EType (substKind c1 rO1 (substKind (Succ c1) rW1 kq))
                                                            : local0'
                                                        )
                                                    )
                                                    (Is (shiftRepl Zero (shiftRepl Zero rW1)))
                                                    (Is (shiftRepl Zero (shiftRepl Zero rO1)))
                                                    (Is (shiftRTerm Zero (shiftRTerm Zero rObs1)))
                                                    (DropThere rem1)
                                                    (Push dq' frames1)
                                                    op'
                                                    closeNext
                                                    (SplitOuter dq' sp')

-- | Result of releasing the focused package at 'FrameSplit', with its shifted observed-field trace.
data FocusStackOpened sig g r ps local t (i :: Nat) parents terminal where
    FocusStackOpened ::
        Is ps' ->
        Is local' ->
        Is rW ->
        Is rO ->
        Is rObs ->
        Is eO ->
        Is eAct ->
        Removed ps ps' ->
        Frames sig g r ps' local' (OpenTyAt i rW rO t) ->
        OpenAt sig i local local' rW rO rObs ->
        (foreach (b :: RTerm) -> closeFrames ps b :~: closeFrames ps' (CloseAt i rObs b)) ->
        replE rO :~: eO ->
        NonCastSteps sig local' eO eAct ->
        closeFrames ps' (eraseTerm eAct) :~: closeFrames parents (eraseTerm terminal) ->
        FocusStackOpened sig g r ps local t i parents terminal

-- | Lift @StepsTo sig g p t@ into @NonCastSteps sig g (EObservedField schema p t) (EObservedField schema t t)@.
obsFieldSteps ::
    foreach (sig :: Sig) (g :: List Entry) (schema :: Ty) (p :: Expr) (t :: Expr) ->
    StepsTo sig g p t ->
    NonCastSteps sig g (EObservedField schema p t) (EObservedField schema t t)
obsFieldSteps _ _ _ _ _ StarRefl = NCSRefl
obsFieldSteps sig g schema p t (StarStep st rest) = case stepTarget sig g p st of
    Is mid -> NCSStep Refl (SObservedFieldScrut st) (obsFieldSteps sig g schema mid t rest)

-- | Weaken a 'NonCastSteps' trace across an 'Insert'.
nonCastTraceWk ::
    forall en g' e'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    NonCastSteps sig g e e' ->
    NonCastSteps sig g' (shiftE c e) (shiftE c e')
nonCastTraceWk _ _ _ _ _ NCSRefl = NCSRefl
nonCastTraceWk sig c g e ins (NCSStep eq st rest) = case stepTarget sig g e st of
    Is mid -> case isCastShift c e of
        Refl -> NCSStep eq (stepWk sig c g e ins st) (nonCastTraceWk sig c g mid ins rest)

replEShiftLocal :: foreach (c :: Nat) (r :: Repl) -> replE (shiftRepl c r) :~: shiftE c (replE r)
replEShiftLocal _ (Repl _ _ _) = Refl

cancelRLocal :: foreach (c :: Nat) (s :: RTerm) (e :: RTerm) -> substRTerm c s (shiftRTerm c e) :~: e
cancelRLocal c s e = case substShiftRTerms c s [e] of Refl -> Refl

-- | Release an authenticated focused package along 'FrameSplit', shifting its observed-field trace upward.
releaseFocusStack ::
    foreach (sig :: Sig) (g :: List Entry) (r :: Ty) (ps :: List Expr) (i :: Nat) (p :: Expr) (parents :: List Expr) (parentLocal :: List Entry) (t0 :: Ty) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (terminal :: Expr) (w :: Ty) ->
    FrameSplit sig g r ps local t i p (TExists f k a) parents parentLocal t0 ->
    Frames sig g r parents parentLocal t0 ->
    PackedWitness sig parentLocal terminal (TExists f k a) w ->
    StepsTo sig parentLocal p terminal ->
    HasType sig parentLocal terminal (TExists f k a) ->
    HasKind sig parentLocal w k ->
    FocusStackOpened sig g r ps local t i parents terminal
releaseFocusStack sig _ _ (p0 : ps0) Zero _ _ parentLocal t0 f k a terminal w (SplitHere dp) parentFrames witness steps dt kw =
    let schema = TExists f k a
        obs = EObservedField schema p0 terminal
        act = EObservedField schema terminal terminal
        dObs = TyObservedField witness dp dt steps
        rW = shiftRepl Zero (typeRepl w)
        rO = termRepl obs
        subW = under @(ETerm a) sig Zero parentLocal (SZ (Is (EType k)) (HitType (Is w) kw))
        subO = SZ (Is (ETerm (instTy a w))) (HitTerm (Is obs) dObs)
     in case shiftCohRepl Zero (CoRefl unitBody) (unreflect w) of
            Refl -> case shiftSubstTy Zero Zero LEZero (typeRepl w) (shiftTy Zero t0) of
                Refl -> case substShiftTy Zero (typeRepl w) t0 of
                    Refl -> case substShiftTy Zero rO t0 of
                        Refl ->
                            FocusStackOpened
                                (Is ps0)
                                (Is parentLocal)
                                (Is rW)
                                (Is rO)
                                (Is (eraseTerm p0))
                                (Is obs)
                                (Is act)
                                DropHere
                                parentFrames
                                ( OpenAt
                                    (Is (ETerm (instTy a w) : parentLocal))
                                    (Is (RANom (shiftCo Zero (CoRefl unitBody))))
                                    (Is (shiftE Zero (unreflect w)))
                                    (Is (RANom (CoRefl unitBody)))
                                    (Is obs)
                                    subW
                                    Refl
                                    (AtIrrelType (EThere EHere))
                                    subO
                                    Refl
                                    Refl
                                )
                                (\_ -> Refl)
                                Refl
                                (obsFieldSteps sig parentLocal schema p0 terminal steps)
                                Refl
releaseFocusStack sig g r (q : ps0) (Succ (Succ i0)) p parents parentLocal t0 f k a terminal w (SplitOuter dq sp) parentFrames witness steps dt kw =
    case frameInfo sig g r ps0 (rejoinFrames sp parentFrames) of
        FrameInfo (Is local0) (Is t0') -> case typeOfD sig local0 q dq of
            Is (TExists _ kq aq) ->
                case releaseFocusStack sig g r ps0 i0 p parents parentLocal t0 f k a terminal w sp parentFrames witness steps dt kw of
                    FocusStackOpened (Is ps') (Is local') (Is rW) (Is rO) (Is rObs) (Is eO) (Is eAct) rem' frames' op eqClose eqRepl obsTrace eqTerm ->
                        case applyOpen sig i0 local0 local' rW rO rObs q op dq of
                            OpenedExpr dq' eqQ ->
                                let op' = openUnderPair kq aq sig i0 local' rW rO op
                                    q' = substE i0 rO (substE (Succ i0) rW q)
                                    eO' = shiftE Zero (shiftE Zero eO)
                                    eAct' = shiftE Zero (shiftE Zero eAct)
                                    kq' = substKind i0 rO (substKind (Succ i0) rW kq)
                                    aq' = substTy (Succ i0) (shiftRepl Zero rO) (substTy (Succ (Succ i0)) (shiftRepl Zero rW) aq)
                                    obsTrace1 = nonCastTraceWk @(EType kq') sig Zero local' eO InsZ obsTrace
                                    obsTrace' = nonCastTraceWk @(ETerm aq') sig Zero (EType kq' : local') (shiftE Zero eO) InsZ obsTrace1
                                    closeNext ::
                                        foreach (b :: RTerm) ->
                                        closeFrames (q : ps0) b
                                            :~: closeFrames (OpenExprAt i0 rW rO q : ps') (CloseAt (Succ (Succ i0)) (shiftRTerm Zero (shiftRTerm Zero rObs)) b)
                                    closeNext b =
                                        case eqClose (substRTerm Zero (eraseTerm q) (substRTerm (Succ Zero) RAbsurd b)) of
                                            Refl -> case composeAt i0 rObs (eraseTerm q) b of
                                                Refl -> case shiftShiftRTerm @Zero @Zero LEZero rObs of
                                                    Refl -> case eqQ of
                                                        Refl -> Refl
                                    eqRepl' :: replE (shiftRepl Zero (shiftRepl Zero rO)) :~: shiftE Zero (shiftE Zero eO)
                                    eqRepl' = case replEShiftLocal Zero (shiftRepl Zero rO) of
                                        Refl -> case replEShiftLocal Zero rO of
                                            Refl -> case eqRepl of Refl -> Refl
                                    eqTerm' :: closeFrames (OpenExprAt i0 rW rO q : ps') (eraseTerm (shiftE Zero (shiftE Zero eAct))) :~: closeFrames parents (eraseTerm terminal)
                                    eqTerm' =
                                        case eraseShift Zero (shiftE Zero eAct) of
                                            Refl -> case eraseShift Zero eAct of
                                                Refl -> case shiftShiftRTerm @Zero @Zero LEZero (eraseTerm eAct) of
                                                    Refl -> case cancelRLocal (Succ Zero) RAbsurd (shiftRTerm Zero (eraseTerm eAct)) of
                                                        Refl -> case cancelRLocal Zero (eraseTerm q') (eraseTerm eAct) of
                                                            Refl -> eqTerm
                                 in case openShiftTwo i0 rW rO t0' of
                                        Refl ->
                                            FocusStackOpened
                                                (Is (q' : ps'))
                                                ( Is
                                                    ( ETerm (substTy (Succ i0) (shiftRepl Zero rO) (substTy (Succ (Succ i0)) (shiftRepl Zero rW) aq))
                                                        : EType (substKind i0 rO (substKind (Succ i0) rW kq))
                                                        : local'
                                                    )
                                                )
                                                (Is (shiftRepl Zero (shiftRepl Zero rW)))
                                                (Is (shiftRepl Zero (shiftRepl Zero rO)))
                                                (Is (shiftRTerm Zero (shiftRTerm Zero rObs)))
                                                (Is eO')
                                                (Is eAct')
                                                (DropThere rem')
                                                (Push dq' frames')
                                                op'
                                                closeNext
                                                eqRepl'
                                                obsTrace'
                                                eqTerm'

-- | Walk down 'FieldFrame' to release the selected package and carry the opening upward.
releaseStack ::
    foreach (sig :: Sig) (g :: List Entry) (r :: Ty) (ps :: List Expr) (i :: Nat) (p :: Expr) (parents :: List Expr) ->
    Frames sig g r ps local t ->
    FieldFrame ps i p parents ->
    (forall parentLocal t0 f k a. Frames sig g r parents parentLocal t0 -> HasType sig parentLocal p (TExists f k a) -> AuthenticatedAt sig parentLocal p (TExists f k a)) ->
    StackOpened sig g r ps local t i
releaseStack sig g r (p0 : ps0) Zero _ _ (Push dp parentFrames) ThisField auth =
    case frameInfo sig g r ps0 parentFrames of
        FrameInfo (Is parentLocal) (Is t0) -> case typeOfD sig parentLocal p0 dp of
            Is (TExists f k a) -> case auth parentFrames dp of
                AuthenticatedAt (Is terminal) (Is w) witness steps dt kw ->
                    let obs = EObservedField (TExists f k a) p0 terminal
                        dObs = TyObservedField witness dp dt steps
                        rW = shiftRepl Zero (typeRepl w)
                        rO = termRepl obs
                        subW = under @(ETerm a) sig Zero parentLocal (SZ (Is (EType k)) (HitType (Is w) kw))
                        subO = SZ (Is (ETerm (instTy a w))) (HitTerm (Is obs) dObs)
                     in case shiftCohRepl Zero (CoRefl unitBody) (unreflect w) of
                            Refl -> case shiftSubstTy Zero Zero LEZero (typeRepl w) (shiftTy Zero t0) of
                                Refl -> case substShiftTy Zero (typeRepl w) t0 of
                                    Refl -> case substShiftTy Zero rO t0 of
                                        Refl ->
                                            StackOpened
                                                (Is ps0)
                                                (Is parentLocal)
                                                (Is rW)
                                                (Is rO)
                                                (Is (eraseTerm p0))
                                                DropHere
                                                parentFrames
                                                ( OpenAt
                                                    (Is (ETerm (instTy a w) : parentLocal))
                                                    (Is (RANom (shiftCo Zero (CoRefl unitBody))))
                                                    (Is (shiftE Zero (unreflect w)))
                                                    (Is (RANom (CoRefl unitBody)))
                                                    (Is obs)
                                                    subW
                                                    Refl
                                                    (AtIrrelType (EThere EHere))
                                                    subO
                                                    Refl
                                                    Refl
                                                )
                                                (\_ -> Refl)
releaseStack sig g r (q : ps0) (Succ (Succ i0)) p parents (Push dq rest) (OuterField sel) auth =
    case frameInfo sig g r ps0 rest of
        FrameInfo (Is local0) (Is t0) -> case typeOfD sig local0 q dq of
            Is (TExists _ kq aq) -> case releaseStack sig g r ps0 i0 p parents rest sel auth of
                StackOpened (Is ps') (Is local') (Is rW) (Is rO) (Is rObs) rem' frames' op eqClose ->
                    case applyOpen sig i0 local0 local' rW rO rObs q op dq of
                        OpenedExpr dq' eqQ ->
                            let op' = openUnderPair kq aq sig i0 local' rW rO op
                                q' = substE i0 rO (substE (Succ i0) rW q)
                                closeNext ::
                                    foreach (b :: RTerm) ->
                                    closeFrames (q : ps0) b :~: closeFrames (OpenExprAt i0 rW rO q : ps') (CloseAt (Succ (Succ i0)) (shiftRTerm Zero (shiftRTerm Zero rObs)) b)
                                closeNext b =
                                    case eqClose (substRTerm Zero (eraseTerm q) (substRTerm (Succ Zero) RAbsurd b)) of
                                        Refl -> case composeAt i0 rObs (eraseTerm q) b of
                                            Refl -> case shiftShiftRTerm @Zero @Zero LEZero rObs of
                                                Refl -> case eqQ of
                                                    Refl -> Refl
                             in case openShiftTwo i0 rW rO t0 of
                                    Refl ->
                                        StackOpened
                                            (Is (q' : ps'))
                                            ( Is
                                                ( ETerm (substTy (Succ i0) (shiftRepl Zero rO) (substTy (Succ (Succ i0)) (shiftRepl Zero rW) aq))
                                                    : EType (substKind i0 rO (substKind (Succ i0) rW kq))
                                                    : local'
                                                )
                                            )
                                            (Is (shiftRepl Zero (shiftRepl Zero rW)))
                                            (Is (shiftRepl Zero (shiftRepl Zero rO)))
                                            (Is (shiftRTerm Zero (shiftRTerm Zero rObs)))
                                            (DropThere rem')
                                            (Push dq' frames')
                                            op'
                                            closeNext

-- | Release an authenticated package at any depth in 'Frames'. See Note [Releasing a package under inner frames].
releaseAt ::
    foreach (sig :: Sig) (g :: List Entry) (r :: Ty) (ps :: List Expr) (e :: Expr) (p :: Expr) (parents :: List Expr) ->
    Frames sig g r ps local t ->
    FieldFrame ps i p parents ->
    (forall parentLocal t0 f k a. Frames sig g r parents parentLocal t0 -> HasType sig parentLocal p (TExists f k a) -> AuthenticatedAt sig parentLocal p (TExists f k a)) ->
    HasType sig local e t ->
    ReleasedFrame sig g r ps e
releaseAt sig g r ps e p parents frames sel auth de =
    case frameInfo sig g r ps frames of
        FrameInfo (Is local) _ -> case fieldIndex sel of
            Is idx -> case releaseStack sig g r ps idx p parents frames sel auth of
                StackOpened (Is ps') (Is local') (Is rW) (Is rO) (Is rObs) rem' frames' op eqClose ->
                    case applyOpen sig idx local local' rW rO rObs e op de of
                        OpenedExpr de' eqE ->
                            case eqClose (eraseTerm e) of
                                Refl -> case eqE of
                                    Refl -> ReleasedFrame (Is ps') (Is (substE idx rO (substE (Succ idx) rW e))) rem' (Nested frames' de') Refl
  where
    fieldIndex :: FieldFrame ps' j p' parents' -> Is j
    fieldIndex ThisField = Is Zero
    fieldIndex (OuterField rest) = case fieldIndex rest of
        Is j -> Is (Succ (Succ j))

-- | Witness value and kind extracted from a closed 'PackedWitness'.
data WitnessKind sig k w where
    WitnessKind :: Is w -> HasKind sig [] w k -> WitnessKind sig k w

-- | Extract the authenticated witness kind from a closed 'PackedWitness'.
witnessKind ::
    foreach (sig :: Sig) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (t :: Expr) ->
    WfSig sig ->
    HasType sig [] t (TExists f k a) ->
    PackedWitness sig [] t (TExists f k a) w ->
    WitnessKind sig k w
witnessKind _ _ _ _ (EPack _ w _) _ (TyPack _ kw _) (BareWitness _) = WitnessKind (Is w) kw
witnessKind sig _ k a (ECastR (EPack (TExists f1 k1 b1) w x) co) ws (TyCastR dp@TyPack{} dc kt) (CastWitness v _) =
    let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k TMatchability) (EPack (TExists f1 k1 b1) w x) co
     in case pushedPackageTyping sig f1 k1 b1 k a w x co ws v dp kt dc of
            (kw, _) -> WitnessKind (Is (adjustPackWitness k w marker)) kw

-- | Release a closed outermost package whose erasure is a runtime value, even beneath inner frames.
releaseClosed ::
    foreach (sig :: Sig) (r :: Ty) (ps :: List Expr) (e :: Expr) (p :: Expr) ->
    WfSig sig ->
    Frames sig [] r ps local t ->
    FieldFrame ps i p [] ->
    HasType sig local e t ->
    RValue (eraseTerm p) ->
    ReleasedFrame sig [] r ps e
releaseClosed sig r ps e p ws frames sel de rv =
    releaseAt
        sig
        []
        r
        ps
        e
        p
        []
        frames
        sel
        ( \parentFrames dp -> case parentFrames of
            Base -> case typeOfD sig [] p dp of
                Is (TExists f k a) -> case observeHead sig ws f k a p dp rv of
                    WitnessAt terminal steps dt witness _ -> case witnessKind sig f k a terminal ws dt witness of
                        WitnessKind (Is w) kw -> AuthenticatedAt (Is terminal) (Is w) witness steps dt kw
        )
        de
