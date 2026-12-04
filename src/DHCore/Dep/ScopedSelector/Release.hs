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
    OpenAt (..),
    Removed (..),
    AuthenticatedAt (..),
    ReleasedFrame (..),
    WitnessKind (..),
    witnessKind,
    releaseAt,
    releaseClosed,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (typeOfD)
import DHCore.Dep.EraseThm.RuntimeLemmas (shiftShiftRTerm, substSubstRTerm)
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
import DHCore.Dep.Step (PackedWitness (..), StepsTo)
import DHCore.Dep.Subst (Hit (..), SubstAt (..), tySubst, under)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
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
        PackedWitness sig terminal (TExists f k a) w ->
        StepsTo sig p terminal ->
        HasType sig local terminal (TExists f k a) ->
        HasKind sig local w k ->
        AuthenticatedAt sig local p (TExists f k a)

-- | Intermediate result of releasing one frame inside a stack.
data StackOpened sig g r ps local t where
    StackOpened ::
        Is ps' ->
        Is local' ->
        Is c ->
        Is rW ->
        Is rO ->
        Is rObs ->
        Removed ps ps' ->
        Frames sig g r ps' local' (OpenTyAt c rW rO t) ->
        OpenAt sig c local local' rW rO rObs ->
        (foreach (b :: RTerm) -> closeFrames ps b :~: closeFrames ps' (CloseAt c rObs b)) ->
        StackOpened sig g r ps local t

-- | Walk down 'FieldFrame' to release the selected package and carry the opening upward.
releaseStack ::
    foreach (sig :: Sig) (g :: List Entry) (r :: Ty) (ps :: List Expr) (p :: Expr) (parents :: List Expr) ->
    Frames sig g r ps local t ->
    FieldFrame ps i p parents ->
    (forall parentLocal t0 f k a. Frames sig g r parents parentLocal t0 -> HasType sig parentLocal p (TExists f k a) -> AuthenticatedAt sig parentLocal p (TExists f k a)) ->
    StackOpened sig g r ps local t
releaseStack sig g r (p0 : ps0) _ _ (Push dp parentFrames) ThisField auth =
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
                                                (Is Zero)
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
releaseStack sig g r (q : ps0) p parents (Push dq rest) (OuterField sel) auth =
    case frameInfo sig g r ps0 rest of
        FrameInfo (Is local0) (Is t0) -> case typeOfD sig local0 q dq of
            Is (TExists _ kq aq) -> case releaseStack sig g r ps0 p parents rest sel auth of
                StackOpened (Is ps') (Is local') (Is c) (Is rW) (Is rO) (Is rObs) rem' frames' op eqClose ->
                    case applyOpen sig c local0 local' rW rO rObs q op dq of
                        OpenedExpr dq' eqQ ->
                            let op' = openUnderPair kq aq sig c local' rW rO op
                                q' = substE c rO (substE (Succ c) rW q)
                                closeNext ::
                                    foreach (b :: RTerm) ->
                                    closeFrames (q : ps0) b :~: closeFrames (OpenExprAt c rW rO q : ps') (CloseAt (Succ (Succ c)) (shiftRTerm Zero (shiftRTerm Zero rObs)) b)
                                closeNext b =
                                    case eqClose (substRTerm Zero (eraseTerm q) (substRTerm (Succ Zero) RAbsurd b)) of
                                        Refl -> case composeAt c rObs (eraseTerm q) b of
                                            Refl -> case shiftShiftRTerm @Zero @Zero LEZero rObs of
                                                Refl -> case eqQ of
                                                    Refl -> Refl
                             in case openShiftTwo c rW rO t0 of
                                    Refl ->
                                        StackOpened
                                            (Is (q' : ps'))
                                            ( Is
                                                ( ETerm (substTy (Succ c) (shiftRepl Zero rO) (substTy (Succ (Succ c)) (shiftRepl Zero rW) aq))
                                                    : EType (substKind c rO (substKind (Succ c) rW kq))
                                                    : local'
                                                )
                                            )
                                            (Is (Succ (Succ c)))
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
        FrameInfo (Is local) _ -> case releaseStack sig g r ps p parents frames sel auth of
            StackOpened (Is ps') (Is local') (Is c) (Is rW) (Is rO) (Is rObs) rem' frames' op eqClose ->
                case applyOpen sig c local local' rW rO rObs e op de of
                    OpenedExpr de' eqE ->
                        case eqClose (eraseTerm e) of
                            Refl -> case eqE of
                                Refl -> ReleasedFrame (Is ps') (Is (substE c rO (substE (Succ c) rW e))) rem' (Nested frames' de') Refl

-- | Witness value and kind extracted from a closed 'PackedWitness'.
data WitnessKind sig k w where
    WitnessKind :: Is w -> HasKind sig [] w k -> WitnessKind sig k w

-- | Extract the authenticated witness kind from a closed 'PackedWitness'.
witnessKind ::
    foreach (sig :: Sig) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (t :: Expr) ->
    WfSig sig ->
    HasType sig [] t (TExists f k a) ->
    PackedWitness sig t (TExists f k a) w ->
    WitnessKind sig k w
witnessKind _ _ _ _ (EPack _ w _) _ (TyPack _ kw _) (BareWitness _) = WitnessKind (Is w) kw
witnessKind sig _ k a (ECastR (EPack (TExists f1 k1 b1) w x) co) ws (TyCastR dp@TyPack{} dc kt) (CastWitness v) =
    let marker = RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k TMatchability) (EPack (TExists f1 k1 b1) w x) co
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
