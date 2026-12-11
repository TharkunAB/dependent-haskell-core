{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Free-variable freshness judgments and lemmas for the second kernel.

The rules 'TyLam' and 'TyLet' of "DHCore.Dep.Typing" require that an ordinary
binder does not occur free in its body or result type. Each judgment wraps
'FreshTm4' or 'FreshTms4' from "DHCore.Dep.Desc" over the 'toDescK'..'toDescEs'
embedding from "DHCore.Dep.Syntax.Desc", and every lemma transports the generic
proof once instead of repeating structural induction across all syntax
constructors.
-}
module DHCore.Dep.Fresh (
    module DHCore.Dep.Fresh,
    Neq (..),
    Thicked (..),
    ThickNeq (..),
    adjacentShiftVar,
    invNeqSucc,
    neqDec,
    neqShift,
    neqShifted,
    neqThick,
    thickNeq,
    thickNeqSucc,
    thickNeqZero,
) where

import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Desc (
    FreshArg4 (..),
    FreshArgs4 (..),
    FreshDecision4 (..),
    FreshRepl4 (..),
    FreshTm4 (..),
    FreshTms4 (..),
    Repl4 (..),
    adjacentShift4,
    adjacentShiftList4,
    freshBoth4 (..),
    freshDecision4,
    freshDecisionList4,
    freshFlag4 (..),
    freshFlagList4 (..),
    freshIndex4 (..),
    freshShift4,
    freshShiftList4,
    freshShifted4,
    freshShiftedList4,
    freshSubst4,
    freshSubstList4,
    unsubstFresh4,
    unsubstFreshList4,
 )
import DHCore.Dep.Lemmas (
    substShiftCo,
    substShiftK,
    substShiftRArgs,
    substShiftRCo,
    substShiftSizeOrd,
    substShiftSizeSub,
    substShiftSubMultCo,
    substShiftTy,
    substShiftTys,
 )
import DHCore.Dep.Syntax
import DHCore.Dep.Syntax.Desc (
    toDescCo (..),
    toDescCos (..),
    toDescE (..),
    toDescEs (..),
    toDescK (..),
    toDescKCo (..),
    toDescRArg (..),
    toDescRArgs (..),
    toDescRCo (..),
    toDescRepl (..),
    toDescSizeOrd (..),
    toDescSizeSub (..),
    toDescSubMultCo (..),
    toDescTy (..),
    toDescTys (..),
 )
import DHCore.Dep.Syntax.DescLaws (
    fromShift1Co,
    fromShift1Cos,
    fromShift1E,
    fromShift1Es,
    fromShift1K,
    fromShift1RArg,
    fromShift1RArgs,
    fromShift1RCo,
    fromShift1SizeOrd,
    fromShift1SizeSub,
    fromShift1SubMultCo,
    fromShift1Ty,
    fromShift1Tys,
    fromSubstFreshCo,
    fromSubstFreshCos,
    fromSubstFreshE,
    fromSubstFreshEs,
    fromSubstFreshK,
    fromSubstFreshRArg,
    fromSubstFreshRArgs,
    fromSubstFreshRCo,
    fromSubstFreshSizeOrd,
    fromSubstFreshSizeSub,
    fromSubstFreshSubMultCo,
    fromSubstFreshTy,
    fromSubstFreshTys,
    toShiftCo,
    toShiftCos,
    toShiftE,
    toShiftEs,
    toShiftK,
    toShiftRArg,
    toShiftRArgs,
    toShiftRCo,
    toShiftSizeOrd,
    toShiftSizeSub,
    toShiftSubMultCo,
    toShiftTy,
    toShiftTys,
    toSubstCo,
    toSubstCos,
    toSubstE,
    toSubstEs,
    toSubstK,
    toSubstRArg,
    toSubstRArgs,
    toSubstRCo,
    toSubstSizeOrd,
    toSubstSizeSub,
    toSubstSubMultCo,
    toSubstTy,
    toSubstTys,
 )
import DHCore.Type (maybeSucc (..), shiftVar (..), thick (..))
import Data.Decision (absurd)
import Data.Kind (Type)
import Data.List.Thinning.Dependent (
    ThickNeq (..),
    Thicked (..),
    adjacentShiftVar,
    neqShift,
    neqShifted,
    neqThick,
    thickNeq,
    thickNeqSucc,
    thickNeqZero,
 )
import Data.Nat.Dependent (LE (..), LTNat, Nat (..))
import Data.Nat.Order.Dependent (Neq (..), invNeqSucc, ltZeroSucc, neqDec)
import qualified Data.Nat.Order.Dependent as Ord
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

-- | Irreflexivity of 'Neq', polymorphic in the result type.
neqIrrefl :: Neq x x -> a
neqIrrefl p = absurd (Ord.neqIrrefl p)

-- | Two different variables, one level down.
neqPred :: Neq (Succ x) (Succ y) -> Neq x y
neqPred = invNeqSucc

{- Note [Freshness wrappers]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each 'Fresh*' judgment retains its syntax term alongside a generic 'FreshTm4'
or 'FreshTms4' proof over 'toDesc*'. Retaining the syntax term preserves the
erased-term signatures of 'adjacentShift*', 'freshShift*', 'freshIndep*', and
'freshSubst*', so callers outside this module keep their types unchanged.
-}

-- | See 'FreshTy'.
type FreshK :: Nat -> Kind -> Type
data FreshK x t where
    FreshK :: foreach (t :: Kind) -> FreshTm4 x (toDescK t) -> FreshK x t

{- Note [Reflected boolean freshness]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'FreshTyFlag' stores the variable @x@, the type @t@, and a proof that
@freshFlagTy x t :~: True@. This representation avoids converting @t@ to
@Tm4@ and allocating a structural @FreshTm4@ tree during type checking.
'freshTyView' reconstructs the @FreshTm4@ proof on demand from the boolean
reflection theorem ('freshFlagToDescTy' and 'freshDecision4') whenever a
metatheory lemma needs structural induction.
-}

-- | @FreshTy x t@: the variable @x@ does not occur free in @t@.
type FreshTy :: Nat -> Ty -> Type
data FreshTy x t where
    FreshTy :: foreach (t :: Ty) -> FreshTm4 x (toDescTy t) -> FreshTy x t
    FreshTyFlag :: foreach (x :: Nat) (t :: Ty) -> freshFlagTy x t :~: True -> FreshTy x t

-- | Structural view of a 'FreshTy' proof over 'toDescTy'.
type FreshTyView :: Nat -> Ty -> Type
data FreshTyView x t where
    FreshTyView :: foreach (t :: Ty) -> FreshTm4 x (toDescTy t) -> FreshTyView x t

-- | Reconstruct the structural 'FreshTm4' proof for any 'FreshTy'.
freshTyView :: FreshTy x t -> FreshTyView x t
freshTyView (FreshTy t p) = FreshTyView t p
freshTyView (FreshTyFlag x t eq) = case freshFlagToDescTy x t of
    Refl -> case eq of
        Refl -> case freshDecision4 x (toDescTy t) of
            FreshYes4 p -> FreshTyView t p

-- | Refute 'FreshTy' when 'freshFlagTy' returns 'False'.
refuteFreshTy :: foreach (x :: Nat) (t :: Ty) -> freshFlagTy x t :~: False -> FreshTy x t -> Void
refuteFreshTy x t eq fr = case freshTyView fr of
    FreshTyView _ p -> case freshFlagToDescTy x t of
        Refl -> case eq of
            Refl -> case freshDecision4 x (toDescTy t) of
                FreshNo4 refute -> refute p

-- | See 'FreshTy'.
type FreshTys :: Nat -> List Ty -> Type
data FreshTys x t where
    FreshTys :: foreach (t :: List Ty) -> FreshTms4 x (toDescTys t) -> FreshTys x t

-- | See 'FreshTy'.
type FreshCo :: Nat -> Co -> Type
data FreshCo x t where
    FreshCo :: foreach (t :: Co) -> FreshTm4 x (toDescCo t) -> FreshCo x t

-- | See 'FreshTy'.
type FreshCos :: Nat -> List Co -> Type
data FreshCos x t where
    FreshCos :: foreach (t :: List Co) -> FreshTms4 x (toDescCos t) -> FreshCos x t

-- | See 'FreshTy'.
type FreshRCo :: Nat -> RCo -> Type
data FreshRCo x t where
    FreshRCo :: foreach (t :: RCo) -> FreshTm4 x (toDescRCo t) -> FreshRCo x t

-- | See 'FreshTy'.
type FreshRArg :: Nat -> RArg -> Type
data FreshRArg x t where
    FreshRArg :: foreach (t :: RArg) -> FreshTm4 x (toDescRArg t) -> FreshRArg x t

-- | See 'FreshTy'.
type FreshRArgs :: Nat -> List RArg -> Type
data FreshRArgs x t where
    FreshRArgs :: foreach (t :: List RArg) -> FreshTms4 x (toDescRArgs t) -> FreshRArgs x t

-- | See 'FreshTy'.
type FreshSubMultCo :: Nat -> SubMultCo -> Type
data FreshSubMultCo x t where
    FreshSubMultCo :: foreach (t :: SubMultCo) -> FreshTm4 x (toDescSubMultCo t) -> FreshSubMultCo x t

-- | See 'FreshTy'.
type FreshSizeOrd :: Nat -> SizeOrdEv -> Type
data FreshSizeOrd x t where
    FreshSizeOrd :: foreach (t :: SizeOrdEv) -> FreshTm4 x (toDescSizeOrd t) -> FreshSizeOrd x t

-- | See 'FreshTy'.
type FreshSizeSub :: Nat -> SizeSubEv -> Type
data FreshSizeSub x t where
    FreshSizeSub :: foreach (t :: SizeSubEv) -> FreshTm4 x (toDescSizeSub t) -> FreshSizeSub x t

-- | See 'FreshTy'.
type FreshE :: Nat -> Expr -> Type
data FreshE x t where
    FreshE :: foreach (t :: Expr) -> FreshTm4 x (toDescE t) -> FreshE x t

-- | See 'FreshTy'.
type FreshEs :: Nat -> List Expr -> Type
data FreshEs x t where
    FreshEs :: foreach (t :: List Expr) -> FreshTms4 x (toDescEs t) -> FreshEs x t

-- | The replacements of a substitution do not mention the variable @x@.
type FreshRepl :: Nat -> Repl -> Type
data FreshRepl x s where
    FreshRepl :: FreshTy x t -> FreshRArg x k -> FreshE x e -> FreshRepl x ('Repl t k e)

-- | Construct 'FreshK' for 'KType'.
fKKType :: FreshK x KType
fKKType = FreshK KType (FrCon4 FrArgsNil4)

-- | Construct 'FreshK' for 'KTy'.
fKKTy :: FreshTy x a0 -> FreshK x (KTy a0)
fKKTy fr0 = case freshTyView fr0 of
    FreshTyView a0 p0 -> FreshK (KTy a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) FrArgsNil4))

-- | Construct 'FreshTy' for 'TVar'.
fTyVar :: foreach (y :: Nat) -> Neq x y -> FreshTy x (TVar y)
fTyVar y n = FreshTy (TVar y) (FrVar4 n)

-- | Construct 'FreshTy' for 'TMatchability'.
fTyTMatchability :: FreshTy x TMatchability
fTyTMatchability = FreshTy TMatchability (FrCon4 FrArgsNil4)

-- | Construct 'FreshTy' for 'TMultiplicity'.
fTyTMultiplicity :: FreshTy x TMultiplicity
fTyTMultiplicity = FreshTy TMultiplicity (FrCon4 FrArgsNil4)

-- | Construct 'FreshTy' for 'TMultOne'.
fTyTMultOne :: FreshTy x TMultOne
fTyTMultOne = FreshTy TMultOne (FrCon4 FrArgsNil4)

-- | Construct 'FreshTy' for 'TMultMany'.
fTyTMultMany :: FreshTy x TMultMany
fTyTMultMany = FreshTy TMultMany (FrCon4 FrArgsNil4)

-- | Construct 'FreshTy' for 'TMultMul'.
fTyTMultMul :: FreshTy x a0 -> FreshTy x a1 -> FreshTy x (TMultMul a0 a1)
fTyTMultMul fr0 fr1 = case freshTyView fr0 of
    FreshTyView a0 p0 -> case freshTyView fr1 of
        FreshTyView a1 p1 ->
            FreshTy (TMultMul a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4)))

-- | Construct 'FreshTy' for 'TArr'.
fTyTArr :: foreach (tm :: TermMode) -> FreshTy x a0 -> FreshTy x a1 -> FreshTy x a2 -> FreshTy x a3 -> FreshTy x (TArr tm a0 a1 a2 a3)
fTyTArr tm fr0 fr1 fr2 fr3 = case freshTyView fr0 of
    FreshTyView a0 p0 -> case freshTyView fr1 of
        FreshTyView a1 p1 -> case freshTyView fr2 of
            FreshTyView a2 p2 -> case freshTyView fr3 of
                FreshTyView a3 p3 ->
                    FreshTy
                        (TArr tm a0 a1 a2 a3)
                        (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) FrArgsNil4)))))

-- | Construct 'FreshTy' for 'TExists'.
fTyTExists :: foreach (ef :: ExistsFlag) -> FreshK x a1 -> FreshTy (Succ x) a2 -> FreshTy x (TExists ef a1 a2)
fTyTExists ef (FreshK a1 p1) fr2 = case freshTyView fr2 of
    FreshTyView a2 p2 ->
        FreshTy
            (TExists ef a1 a2)
            (FrCon4 (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) FrArgsNil4)))

-- | Construct 'FreshTy' for 'TCon'.
fTyTCon :: foreach (d :: Nat) -> FreshTy x (TCon d)
fTyTCon d = FreshTy (TCon d) (FrCon4 FrArgsNil4)

-- | Construct 'FreshTy' for 'TPrim'.
fTyTPrim :: foreach (p :: PrimTy) -> FreshTy x (TPrim p)
fTyTPrim p = FreshTy (TPrim p) (FrCon4 FrArgsNil4)

-- | Construct 'FreshTy' for 'TTm'.
fTyTTm :: FreshE x a0 -> FreshTy x (TTm a0)
fTyTTm (FreshE a0 p0) = FreshTy (TTm a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) FrArgsNil4))

-- | Construct 'FreshTys' for the empty list.
fTysNil :: FreshTys x []
fTysNil = FreshTys [] FrTmsNil4

-- | Construct 'FreshCo' for 'CoRefl'.
fCoCoRefl :: FreshTy x a0 -> FreshCo x (CoRefl a0)
fCoCoRefl fr0 = case freshTyView fr0 of
    FreshTyView a0 p0 -> FreshCo (CoRefl a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) FrArgsNil4))

-- | Construct 'FreshCo' for 'CoSym'.
fCoCoSym :: FreshCo x a0 -> FreshCo x (CoSym a0)
fCoCoSym (FreshCo a0 p0) = FreshCo (CoSym a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) FrArgsNil4))

-- | Construct 'FreshRCo' for 'RCoNew'.
fRCoRCoNew :: foreach (d :: Nat) -> FreshTys x a1 -> FreshRCo x (RCoNew d a1)
fRCoRCoNew d (FreshTys a1 p1) = FreshRCo (RCoNew d a1) (FrCon4 (FrArgsCons4 (FrMany4 p1) FrArgsNil4))

-- | Construct 'FreshRArg' for 'RANom'.
fRArgRANom :: FreshCo x a0 -> FreshRArg x (RANom a0)
fRArgRANom (FreshCo a0 p0) = FreshRArg (RANom a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) FrArgsNil4))

-- | Construct 'FreshE' for 'EMatch'.
fEEMatch :: foreach (m :: MatchFlag) -> FreshE x (EMatch m)
fEEMatch m = FreshE (EMatch m) (FrCon4 FrArgsNil4)

-- | Construct 'FreshE' for 'ETLam'.
fEETLam :: foreach (tm :: TermMode) -> FreshK x a0 -> FreshE (Succ x) a1 -> FreshE x (ETLam tm a0 a1)
fEETLam tm (FreshK a0 p0) (FreshE a1 p1) =
    FreshE (ETLam tm a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrUnder4 (FrOne4 p1)) FrArgsNil4)))

-- | Construct 'FreshE' for 'ETApp'.
fEETApp :: FreshE x a0 -> FreshTy x a1 -> FreshE x (ETApp a0 a1)
fEETApp (FreshE a0 p0) fr1 = case freshTyView fr1 of
    FreshTyView a1 p1 ->
        FreshE (ETApp a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4)))

-- | Construct 'FreshE' for 'ETy'.
fEETy :: FreshTy x a0 -> FreshE x (ETy a0)
fEETy fr0 = case freshTyView fr0 of
    FreshTyView a0 p0 -> FreshE (ETy a0) (FrCon4 (FrArgsCons4 (FrOne4 p0) FrArgsNil4))

freshDummyTm4 :: FreshTm4 x (toDescTy unitBody)
freshDummyTm4 =
    FrCon4
        ( FrArgsCons4
            (FrOne4 (FrCon4 (FrArgsCons4 (FrOne4 (FrCon4 FrArgsNil4)) FrArgsNil4)))
            ( FrArgsCons4
                (FrOne4 (FrCon4 FrArgsNil4))
                ( FrArgsCons4
                    ( FrUnder4
                        ( FrOne4
                            ( FrCon4
                                ( FrArgsCons4
                                    (FrOne4 (FrCon4 (FrArgsCons4 (FrOne4 (FrCon4 FrArgsNil4)) FrArgsNil4)))
                                    ( FrArgsCons4
                                        (FrOne4 (FrCon4 FrArgsNil4))
                                        ( FrArgsCons4
                                            (FrOne4 (FrVar4 (NeqGt (LESucc LEZero))))
                                            (FrArgsCons4 (FrOne4 (FrVar4 (NeqGt (LESucc LEZero)))) FrArgsNil4)
                                        )
                                    )
                                )
                            )
                        )
                    )
                    FrArgsNil4
                )
            )
        )

freshDummyCo4 :: FreshTm4 x (toDescCo (CoRefl unitBody))
freshDummyCo4 = FrCon4 (FrArgsCons4 (FrOne4 freshDummyTm4) FrArgsNil4)

freshDummyRCo4 :: FreshTm4 x (toDescRCo (RCoSub (CoRefl unitBody)))
freshDummyRCo4 = FrCon4 (FrArgsCons4 (FrOne4 freshDummyCo4) FrArgsNil4)

freshDummySizeOrd4 :: FreshTm4 x (toDescSizeOrd (SOrdReflLe SortSize TSize0))
freshDummySizeOrd4 = FrCon4 (FrArgsCons4 (FrOne4 (FrCon4 FrArgsNil4)) FrArgsNil4)

freshDummySizeSub4 :: FreshTm4 x (toDescSizeSub (SubRefl TSize))
freshDummySizeSub4 = FrCon4 (FrArgsCons4 (FrOne4 (FrCon4 FrArgsNil4)) FrArgsNil4)

-- | The reflexive fallback for an evidence projection is closed.
freshDummy :: FreshTy x unitBody
freshDummy = FreshTy unitBody freshDummyTm4

-- | 'freshShiftTy' for replacements, at the cutoff zero.
freshShiftRepl :: FreshRepl x s -> FreshRepl (Succ x) (shiftRepl Zero s)
freshShiftRepl (FreshRepl p q r) = FreshRepl (freshShiftTy Zero p) (freshShiftRArg Zero q) (freshShiftE Zero r)

-- | 'freshShiftedTy' for replacements, at the cutoff zero.
freshShiftedRepl :: foreach (s :: Repl) -> FreshRepl Zero (shiftRepl Zero s)
freshShiftedRepl (Repl t k e) = FreshRepl (freshShiftedTy Zero t) (freshShiftedRArg Zero k) (freshShiftedE Zero e)

-- | Generic 'FreshRepl4' view of a 'FreshRepl'.
type FreshRepl4View :: Nat -> Repl -> Type
data FreshRepl4View x s where
    FreshRepl4View ::
        forall x s rt rco rrco re rso rss.
        foreach (s' :: Repl) ->
        s :~: s' ->
        toDescRepl s' :~: 'Repl4 rt rco rrco re rso rss ->
        FreshRepl4 x rt rco rrco re rso rss ->
        FreshRepl4View x s

toFreshRepl4 :: FreshRepl x s -> FreshRepl4View x s
toFreshRepl4 (FreshRepl frt (FreshRArg (RANom k) (FrCon4 (FrArgsCons4 (FrOne4 pk) FrArgsNil4))) (FreshE e pe)) =
    case freshTyView frt of
        FreshTyView t pt -> FreshRepl4View (Repl t (RANom k) e) Refl Refl (FreshRepl4 pt pk (FrCon4 (FrArgsCons4 (FrOne4 pk) FrArgsNil4)) pe freshDummySizeOrd4 freshDummySizeSub4)
toFreshRepl4 (FreshRepl frt (FreshRArg (RARep r) (FrCon4 (FrArgsCons4 (FrOne4 pr) FrArgsNil4))) (FreshE e pe)) =
    case freshTyView frt of
        FreshTyView t pt -> FreshRepl4View (Repl t (RARep r) e) Refl Refl (FreshRepl4 pt freshDummyCo4 pr pe freshDummySizeOrd4 freshDummySizeSub4)
toFreshRepl4 (FreshRepl frt (FreshRArg (RAPhant a b) _) (FreshE e pe)) =
    case freshTyView frt of
        FreshTyView t pt -> FreshRepl4View (Repl t (RAPhant a b) e) Refl Refl (FreshRepl4 pt freshDummyCo4 freshDummyRCo4 pe freshDummySizeOrd4 freshDummySizeSub4)
toFreshRepl4 (FreshRepl frt (FreshRArg (RASizeOrd ev) (FrCon4 (FrArgsCons4 (FrOne4 pev) FrArgsNil4))) (FreshE e pe)) =
    case freshTyView frt of
        FreshTyView t pt -> FreshRepl4View (Repl t (RASizeOrd ev) e) Refl Refl (FreshRepl4 pt freshDummyCo4 freshDummyRCo4 pe pev freshDummySizeSub4)
toFreshRepl4 (FreshRepl frt (FreshRArg (RASizeSub ev) (FrCon4 (FrArgsCons4 (FrOne4 pev) FrArgsNil4))) (FreshE e pe)) =
    case freshTyView frt of
        FreshTyView t pt -> FreshRepl4View (Repl t (RASizeSub ev) e) Refl Refl (FreshRepl4 pt freshDummyCo4 freshDummyRCo4 pe freshDummySizeOrd4 pev)

-- | Shifting at @Succ c@ and at @c@ agree when @c@ does not occur free in 'Kind'.
adjacentShiftK :: forall c t. FreshK c t -> shiftKind (Succ c) t :~: shiftKind c t
adjacentShiftK (FreshK t p) = case fromShift1K @(Succ c) t of
    Refl -> case fromShift1K @c t of
        Refl -> case adjacentShift4 p of Refl -> Refl

-- | Shifting at @Succ c@ and at @c@ agree when @c@ does not occur free in 'Ty'.
adjacentShiftTy :: forall c t. FreshTy c t -> shiftTy (Succ c) t :~: shiftTy c t
adjacentShiftTy fr = case freshTyView fr of
    FreshTyView t p -> case fromShift1Ty @(Succ c) t of
        Refl -> case fromShift1Ty @c t of
            Refl -> case adjacentShift4 p of Refl -> Refl

-- | 'adjacentShiftTy' for 'List Ty'.
adjacentShiftTys :: forall c t. FreshTys c t -> shiftTys (Succ c) t :~: shiftTys c t
adjacentShiftTys (FreshTys t p) = case fromShift1Tys @(Succ c) t of
    Refl -> case fromShift1Tys @c t of
        Refl -> case adjacentShiftList4 p of Refl -> Refl

-- | 'adjacentShiftTy' for 'Co'.
adjacentShiftCo :: forall c t. FreshCo c t -> shiftCo (Succ c) t :~: shiftCo c t
adjacentShiftCo (FreshCo t p) = case fromShift1Co @(Succ c) t of
    Refl -> case fromShift1Co @c t of
        Refl -> case adjacentShift4 p of Refl -> Refl

-- | 'adjacentShiftTy' for 'List Co'.
adjacentShiftCos :: forall c t. FreshCos c t -> shiftCos (Succ c) t :~: shiftCos c t
adjacentShiftCos (FreshCos t p) = case fromShift1Cos @(Succ c) t of
    Refl -> case fromShift1Cos @c t of
        Refl -> case adjacentShiftList4 p of Refl -> Refl

-- | 'adjacentShiftTy' for 'RCo'.
adjacentShiftRCo :: forall c t. FreshRCo c t -> shiftRCo (Succ c) t :~: shiftRCo c t
adjacentShiftRCo (FreshRCo t p) = case fromShift1RCo @(Succ c) t of
    Refl -> case fromShift1RCo @c t of
        Refl -> case adjacentShift4 p of Refl -> Refl

-- | 'adjacentShiftTy' for 'RArg'.
adjacentShiftRArg :: forall c t. FreshRArg c t -> shiftRArg (Succ c) t :~: shiftRArg c t
adjacentShiftRArg (FreshRArg t p) = case fromShift1RArg @(Succ c) t of
    Refl -> case fromShift1RArg @c t of
        Refl -> case adjacentShift4 p of Refl -> Refl

-- | 'adjacentShiftTy' for 'List RArg'.
adjacentShiftRArgs :: forall c t. FreshRArgs c t -> shiftRArgs (Succ c) t :~: shiftRArgs c t
adjacentShiftRArgs (FreshRArgs t p) = case fromShift1RArgs @(Succ c) t of
    Refl -> case fromShift1RArgs @c t of
        Refl -> case adjacentShiftList4 p of Refl -> Refl

-- | 'adjacentShiftTy' for 'SubMultCo'.
adjacentShiftSubMultCo :: forall c t. FreshSubMultCo c t -> shiftSubMultCo (Succ c) t :~: shiftSubMultCo c t
adjacentShiftSubMultCo (FreshSubMultCo t p) = case fromShift1SubMultCo @(Succ c) t of
    Refl -> case fromShift1SubMultCo @c t of
        Refl -> case adjacentShift4 p of Refl -> Refl

-- | 'adjacentShiftTy' for 'SizeOrdEv'.
adjacentShiftSizeOrd :: forall c t. FreshSizeOrd c t -> shiftSizeOrd (Succ c) t :~: shiftSizeOrd c t
adjacentShiftSizeOrd (FreshSizeOrd t p) = case fromShift1SizeOrd @(Succ c) t of
    Refl -> case fromShift1SizeOrd @c t of
        Refl -> case adjacentShift4 p of Refl -> Refl

-- | 'adjacentShiftTy' for 'SizeSubEv'.
adjacentShiftSizeSub :: forall c t. FreshSizeSub c t -> shiftSizeSub (Succ c) t :~: shiftSizeSub c t
adjacentShiftSizeSub (FreshSizeSub t p) = case fromShift1SizeSub @(Succ c) t of
    Refl -> case fromShift1SizeSub @c t of
        Refl -> case adjacentShift4 p of Refl -> Refl

-- | 'adjacentShiftTy' for 'Expr'.
adjacentShiftE :: forall c t. FreshE c t -> shiftE (Succ c) t :~: shiftE c t
adjacentShiftE (FreshE t p) = case fromShift1E @(Succ c) t of
    Refl -> case fromShift1E @c t of
        Refl -> case adjacentShift4 p of Refl -> Refl

-- | 'adjacentShiftTy' for 'List Expr'.
adjacentShiftEs :: forall c t. FreshEs c t -> shiftEs (Succ c) t :~: shiftEs c t
adjacentShiftEs (FreshEs t p) = case fromShift1Es @(Succ c) t of
    Refl -> case fromShift1Es @c t of
        Refl -> case adjacentShiftList4 p of Refl -> Refl

-- | 'freshShiftTy' for 'Kind'.
freshShiftK :: forall x t. foreach (c :: Nat) -> FreshK x t -> FreshK (shiftVar c x) (shiftKind c t)
freshShiftK c (FreshK t p) = case toShiftK c t of
    Refl -> FreshK (shiftKind c t) (freshShift4 c p)

-- | Shifting preserves freshness of a shifted variable in 'Ty'.
freshShiftTy :: forall x t. foreach (c :: Nat) -> FreshTy x t -> FreshTy (shiftVar c x) (shiftTy c t)
freshShiftTy c fr = case freshTyView fr of
    FreshTyView t p -> case toShiftTy c t of
        Refl -> FreshTy (shiftTy c t) (freshShift4 c p)

-- | 'freshShiftTy' for 'List Ty'.
freshShiftTys :: forall x t. foreach (c :: Nat) -> FreshTys x t -> FreshTys (shiftVar c x) (shiftTys c t)
freshShiftTys c (FreshTys t p) = case toShiftTys c t of
    Refl -> FreshTys (shiftTys c t) (freshShiftList4 c p)

-- | 'freshShiftTy' for 'Co'.
freshShiftCo :: forall x t. foreach (c :: Nat) -> FreshCo x t -> FreshCo (shiftVar c x) (shiftCo c t)
freshShiftCo c (FreshCo t p) = case toShiftCo c t of
    Refl -> FreshCo (shiftCo c t) (freshShift4 c p)

-- | 'freshShiftTy' for 'List Co'.
freshShiftCos :: forall x t. foreach (c :: Nat) -> FreshCos x t -> FreshCos (shiftVar c x) (shiftCos c t)
freshShiftCos c (FreshCos t p) = case toShiftCos c t of
    Refl -> FreshCos (shiftCos c t) (freshShiftList4 c p)

-- | 'freshShiftTy' for 'RCo'.
freshShiftRCo :: forall x t. foreach (c :: Nat) -> FreshRCo x t -> FreshRCo (shiftVar c x) (shiftRCo c t)
freshShiftRCo c (FreshRCo t p) = case toShiftRCo c t of
    Refl -> FreshRCo (shiftRCo c t) (freshShift4 c p)

-- | 'freshShiftTy' for 'RArg'.
freshShiftRArg :: forall x t. foreach (c :: Nat) -> FreshRArg x t -> FreshRArg (shiftVar c x) (shiftRArg c t)
freshShiftRArg c (FreshRArg t p) = case toShiftRArg c t of
    Refl -> FreshRArg (shiftRArg c t) (freshShift4 c p)

-- | 'freshShiftTy' for 'List RArg'.
freshShiftRArgs :: forall x t. foreach (c :: Nat) -> FreshRArgs x t -> FreshRArgs (shiftVar c x) (shiftRArgs c t)
freshShiftRArgs c (FreshRArgs t p) = case toShiftRArgs c t of
    Refl -> FreshRArgs (shiftRArgs c t) (freshShiftList4 c p)

-- | 'freshShiftTy' for 'SubMultCo'.
freshShiftSubMultCo :: forall x t. foreach (c :: Nat) -> FreshSubMultCo x t -> FreshSubMultCo (shiftVar c x) (shiftSubMultCo c t)
freshShiftSubMultCo c (FreshSubMultCo t p) = case toShiftSubMultCo c t of
    Refl -> FreshSubMultCo (shiftSubMultCo c t) (freshShift4 c p)

-- | 'freshShiftTy' for 'SizeOrdEv'.
freshShiftSizeOrd :: forall x t. foreach (c :: Nat) -> FreshSizeOrd x t -> FreshSizeOrd (shiftVar c x) (shiftSizeOrd c t)
freshShiftSizeOrd c (FreshSizeOrd t p) = case toShiftSizeOrd c t of
    Refl -> FreshSizeOrd (shiftSizeOrd c t) (freshShift4 c p)

-- | 'freshShiftTy' for 'SizeSubEv'.
freshShiftSizeSub :: forall x t. foreach (c :: Nat) -> FreshSizeSub x t -> FreshSizeSub (shiftVar c x) (shiftSizeSub c t)
freshShiftSizeSub c (FreshSizeSub t p) = case toShiftSizeSub c t of
    Refl -> FreshSizeSub (shiftSizeSub c t) (freshShift4 c p)

-- | 'freshShiftTy' for 'Expr'.
freshShiftE :: forall x t. foreach (c :: Nat) -> FreshE x t -> FreshE (shiftVar c x) (shiftE c t)
freshShiftE c (FreshE t p) = case toShiftE c t of
    Refl -> FreshE (shiftE c t) (freshShift4 c p)

-- | 'freshShiftTy' for 'List Expr'.
freshShiftEs :: forall x t. foreach (c :: Nat) -> FreshEs x t -> FreshEs (shiftVar c x) (shiftEs c t)
freshShiftEs c (FreshEs t p) = case toShiftEs c t of
    Refl -> FreshEs (shiftEs c t) (freshShiftList4 c p)

-- | 'freshIndepTy' for 'Kind'.
freshIndepK :: forall s s' c t. FreshK c t -> substKind c s t :~: substKind c s' t
freshIndepK (FreshK t p) = case fromSubstFreshK @c @s t p of
    Refl -> case fromSubstFreshK @c @s' t p of Refl -> Refl

-- | Substituting a variable that does not occur free does not depend on the replacement.
freshIndepTy :: forall s s' c t. FreshTy c t -> substTy c s t :~: substTy c s' t
freshIndepTy fr = case freshTyView fr of
    FreshTyView t p -> case fromSubstFreshTy @c @s t p of
        Refl -> case fromSubstFreshTy @c @s' t p of Refl -> Refl

-- | 'freshIndepTy' for 'List Ty'.
freshIndepTys :: forall s s' c t. FreshTys c t -> substTys c s t :~: substTys c s' t
freshIndepTys (FreshTys t p) = case fromSubstFreshTys @c @s t p of
    Refl -> case fromSubstFreshTys @c @s' t p of Refl -> Refl

-- | 'freshIndepTy' for 'Co'.
freshIndepCo :: forall s s' c t. FreshCo c t -> substCo c s t :~: substCo c s' t
freshIndepCo (FreshCo t p) = case fromSubstFreshCo @c @s t p of
    Refl -> case fromSubstFreshCo @c @s' t p of Refl -> Refl

-- | 'freshIndepTy' for 'List Co'.
freshIndepCos :: forall s s' c t. FreshCos c t -> substCos c s t :~: substCos c s' t
freshIndepCos (FreshCos t p) = case fromSubstFreshCos @c @s t p of
    Refl -> case fromSubstFreshCos @c @s' t p of Refl -> Refl

-- | 'freshIndepTy' for 'RCo'.
freshIndepRCo :: forall s s' c t. FreshRCo c t -> substRCo c s t :~: substRCo c s' t
freshIndepRCo (FreshRCo t p) = case fromSubstFreshRCo @c @s t p of
    Refl -> case fromSubstFreshRCo @c @s' t p of Refl -> Refl

-- | 'freshIndepTy' for 'RArg'.
freshIndepRArg :: forall s s' c t. FreshRArg c t -> substRArg c s t :~: substRArg c s' t
freshIndepRArg (FreshRArg t p) = case fromSubstFreshRArg @c @s t p of
    Refl -> case fromSubstFreshRArg @c @s' t p of Refl -> Refl

-- | 'freshIndepTy' for 'List RArg'.
freshIndepRArgs :: forall s s' c t. FreshRArgs c t -> substRArgs c s t :~: substRArgs c s' t
freshIndepRArgs (FreshRArgs t p) = case fromSubstFreshRArgs @c @s t p of
    Refl -> case fromSubstFreshRArgs @c @s' t p of Refl -> Refl

-- | 'freshIndepTy' for 'SubMultCo'.
freshIndepSubMultCo :: forall s s' c t. FreshSubMultCo c t -> substSubMultCo c s t :~: substSubMultCo c s' t
freshIndepSubMultCo (FreshSubMultCo t p) = case fromSubstFreshSubMultCo @c @s t p of
    Refl -> case fromSubstFreshSubMultCo @c @s' t p of Refl -> Refl

-- | 'freshIndepTy' for 'SizeOrdEv'.
freshIndepSizeOrd :: forall s s' c t. FreshSizeOrd c t -> substSizeOrd c s t :~: substSizeOrd c s' t
freshIndepSizeOrd (FreshSizeOrd t p) = case fromSubstFreshSizeOrd @c @s t p of
    Refl -> case fromSubstFreshSizeOrd @c @s' t p of Refl -> Refl

-- | 'freshIndepTy' for 'SizeSubEv'.
freshIndepSizeSub :: forall s s' c t. FreshSizeSub c t -> substSizeSub c s t :~: substSizeSub c s' t
freshIndepSizeSub (FreshSizeSub t p) = case fromSubstFreshSizeSub @c @s t p of
    Refl -> case fromSubstFreshSizeSub @c @s' t p of Refl -> Refl

-- | 'freshIndepTy' for 'Expr'.
freshIndepE :: forall s s' c t. FreshE c t -> substE c s t :~: substE c s' t
freshIndepE (FreshE t p) = case fromSubstFreshE @c @s t p of
    Refl -> case fromSubstFreshE @c @s' t p of Refl -> Refl

-- | 'freshIndepTy' for 'List Expr'.
freshIndepEs :: forall s s' c t. FreshEs c t -> substEs c s t :~: substEs c s' t
freshIndepEs (FreshEs t p) = case fromSubstFreshEs @c @s t p of
    Refl -> case fromSubstFreshEs @c @s' t p of Refl -> Refl

-- | 'freshShiftedTy' for 'Kind'.
freshShiftedK :: foreach (c :: Nat) (t :: Kind) -> FreshK c (shiftKind c t)
freshShiftedK c t = case toShiftK c t of
    Refl -> FreshK (shiftKind c t) (freshShifted4 c (toDescK t))

-- | A shifted type does not mention the cutoff variable.
freshShiftedTy :: foreach (c :: Nat) (t :: Ty) -> FreshTy c (shiftTy c t)
freshShiftedTy c t = case toShiftTy c t of
    Refl -> FreshTy (shiftTy c t) (freshShifted4 c (toDescTy t))

-- | 'freshShiftedTy' for 'List Ty'.
freshShiftedTys :: foreach (c :: Nat) (t :: List Ty) -> FreshTys c (shiftTys c t)
freshShiftedTys c t = case toShiftTys c t of
    Refl -> FreshTys (shiftTys c t) (freshShiftedList4 c (toDescTys t))

-- | 'freshShiftedTy' for 'Co'.
freshShiftedCo :: foreach (c :: Nat) (t :: Co) -> FreshCo c (shiftCo c t)
freshShiftedCo c t = case toShiftCo c t of
    Refl -> FreshCo (shiftCo c t) (freshShifted4 c (toDescCo t))

-- | 'freshShiftedTy' for 'List Co'.
freshShiftedCos :: foreach (c :: Nat) (t :: List Co) -> FreshCos c (shiftCos c t)
freshShiftedCos c t = case toShiftCos c t of
    Refl -> FreshCos (shiftCos c t) (freshShiftedList4 c (toDescCos t))

-- | 'freshShiftedTy' for 'RCo'.
freshShiftedRCo :: foreach (c :: Nat) (t :: RCo) -> FreshRCo c (shiftRCo c t)
freshShiftedRCo c t = case toShiftRCo c t of
    Refl -> FreshRCo (shiftRCo c t) (freshShifted4 c (toDescRCo t))

-- | 'freshShiftedTy' for 'RArg'.
freshShiftedRArg :: foreach (c :: Nat) (t :: RArg) -> FreshRArg c (shiftRArg c t)
freshShiftedRArg c t = case toShiftRArg c t of
    Refl -> FreshRArg (shiftRArg c t) (freshShifted4 c (toDescRArg t))

-- | 'freshShiftedTy' for 'List RArg'.
freshShiftedRArgs :: foreach (c :: Nat) (t :: List RArg) -> FreshRArgs c (shiftRArgs c t)
freshShiftedRArgs c t = case toShiftRArgs c t of
    Refl -> FreshRArgs (shiftRArgs c t) (freshShiftedList4 c (toDescRArgs t))

-- | 'freshShiftedTy' for 'SubMultCo'.
freshShiftedSubMultCo :: foreach (c :: Nat) (t :: SubMultCo) -> FreshSubMultCo c (shiftSubMultCo c t)
freshShiftedSubMultCo c t = case toShiftSubMultCo c t of
    Refl -> FreshSubMultCo (shiftSubMultCo c t) (freshShifted4 c (toDescSubMultCo t))

-- | 'freshShiftedTy' for 'SizeOrdEv'.
freshShiftedSizeOrd :: foreach (c :: Nat) (t :: SizeOrdEv) -> FreshSizeOrd c (shiftSizeOrd c t)
freshShiftedSizeOrd c t = case toShiftSizeOrd c t of
    Refl -> FreshSizeOrd (shiftSizeOrd c t) (freshShifted4 c (toDescSizeOrd t))

-- | 'freshShiftedTy' for 'SizeSubEv'.
freshShiftedSizeSub :: foreach (c :: Nat) (t :: SizeSubEv) -> FreshSizeSub c (shiftSizeSub c t)
freshShiftedSizeSub c t = case toShiftSizeSub c t of
    Refl -> FreshSizeSub (shiftSizeSub c t) (freshShifted4 c (toDescSizeSub t))

-- | 'freshShiftedTy' for 'Expr'.
freshShiftedE :: foreach (c :: Nat) (t :: Expr) -> FreshE c (shiftE c t)
freshShiftedE c t = case toShiftE c t of
    Refl -> FreshE (shiftE c t) (freshShifted4 c (toDescE t))

-- | 'freshShiftedTy' for 'List Expr'.
freshShiftedEs :: foreach (c :: Nat) (t :: List Expr) -> FreshEs c (shiftEs c t)
freshShiftedEs c t = case toShiftEs c t of
    Refl -> FreshEs (shiftEs c t) (freshShiftedList4 c (toDescEs t))

-- | 'freshSubstTy' for 'Kind'.
freshSubstK :: forall x s. foreach (c :: Nat) (t :: Kind) -> LTNat x c -> FreshRepl x s -> FreshK x t -> FreshK x (substKind c s t)
freshSubstK c t lt fr (FreshK _ p) = case toFreshRepl4 fr of
    FreshRepl4View s Refl Refl fr4 -> case toSubstK c s t of
        Refl -> FreshK (substKind c s t) (freshSubst4 c (toDescK t) lt fr4 p)

-- | A substitution above @x@ with replacements that do not mention @x@ keeps @x@ fresh.
freshSubstTy :: forall x s. foreach (c :: Nat) (t :: Ty) -> LTNat x c -> FreshRepl x s -> FreshTy x t -> FreshTy x (substTy c s t)
freshSubstTy c t lt fr frt = case freshTyView frt of
    FreshTyView _ p -> case toFreshRepl4 fr of
        FreshRepl4View s Refl Refl fr4 -> case toSubstTy c s t of
            Refl -> FreshTy (substTy c s t) (freshSubst4 c (toDescTy t) lt fr4 p)

-- | 'freshSubstTy' for 'List Ty'.
freshSubstTys :: forall x s. foreach (c :: Nat) (t :: List Ty) -> LTNat x c -> FreshRepl x s -> FreshTys x t -> FreshTys x (substTys c s t)
freshSubstTys c t lt fr (FreshTys _ p) = case toFreshRepl4 fr of
    FreshRepl4View s Refl Refl fr4 -> case toSubstTys c s t of
        Refl -> FreshTys (substTys c s t) (freshSubstList4 c (toDescTys t) lt fr4 p)

-- | 'freshSubstTy' for 'Co'.
freshSubstCo :: forall x s. foreach (c :: Nat) (t :: Co) -> LTNat x c -> FreshRepl x s -> FreshCo x t -> FreshCo x (substCo c s t)
freshSubstCo c t lt fr (FreshCo _ p) = case toFreshRepl4 fr of
    FreshRepl4View s Refl Refl fr4 -> case toSubstCo c s t of
        Refl -> FreshCo (substCo c s t) (freshSubst4 c (toDescCo t) lt fr4 p)

-- | 'freshSubstTy' for 'List Co'.
freshSubstCos :: forall x s. foreach (c :: Nat) (t :: List Co) -> LTNat x c -> FreshRepl x s -> FreshCos x t -> FreshCos x (substCos c s t)
freshSubstCos c t lt fr (FreshCos _ p) = case toFreshRepl4 fr of
    FreshRepl4View s Refl Refl fr4 -> case toSubstCos c s t of
        Refl -> FreshCos (substCos c s t) (freshSubstList4 c (toDescCos t) lt fr4 p)

-- | 'freshSubstTy' for 'RCo'.
freshSubstRCo :: forall x s. foreach (c :: Nat) (t :: RCo) -> LTNat x c -> FreshRepl x s -> FreshRCo x t -> FreshRCo x (substRCo c s t)
freshSubstRCo c t lt fr (FreshRCo _ p) = case toFreshRepl4 fr of
    FreshRepl4View s Refl Refl fr4 -> case toSubstRCo c s t of
        Refl -> FreshRCo (substRCo c s t) (freshSubst4 c (toDescRCo t) lt fr4 p)

-- | 'freshSubstTy' for 'RArg'.
freshSubstRArg :: forall x s. foreach (c :: Nat) (t :: RArg) -> LTNat x c -> FreshRepl x s -> FreshRArg x t -> FreshRArg x (substRArg c s t)
freshSubstRArg c t lt fr (FreshRArg _ p) = case toFreshRepl4 fr of
    FreshRepl4View s Refl Refl fr4 -> case toSubstRArg c s t of
        Refl -> FreshRArg (substRArg c s t) (freshSubst4 c (toDescRArg t) lt fr4 p)

-- | 'freshSubstTy' for 'List RArg'.
freshSubstRArgs :: forall x s. foreach (c :: Nat) (t :: List RArg) -> LTNat x c -> FreshRepl x s -> FreshRArgs x t -> FreshRArgs x (substRArgs c s t)
freshSubstRArgs c t lt fr (FreshRArgs _ p) = case toFreshRepl4 fr of
    FreshRepl4View s Refl Refl fr4 -> case toSubstRArgs c s t of
        Refl -> FreshRArgs (substRArgs c s t) (freshSubstList4 c (toDescRArgs t) lt fr4 p)

-- | 'freshSubstTy' for 'SubMultCo'.
freshSubstSubMultCo :: forall x s. foreach (c :: Nat) (t :: SubMultCo) -> LTNat x c -> FreshRepl x s -> FreshSubMultCo x t -> FreshSubMultCo x (substSubMultCo c s t)
freshSubstSubMultCo c t lt fr (FreshSubMultCo _ p) = case toFreshRepl4 fr of
    FreshRepl4View s Refl Refl fr4 -> case toSubstSubMultCo c s t of
        Refl -> FreshSubMultCo (substSubMultCo c s t) (freshSubst4 c (toDescSubMultCo t) lt fr4 p)

-- | 'freshSubstTy' for 'SizeOrdEv'.
freshSubstSizeOrd :: forall x s. foreach (c :: Nat) (t :: SizeOrdEv) -> LTNat x c -> FreshRepl x s -> FreshSizeOrd x t -> FreshSizeOrd x (substSizeOrd c s t)
freshSubstSizeOrd c t lt fr (FreshSizeOrd _ p) = case toFreshRepl4 fr of
    FreshRepl4View s Refl Refl fr4 -> case toSubstSizeOrd c s t of
        Refl -> FreshSizeOrd (substSizeOrd c s t) (freshSubst4 c (toDescSizeOrd t) lt fr4 p)

-- | 'freshSubstTy' for 'SizeSubEv'.
freshSubstSizeSub :: forall x s. foreach (c :: Nat) (t :: SizeSubEv) -> LTNat x c -> FreshRepl x s -> FreshSizeSub x t -> FreshSizeSub x (substSizeSub c s t)
freshSubstSizeSub c t lt fr (FreshSizeSub _ p) = case toFreshRepl4 fr of
    FreshRepl4View s Refl Refl fr4 -> case toSubstSizeSub c s t of
        Refl -> FreshSizeSub (substSizeSub c s t) (freshSubst4 c (toDescSizeSub t) lt fr4 p)

-- | 'freshSubstTy' for 'Expr'.
freshSubstE :: forall x s. foreach (c :: Nat) (t :: Expr) -> LTNat x c -> FreshRepl x s -> FreshE x t -> FreshE x (substE c s t)
freshSubstE c t lt fr (FreshE _ p) = case toFreshRepl4 fr of
    FreshRepl4View s Refl Refl fr4 -> case toSubstE c s t of
        Refl -> FreshE (substE c s t) (freshSubst4 c (toDescE t) lt fr4 p)

-- | 'freshSubstTy' for 'List Expr'.
freshSubstEs :: forall x s. foreach (c :: Nat) (t :: List Expr) -> LTNat x c -> FreshRepl x s -> FreshEs x t -> FreshEs x (substEs c s t)
freshSubstEs c t lt fr (FreshEs _ p) = case toFreshRepl4 fr of
    FreshRepl4View s Refl Refl fr4 -> case toSubstEs c s t of
        Refl -> FreshEs (substEs c s t) (freshSubstList4 c (toDescEs t) lt fr4 p)

-- | A freshness decision and the evidence for its Boolean result.
data FreshDecision (b :: Bool) (p :: Type) where
    ProvenFresh :: p -> FreshDecision True p
    Mentioned :: (p -> Void) -> FreshDecision False p

-- | Freshness of a variable index.
freshIndex :: Nat -> Nat -> Bool
freshIndex Zero Zero = False
freshIndex Zero (Succ _) = True
freshIndex (Succ _) Zero = True
freshIndex (Succ x) (Succ y) = freshIndex x y

-- | Decide a variable's freshness and retain its Boolean result.
indexDecision :: foreach (x :: Nat) (y :: Nat) -> FreshDecision (freshIndex x y) (Neq x y)
indexDecision Zero Zero = Mentioned neqIrrefl
indexDecision Zero (Succ _) = ProvenFresh (NeqLt ltZeroSucc)
indexDecision (Succ _) Zero = ProvenFresh (NeqGt ltZeroSucc)
indexDecision (Succ x) (Succ y) = case indexDecision x y of
    ProvenFresh (NeqLt p) -> ProvenFresh (NeqLt (LESucc p))
    ProvenFresh (NeqGt p) -> ProvenFresh (NeqGt (LESucc p))
    Mentioned refute -> Mentioned (\q -> refute (neqPred q))

-- | All the children of a constructor must be fresh.
freshBoth :: Bool -> Bool -> Bool
freshBoth False _ = False
freshBoth True b = b

{- Note [Direct boolean freshness flags]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'freshFlagK' through 'freshFlagEs' match directly on "DHCore.Dep.Syntax"
instead of delegating to 'freshFlag4' and 'toDesc*'. Downstream source tables
such as 'DHCore.Dep.Sig.galtTy' transitively reference 'freshFlagTy' through
'DHCore.Dep.Retained.mkRetFun'. Keeping the boolean tests directly over raw
syntax keeps the transitive source-table closure free of internal descriptor
datatypes ('Tm4', 'Arg4', 'VarSort', 'SynTag'), which downstream modules do
not import. 'freshFlagToDescK' through 'freshFlagToDescEs' bridge the direct
flags to 'freshFlag4' so every 'freshDecision*' still reuses 'freshDecision4'.
-}

-- | The free-variable test for 'Kind'.
freshFlagK :: Nat -> Kind -> Bool
freshFlagK _ KType = True
freshFlagK _ (KUnboxed _) = True
freshFlagK x (KTy a0) = freshFlagTy x a0
freshFlagK x (KFun a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagK x a1) (freshFlagK (Succ x) a2))
freshFlagK x (KCoFun a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagK (Succ x) a2))

-- | The free-variable test for 'Ty'.
freshFlagTy :: Nat -> Ty -> Bool
freshFlagTy x (TVar y) = freshIndex x y
freshFlagTy _ TMatchability = True
freshFlagTy _ TMultiplicity = True
freshFlagTy _ TMultOne = True
freshFlagTy _ TMultMany = True
freshFlagTy x (TMultMul a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagTy x a1)
freshFlagTy _ TSize = True
freshFlagTy _ TExtSize = True
freshFlagTy _ TSize0 = True
freshFlagTy x (TSizeUp a0) = freshFlagTy x a0
freshFlagTy x (TSolo a0) = freshFlagTy x a0
freshFlagTy x (TSizeMax a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagTy x a1)
freshFlagTy x (TSizeFin a0) = freshFlagTy x a0
freshFlagTy _ TSizeInfty = True
freshFlagTy x (TSizeLt _ a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagTy x a1)
freshFlagTy x (TSizeLe _ a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagTy x a1)
freshFlagTy x (TSizeSub a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagTy x a1)
freshFlagTy x (TDelayed _ a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagTy x a1)
freshFlagTy x (TSizeArr a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagTy x a1)
freshFlagTy x (THidden a0) = freshFlagE x a0
freshFlagTy x (TArr _ a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagTy x a2) (freshFlagTy x a3)))
freshFlagTy x (TAll _ a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagK x a1) (freshFlagTy (Succ x) a2))
freshFlagTy x (TExists _ a1 a2) = freshBoth (freshFlagK x a1) (freshFlagTy (Succ x) a2)
freshFlagTy x (TPi _ _ a1 a2 a3) = freshBoth (freshFlagTy x a1) (freshBoth (freshFlagTy x a2) (freshFlagTy (Succ x) a3))
freshFlagTy x (TCoArr a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagTy (Succ x) a2))
freshFlagTy x (TCoArrR a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagTy (Succ x) a2))
freshFlagTy _ (TCon _) = True
freshFlagTy x (TFam _ a1) = freshFlagTys x a1
freshFlagTy _ (TPrim _) = True
freshFlagTy x (TApp a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagTy x a1)
freshFlagTy x (TCast a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagKCo x a1)
freshFlagTy x (TCApp a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagCo x a1)
freshFlagTy x (TPro _ _ a2 a3) = freshBoth (freshFlagTys x a2) (freshFlagTys x a3)
freshFlagTy x (TTm a0) = freshFlagE x a0

-- | The free-variable test for 'List Ty'.
freshFlagTys :: Nat -> List Ty -> Bool
freshFlagTys _ [] = True
freshFlagTys x (a : as) = freshBoth (freshFlagTy x a) (freshFlagTys x as)

-- | The free-variable test for 'Co'.
freshFlagCo :: Nat -> Co -> Bool
freshFlagCo x (CoVar y) = freshIndex x y
freshFlagCo x (CoRefl a0) = freshFlagTy x a0
freshFlagCo x (CoSym a0) = freshFlagCo x a0
freshFlagCo x (CoTrans a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoCon _ a1) = freshFlagCos x a1
freshFlagCo x (CoFamily _ _ a2 a3) = freshBoth (freshFlagTys x a2) (freshFlagTys x a3)
freshFlagCo x (CoFamilyCong _ a1) = freshFlagCos x a1
freshFlagCo x (CoApp a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoCApp a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagCo x a1) (freshFlagCo x a2))
freshFlagCo x (CoAppL a0) = freshFlagCo x a0
freshFlagCo x (CoAppR a0) = freshFlagCo x a0
freshFlagCo x (CoPro _ _ a2 a3) = freshBoth (freshFlagTys x a2) (freshFlagCos x a3)
freshFlagCo x (CoStep a0 a1) = freshBoth (freshFlagE x a0) (freshFlagE x a1)
freshFlagCo x (CoNth _ a1) = freshFlagCo x a1
freshFlagCo x (CoCall a0 a1) = freshBoth (freshFlagE x a0) (freshFlagCos x a1)
freshFlagCo x (CoFunExt _ f g p) = freshBoth (freshFlagTy x f) (freshBoth (freshFlagTy x g) (freshFlagE x p))
freshFlagCo x (CoCase a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagCo x a1) (freshBoth (freshFlagCo x a2) (freshFlagCos x a3)))
freshFlagCo x (CoCaseR a0 a1 a2 a3 a4 a5 a6) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagCo x a1) (freshBoth (freshFlagCo x a2) (freshBoth (freshFlagCo x a3) (freshBoth (freshFlagCo x a4) (freshBoth (freshFlagCo x a5) (freshFlagCos x a6))))))
freshFlagCo x (CoFieldR _ _ a2 a3 a4 a5) = freshBoth (freshFlagTys x a2) (freshBoth (freshFlagRArgs x a3) (freshBoth (freshFlagEs x a4) (freshFlagRCo x a5)))
freshFlagCo x (CoCoArrL a0) = freshFlagRCo x a0
freshFlagCo x (CoCoArrR a0) = freshFlagRCo x a0
freshFlagCo x (CoKindDom a0) = freshFlagKCo x a0
freshFlagCo x (CoMultMul a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoSelMult a0) = freshFlagCo x a0
freshFlagCo x (CoSelMultR a0) = freshFlagRCo x a0
freshFlagCo x (CoSizeUp a0) = freshFlagCo x a0
freshFlagCo x (CoSizeUpDom a0) = freshFlagCo x a0
freshFlagCo x (CoSizeMax a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoSizeFin a0) = freshFlagCo x a0
freshFlagCo x (CoSizeFinDom a0) = freshFlagCo x a0
freshFlagCo x (CoSizeLt _ a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoSizeLe _ a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoSizeOrdL a0) = freshFlagCo x a0
freshFlagCo x (CoSizeOrdR a0) = freshFlagCo x a0
freshFlagCo x (CoSizeSub a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoSizeSubL a0) = freshFlagCo x a0
freshFlagCo x (CoSizeSubR a0) = freshFlagCo x a0
freshFlagCo x (CoDelayed _ a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoDelayedSize a0) = freshFlagRCo x a0
freshFlagCo x (CoDelayedFn a0) = freshFlagRCo x a0
freshFlagCo x (CoSizeArr a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoSizeArrDom a0) = freshFlagRCo x a0
freshFlagCo x (CoSizeArrCod a0) = freshFlagCo x a0
freshFlagCo x (CoArr _ a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagCo x a1) (freshBoth (freshFlagCo x a2) (freshFlagCo x a3)))
freshFlagCo x (CoAll _ a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagK x a1) (freshFlagCo (Succ x) a2))
freshFlagCo x (CoAllD _ a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagKCo x a1) (freshFlagCo (Succ x) a2))
freshFlagCo x (CoExists _ a1) = freshFlagCo x a1
freshFlagCo x (CoPi _ _ _ a2 a3 a4) = freshBoth (freshFlagTy x a2) (freshBoth (freshFlagTy x a3) (freshFlagCo (Succ x) a4))
freshFlagCo x (CoPiD _ _ _ a2 a3 a4) = freshBoth (freshFlagCo x a2) (freshBoth (freshFlagCo x a3) (freshFlagCo (Succ x) a4))
freshFlagCo x (CoCoArr a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagCo x a1) (freshFlagCo (Succ x) a2))
freshFlagCo x (CoPiDom a0) = freshFlagCo x a0
freshFlagCo x (CoDom a0) = freshFlagCo x a0
freshFlagCo x (CoCod a0) = freshFlagCo x a0
freshFlagCo x (CoInst a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoInstR a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoCoInst a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagCo x a1) (freshFlagCo x a2))
freshFlagCo x (CoGRefl a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagCo x a1)
freshFlagCo x (CoGReflFun a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagKCo x a1)
freshFlagCo x (CoLam _ a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagCo x a1) (freshFlagCo (Succ x) a2))
freshFlagCo x (CoLamR _ _ _ a2 a3 a4) = freshBoth (freshFlagTy x a2) (freshBoth (freshFlagCo x a3) (freshFlagCo (Succ x) a4))
freshFlagCo x (CoTLam _ a0 a1) = freshBoth (freshFlagKCo x a0) (freshFlagCo (Succ x) a1)
freshFlagCo x (CoCoLam a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagCo x a1) (freshFlagCo (Succ x) a2))
freshFlagCo x (CoFix a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo (Succ x) a1)
freshFlagCo x (CoLet a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagCo x a1) (freshBoth (freshFlagCo x a2) (freshFlagCo (Succ x) a3)))
freshFlagCo x (CoAbsurd a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagCo x a1) (freshFlagCo x a2))

-- | The free-variable test for 'List Co'.
freshFlagCos :: Nat -> List Co -> Bool
freshFlagCos _ [] = True
freshFlagCos x (a : as) = freshBoth (freshFlagCo x a) (freshFlagCos x as)

-- | The free-variable test for 'KCo'.
freshFlagKCo :: Nat -> KCo -> Bool
freshFlagKCo x (KCoRefl a0) = freshFlagK x a0
freshFlagKCo x (KCoSym a0) = freshFlagKCo x a0
freshFlagKCo x (KCoTrans a0 a1) = freshBoth (freshFlagKCo x a0) (freshFlagKCo x a1)
freshFlagKCo x (KCoTy a0) = freshFlagCo x a0
freshFlagKCo x (KCoFunK a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagKCo x a1) (freshFlagKCo (Succ x) a2))
freshFlagKCo x (KCoCoFun a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagCo x a1) (freshFlagKCo (Succ x) a2))
freshFlagKCo x (KCoAllDom a0) = freshFlagRCo x a0

-- | The free-variable test for 'RCo'.
freshFlagRCo :: Nat -> RCo -> Bool
freshFlagRCo x (RCoVar y) = freshIndex x y
freshFlagRCo x (RCoRefl a0) = freshFlagTy x a0
freshFlagRCo x (RCoReplay a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagE x a2) (freshFlagE x a3)))
freshFlagRCo x (RCoPackPush a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagE x a2) (freshFlagRCo x a3)))
freshFlagRCo x (RCoSym a0) = freshFlagRCo x a0
freshFlagRCo x (RCoTrans a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagRCo x a1)
freshFlagRCo x (RCoSub a0) = freshFlagCo x a0
freshFlagRCo x (RCoNew _ a1) = freshFlagTys x a1
freshFlagRCo x (RCoArr _ a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagCo x a1) (freshBoth (freshFlagRCo x a2) (freshFlagRCo x a3)))
freshFlagRCo x (RCoAll _ a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagK x a1) (freshFlagRCo (Succ x) a2))
freshFlagRCo x (RCoAllD _ a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagKCo x a1) (freshFlagRCo (Succ x) a2))
freshFlagRCo x (RCoExists _ a1) = freshFlagRCo x a1
freshFlagRCo x (RCoPi _ _ _ a2 a3 a4) = freshBoth (freshFlagTy x a2) (freshBoth (freshFlagTy x a3) (freshFlagRCo (Succ x) a4))
freshFlagRCo x (RCoPiD _ _ _ a2 a3 a4) = freshBoth (freshFlagCo x a2) (freshBoth (freshFlagCo x a3) (freshFlagRCo (Succ x) a4))
freshFlagRCo x (RCoCon _ a1) = freshFlagRArgs x a1
freshFlagRCo x (RCoApp a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagCo x a1)
freshFlagRCo x (RCoDom a0) = freshFlagRCo x a0
freshFlagRCo x (RCoSoloField a0) = freshFlagRCo x a0
freshFlagRCo x (RCoCod a0) = freshFlagRCo x a0
freshFlagRCo x (RCoInst a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagTy x a1)
freshFlagRCo x (RCoInstK a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagTy x a1)
freshFlagRCo x (RCoInstArr a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagTy x a1)
freshFlagRCo x (RCoFunDom a0) = freshFlagRCo x a0
freshFlagRCo x (RCoFunInst a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagE x a1)
freshFlagRCo x (RCoPiDom a0) = freshFlagRCo x a0
freshFlagRCo x (RCoInstR a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagE x a1)
freshFlagRCo x (RCoCoInst a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagCo x a1)
freshFlagRCo x (RCoRCoArrL a0) = freshFlagRCo x a0
freshFlagRCo x (RCoRCoArrR a0) = freshFlagRCo x a0
freshFlagRCo x (RCoRCoInst a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagRCo x a1)
freshFlagRCo x (RCoField _ _ a2 a3 a4 a5) = freshBoth (freshFlagTys x a2) (freshBoth (freshFlagRArgs x a3) (freshBoth (freshFlagEs x a4) (freshFlagRCo x a5)))
freshFlagRCo x (RCoSizeArr a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagRCo x a1)
freshFlagRCo x (RCoSizeArrCod a0) = freshFlagRCo x a0

-- | The free-variable test for 'RArg'.
freshFlagRArg :: Nat -> RArg -> Bool
freshFlagRArg x (RANom a0) = freshFlagCo x a0
freshFlagRArg x (RARep a0) = freshFlagRCo x a0
freshFlagRArg x (RAPhant a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagTy x a1)
freshFlagRArg x (RASizeOrd a0) = freshFlagSizeOrd x a0
freshFlagRArg x (RASizeSub a0) = freshFlagSizeSub x a0

-- | The free-variable test for 'List RArg'.
freshFlagRArgs :: Nat -> List RArg -> Bool
freshFlagRArgs _ [] = True
freshFlagRArgs x (a : as) = freshBoth (freshFlagRArg x a) (freshFlagRArgs x as)

-- | The free-variable test for 'SubMultCo'.
freshFlagSubMultCo :: Nat -> SubMultCo -> Bool
freshFlagSubMultCo x (SMCoRefl a0) = freshFlagTy x a0
freshFlagSubMultCo x (SMCoOne _ a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagTy x a2) (freshFlagTy x a3)))
freshFlagSubMultCo x (SMCoArr _ a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagSubMultCo x a2) (freshFlagSubMultCo x a3)))
freshFlagSubMultCo x (SMCoAll _ a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagK x a1) (freshFlagSubMultCo (Succ x) a2))
freshFlagSubMultCo x (SMCoPi _ _ a1 a2 a3) = freshBoth (freshFlagTy x a1) (freshBoth (freshFlagTy x a2) (freshFlagSubMultCo (Succ x) a3))
freshFlagSubMultCo x (SMCoTrans a0 a1) = freshBoth (freshFlagSubMultCo x a0) (freshFlagSubMultCo x a1)

-- | The free-variable test for 'SizeOrdEv'.
freshFlagSizeOrd :: Nat -> SizeOrdEv -> Bool
freshFlagSizeOrd x (SOrdVar y) = freshIndex x y
freshFlagSizeOrd x (SOrdCast a0 a1 a2) = freshBoth (freshFlagSizeOrd x a0) (freshBoth (freshFlagCo x a1) (freshFlagCo x a2))
freshFlagSizeOrd x (SOrdReflLe _ a0) = freshFlagTy x a0
freshFlagSizeOrd x (SOrdZeroLe a0) = freshFlagTy x a0
freshFlagSizeOrd x (SOrdUpLt a0) = freshFlagTy x a0
freshFlagSizeOrd x (SOrdTransLe _ a0 a1) = freshBoth (freshFlagSizeOrd x a0) (freshFlagSizeOrd x a1)
freshFlagSizeOrd x (SOrdTransLt _ a0 a1) = freshBoth (freshFlagSizeOrd x a0) (freshFlagSizeOrd x a1)
freshFlagSizeOrd x (SOrdTransLtLe _ a0 a1) = freshBoth (freshFlagSizeOrd x a0) (freshFlagSizeOrd x a1)
freshFlagSizeOrd x (SOrdTransLeLt _ a0 a1) = freshBoth (freshFlagSizeOrd x a0) (freshFlagSizeOrd x a1)
freshFlagSizeOrd x (SOrdLtToLe a0) = freshFlagSizeOrd x a0
freshFlagSizeOrd x (SOrdUpMonoLe a0) = freshFlagSizeOrd x a0
freshFlagSizeOrd x (SOrdUpMonoLt a0) = freshFlagSizeOrd x a0
freshFlagSizeOrd x (SOrdLtUp a0) = freshFlagSizeOrd x a0
freshFlagSizeOrd x (SOrdUpLe a0) = freshFlagSizeOrd x a0
freshFlagSizeOrd x (SOrdMaxL a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagTy x a1)
freshFlagSizeOrd x (SOrdMaxR a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagTy x a1)
freshFlagSizeOrd x (SOrdMaxLubLe a0 a1) = freshBoth (freshFlagSizeOrd x a0) (freshFlagSizeOrd x a1)
freshFlagSizeOrd x (SOrdMaxLubLt _ a0 a1) = freshBoth (freshFlagSizeOrd x a0) (freshFlagSizeOrd x a1)
freshFlagSizeOrd x (SOrdFinInf a0) = freshFlagTy x a0
freshFlagSizeOrd x (SOrdLeInf a0) = freshFlagTy x a0
freshFlagSizeOrd x (SOrdExtZeroLe a0) = freshFlagTy x a0
freshFlagSizeOrd x (SOrdFinMonoLe a0) = freshFlagSizeOrd x a0
freshFlagSizeOrd x (SOrdFinUnpackLe a0) = freshFlagSizeOrd x a0
freshFlagSizeOrd x (SOrdFinLt a0) = freshFlagSizeOrd x a0
freshFlagSizeOrd x (SOrdFinUnpackLt a0) = freshFlagSizeOrd x a0
freshFlagSizeOrd x (SOrdExtLtToLe a0) = freshFlagSizeOrd x a0
freshFlagSizeOrd x (SOrdExtUpLe a0) = freshFlagSizeOrd x a0
freshFlagSizeOrd x (SOrdExtLtToUpLe a0) = freshFlagSizeOrd x a0
freshFlagSizeOrd x (SOrdExtMaxLubLe a0 a1) = freshBoth (freshFlagSizeOrd x a0) (freshFlagSizeOrd x a1)

-- | The free-variable test for 'SizeSubEv'.
freshFlagSizeSub :: Nat -> SizeSubEv -> Bool
freshFlagSizeSub x (SSubVar y) = freshIndex x y
freshFlagSizeSub x (SubCast a0 a1) = freshBoth (freshFlagSizeSub x a0) (freshFlagCo x a1)
freshFlagSizeSub x (SubRefl a0) = freshFlagTy x a0
freshFlagSizeSub x (SubTrans a0 a1) = freshBoth (freshFlagSizeSub x a0) (freshFlagSizeSub x a1)
freshFlagSizeSub x (SubFun _ a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagSizeSub x a2) (freshFlagSizeSub x a3)))
freshFlagSizeSub x (SubDelay _ a0 a1 a2 a3 a4 a5) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagTy x a2) (freshBoth (freshFlagTy x a3) (freshBoth (freshFlagSizeOrd x a4) (freshFlagSizeSub (Succ (Succ x)) a5)))))

-- | The free-variable test for 'Expr'.
freshFlagE :: Nat -> Expr -> Bool
freshFlagE x (EVar y) = freshIndex x y
freshFlagE _ (EMatch _) = True
freshFlagE _ EMultOne = True
freshFlagE _ EMultMany = True
freshFlagE x (EMultMul a0 a1) = freshBoth (freshFlagE x a0) (freshFlagE x a1)
freshFlagE _ ESize0 = True
freshFlagE x (ESizeUp a0) = freshFlagE x a0
freshFlagE x (ESolo a0) = freshFlagE x a0
freshFlagE x (ESizeMax a0 a1) = freshBoth (freshFlagE x a0) (freshFlagE x a1)
freshFlagE x (ESizeFin a0) = freshFlagE x a0
freshFlagE _ ESizeInfty = True
freshFlagE x (ELam _ a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagE (Succ x) a2))
freshFlagE x (ELamR _ _ a1 a2 a3) = freshBoth (freshFlagTy x a1) (freshBoth (freshFlagTy x a2) (freshFlagE (Succ x) a3))
freshFlagE x (EIntAdd _ a0 a1) = freshBoth (freshFlagE x a0) (freshFlagE x a1)
freshFlagE x (EApp a0 a1) = freshBoth (freshFlagE x a0) (freshFlagE x a1)
freshFlagE x (ECaseSolo a0 a1) = freshBoth (freshFlagE x a0) (freshFlagE x a1)
freshFlagE x (ETLam _ a0 a1) = freshBoth (freshFlagK x a0) (freshFlagE (Succ x) a1)
freshFlagE x (ETApp a0 a1) = freshBoth (freshFlagE x a0) (freshFlagTy x a1)
freshFlagE x (ECoLam a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagE (Succ x) a2))
freshFlagE x (ECoLamR a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagE (Succ x) a2))
freshFlagE x (EPack a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagE x a2))
freshFlagE x (EUnpack a0 a1 a2 a3 a4) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagE x a2) (freshBoth (freshFlagTy x a3) (freshFlagE (Succ (Succ x)) a4))))
freshFlagE x (EObservedCase a0 a1 a2 a3 a4) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshBoth (freshFlagE x a2) (freshBoth (freshFlagTy x a3) (freshFlagEs (Succ (Succ x)) a4))))
freshFlagE x (EObservedField a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshFlagE x a2))
freshFlagE x (EPrivateField a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshFlagE x a2))
freshFlagE x (EUnpackNested a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshBoth (freshFlagTy x a2) (freshFlagEs (Succ (Succ x)) a3)))
freshFlagE x (EUnpackCase a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshBoth (freshFlagTy x a2) (freshFlagEs (Succ x) a3)))
freshFlagE x (EUnpackPack a0 a1 a2 a3 a4) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagTy x a2) (freshBoth (freshFlagE x a3) (freshFlagE (Succ (Succ x)) a4))))
freshFlagE x (ECoApp a0 a1) = freshBoth (freshFlagE x a0) (freshFlagCo x a1)
freshFlagE x (ECoAppR a0 a1) = freshBoth (freshFlagE x a0) (freshFlagRCo x a1)
freshFlagE x (ECast a0 a1) = freshBoth (freshFlagE x a0) (freshFlagCo x a1)
freshFlagE x (ECastR a0 a1) = freshBoth (freshFlagE x a0) (freshFlagRCo x a1)
freshFlagE x (ESubMult a0 a1) = freshBoth (freshFlagE x a0) (freshFlagSubMultCo x a1)
freshFlagE x (ESizeOrdLam a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagE (Succ x) a1)
freshFlagE x (ESizeSubLam a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagE (Succ x) a2))
freshFlagE x (ESizeOrdApp a0 a1) = freshBoth (freshFlagE x a0) (freshFlagSizeOrd x a1)
freshFlagE x (ESizeSubApp a0 a1) = freshBoth (freshFlagE x a0) (freshFlagSizeSub x a1)
freshFlagE x (EDelay _ a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagE x a2))
freshFlagE x (EForce a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagSizeOrd x a1) (freshFlagE x a2))
freshFlagE x (ECoerceSize a0 a1) = freshBoth (freshFlagE x a0) (freshFlagSizeSub x a1)
freshFlagE x (ECon _ _ a2 _ a4 a5 a6) = freshBoth (freshFlagTys x a2) (freshBoth (freshFlagTys x a4) (freshBoth (freshFlagRArgs x a5) (freshFlagEs x a6)))
freshFlagE x (ECaseLit a0 a1 _ a3 a4) = freshBoth (freshFlagE x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagEs (Succ x) a3) (freshFlagE (Succ x) a4)))
freshFlagE x (ECase a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshBoth (freshFlagTy x a2) (freshFlagEs x a3)))
freshFlagE x (ECaseMatch a0 a1 a2 a3) = freshBoth (freshFlagE x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagE x a2) (freshFlagE x a3)))
freshFlagE x (ECaseR a0 a1 a2 a3 a4 a5) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagE x a2) (freshBoth (freshFlagCo x a3) (freshBoth (freshFlagTy x a4) (freshFlagEs x a5)))))
freshFlagE x (ELet a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagE x a2) (freshFlagE (Succ x) a3)))
freshFlagE x (EFix a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagE (Succ x) a1)
freshFlagE _ (ELit _) = True
freshFlagE x (ETy a0) = freshFlagTy x a0
freshFlagE x (EAbsurd a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagCo x a1)

-- | The free-variable test for 'List Expr'.
freshFlagEs :: Nat -> List Expr -> Bool
freshFlagEs _ [] = True
freshFlagEs x (a : as) = freshBoth (freshFlagE x a) (freshFlagEs x as)

freshIndexEq :: foreach (x :: Nat) (y :: Nat) -> freshIndex x y :~: freshIndex4 x y
freshIndexEq Zero Zero = Refl
freshIndexEq Zero (Succ _) = Refl
freshIndexEq (Succ _) Zero = Refl
freshIndexEq (Succ x) (Succ y) = freshIndexEq x y

freshBothEq :: foreach (a :: Bool) (b :: Bool) -> freshBoth a b :~: freshBoth4 a b
freshBothEq False _ = Refl
freshBothEq True _ = Refl

freshBoth4True :: foreach (b :: Bool) -> freshBoth4 b True :~: b
freshBoth4True False = Refl
freshBoth4True True = Refl

freshFlagToDescK :: foreach (x :: Nat) (t :: Kind) -> freshFlagK x t :~: freshFlag4 x (toDescK t)
freshFlagToDescK _ KType = Refl
freshFlagToDescK _ (KUnboxed _) = Refl
freshFlagToDescK x (KTy a0) = case freshFlagToDescTy x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a0)) of Refl -> Refl
freshFlagToDescK x (KFun a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescK x a1 of Refl -> case freshFlagToDescK (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescK a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescK a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescK a2))) of Refl -> Refl
freshFlagToDescK x (KCoFun a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescK (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescK a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescK a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescK a2))) of Refl -> Refl

freshFlagToDescTy :: foreach (x :: Nat) (t :: Ty) -> freshFlagTy x t :~: freshFlag4 x (toDescTy t)
freshFlagToDescTy x (TVar y) = freshIndexEq x y
freshFlagToDescTy _ TMatchability = Refl
freshFlagToDescTy _ TMultiplicity = Refl
freshFlagToDescTy _ TMultOne = Refl
freshFlagToDescTy _ TMultMany = Refl
freshFlagToDescTy x (TMultMul a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescTy _ TSize = Refl
freshFlagToDescTy _ TExtSize = Refl
freshFlagToDescTy _ TSize0 = Refl
freshFlagToDescTy x (TSizeUp a0) = case freshFlagToDescTy x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a0)) of Refl -> Refl
freshFlagToDescTy x (TSolo a0) = case freshFlagToDescTy x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a0)) of Refl -> Refl
freshFlagToDescTy x (TSizeMax a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescTy x (TSizeFin a0) = case freshFlagToDescTy x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a0)) of Refl -> Refl
freshFlagToDescTy _ TSizeInfty = Refl
freshFlagToDescTy x (TSizeLt _ a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescTy x (TSizeLe _ a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescTy x (TSizeSub a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescTy x (TDelayed _ a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescTy x (TSizeArr a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescTy x (THidden a0) = case freshFlagToDescE x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a0)) of Refl -> Refl
freshFlagToDescTy x (TArr _ a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescTy x a3 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshFlag4 x (toDescTy a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlag4 x (toDescTy a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlag4 x (toDescTy a3)))) of Refl -> Refl
freshFlagToDescTy x (TAll _ a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescK x a1 of Refl -> case freshFlagToDescTy (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescTy a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescTy a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescTy a2))) of Refl -> Refl
freshFlagToDescTy x (TExists _ a1 a2) = case freshFlagToDescK x a1 of Refl -> case freshFlagToDescTy (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescTy a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescTy a2)) of Refl -> Refl
freshFlagToDescTy x (TPi _ _ a1 a2 a3) = case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescTy (Succ x) a3 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescTy a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshFlag4 (Succ x) (toDescTy a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlag4 (Succ x) (toDescTy a3))) of Refl -> Refl
freshFlagToDescTy x (TCoArr a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescTy (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescTy a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescTy a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescTy a2))) of Refl -> Refl
freshFlagToDescTy x (TCoArrR a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescTy (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescTy a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescTy a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescTy a2))) of Refl -> Refl
freshFlagToDescTy _ (TCon _) = Refl
freshFlagToDescTy x (TFam _ a1) = case freshFlagToDescTys x a1 of Refl -> case freshBoth4True (freshFlagList4 x (toDescTys a1)) of Refl -> Refl
freshFlagToDescTy _ (TPrim _) = Refl
freshFlagToDescTy x (TApp a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescTy x (TCast a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescKCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescKCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescKCo a1)) of Refl -> Refl
freshFlagToDescTy x (TCApp a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescTy x (TPro _ _ a2 a3) = case freshFlagToDescTys x a2 of Refl -> case freshFlagToDescTys x a3 of Refl -> case freshBoth4True (freshFlagList4 x (toDescTys a3)) of Refl -> case freshBothEq (freshFlagList4 x (toDescTys a2)) (freshFlagList4 x (toDescTys a3)) of Refl -> Refl
freshFlagToDescTy x (TTm a0) = case freshFlagToDescE x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a0)) of Refl -> Refl

freshFlagToDescTys :: foreach (x :: Nat) (t :: List Ty) -> freshFlagTys x t :~: freshFlagList4 x (toDescTys t)
freshFlagToDescTys _ [] = Refl
freshFlagToDescTys x (a : as) = case freshFlagToDescTy x a of Refl -> case freshFlagToDescTys x as of Refl -> freshBothEq (freshFlag4 x (toDescTy a)) (freshFlagList4 x (toDescTys as))

freshFlagToDescCo :: foreach (x :: Nat) (t :: Co) -> freshFlagCo x t :~: freshFlag4 x (toDescCo t)
freshFlagToDescCo x (CoVar y) = freshIndexEq x y
freshFlagToDescCo x (CoRefl a0) = case freshFlagToDescTy x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a0)) of Refl -> Refl
freshFlagToDescCo x (CoSym a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoTrans a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoCon _ a1) = case freshFlagToDescCos x a1 of Refl -> case freshBoth4True (freshFlagList4 x (toDescCos a1)) of Refl -> Refl
freshFlagToDescCo x (CoFamily _ _ a2 a3) = case freshFlagToDescTys x a2 of Refl -> case freshFlagToDescTys x a3 of Refl -> case freshBoth4True (freshFlagList4 x (toDescTys a3)) of Refl -> case freshBothEq (freshFlagList4 x (toDescTys a2)) (freshFlagList4 x (toDescTys a3)) of Refl -> Refl
freshFlagToDescCo x (CoFamilyCong _ a1) = case freshFlagToDescCos x a1 of Refl -> case freshBoth4True (freshFlagList4 x (toDescCos a1)) of Refl -> Refl
freshFlagToDescCo x (CoApp a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoCApp a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshFlag4 x (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshFlag4 x (toDescCo a2))) of Refl -> Refl
freshFlagToDescCo x (CoAppL a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoAppR a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoPro _ _ a2 a3) = case freshFlagToDescTys x a2 of Refl -> case freshFlagToDescCos x a3 of Refl -> case freshBoth4True (freshFlagList4 x (toDescCos a3)) of Refl -> case freshBothEq (freshFlagList4 x (toDescTys a2)) (freshFlagList4 x (toDescCos a3)) of Refl -> Refl
freshFlagToDescCo x (CoStep a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescE a1)) of Refl -> Refl
freshFlagToDescCo x (CoNth _ a1) = case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoCall a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescCos x a1 of Refl -> case freshBoth4True (freshFlagList4 x (toDescCos a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlagList4 x (toDescCos a1)) of Refl -> Refl
freshFlagToDescCo x (CoFunExt _ f g p) = case freshFlagToDescTy x f of
    Refl -> case freshFlagToDescTy x g of
        Refl -> case freshFlagToDescE x p of
            Refl -> case freshBoth4True (freshFlag4 x (toDescE p)) of
                Refl -> case freshBothEq (freshFlag4 x (toDescTy g)) (freshFlag4 x (toDescE p)) of
                    Refl -> case freshBothEq (freshFlag4 x (toDescTy f)) (freshBoth4 (freshFlag4 x (toDescTy g)) (freshFlag4 x (toDescE p))) of
                        Refl -> Refl
freshFlagToDescCo x (CoCase a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo x a2 of Refl -> case freshFlagToDescCos x a3 of Refl -> case freshBoth4True (freshFlagList4 x (toDescCos a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a2)) (freshFlagList4 x (toDescCos a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshBoth4 (freshFlag4 x (toDescCo a2)) (freshFlagList4 x (toDescCos a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshBoth4 (freshFlag4 x (toDescCo a2)) (freshFlagList4 x (toDescCos a3)))) of Refl -> Refl
freshFlagToDescCo x (CoCaseR a0 a1 a2 a3 a4 a5 a6) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo x a2 of Refl -> case freshFlagToDescCo x a3 of Refl -> case freshFlagToDescCo x a4 of Refl -> case freshFlagToDescCo x a5 of Refl -> case freshFlagToDescCos x a6 of Refl -> case freshBoth4True (freshFlagList4 x (toDescCos a6)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a5)) (freshFlagList4 x (toDescCos a6)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a4)) (freshBoth4 (freshFlag4 x (toDescCo a5)) (freshFlagList4 x (toDescCos a6))) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a3)) (freshBoth4 (freshFlag4 x (toDescCo a4)) (freshBoth4 (freshFlag4 x (toDescCo a5)) (freshFlagList4 x (toDescCos a6)))) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a2)) (freshBoth4 (freshFlag4 x (toDescCo a3)) (freshBoth4 (freshFlag4 x (toDescCo a4)) (freshBoth4 (freshFlag4 x (toDescCo a5)) (freshFlagList4 x (toDescCos a6))))) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshBoth4 (freshFlag4 x (toDescCo a2)) (freshBoth4 (freshFlag4 x (toDescCo a3)) (freshBoth4 (freshFlag4 x (toDescCo a4)) (freshBoth4 (freshFlag4 x (toDescCo a5)) (freshFlagList4 x (toDescCos a6)))))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshBoth4 (freshFlag4 x (toDescCo a2)) (freshBoth4 (freshFlag4 x (toDescCo a3)) (freshBoth4 (freshFlag4 x (toDescCo a4)) (freshBoth4 (freshFlag4 x (toDescCo a5)) (freshFlagList4 x (toDescCos a6))))))) of Refl -> Refl
freshFlagToDescCo x (CoFieldR _ _ a2 a3 a4 a5) = case freshFlagToDescTys x a2 of Refl -> case freshFlagToDescRArgs x a3 of Refl -> case freshFlagToDescEs x a4 of Refl -> case freshFlagToDescRCo x a5 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a5)) of Refl -> case freshBothEq (freshFlagList4 x (toDescEs a4)) (freshFlag4 x (toDescRCo a5)) of Refl -> case freshBothEq (freshFlagList4 x (toDescRArgs a3)) (freshBoth4 (freshFlagList4 x (toDescEs a4)) (freshFlag4 x (toDescRCo a5))) of Refl -> case freshBothEq (freshFlagList4 x (toDescTys a2)) (freshBoth4 (freshFlagList4 x (toDescRArgs a3)) (freshBoth4 (freshFlagList4 x (toDescEs a4)) (freshFlag4 x (toDescRCo a5)))) of Refl -> Refl
freshFlagToDescCo x (CoCoArrL a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoCoArrR a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoKindDom a0) = case freshFlagToDescKCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescKCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoMultMul a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoSelMult a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoSelMultR a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoSizeUp a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoSizeUpDom a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoSizeMax a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoSizeFin a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoSizeFinDom a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoSizeLt _ a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoSizeLe _ a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoSizeOrdL a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoSizeOrdR a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoSizeSub a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoSizeSubL a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoSizeSubR a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoDelayed _ a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoDelayedSize a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoDelayedFn a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoSizeArr a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoSizeArrDom a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoSizeArrCod a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoArr _ a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo x a2 of Refl -> case freshFlagToDescCo x a3 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a2)) (freshFlag4 x (toDescCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshBoth4 (freshFlag4 x (toDescCo a2)) (freshFlag4 x (toDescCo a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshBoth4 (freshFlag4 x (toDescCo a2)) (freshFlag4 x (toDescCo a3)))) of Refl -> Refl
freshFlagToDescCo x (CoAll _ a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescK x a1 of Refl -> case freshFlagToDescCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescCo a2))) of Refl -> Refl
freshFlagToDescCo x (CoAllD _ a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescKCo x a1 of Refl -> case freshFlagToDescCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescKCo a1)) (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescKCo a1)) (freshFlag4 (Succ x) (toDescCo a2))) of Refl -> Refl
freshFlagToDescCo x (CoExists _ a1) = case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoPi _ _ _ a2 a3 a4) = case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescTy x a3 of Refl -> case freshFlagToDescCo (Succ x) a4 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a3)) (freshFlag4 (Succ x) (toDescCo a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshFlag4 (Succ x) (toDescCo a4))) of Refl -> Refl
freshFlagToDescCo x (CoPiD _ _ _ a2 a3 a4) = case freshFlagToDescCo x a2 of Refl -> case freshFlagToDescCo x a3 of Refl -> case freshFlagToDescCo (Succ x) a4 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a3)) (freshFlag4 (Succ x) (toDescCo a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a2)) (freshBoth4 (freshFlag4 x (toDescCo a3)) (freshFlag4 (Succ x) (toDescCo a4))) of Refl -> Refl
freshFlagToDescCo x (CoCoArr a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshFlag4 (Succ x) (toDescCo a2))) of Refl -> Refl
freshFlagToDescCo x (CoPiDom a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoDom a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoCod a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoInst a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoInstR a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoCoInst a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshFlag4 x (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshFlag4 x (toDescCo a2))) of Refl -> Refl
freshFlagToDescCo x (CoGRefl a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoGReflFun a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescKCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescKCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescKCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoLam _ a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshFlag4 (Succ x) (toDescCo a2))) of Refl -> Refl
freshFlagToDescCo x (CoLamR _ _ _ a2 a3 a4) = case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescCo x a3 of Refl -> case freshFlagToDescCo (Succ x) a4 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a3)) (freshFlag4 (Succ x) (toDescCo a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshBoth4 (freshFlag4 x (toDescCo a3)) (freshFlag4 (Succ x) (toDescCo a4))) of Refl -> Refl
freshFlagToDescCo x (CoTLam _ a0 a1) = case freshFlagToDescKCo x a0 of Refl -> case freshFlagToDescCo (Succ x) a1 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescKCo a0)) (freshFlag4 (Succ x) (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoCoLam a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshFlag4 (Succ x) (toDescCo a2))) of Refl -> Refl
freshFlagToDescCo x (CoFix a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo (Succ x) a1 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 (Succ x) (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoLet a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo x a2 of Refl -> case freshFlagToDescCo (Succ x) a3 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a2)) (freshFlag4 (Succ x) (toDescCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshBoth4 (freshFlag4 x (toDescCo a2)) (freshFlag4 (Succ x) (toDescCo a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshBoth4 (freshFlag4 x (toDescCo a2)) (freshFlag4 (Succ x) (toDescCo a3)))) of Refl -> Refl
freshFlagToDescCo x (CoAbsurd a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshFlag4 x (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshFlag4 x (toDescCo a2))) of Refl -> Refl

freshFlagToDescCos :: foreach (x :: Nat) (t :: List Co) -> freshFlagCos x t :~: freshFlagList4 x (toDescCos t)
freshFlagToDescCos _ [] = Refl
freshFlagToDescCos x (a : as) = case freshFlagToDescCo x a of Refl -> case freshFlagToDescCos x as of Refl -> freshBothEq (freshFlag4 x (toDescCo a)) (freshFlagList4 x (toDescCos as))

freshFlagToDescKCo :: foreach (x :: Nat) (t :: KCo) -> freshFlagKCo x t :~: freshFlag4 x (toDescKCo t)
freshFlagToDescKCo x (KCoRefl a0) = case freshFlagToDescK x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescK a0)) of Refl -> Refl
freshFlagToDescKCo x (KCoSym a0) = case freshFlagToDescKCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescKCo a0)) of Refl -> Refl
freshFlagToDescKCo x (KCoTrans a0 a1) = case freshFlagToDescKCo x a0 of Refl -> case freshFlagToDescKCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescKCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescKCo a0)) (freshFlag4 x (toDescKCo a1)) of Refl -> Refl
freshFlagToDescKCo x (KCoTy a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescKCo x (KCoFunK a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescKCo x a1 of Refl -> case freshFlagToDescKCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescKCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescKCo a1)) (freshFlag4 (Succ x) (toDescKCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescKCo a1)) (freshFlag4 (Succ x) (toDescKCo a2))) of Refl -> Refl
freshFlagToDescKCo x (KCoCoFun a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescKCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescKCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshFlag4 (Succ x) (toDescKCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshFlag4 (Succ x) (toDescKCo a2))) of Refl -> Refl
freshFlagToDescKCo x (KCoAllDom a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl

freshFlagToDescRCo :: foreach (x :: Nat) (t :: RCo) -> freshFlagRCo x t :~: freshFlag4 x (toDescRCo t)
freshFlagToDescRCo x (RCoVar y) = freshIndexEq x y
freshFlagToDescRCo x (RCoRefl a0) = case freshFlagToDescTy x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a0)) of Refl -> Refl
freshFlagToDescRCo x (RCoReplay a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshFlagToDescE x a3 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a2)) (freshFlag4 x (toDescE a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshFlag4 x (toDescE a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshFlag4 x (toDescE a3)))) of Refl -> Refl
freshFlagToDescRCo x (RCoPackPush a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshFlagToDescRCo x a3 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a2)) (freshFlag4 x (toDescRCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshFlag4 x (toDescRCo a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshFlag4 x (toDescRCo a3)))) of Refl -> Refl
freshFlagToDescRCo x (RCoSym a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescRCo x (RCoTrans a0 a1) = case freshFlagToDescRCo x a0 of Refl -> case freshFlagToDescRCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescRCo a0)) (freshFlag4 x (toDescRCo a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoSub a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescRCo x (RCoNew _ a1) = case freshFlagToDescTys x a1 of Refl -> case freshBoth4True (freshFlagList4 x (toDescTys a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoArr _ a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescRCo x a2 of Refl -> case freshFlagToDescRCo x a3 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescRCo a2)) (freshFlag4 x (toDescRCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshBoth4 (freshFlag4 x (toDescRCo a2)) (freshFlag4 x (toDescRCo a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshBoth4 (freshFlag4 x (toDescRCo a2)) (freshFlag4 x (toDescRCo a3)))) of Refl -> Refl
freshFlagToDescRCo x (RCoAll _ a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescK x a1 of Refl -> case freshFlagToDescRCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescRCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescRCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescRCo a2))) of Refl -> Refl
freshFlagToDescRCo x (RCoAllD _ a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescKCo x a1 of Refl -> case freshFlagToDescRCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescRCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescKCo a1)) (freshFlag4 (Succ x) (toDescRCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescKCo a1)) (freshFlag4 (Succ x) (toDescRCo a2))) of Refl -> Refl
freshFlagToDescRCo x (RCoExists _ a1) = case freshFlagToDescRCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoPi _ _ _ a2 a3 a4) = case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescTy x a3 of Refl -> case freshFlagToDescRCo (Succ x) a4 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescRCo a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a3)) (freshFlag4 (Succ x) (toDescRCo a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshFlag4 (Succ x) (toDescRCo a4))) of Refl -> Refl
freshFlagToDescRCo x (RCoPiD _ _ _ a2 a3 a4) = case freshFlagToDescCo x a2 of Refl -> case freshFlagToDescCo x a3 of Refl -> case freshFlagToDescRCo (Succ x) a4 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescRCo a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a3)) (freshFlag4 (Succ x) (toDescRCo a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a2)) (freshBoth4 (freshFlag4 x (toDescCo a3)) (freshFlag4 (Succ x) (toDescRCo a4))) of Refl -> Refl
freshFlagToDescRCo x (RCoCon _ a1) = case freshFlagToDescRArgs x a1 of Refl -> case freshBoth4True (freshFlagList4 x (toDescRArgs a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoApp a0 a1) = case freshFlagToDescRCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescRCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoDom a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescRCo x (RCoSoloField a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescRCo x (RCoCod a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescRCo x (RCoInst a0 a1) = case freshFlagToDescRCo x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescRCo a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoInstK a0 a1) = case freshFlagToDescRCo x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescRCo a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoInstArr a0 a1) = case freshFlagToDescRCo x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescRCo a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoFunDom a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescRCo x (RCoFunInst a0 a1) = case freshFlagToDescRCo x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescRCo a0)) (freshFlag4 x (toDescE a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoPiDom a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescRCo x (RCoInstR a0 a1) = case freshFlagToDescRCo x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescRCo a0)) (freshFlag4 x (toDescE a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoCoInst a0 a1) = case freshFlagToDescRCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescRCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoRCoArrL a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescRCo x (RCoRCoArrR a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescRCo x (RCoRCoInst a0 a1) = case freshFlagToDescRCo x a0 of Refl -> case freshFlagToDescRCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescRCo a0)) (freshFlag4 x (toDescRCo a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoField _ _ a2 a3 a4 a5) = case freshFlagToDescTys x a2 of Refl -> case freshFlagToDescRArgs x a3 of Refl -> case freshFlagToDescEs x a4 of Refl -> case freshFlagToDescRCo x a5 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a5)) of Refl -> case freshBothEq (freshFlagList4 x (toDescEs a4)) (freshFlag4 x (toDescRCo a5)) of Refl -> case freshBothEq (freshFlagList4 x (toDescRArgs a3)) (freshBoth4 (freshFlagList4 x (toDescEs a4)) (freshFlag4 x (toDescRCo a5))) of Refl -> case freshBothEq (freshFlagList4 x (toDescTys a2)) (freshBoth4 (freshFlagList4 x (toDescRArgs a3)) (freshBoth4 (freshFlagList4 x (toDescEs a4)) (freshFlag4 x (toDescRCo a5)))) of Refl -> Refl
freshFlagToDescRCo x (RCoSizeArr a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescRCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 x (toDescRCo a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoSizeArrCod a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl

freshFlagToDescRArg :: foreach (x :: Nat) (t :: RArg) -> freshFlagRArg x t :~: freshFlag4 x (toDescRArg t)
freshFlagToDescRArg x (RANom a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescRArg x (RARep a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescRArg x (RAPhant a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescRArg x (RASizeOrd a0) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a0)) of Refl -> Refl
freshFlagToDescRArg x (RASizeSub a0) = case freshFlagToDescSizeSub x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeSub a0)) of Refl -> Refl

freshFlagToDescRArgs :: foreach (x :: Nat) (t :: List RArg) -> freshFlagRArgs x t :~: freshFlagList4 x (toDescRArgs t)
freshFlagToDescRArgs _ [] = Refl
freshFlagToDescRArgs x (a : as) = case freshFlagToDescRArg x a of Refl -> case freshFlagToDescRArgs x as of Refl -> freshBothEq (freshFlag4 x (toDescRArg a)) (freshFlagList4 x (toDescRArgs as))

freshFlagToDescSubMultCo :: foreach (x :: Nat) (t :: SubMultCo) -> freshFlagSubMultCo x t :~: freshFlag4 x (toDescSubMultCo t)
freshFlagToDescSubMultCo x (SMCoRefl a0) = case freshFlagToDescTy x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a0)) of Refl -> Refl
freshFlagToDescSubMultCo x (SMCoOne _ a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescTy x a3 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshFlag4 x (toDescTy a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlag4 x (toDescTy a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlag4 x (toDescTy a3)))) of Refl -> Refl
freshFlagToDescSubMultCo x (SMCoArr _ a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescSubMultCo x a2 of Refl -> case freshFlagToDescSubMultCo x a3 of Refl -> case freshBoth4True (freshFlag4 x (toDescSubMultCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescSubMultCo a2)) (freshFlag4 x (toDescSubMultCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescSubMultCo a2)) (freshFlag4 x (toDescSubMultCo a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescSubMultCo a2)) (freshFlag4 x (toDescSubMultCo a3)))) of Refl -> Refl
freshFlagToDescSubMultCo x (SMCoAll _ a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescK x a1 of Refl -> case freshFlagToDescSubMultCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescSubMultCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescSubMultCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescSubMultCo a2))) of Refl -> Refl
freshFlagToDescSubMultCo x (SMCoPi _ _ a1 a2 a3) = case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescSubMultCo (Succ x) a3 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescSubMultCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshFlag4 (Succ x) (toDescSubMultCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlag4 (Succ x) (toDescSubMultCo a3))) of Refl -> Refl
freshFlagToDescSubMultCo x (SMCoTrans a0 a1) = case freshFlagToDescSubMultCo x a0 of Refl -> case freshFlagToDescSubMultCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescSubMultCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescSubMultCo a0)) (freshFlag4 x (toDescSubMultCo a1)) of Refl -> Refl

freshFlagToDescSizeOrd :: foreach (x :: Nat) (t :: SizeOrdEv) -> freshFlagSizeOrd x t :~: freshFlag4 x (toDescSizeOrd t)
freshFlagToDescSizeOrd x (SOrdVar y) = freshIndexEq x y
freshFlagToDescSizeOrd x (SOrdCast a0 a1 a2) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshFlag4 x (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescSizeOrd a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshFlag4 x (toDescCo a2))) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdReflLe _ a0) = case freshFlagToDescTy x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdZeroLe a0) = case freshFlagToDescTy x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdUpLt a0) = case freshFlagToDescTy x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdTransLe _ a0 a1) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshFlagToDescSizeOrd x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescSizeOrd a0)) (freshFlag4 x (toDescSizeOrd a1)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdTransLt _ a0 a1) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshFlagToDescSizeOrd x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescSizeOrd a0)) (freshFlag4 x (toDescSizeOrd a1)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdTransLtLe _ a0 a1) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshFlagToDescSizeOrd x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescSizeOrd a0)) (freshFlag4 x (toDescSizeOrd a1)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdTransLeLt _ a0 a1) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshFlagToDescSizeOrd x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescSizeOrd a0)) (freshFlag4 x (toDescSizeOrd a1)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdLtToLe a0) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdUpMonoLe a0) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdUpMonoLt a0) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdLtUp a0) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdUpLe a0) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdMaxL a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdMaxR a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdMaxLubLe a0 a1) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshFlagToDescSizeOrd x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescSizeOrd a0)) (freshFlag4 x (toDescSizeOrd a1)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdMaxLubLt _ a0 a1) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshFlagToDescSizeOrd x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescSizeOrd a0)) (freshFlag4 x (toDescSizeOrd a1)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdFinInf a0) = case freshFlagToDescTy x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdLeInf a0) = case freshFlagToDescTy x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdExtZeroLe a0) = case freshFlagToDescTy x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdFinMonoLe a0) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdFinUnpackLe a0) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdFinLt a0) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdFinUnpackLt a0) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdExtLtToLe a0) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdExtUpLe a0) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdExtLtToUpLe a0) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a0)) of Refl -> Refl
freshFlagToDescSizeOrd x (SOrdExtMaxLubLe a0 a1) = case freshFlagToDescSizeOrd x a0 of Refl -> case freshFlagToDescSizeOrd x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescSizeOrd a0)) (freshFlag4 x (toDescSizeOrd a1)) of Refl -> Refl

freshFlagToDescSizeSub :: foreach (x :: Nat) (t :: SizeSubEv) -> freshFlagSizeSub x t :~: freshFlag4 x (toDescSizeSub t)
freshFlagToDescSizeSub x (SSubVar y) = freshIndexEq x y
freshFlagToDescSizeSub x (SubCast a0 a1) = case freshFlagToDescSizeSub x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescSizeSub a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescSizeSub x (SubRefl a0) = case freshFlagToDescTy x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a0)) of Refl -> Refl
freshFlagToDescSizeSub x (SubTrans a0 a1) = case freshFlagToDescSizeSub x a0 of Refl -> case freshFlagToDescSizeSub x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeSub a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescSizeSub a0)) (freshFlag4 x (toDescSizeSub a1)) of Refl -> Refl
freshFlagToDescSizeSub x (SubFun _ a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescSizeSub x a2 of Refl -> case freshFlagToDescSizeSub x a3 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeSub a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescSizeSub a2)) (freshFlag4 x (toDescSizeSub a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescSizeSub a2)) (freshFlag4 x (toDescSizeSub a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescSizeSub a2)) (freshFlag4 x (toDescSizeSub a3)))) of Refl -> Refl
freshFlagToDescSizeSub x (SubDelay _ a0 a1 a2 a3 a4 a5) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescTy x a3 of Refl -> case freshFlagToDescSizeOrd x a4 of Refl -> case freshFlagToDescSizeSub (Succ (Succ x)) a5 of Refl -> case freshBoth4True (freshFlag4 (Succ (Succ x)) (toDescSizeSub a5)) of Refl -> case freshBothEq (freshFlag4 x (toDescSizeOrd a4)) (freshFlag4 (Succ (Succ x)) (toDescSizeSub a5)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a3)) (freshBoth4 (freshFlag4 x (toDescSizeOrd a4)) (freshFlag4 (Succ (Succ x)) (toDescSizeSub a5))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshBoth4 (freshFlag4 x (toDescSizeOrd a4)) (freshFlag4 (Succ (Succ x)) (toDescSizeSub a5)))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshBoth4 (freshFlag4 x (toDescSizeOrd a4)) (freshFlag4 (Succ (Succ x)) (toDescSizeSub a5))))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshBoth4 (freshFlag4 x (toDescSizeOrd a4)) (freshFlag4 (Succ (Succ x)) (toDescSizeSub a5)))))) of Refl -> Refl

freshFlagToDescE :: foreach (x :: Nat) (t :: Expr) -> freshFlagE x t :~: freshFlag4 x (toDescE t)
freshFlagToDescE x (EVar y) = freshIndexEq x y
freshFlagToDescE _ (EMatch _) = Refl
freshFlagToDescE _ EMultOne = Refl
freshFlagToDescE _ EMultMany = Refl
freshFlagToDescE x (EMultMul a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescE a1)) of Refl -> Refl
freshFlagToDescE _ ESize0 = Refl
freshFlagToDescE x (ESizeUp a0) = case freshFlagToDescE x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a0)) of Refl -> Refl
freshFlagToDescE x (ESolo a0) = case freshFlagToDescE x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a0)) of Refl -> Refl
freshFlagToDescE x (ESizeMax a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescE a1)) of Refl -> Refl
freshFlagToDescE x (ESizeFin a0) = case freshFlagToDescE x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a0)) of Refl -> Refl
freshFlagToDescE _ ESizeInfty = Refl
freshFlagToDescE x (ELam _ a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescE a2))) of Refl -> Refl
freshFlagToDescE x (ELamR _ _ a1 a2 a3) = case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescE (Succ x) a3 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshFlag4 (Succ x) (toDescE a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlag4 (Succ x) (toDescE a3))) of Refl -> Refl
freshFlagToDescE x (EIntAdd _ a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescE a1)) of Refl -> Refl
freshFlagToDescE x (EApp a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescE a1)) of Refl -> Refl
freshFlagToDescE x (ECaseSolo a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescE a1)) of Refl -> Refl
freshFlagToDescE x (ETLam _ a0 a1) = case freshFlagToDescK x a0 of Refl -> case freshFlagToDescE (Succ x) a1 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescK a0)) (freshFlag4 (Succ x) (toDescE a1)) of Refl -> Refl
freshFlagToDescE x (ETApp a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescE x (ECoLam a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescE a2))) of Refl -> Refl
freshFlagToDescE x (ECoLamR a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescE a2))) of Refl -> Refl
freshFlagToDescE x (EPack a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshFlag4 x (toDescE a2))) of Refl -> Refl
freshFlagToDescE x (EUnpack a0 a1 a2 a3 a4) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshFlagToDescTy x a3 of Refl -> case freshFlagToDescE (Succ (Succ x)) a4 of Refl -> case freshBoth4True (freshFlag4 (Succ (Succ x)) (toDescE a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a3)) (freshFlag4 (Succ (Succ x)) (toDescE a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshFlag4 (Succ (Succ x)) (toDescE a4))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshFlag4 (Succ (Succ x)) (toDescE a4)))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshFlag4 (Succ (Succ x)) (toDescE a4))))) of Refl -> Refl
freshFlagToDescE x (EObservedCase a0 a1 a2 a3 a4) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshFlagToDescTy x a3 of Refl -> case freshFlagToDescEs (Succ (Succ x)) a4 of Refl -> case freshBoth4True (freshFlagList4 (Succ (Succ x)) (toDescEs a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a3)) (freshFlagList4 (Succ (Succ x)) (toDescEs a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshFlagList4 (Succ (Succ x)) (toDescEs a4))) of Refl -> case freshBothEq (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshFlagList4 (Succ (Succ x)) (toDescEs a4)))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshFlagList4 (Succ (Succ x)) (toDescEs a4))))) of Refl -> Refl
freshFlagToDescE x (EObservedField a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a1)) (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescE a1)) (freshFlag4 x (toDescE a2))) of Refl -> Refl
freshFlagToDescE x (EPrivateField a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a1)) (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescE a1)) (freshFlag4 x (toDescE a2))) of Refl -> Refl
freshFlagToDescE x (EUnpackNested a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescEs (Succ (Succ x)) a3 of Refl -> case freshBoth4True (freshFlagList4 (Succ (Succ x)) (toDescEs a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshFlagList4 (Succ (Succ x)) (toDescEs a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlagList4 (Succ (Succ x)) (toDescEs a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlagList4 (Succ (Succ x)) (toDescEs a3)))) of Refl -> Refl
freshFlagToDescE x (EUnpackCase a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescEs (Succ x) a3 of Refl -> case freshBoth4True (freshFlagList4 (Succ x) (toDescEs a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshFlagList4 (Succ x) (toDescEs a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlagList4 (Succ x) (toDescEs a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlagList4 (Succ x) (toDescEs a3)))) of Refl -> Refl
freshFlagToDescE x (EUnpackPack a0 a1 a2 a3 a4) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescE x a3 of Refl -> case freshFlagToDescE (Succ (Succ x)) a4 of Refl -> case freshBoth4True (freshFlag4 (Succ (Succ x)) (toDescE a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a3)) (freshFlag4 (Succ (Succ x)) (toDescE a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshBoth4 (freshFlag4 x (toDescE a3)) (freshFlag4 (Succ (Succ x)) (toDescE a4))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshBoth4 (freshFlag4 x (toDescE a3)) (freshFlag4 (Succ (Succ x)) (toDescE a4)))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshBoth4 (freshFlag4 x (toDescE a3)) (freshFlag4 (Succ (Succ x)) (toDescE a4))))) of Refl -> Refl
freshFlagToDescE x (ECoApp a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescE x (ECoAppR a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescRCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescRCo a1)) of Refl -> Refl
freshFlagToDescE x (ECast a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescE x (ECastR a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescRCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescRCo a1)) of Refl -> Refl
freshFlagToDescE x (ESubMult a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescSubMultCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescSubMultCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescSubMultCo a1)) of Refl -> Refl
freshFlagToDescE x (ESizeOrdLam a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE (Succ x) a1 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 (Succ x) (toDescE a1)) of Refl -> Refl
freshFlagToDescE x (ESizeSubLam a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescE a2))) of Refl -> Refl
freshFlagToDescE x (ESizeOrdApp a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescSizeOrd x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeOrd a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescSizeOrd a1)) of Refl -> Refl
freshFlagToDescE x (ESizeSubApp a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescSizeSub x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeSub a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescSizeSub a1)) of Refl -> Refl
freshFlagToDescE x (EDelay _ a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshFlag4 x (toDescE a2))) of Refl -> Refl
freshFlagToDescE x (EForce a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescSizeOrd x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescSizeOrd a1)) (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescSizeOrd a1)) (freshFlag4 x (toDescE a2))) of Refl -> Refl
freshFlagToDescE x (ECoerceSize a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescSizeSub x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescSizeSub a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescSizeSub a1)) of Refl -> Refl
freshFlagToDescE x (ECon _ _ a2 _ a4 a5 a6) = case freshFlagToDescTys x a2 of Refl -> case freshFlagToDescTys x a4 of Refl -> case freshFlagToDescRArgs x a5 of Refl -> case freshFlagToDescEs x a6 of Refl -> case freshBoth4True (freshFlagList4 x (toDescEs a6)) of Refl -> case freshBothEq (freshFlagList4 x (toDescRArgs a5)) (freshFlagList4 x (toDescEs a6)) of Refl -> case freshBothEq (freshFlagList4 x (toDescTys a4)) (freshBoth4 (freshFlagList4 x (toDescRArgs a5)) (freshFlagList4 x (toDescEs a6))) of Refl -> case freshBothEq (freshFlagList4 x (toDescTys a2)) (freshBoth4 (freshFlagList4 x (toDescTys a4)) (freshBoth4 (freshFlagList4 x (toDescRArgs a5)) (freshFlagList4 x (toDescEs a6)))) of Refl -> Refl
freshFlagToDescE x (ECaseLit a0 a1 _ a3 a4) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescEs (Succ x) a3 of Refl -> case freshFlagToDescE (Succ x) a4 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a4)) of Refl -> case freshBothEq (freshFlagList4 (Succ x) (toDescEs a3)) (freshFlag4 (Succ x) (toDescE a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlagList4 (Succ x) (toDescEs a3)) (freshFlag4 (Succ x) (toDescE a4))) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlagList4 (Succ x) (toDescEs a3)) (freshFlag4 (Succ x) (toDescE a4)))) of Refl -> Refl
freshFlagToDescE x (ECase a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescEs x a3 of Refl -> case freshBoth4True (freshFlagList4 x (toDescEs a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshFlagList4 x (toDescEs a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlagList4 x (toDescEs a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlagList4 x (toDescEs a3)))) of Refl -> Refl
freshFlagToDescE x (ECaseMatch a0 a1 a2 a3) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshFlagToDescE x a3 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a2)) (freshFlag4 x (toDescE a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshFlag4 x (toDescE a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshFlag4 x (toDescE a3)))) of Refl -> Refl
freshFlagToDescE x (ECaseR a0 a1 a2 a3 a4 a5) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshFlagToDescCo x a3 of Refl -> case freshFlagToDescTy x a4 of Refl -> case freshFlagToDescEs x a5 of Refl -> case freshBoth4True (freshFlagList4 x (toDescEs a5)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a4)) (freshFlagList4 x (toDescEs a5)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a3)) (freshBoth4 (freshFlag4 x (toDescTy a4)) (freshFlagList4 x (toDescEs a5))) of Refl -> case freshBothEq (freshFlag4 x (toDescE a2)) (freshBoth4 (freshFlag4 x (toDescCo a3)) (freshBoth4 (freshFlag4 x (toDescTy a4)) (freshFlagList4 x (toDescEs a5)))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshBoth4 (freshFlag4 x (toDescCo a3)) (freshBoth4 (freshFlag4 x (toDescTy a4)) (freshFlagList4 x (toDescEs a5))))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshBoth4 (freshFlag4 x (toDescCo a3)) (freshBoth4 (freshFlag4 x (toDescTy a4)) (freshFlagList4 x (toDescEs a5)))))) of Refl -> Refl
freshFlagToDescE x (ELet a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshFlagToDescE (Succ x) a3 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a2)) (freshFlag4 (Succ x) (toDescE a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshFlag4 (Succ x) (toDescE a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshFlag4 (Succ x) (toDescE a3)))) of Refl -> Refl
freshFlagToDescE x (EFix a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE (Succ x) a1 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 (Succ x) (toDescE a1)) of Refl -> Refl
freshFlagToDescE _ (ELit _) = Refl
freshFlagToDescE x (ETy a0) = case freshFlagToDescTy x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a0)) of Refl -> Refl
freshFlagToDescE x (EAbsurd a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl

freshFlagToDescEs :: foreach (x :: Nat) (t :: List Expr) -> freshFlagEs x t :~: freshFlagList4 x (toDescEs t)
freshFlagToDescEs _ [] = Refl
freshFlagToDescEs x (a : as) = case freshFlagToDescE x a of Refl -> case freshFlagToDescEs x as of Refl -> freshBothEq (freshFlag4 x (toDescE a)) (freshFlagList4 x (toDescEs as))

-- | Decide freshness and retain its Boolean result for 'Kind'.
freshDecisionK :: foreach (x :: Nat) (t :: Kind) -> FreshDecision (freshFlagK x t) (FreshK x t)
freshDecisionK x t = case freshFlagToDescK x t of
    Refl -> case freshDecision4 x (toDescK t) of
        FreshYes4 p -> ProvenFresh (FreshK t p)
        FreshNo4 refute -> Mentioned (\(FreshK _ p) -> refute p)

-- | Decide whether an index is fresh in 'Kind'.
freshDecK :: foreach (x :: Nat) (t :: Kind) -> Maybe (FreshK x t)
freshDecK x t = case freshDecisionK x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

freshDecisionTyFrom :: foreach (x :: Nat) (t :: Ty) (b :: Bool) -> freshFlagTy x t :~: b -> FreshDecision b (FreshTy x t)
freshDecisionTyFrom x t True eq = ProvenFresh (FreshTyFlag x t eq)
freshDecisionTyFrom x t False eq = Mentioned (refuteFreshTy x t eq)

-- | Decide freshness and retain its Boolean result for 'Ty'.
freshDecisionTy :: foreach (x :: Nat) (t :: Ty) -> FreshDecision (freshFlagTy x t) (FreshTy x t)
freshDecisionTy x t = freshDecisionTyFrom x t (freshFlagTy x t) Refl

freshDecTyFrom :: foreach (x :: Nat) (t :: Ty) (b :: Bool) -> freshFlagTy x t :~: b -> Maybe (FreshTy x t)
freshDecTyFrom x t True eq = Just (FreshTyFlag x t eq)
freshDecTyFrom _ _ False _ = Nothing

-- | Decide whether an index is fresh in 'Ty'.
freshDecTy :: foreach (x :: Nat) (t :: Ty) -> Maybe (FreshTy x t)
freshDecTy x t = freshDecTyFrom x t (freshFlagTy x t) Refl

-- | Decide freshness and retain its Boolean result for 'List Ty'.
freshDecisionTys :: foreach (x :: Nat) (t :: List Ty) -> FreshDecision (freshFlagTys x t) (FreshTys x t)
freshDecisionTys x t = case freshFlagToDescTys x t of
    Refl -> case freshDecisionList4 x (toDescTys t) of
        FreshYes4 p -> ProvenFresh (FreshTys t p)
        FreshNo4 refute -> Mentioned (\(FreshTys _ p) -> refute p)

-- | Decide whether an index is fresh in 'List Ty'.
freshDecTys :: foreach (x :: Nat) (t :: List Ty) -> Maybe (FreshTys x t)
freshDecTys x t = case freshDecisionTys x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for 'Co'.
freshDecisionCo :: foreach (x :: Nat) (t :: Co) -> FreshDecision (freshFlagCo x t) (FreshCo x t)
freshDecisionCo x t = case freshFlagToDescCo x t of
    Refl -> case freshDecision4 x (toDescCo t) of
        FreshYes4 p -> ProvenFresh (FreshCo t p)
        FreshNo4 refute -> Mentioned (\(FreshCo _ p) -> refute p)

-- | Decide whether an index is fresh in 'Co'.
freshDecCo :: foreach (x :: Nat) (t :: Co) -> Maybe (FreshCo x t)
freshDecCo x t = case freshDecisionCo x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for 'List Co'.
freshDecisionCos :: foreach (x :: Nat) (t :: List Co) -> FreshDecision (freshFlagCos x t) (FreshCos x t)
freshDecisionCos x t = case freshFlagToDescCos x t of
    Refl -> case freshDecisionList4 x (toDescCos t) of
        FreshYes4 p -> ProvenFresh (FreshCos t p)
        FreshNo4 refute -> Mentioned (\(FreshCos _ p) -> refute p)

-- | Decide whether an index is fresh in 'List Co'.
freshDecCos :: foreach (x :: Nat) (t :: List Co) -> Maybe (FreshCos x t)
freshDecCos x t = case freshDecisionCos x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for 'RCo'.
freshDecisionRCo :: foreach (x :: Nat) (t :: RCo) -> FreshDecision (freshFlagRCo x t) (FreshRCo x t)
freshDecisionRCo x t = case freshFlagToDescRCo x t of
    Refl -> case freshDecision4 x (toDescRCo t) of
        FreshYes4 p -> ProvenFresh (FreshRCo t p)
        FreshNo4 refute -> Mentioned (\(FreshRCo _ p) -> refute p)

-- | Decide whether an index is fresh in 'RCo'.
freshDecRCo :: foreach (x :: Nat) (t :: RCo) -> Maybe (FreshRCo x t)
freshDecRCo x t = case freshDecisionRCo x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for 'RArg'.
freshDecisionRArg :: foreach (x :: Nat) (t :: RArg) -> FreshDecision (freshFlagRArg x t) (FreshRArg x t)
freshDecisionRArg x t = case freshFlagToDescRArg x t of
    Refl -> case freshDecision4 x (toDescRArg t) of
        FreshYes4 p -> ProvenFresh (FreshRArg t p)
        FreshNo4 refute -> Mentioned (\(FreshRArg _ p) -> refute p)

-- | Decide whether an index is fresh in 'RArg'.
freshDecRArg :: foreach (x :: Nat) (t :: RArg) -> Maybe (FreshRArg x t)
freshDecRArg x t = case freshDecisionRArg x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for 'List RArg'.
freshDecisionRArgs :: foreach (x :: Nat) (t :: List RArg) -> FreshDecision (freshFlagRArgs x t) (FreshRArgs x t)
freshDecisionRArgs x t = case freshFlagToDescRArgs x t of
    Refl -> case freshDecisionList4 x (toDescRArgs t) of
        FreshYes4 p -> ProvenFresh (FreshRArgs t p)
        FreshNo4 refute -> Mentioned (\(FreshRArgs _ p) -> refute p)

-- | Decide whether an index is fresh in 'List RArg'.
freshDecRArgs :: foreach (x :: Nat) (t :: List RArg) -> Maybe (FreshRArgs x t)
freshDecRArgs x t = case freshDecisionRArgs x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for 'SubMultCo'.
freshDecisionSubMultCo :: foreach (x :: Nat) (t :: SubMultCo) -> FreshDecision (freshFlagSubMultCo x t) (FreshSubMultCo x t)
freshDecisionSubMultCo x t = case freshFlagToDescSubMultCo x t of
    Refl -> case freshDecision4 x (toDescSubMultCo t) of
        FreshYes4 p -> ProvenFresh (FreshSubMultCo t p)
        FreshNo4 refute -> Mentioned (\(FreshSubMultCo _ p) -> refute p)

-- | Decide whether an index is fresh in 'SubMultCo'.
freshDecSubMultCo :: foreach (x :: Nat) (t :: SubMultCo) -> Maybe (FreshSubMultCo x t)
freshDecSubMultCo x t = case freshDecisionSubMultCo x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for 'SizeOrdEv'.
freshDecisionSizeOrd :: foreach (x :: Nat) (t :: SizeOrdEv) -> FreshDecision (freshFlagSizeOrd x t) (FreshSizeOrd x t)
freshDecisionSizeOrd x t = case freshFlagToDescSizeOrd x t of
    Refl -> case freshDecision4 x (toDescSizeOrd t) of
        FreshYes4 p -> ProvenFresh (FreshSizeOrd t p)
        FreshNo4 refute -> Mentioned (\(FreshSizeOrd _ p) -> refute p)

-- | Decide whether an index is fresh in 'SizeOrdEv'.
freshDecSizeOrd :: foreach (x :: Nat) (t :: SizeOrdEv) -> Maybe (FreshSizeOrd x t)
freshDecSizeOrd x t = case freshDecisionSizeOrd x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for 'SizeSubEv'.
freshDecisionSizeSub :: foreach (x :: Nat) (t :: SizeSubEv) -> FreshDecision (freshFlagSizeSub x t) (FreshSizeSub x t)
freshDecisionSizeSub x t = case freshFlagToDescSizeSub x t of
    Refl -> case freshDecision4 x (toDescSizeSub t) of
        FreshYes4 p -> ProvenFresh (FreshSizeSub t p)
        FreshNo4 refute -> Mentioned (\(FreshSizeSub _ p) -> refute p)

-- | Decide whether an index is fresh in 'SizeSubEv'.
freshDecSizeSub :: foreach (x :: Nat) (t :: SizeSubEv) -> Maybe (FreshSizeSub x t)
freshDecSizeSub x t = case freshDecisionSizeSub x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for 'Expr'.
freshDecisionE :: foreach (x :: Nat) (t :: Expr) -> FreshDecision (freshFlagE x t) (FreshE x t)
freshDecisionE x t = case freshFlagToDescE x t of
    Refl -> case freshDecision4 x (toDescE t) of
        FreshYes4 p -> ProvenFresh (FreshE t p)
        FreshNo4 refute -> Mentioned (\(FreshE _ p) -> refute p)

-- | Decide whether an index is fresh in 'Expr'.
freshDecE :: foreach (x :: Nat) (t :: Expr) -> Maybe (FreshE x t)
freshDecE x t = case freshDecisionE x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for 'List Expr'.
freshDecisionEs :: foreach (x :: Nat) (t :: List Expr) -> FreshDecision (freshFlagEs x t) (FreshEs x t)
freshDecisionEs x t = case freshFlagToDescEs x t of
    Refl -> case freshDecisionList4 x (toDescEs t) of
        FreshYes4 p -> ProvenFresh (FreshEs t p)
        FreshNo4 refute -> Mentioned (\(FreshEs _ p) -> refute p)

-- | Decide whether an index is fresh in 'List Expr'.
freshDecEs :: foreach (x :: Nat) (t :: List Expr) -> Maybe (FreshEs x t)
freshDecEs x t = case freshDecisionEs x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Reflect freshness below a substitution cutoff in 'Kind'.
unsubstFreshK :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: Kind) -> LTNat x c -> FreshK x (substKind c s t) -> FreshK x t
unsubstFreshK x c s t lt (FreshK _ p) = case toSubstK c s t of
    Refl -> FreshK t (unsubstFresh4 x c (toDescRepl s) (toDescK t) lt p)

-- | Reflect freshness below a substitution cutoff in 'Ty'.
unsubstFreshTy :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: Ty) -> LTNat x c -> FreshTy x (substTy c s t) -> FreshTy x t
unsubstFreshTy x c s t lt frt = case freshTyView frt of
    FreshTyView _ p -> case toSubstTy c s t of
        Refl -> FreshTy t (unsubstFresh4 x c (toDescRepl s) (toDescTy t) lt p)

-- | Reflect freshness below a substitution cutoff in 'List Ty'.
unsubstFreshTys :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: List Ty) -> LTNat x c -> FreshTys x (substTys c s t) -> FreshTys x t
unsubstFreshTys x c s t lt (FreshTys _ p) = case toSubstTys c s t of
    Refl -> FreshTys t (unsubstFreshList4 x c (toDescRepl s) (toDescTys t) lt p)

-- | Reflect freshness below a substitution cutoff in 'Co'.
unsubstFreshCo :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: Co) -> LTNat x c -> FreshCo x (substCo c s t) -> FreshCo x t
unsubstFreshCo x c s t lt (FreshCo _ p) = case toSubstCo c s t of
    Refl -> FreshCo t (unsubstFresh4 x c (toDescRepl s) (toDescCo t) lt p)

-- | Reflect freshness below a substitution cutoff in 'List Co'.
unsubstFreshCos :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: List Co) -> LTNat x c -> FreshCos x (substCos c s t) -> FreshCos x t
unsubstFreshCos x c s t lt (FreshCos _ p) = case toSubstCos c s t of
    Refl -> FreshCos t (unsubstFreshList4 x c (toDescRepl s) (toDescCos t) lt p)

-- | Reflect freshness below a substitution cutoff in 'RCo'.
unsubstFreshRCo :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: RCo) -> LTNat x c -> FreshRCo x (substRCo c s t) -> FreshRCo x t
unsubstFreshRCo x c s t lt (FreshRCo _ p) = case toSubstRCo c s t of
    Refl -> FreshRCo t (unsubstFresh4 x c (toDescRepl s) (toDescRCo t) lt p)

-- | Reflect freshness below a substitution cutoff in 'RArg'.
unsubstFreshRArg :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: RArg) -> LTNat x c -> FreshRArg x (substRArg c s t) -> FreshRArg x t
unsubstFreshRArg x c s t lt (FreshRArg _ p) = case toSubstRArg c s t of
    Refl -> FreshRArg t (unsubstFresh4 x c (toDescRepl s) (toDescRArg t) lt p)

-- | Reflect freshness below a substitution cutoff in 'List RArg'.
unsubstFreshRArgs :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: List RArg) -> LTNat x c -> FreshRArgs x (substRArgs c s t) -> FreshRArgs x t
unsubstFreshRArgs x c s t lt (FreshRArgs _ p) = case toSubstRArgs c s t of
    Refl -> FreshRArgs t (unsubstFreshList4 x c (toDescRepl s) (toDescRArgs t) lt p)

-- | Reflect freshness below a substitution cutoff in 'SubMultCo'.
unsubstFreshSubMultCo :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: SubMultCo) -> LTNat x c -> FreshSubMultCo x (substSubMultCo c s t) -> FreshSubMultCo x t
unsubstFreshSubMultCo x c s t lt (FreshSubMultCo _ p) = case toSubstSubMultCo c s t of
    Refl -> FreshSubMultCo t (unsubstFresh4 x c (toDescRepl s) (toDescSubMultCo t) lt p)

-- | Reflect freshness below a substitution cutoff in 'SizeOrdEv'.
unsubstFreshSizeOrd :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: SizeOrdEv) -> LTNat x c -> FreshSizeOrd x (substSizeOrd c s t) -> FreshSizeOrd x t
unsubstFreshSizeOrd x c s t lt (FreshSizeOrd _ p) = case toSubstSizeOrd c s t of
    Refl -> FreshSizeOrd t (unsubstFresh4 x c (toDescRepl s) (toDescSizeOrd t) lt p)

-- | Reflect freshness below a substitution cutoff in 'SizeSubEv'.
unsubstFreshSizeSub :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: SizeSubEv) -> LTNat x c -> FreshSizeSub x (substSizeSub c s t) -> FreshSizeSub x t
unsubstFreshSizeSub x c s t lt (FreshSizeSub _ p) = case toSubstSizeSub c s t of
    Refl -> FreshSizeSub t (unsubstFresh4 x c (toDescRepl s) (toDescSizeSub t) lt p)

-- | Reflect freshness below a substitution cutoff in 'Expr'.
unsubstFreshE :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: Expr) -> LTNat x c -> FreshE x (substE c s t) -> FreshE x t
unsubstFreshE x c s t lt (FreshE _ p) = case toSubstE c s t of
    Refl -> FreshE t (unsubstFresh4 x c (toDescRepl s) (toDescE t) lt p)

-- | Reflect freshness below a substitution cutoff in 'List Expr'.
unsubstFreshEs :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: List Expr) -> LTNat x c -> FreshEs x (substEs c s t) -> FreshEs x t
unsubstFreshEs x c s t lt (FreshEs _ p) = case toSubstEs c s t of
    Refl -> FreshEs t (unsubstFreshList4 x c (toDescRepl s) (toDescEs t) lt p)

{- Note [Linear let-bound term-variable index restriction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A linear (or multiplicity-polymorphic) @let@-bound term variable cannot appear
in any type, kind, coercion, or submultiplicity coercion position in the @let@
body (CORE.md §3.1/§3.2, @LetTermVarOk@).

'TypeUnusedE' witnesses that de Bruijn index @x@ does not occur free in any
type, kind, coercion, representational coercion, role-tagged argument, or
submultiplicity coercion subterm of an expression, while permitting term
variable occurrences @EVar x@. 'LetIndexOk' packages the restriction for
'TyLet' and 'CLet': an unrestricted ('TMultMany') @let@ satisfies
'LetIndexMany' in O(1) without traversing the body, while any other
multiplicity requires 'TypeUnusedE Zero body'. Both constructors are preserved
under weakening, substitution, and 'adjustLamBody'.
-}

-- | @TypeUnusedE x e@: index @x@ does not occur free in any type, kind, or coercion child of @e@.
type TypeUnusedE :: Nat -> Expr -> Type
data TypeUnusedE x e where
    TUVar :: TypeUnusedE x (EVar y)
    TUMatch :: TypeUnusedE x (EMatch flag)
    TUMultOne :: TypeUnusedE x EMultOne
    TUMultMany :: TypeUnusedE x EMultMany
    TUMultMul :: TypeUnusedE x p -> TypeUnusedE x q -> TypeUnusedE x (EMultMul p q)
    TUSize0 :: TypeUnusedE x ESize0
    TUSizeUp :: TypeUnusedE x i -> TypeUnusedE x (ESizeUp i)
    TUSolo :: TypeUnusedE x i -> TypeUnusedE x (ESolo i)
    TUSizeMax :: TypeUnusedE x i -> TypeUnusedE x j -> TypeUnusedE x (ESizeMax i j)
    TUSizeFin :: TypeUnusedE x i -> TypeUnusedE x (ESizeFin i)
    TUSizeInfty :: TypeUnusedE x ESizeInfty
    TULam :: FreshTy x mp -> FreshTy x a -> TypeUnusedE (Succ x) b -> TypeUnusedE x (ELam tm mp a b)
    TULamR :: FreshTy x mp -> FreshTy x a -> TypeUnusedE (Succ x) b -> TypeUnusedE x (ELamR tm vis mp a b)
    TUIntAdd :: TypeUnusedE x a -> TypeUnusedE x b -> TypeUnusedE x (EIntAdd w a b)
    TUApp :: TypeUnusedE x f -> TypeUnusedE x a -> TypeUnusedE x (EApp f a)
    TUCaseSolo :: TypeUnusedE x f -> TypeUnusedE x a -> TypeUnusedE x (ECaseSolo f a)
    TUTLam :: FreshK x k -> TypeUnusedE (Succ x) b -> TypeUnusedE x (ETLam tm k b)
    TUTApp :: TypeUnusedE x e -> FreshTy x t -> TypeUnusedE x (ETApp e t)
    TUCoLam :: FreshTy x t1 -> FreshTy x t2 -> TypeUnusedE (Succ x) b -> TypeUnusedE x (ECoLam t1 t2 b)
    TUCoLamR :: FreshTy x t1 -> FreshTy x t2 -> TypeUnusedE (Succ x) b -> TypeUnusedE x (ECoLamR t1 t2 b)
    TUPack :: FreshTy x t -> FreshTy x w -> TypeUnusedE x e -> TypeUnusedE x (EPack t w e)
    TUUnpack :: FreshTy x mp -> FreshTy x t1 -> TypeUnusedE x pkg -> FreshTy x t2 -> TypeUnusedE (Succ (Succ x)) body -> TypeUnusedE x (EUnpack mp t1 pkg t2 body)
    TUObservedCase :: FreshTy x t1 -> TypeUnusedE x orig -> TypeUnusedE x cur -> FreshTy x t2 -> TypeUnusedEs (Succ (Succ x)) arms -> TypeUnusedE x (EObservedCase t1 orig cur t2 arms)
    TUObservedField :: FreshTy x t -> TypeUnusedE x pkg -> TypeUnusedE x e -> TypeUnusedE x (EObservedField t pkg e)
    TUPrivateField :: FreshTy x t -> TypeUnusedE x e -> TypeUnusedE x pkg -> TypeUnusedE x (EPrivateField t e pkg)
    TUUnpackNested :: FreshTy x t1 -> TypeUnusedE x p -> FreshTy x t2 -> TypeUnusedEs (Succ (Succ x)) arms -> TypeUnusedE x (EUnpackNested t1 p t2 arms)
    TUUnpackCase :: FreshTy x t1 -> TypeUnusedE x pkg -> FreshTy x t2 -> TypeUnusedEs (Succ x) arms -> TypeUnusedE x (EUnpackCase t1 pkg t2 arms)
    TUUnpackPack :: FreshTy x mp -> FreshTy x t1 -> FreshTy x w -> TypeUnusedE x e -> TypeUnusedE (Succ (Succ x)) body -> TypeUnusedE x (EUnpackPack mp t1 w e body)
    TUCoApp :: TypeUnusedE x e -> FreshCo x co -> TypeUnusedE x (ECoApp e co)
    TUCoAppR :: TypeUnusedE x e -> FreshRCo x rco -> TypeUnusedE x (ECoAppR e rco)
    TUCast :: TypeUnusedE x e -> FreshCo x co -> TypeUnusedE x (ECast e co)
    TUCastR :: TypeUnusedE x e -> FreshRCo x rco -> TypeUnusedE x (ECastR e rco)
    TUSubMult :: TypeUnusedE x e -> FreshSubMultCo x sc -> TypeUnusedE x (ESubMult e sc)
    TUSizeOrdLam :: FreshTy x p -> TypeUnusedE (Succ x) b -> TypeUnusedE x (ESizeOrdLam p b)
    TUSizeSubLam :: FreshTy x a -> FreshTy x b -> TypeUnusedE (Succ x) e -> TypeUnusedE x (ESizeSubLam a b e)
    TUSizeOrdApp :: TypeUnusedE x f -> FreshSizeOrd x ev -> TypeUnusedE x (ESizeOrdApp f ev)
    TUSizeSubApp :: TypeUnusedE x f -> FreshSizeSub x ev -> TypeUnusedE x (ESizeSubApp f ev)
    TUDelay :: FreshTy x i -> FreshTy x f -> TypeUnusedE x g -> TypeUnusedE x (EDelay s i f g)
    TUForce :: FreshTy x j -> FreshSizeOrd x ev -> TypeUnusedE x d -> TypeUnusedE x (EForce j ev d)
    TUCoerceSize :: TypeUnusedE x e -> FreshSizeSub x ev -> TypeUnusedE x (ECoerceSize e ev)
    TUCon :: FreshTys x ts -> FreshTys x xs -> FreshRArgs x kos -> TypeUnusedEs x es -> TypeUnusedE x (ECon d i ts ord xs kos es)
    TUCaseLit :: TypeUnusedE x e -> FreshTy x r -> TypeUnusedEs (Succ x) alts -> TypeUnusedE (Succ x) def -> TypeUnusedE x (ECaseLit e r ks alts def)
    TUCase :: FreshTy x q -> TypeUnusedE x e -> FreshTy x r -> TypeUnusedEs x alts -> TypeUnusedE x (ECase q e r alts)
    TUCaseMatch :: TypeUnusedE x e -> FreshTy x r -> TypeUnusedE x m -> TypeUnusedE x u -> TypeUnusedE x (ECaseMatch e r m u)
    TUCaseR :: FreshTy x q -> FreshTy x i -> TypeUnusedE x e -> FreshCo x co -> FreshTy x r -> TypeUnusedEs x alts -> TypeUnusedE x (ECaseR q i e co r alts)
    TULet :: FreshTy x mp -> FreshTy x a -> TypeUnusedE x e -> TypeUnusedE (Succ x) b -> TypeUnusedE x (ELet mp a e b)
    TUFix :: FreshTy x a -> TypeUnusedE (Succ x) e -> TypeUnusedE x (EFix a e)
    TULit :: TypeUnusedE x (ELit l)
    TUTy :: FreshTy x t -> TypeUnusedE x (ETy t)
    TUAbsurd :: FreshTy x r -> FreshCo x co -> TypeUnusedE x (EAbsurd r co)

-- | 'TypeUnusedE' on each expression of a list.
type TypeUnusedEs :: Nat -> List Expr -> Type
data TypeUnusedEs x es where
    TUNil :: TypeUnusedEs x []
    TUCons :: TypeUnusedE x e -> TypeUnusedEs x es -> TypeUnusedEs x (e : es)

-- | Complete freshness of an expression implies 'TypeUnusedE'.
freshToTypeUnusedE :: FreshE x e -> TypeUnusedE x e
freshToTypeUnusedE (FreshE e p) = freshToTypeUnusedEGo e p

freshToTypeUnusedEGo :: forall x. foreach (e :: Expr) -> FreshTm4 x (toDescE e) -> TypeUnusedE x e
freshToTypeUnusedEGo (EVar _) _ = TUVar
freshToTypeUnusedEGo (EMatch _) _ = TUMatch
freshToTypeUnusedEGo EMultOne _ = TUMultOne
freshToTypeUnusedEGo EMultMany _ = TUMultMany
freshToTypeUnusedEGo (EMultMul p q) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) =
    TUMultMul (freshToTypeUnusedEGo p p0) (freshToTypeUnusedEGo q p1)
freshToTypeUnusedEGo ESize0 _ = TUSize0
freshToTypeUnusedEGo (ESizeUp i) (FrCon4 (FrArgsCons4 (FrOne4 p0) FrArgsNil4)) =
    TUSizeUp (freshToTypeUnusedEGo i p0)
freshToTypeUnusedEGo (ESolo i) (FrCon4 (FrArgsCons4 (FrOne4 p0) FrArgsNil4)) =
    TUSolo (freshToTypeUnusedEGo i p0)
freshToTypeUnusedEGo (ESizeMax i j) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) =
    TUSizeMax (freshToTypeUnusedEGo i p0) (freshToTypeUnusedEGo j p1)
freshToTypeUnusedEGo (ESizeFin i) (FrCon4 (FrArgsCons4 (FrOne4 p0) FrArgsNil4)) =
    TUSizeFin (freshToTypeUnusedEGo i p0)
freshToTypeUnusedEGo ESizeInfty _ = TUSizeInfty
freshToTypeUnusedEGo (ELam _ pi a b) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) FrArgsNil4)))) =
    TULam (FreshTy pi p0) (FreshTy a p1) (freshToTypeUnusedEGo b p2)
freshToTypeUnusedEGo (ELamR _ _ pi a b) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) FrArgsNil4)))) =
    TULamR (FreshTy pi p0) (FreshTy a p1) (freshToTypeUnusedEGo b p2)
freshToTypeUnusedEGo (EIntAdd _ f a) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) =
    TUIntAdd (freshToTypeUnusedEGo f p0) (freshToTypeUnusedEGo a p1)
freshToTypeUnusedEGo (EApp f a) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) =
    TUApp (freshToTypeUnusedEGo f p0) (freshToTypeUnusedEGo a p1)
freshToTypeUnusedEGo (ECaseSolo f a) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) =
    TUCaseSolo (freshToTypeUnusedEGo f p0) (freshToTypeUnusedEGo a p1)
freshToTypeUnusedEGo (ETLam _ k b) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrUnder4 (FrOne4 p1)) FrArgsNil4))) =
    TUTLam (FreshK k p0) (freshToTypeUnusedEGo b p1)
freshToTypeUnusedEGo (ETApp e t) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) =
    TUTApp (freshToTypeUnusedEGo e p0) (FreshTy t p1)
freshToTypeUnusedEGo (ECoLam t1 t2 b) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) FrArgsNil4)))) =
    TUCoLam (FreshTy t1 p0) (FreshTy t2 p1) (freshToTypeUnusedEGo b p2)
freshToTypeUnusedEGo (ECoLamR t1 t2 b) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) FrArgsNil4)))) =
    TUCoLamR (FreshTy t1 p0) (FreshTy t2 p1) (freshToTypeUnusedEGo b p2)
freshToTypeUnusedEGo (EPack t w e) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) FrArgsNil4)))) =
    TUPack (FreshTy t p0) (FreshTy w p1) (freshToTypeUnusedEGo e p2)
freshToTypeUnusedEGo (EUnpack pi t1 pkg t2 body) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrUnder4 (FrUnder4 (FrOne4 p4))) FrArgsNil4)))))) =
    TUUnpack (FreshTy pi p0) (FreshTy t1 p1) (freshToTypeUnusedEGo pkg p2) (FreshTy t2 p3) (freshToTypeUnusedEGo body p4)
freshToTypeUnusedEGo (EObservedCase t1 orig cur t2 arms) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrUnder4 (FrUnder4 (FrMany4 p4))) FrArgsNil4)))))) =
    TUObservedCase (FreshTy t1 p0) (freshToTypeUnusedEGo orig p1) (freshToTypeUnusedEGo cur p2) (FreshTy t2 p3) (freshToTypeUnusedEsGo arms p4)
freshToTypeUnusedEGo (EObservedField t pkg e) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) FrArgsNil4)))) =
    TUObservedField (FreshTy t p0) (freshToTypeUnusedEGo pkg p1) (freshToTypeUnusedEGo e p2)
freshToTypeUnusedEGo (EPrivateField t e pkg) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) FrArgsNil4)))) =
    TUPrivateField (FreshTy t p0) (freshToTypeUnusedEGo e p1) (freshToTypeUnusedEGo pkg p2)
freshToTypeUnusedEGo (EUnpackNested t1 p t2 arms) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrUnder4 (FrUnder4 (FrMany4 p3))) FrArgsNil4))))) =
    TUUnpackNested (FreshTy t1 p0) (freshToTypeUnusedEGo p p1) (FreshTy t2 p2) (freshToTypeUnusedEsGo arms p3)
freshToTypeUnusedEGo (EUnpackCase t1 pkg t2 arms) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrUnder4 (FrMany4 p3)) FrArgsNil4))))) =
    TUUnpackCase (FreshTy t1 p0) (freshToTypeUnusedEGo pkg p1) (FreshTy t2 p2) (freshToTypeUnusedEsGo arms p3)
freshToTypeUnusedEGo (EUnpackPack pi t1 w e body) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrUnder4 (FrUnder4 (FrOne4 p4))) FrArgsNil4)))))) =
    TUUnpackPack (FreshTy pi p0) (FreshTy t1 p1) (FreshTy w p2) (freshToTypeUnusedEGo e p3) (freshToTypeUnusedEGo body p4)
freshToTypeUnusedEGo (ECoApp e co) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) =
    TUCoApp (freshToTypeUnusedEGo e p0) (FreshCo co p1)
freshToTypeUnusedEGo (ECoAppR e rco) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) =
    TUCoAppR (freshToTypeUnusedEGo e p0) (FreshRCo rco p1)
freshToTypeUnusedEGo (ECast e co) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) =
    TUCast (freshToTypeUnusedEGo e p0) (FreshCo co p1)
freshToTypeUnusedEGo (ECastR e rco) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) =
    TUCastR (freshToTypeUnusedEGo e p0) (FreshRCo rco p1)
freshToTypeUnusedEGo (ESubMult e sc) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) =
    TUSubMult (freshToTypeUnusedEGo e p0) (FreshSubMultCo sc p1)
freshToTypeUnusedEGo (ESizeOrdLam p b) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrUnder4 (FrOne4 p1)) FrArgsNil4))) =
    TUSizeOrdLam (FreshTy p p0) (freshToTypeUnusedEGo b p1)
freshToTypeUnusedEGo (ESizeSubLam a b e) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrOne4 p2)) FrArgsNil4)))) =
    TUSizeSubLam (FreshTy a p0) (FreshTy b p1) (freshToTypeUnusedEGo e p2)
freshToTypeUnusedEGo (ESizeOrdApp f ev) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) =
    TUSizeOrdApp (freshToTypeUnusedEGo f p0) (FreshSizeOrd ev p1)
freshToTypeUnusedEGo (ESizeSubApp f ev) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) =
    TUSizeSubApp (freshToTypeUnusedEGo f p0) (FreshSizeSub ev p1)
freshToTypeUnusedEGo (EDelay _ i f g) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) FrArgsNil4)))) =
    TUDelay (FreshTy i p0) (FreshTy f p1) (freshToTypeUnusedEGo g p2)
freshToTypeUnusedEGo (EForce j ev d) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) FrArgsNil4)))) =
    TUForce (FreshTy j p0) (FreshSizeOrd ev p1) (freshToTypeUnusedEGo d p2)
freshToTypeUnusedEGo (ECoerceSize e ev) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) =
    TUCoerceSize (freshToTypeUnusedEGo e p0) (FreshSizeSub ev p1)
freshToTypeUnusedEGo (ECon _ _ ts _ xs kos es) (FrCon4 (FrArgsCons4 (FrMany4 p0) (FrArgsCons4 (FrMany4 p1) (FrArgsCons4 (FrMany4 p2) (FrArgsCons4 (FrMany4 p3) FrArgsNil4))))) =
    TUCon (FreshTys ts p0) (FreshTys xs p1) (FreshRArgs kos p2) (freshToTypeUnusedEsGo es p3)
freshToTypeUnusedEGo (ECaseLit e r _ alts def) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrUnder4 (FrMany4 p2)) (FrArgsCons4 (FrUnder4 (FrOne4 p3)) FrArgsNil4))))) =
    TUCaseLit (freshToTypeUnusedEGo e p0) (FreshTy r p1) (freshToTypeUnusedEsGo alts p2) (freshToTypeUnusedEGo def p3)
freshToTypeUnusedEGo (ECase q e r alts) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrMany4 p3) FrArgsNil4))))) =
    TUCase (FreshTy q p0) (freshToTypeUnusedEGo e p1) (FreshTy r p2) (freshToTypeUnusedEsGo alts p3)
freshToTypeUnusedEGo (ECaseMatch e r m u) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) FrArgsNil4))))) =
    TUCaseMatch (freshToTypeUnusedEGo e p0) (FreshTy r p1) (freshToTypeUnusedEGo m p2) (freshToTypeUnusedEGo u p3)
freshToTypeUnusedEGo (ECaseR q i e co r alts) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrOne4 p3) (FrArgsCons4 (FrOne4 p4) (FrArgsCons4 (FrMany4 p5) FrArgsNil4))))))) =
    TUCaseR (FreshTy q p0) (FreshTy i p1) (freshToTypeUnusedEGo e p2) (FreshCo co p3) (FreshTy r p4) (freshToTypeUnusedEsGo alts p5)
freshToTypeUnusedEGo (ELet pi a e b) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) (FrArgsCons4 (FrUnder4 (FrOne4 p3)) FrArgsNil4))))) =
    TULet (FreshTy pi p0) (FreshTy a p1) (freshToTypeUnusedEGo e p2) (freshToTypeUnusedEGo b p3)
freshToTypeUnusedEGo (EFix a e) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrUnder4 (FrOne4 p1)) FrArgsNil4))) =
    TUFix (FreshTy a p0) (freshToTypeUnusedEGo e p1)
freshToTypeUnusedEGo (ELit _) _ = TULit
freshToTypeUnusedEGo (ETy t) (FrCon4 (FrArgsCons4 (FrOne4 p0) FrArgsNil4)) = TUTy (FreshTy t p0)
freshToTypeUnusedEGo (EAbsurd r co) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) FrArgsNil4))) =
    TUAbsurd (FreshTy r p0) (FreshCo co p1)

-- | Complete freshness of an expression list implies 'TypeUnusedEs'.
freshToTypeUnusedEs :: FreshEs x es -> TypeUnusedEs x es
freshToTypeUnusedEs (FreshEs es ps) = freshToTypeUnusedEsGo es ps

freshToTypeUnusedEsGo :: forall x. foreach (es :: List Expr) -> FreshTms4 x (toDescEs es) -> TypeUnusedEs x es
freshToTypeUnusedEsGo [] FrTmsNil4 = TUNil
freshToTypeUnusedEsGo (e : es) (FrTmsCons4 p ps) =
    TUCons (freshToTypeUnusedEGo e p) (freshToTypeUnusedEsGo es ps)

-- | Shifting preserves 'TypeUnusedE'.
typeUnusedShiftE ::
    forall x e.
    foreach (c :: Nat) ->
    TypeUnusedE x e ->
    TypeUnusedE (shiftVar c x) (shiftE c e)
typeUnusedShiftE _ TUVar = TUVar
typeUnusedShiftE _ TUMatch = TUMatch
typeUnusedShiftE _ TUMultOne = TUMultOne
typeUnusedShiftE _ TUMultMany = TUMultMany
typeUnusedShiftE c (TUMultMul pp pq) = TUMultMul (typeUnusedShiftE c pp) (typeUnusedShiftE c pq)
typeUnusedShiftE _ TUSize0 = TUSize0
typeUnusedShiftE c (TUSizeUp pi0) = TUSizeUp (typeUnusedShiftE c pi0)
typeUnusedShiftE c (TUSolo pi0) = TUSolo (typeUnusedShiftE c pi0)
typeUnusedShiftE c (TUSizeMax pi0 pj0) = TUSizeMax (typeUnusedShiftE c pi0) (typeUnusedShiftE c pj0)
typeUnusedShiftE c (TUSizeFin pi0) = TUSizeFin (typeUnusedShiftE c pi0)
typeUnusedShiftE _ TUSizeInfty = TUSizeInfty
typeUnusedShiftE c (TULam ppi pa pb) = TULam (freshShiftTy c ppi) (freshShiftTy c pa) (typeUnusedShiftE (Succ c) pb)
typeUnusedShiftE c (TULamR ppi pa pb) = TULamR (freshShiftTy c ppi) (freshShiftTy c pa) (typeUnusedShiftE (Succ c) pb)
typeUnusedShiftE c (TUIntAdd a b) = TUIntAdd (typeUnusedShiftE c a) (typeUnusedShiftE c b)
typeUnusedShiftE c (TUApp pf pa) = TUApp (typeUnusedShiftE c pf) (typeUnusedShiftE c pa)
typeUnusedShiftE c (TUCaseSolo pf pa) = TUCaseSolo (typeUnusedShiftE c pf) (typeUnusedShiftE c pa)
typeUnusedShiftE c (TUTLam pk pb) = TUTLam (freshShiftK c pk) (typeUnusedShiftE (Succ c) pb)
typeUnusedShiftE c (TUTApp pe pt) = TUTApp (typeUnusedShiftE c pe) (freshShiftTy c pt)
typeUnusedShiftE c (TUCoLam p1 p2 pb) = TUCoLam (freshShiftTy c p1) (freshShiftTy c p2) (typeUnusedShiftE (Succ c) pb)
typeUnusedShiftE c (TUCoLamR p1 p2 pb) = TUCoLamR (freshShiftTy c p1) (freshShiftTy c p2) (typeUnusedShiftE (Succ c) pb)
typeUnusedShiftE c (TUPack pt pw pe) = TUPack (freshShiftTy c pt) (freshShiftTy c pw) (typeUnusedShiftE c pe)
typeUnusedShiftE c (TUUnpack ppi pt1 ppkg pt2 pbody) =
    TUUnpack (freshShiftTy c ppi) (freshShiftTy c pt1) (typeUnusedShiftE c ppkg) (freshShiftTy c pt2) (typeUnusedShiftE (Succ (Succ c)) pbody)
typeUnusedShiftE c (TUObservedCase pt1 porig pcur pt2 parms) =
    TUObservedCase (freshShiftTy c pt1) (typeUnusedShiftE c porig) (typeUnusedShiftE c pcur) (freshShiftTy c pt2) (typeUnusedShiftEs (Succ (Succ c)) parms)
typeUnusedShiftE c (TUObservedField pt ppkg pe) = TUObservedField (freshShiftTy c pt) (typeUnusedShiftE c ppkg) (typeUnusedShiftE c pe)
typeUnusedShiftE c (TUPrivateField pt pe ppkg) = TUPrivateField (freshShiftTy c pt) (typeUnusedShiftE c pe) (typeUnusedShiftE c ppkg)
typeUnusedShiftE c (TUUnpackNested pt1 pp pt2 parms) =
    TUUnpackNested (freshShiftTy c pt1) (typeUnusedShiftE c pp) (freshShiftTy c pt2) (typeUnusedShiftEs (Succ (Succ c)) parms)
typeUnusedShiftE c (TUUnpackCase pt1 ppkg pt2 parms) =
    TUUnpackCase (freshShiftTy c pt1) (typeUnusedShiftE c ppkg) (freshShiftTy c pt2) (typeUnusedShiftEs (Succ c) parms)
typeUnusedShiftE c (TUUnpackPack ppi pt1 pw pe pbody) =
    TUUnpackPack (freshShiftTy c ppi) (freshShiftTy c pt1) (freshShiftTy c pw) (typeUnusedShiftE c pe) (typeUnusedShiftE (Succ (Succ c)) pbody)
typeUnusedShiftE c (TUCoApp pe pco) = TUCoApp (typeUnusedShiftE c pe) (freshShiftCo c pco)
typeUnusedShiftE c (TUCoAppR pe prco) = TUCoAppR (typeUnusedShiftE c pe) (freshShiftRCo c prco)
typeUnusedShiftE c (TUCast pe pco) = TUCast (typeUnusedShiftE c pe) (freshShiftCo c pco)
typeUnusedShiftE c (TUCastR pe prco) = TUCastR (typeUnusedShiftE c pe) (freshShiftRCo c prco)
typeUnusedShiftE c (TUSubMult pe psc) = TUSubMult (typeUnusedShiftE c pe) (freshShiftSubMultCo c psc)
typeUnusedShiftE c (TUSizeOrdLam pp pb) = TUSizeOrdLam (freshShiftTy c pp) (typeUnusedShiftE (Succ c) pb)
typeUnusedShiftE c (TUSizeSubLam pa pb pe) = TUSizeSubLam (freshShiftTy c pa) (freshShiftTy c pb) (typeUnusedShiftE (Succ c) pe)
typeUnusedShiftE c (TUSizeOrdApp pf pev) = TUSizeOrdApp (typeUnusedShiftE c pf) (freshShiftSizeOrd c pev)
typeUnusedShiftE c (TUSizeSubApp pf pev) = TUSizeSubApp (typeUnusedShiftE c pf) (freshShiftSizeSub c pev)
typeUnusedShiftE c (TUDelay pi pf pg) = TUDelay (freshShiftTy c pi) (freshShiftTy c pf) (typeUnusedShiftE c pg)
typeUnusedShiftE c (TUForce pj pev pd) = TUForce (freshShiftTy c pj) (freshShiftSizeOrd c pev) (typeUnusedShiftE c pd)
typeUnusedShiftE c (TUCoerceSize pe pev) = TUCoerceSize (typeUnusedShiftE c pe) (freshShiftSizeSub c pev)
typeUnusedShiftE c (TUCon pts pxs pkos pes) = TUCon (freshShiftTys c pts) (freshShiftTys c pxs) (freshShiftRArgs c pkos) (typeUnusedShiftEs c pes)
typeUnusedShiftE c (TUCaseLit pe pr palts pdef) =
    TUCaseLit (typeUnusedShiftE c pe) (freshShiftTy c pr) (typeUnusedShiftEs (Succ c) palts) (typeUnusedShiftE (Succ c) pdef)
typeUnusedShiftE c (TUCase pq pe pr palts) = TUCase (freshShiftTy c pq) (typeUnusedShiftE c pe) (freshShiftTy c pr) (typeUnusedShiftEs c palts)
typeUnusedShiftE c (TUCaseMatch pe pr pm pu) = TUCaseMatch (typeUnusedShiftE c pe) (freshShiftTy c pr) (typeUnusedShiftE c pm) (typeUnusedShiftE c pu)
typeUnusedShiftE c (TUCaseR pq pi pe pco pr palts) =
    TUCaseR (freshShiftTy c pq) (freshShiftTy c pi) (typeUnusedShiftE c pe) (freshShiftCo c pco) (freshShiftTy c pr) (typeUnusedShiftEs c palts)
typeUnusedShiftE c (TULet ppi pa pe pb) = TULet (freshShiftTy c ppi) (freshShiftTy c pa) (typeUnusedShiftE c pe) (typeUnusedShiftE (Succ c) pb)
typeUnusedShiftE c (TUFix pa pe) = TUFix (freshShiftTy c pa) (typeUnusedShiftE (Succ c) pe)
typeUnusedShiftE _ TULit = TULit
typeUnusedShiftE c (TUTy pt) = TUTy (freshShiftTy c pt)
typeUnusedShiftE c (TUAbsurd pr pco) = TUAbsurd (freshShiftTy c pr) (freshShiftCo c pco)

-- | Shifting preserves 'TypeUnusedEs'.
typeUnusedShiftEs ::
    forall x es.
    foreach (c :: Nat) ->
    TypeUnusedEs x es ->
    TypeUnusedEs (shiftVar c x) (shiftEs c es)
typeUnusedShiftEs _ TUNil = TUNil
typeUnusedShiftEs c (TUCons pe pes) = TUCons (typeUnusedShiftE c pe) (typeUnusedShiftEs c pes)

typeUnusedSubstVar ::
    forall x.
    foreach (s :: Repl) (r :: Maybe Nat) ->
    FreshRepl x s ->
    TypeUnusedE x (substEVar s r)
typeUnusedSubstVar (Repl _ _ _) Nothing (FreshRepl _ _ fe) = freshToTypeUnusedE fe
typeUnusedSubstVar _ (Just _) _ = TUVar

-- | Substitution above @x@ with a replacement fresh at @x@ preserves 'TypeUnusedE'.
typeUnusedSubstAbove ::
    forall x.
    foreach (c :: Nat) (s :: Repl) (e :: Expr) ->
    LTNat x c ->
    FreshRepl x s ->
    TypeUnusedE x e ->
    TypeUnusedE x (substE c s e)
typeUnusedSubstAbove c s (EVar y) _ fr TUVar = typeUnusedSubstVar @x s (thick c y) fr
typeUnusedSubstAbove _ _ (EMatch _) _ _ TUMatch = TUMatch
typeUnusedSubstAbove _ _ EMultOne _ _ TUMultOne = TUMultOne
typeUnusedSubstAbove _ _ EMultMany _ _ TUMultMany = TUMultMany
typeUnusedSubstAbove c s (EMultMul p q) lt fr (TUMultMul pp pq) =
    TUMultMul (typeUnusedSubstAbove c s p lt fr pp) (typeUnusedSubstAbove c s q lt fr pq)
typeUnusedSubstAbove _ _ ESize0 _ _ TUSize0 = TUSize0
typeUnusedSubstAbove c s (ESizeUp i) lt fr (TUSizeUp pi0) =
    TUSizeUp (typeUnusedSubstAbove c s i lt fr pi0)
typeUnusedSubstAbove c s (ESolo i) lt fr (TUSolo pi0) =
    TUSolo (typeUnusedSubstAbove c s i lt fr pi0)
typeUnusedSubstAbove c s (ESizeMax i j) lt fr (TUSizeMax pi0 pj0) =
    TUSizeMax (typeUnusedSubstAbove c s i lt fr pi0) (typeUnusedSubstAbove c s j lt fr pj0)
typeUnusedSubstAbove c s (ESizeFin i) lt fr (TUSizeFin pi0) =
    TUSizeFin (typeUnusedSubstAbove c s i lt fr pi0)
typeUnusedSubstAbove _ _ ESizeInfty _ _ TUSizeInfty = TUSizeInfty
typeUnusedSubstAbove c s (ELam _ pi a b) lt fr (TULam ppi pa pb) =
    TULam
        (freshSubstTy c pi lt fr ppi)
        (freshSubstTy c a lt fr pa)
        (typeUnusedSubstAbove (Succ c) (shiftRepl Zero s) b (LESucc lt) (freshShiftRepl fr) pb)
typeUnusedSubstAbove c s (ELamR _ _ pi a b) lt fr (TULamR ppi pa pb) =
    TULamR
        (freshSubstTy c pi lt fr ppi)
        (freshSubstTy c a lt fr pa)
        (typeUnusedSubstAbove (Succ c) (shiftRepl Zero s) b (LESucc lt) (freshShiftRepl fr) pb)
typeUnusedSubstAbove c s (EIntAdd _ f a) lt fr (TUIntAdd pf pa) =
    TUIntAdd (typeUnusedSubstAbove c s f lt fr pf) (typeUnusedSubstAbove c s a lt fr pa)
typeUnusedSubstAbove c s (EApp f a) lt fr (TUApp pf pa) =
    TUApp (typeUnusedSubstAbove c s f lt fr pf) (typeUnusedSubstAbove c s a lt fr pa)
typeUnusedSubstAbove c s (ECaseSolo f a) lt fr (TUCaseSolo pf pa) =
    TUCaseSolo (typeUnusedSubstAbove c s f lt fr pf) (typeUnusedSubstAbove c s a lt fr pa)
typeUnusedSubstAbove c s (ETLam _ k b) lt fr (TUTLam pk pb) =
    TUTLam
        (freshSubstK c k lt fr pk)
        (typeUnusedSubstAbove (Succ c) (shiftRepl Zero s) b (LESucc lt) (freshShiftRepl fr) pb)
typeUnusedSubstAbove c s (ETApp e t) lt fr (TUTApp pe pt) =
    TUTApp (typeUnusedSubstAbove c s e lt fr pe) (freshSubstTy c t lt fr pt)
typeUnusedSubstAbove c s (ECoLam t1 t2 b) lt fr (TUCoLam p1 p2 pb) =
    TUCoLam
        (freshSubstTy c t1 lt fr p1)
        (freshSubstTy c t2 lt fr p2)
        (typeUnusedSubstAbove (Succ c) (shiftRepl Zero s) b (LESucc lt) (freshShiftRepl fr) pb)
typeUnusedSubstAbove c s (ECoLamR t1 t2 b) lt fr (TUCoLamR p1 p2 pb) =
    TUCoLamR
        (freshSubstTy c t1 lt fr p1)
        (freshSubstTy c t2 lt fr p2)
        (typeUnusedSubstAbove (Succ c) (shiftRepl Zero s) b (LESucc lt) (freshShiftRepl fr) pb)
typeUnusedSubstAbove c s (EPack t w e) lt fr (TUPack pt pw pe) =
    TUPack (freshSubstTy c t lt fr pt) (freshSubstTy c w lt fr pw) (typeUnusedSubstAbove c s e lt fr pe)
typeUnusedSubstAbove c s (EUnpack pi t1 pkg t2 body) lt fr (TUUnpack ppi pt1 ppkg pt2 pbody) =
    TUUnpack
        (freshSubstTy c pi lt fr ppi)
        (freshSubstTy c t1 lt fr pt1)
        (typeUnusedSubstAbove c s pkg lt fr ppkg)
        (freshSubstTy c t2 lt fr pt2)
        (typeUnusedSubstAbove (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) body (LESucc (LESucc lt)) (freshShiftRepl (freshShiftRepl fr)) pbody)
typeUnusedSubstAbove c s (EObservedCase t1 orig cur t2 arms) lt fr (TUObservedCase pt1 porig pcur pt2 parms) =
    TUObservedCase
        (freshSubstTy c t1 lt fr pt1)
        (typeUnusedSubstAbove c s orig lt fr porig)
        (typeUnusedSubstAbove c s cur lt fr pcur)
        (freshSubstTy c t2 lt fr pt2)
        (typeUnusedSubstAboveEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) arms (LESucc (LESucc lt)) (freshShiftRepl (freshShiftRepl fr)) parms)
typeUnusedSubstAbove c s (EObservedField t pkg e) lt fr (TUObservedField pt ppkg pe) =
    TUObservedField (freshSubstTy c t lt fr pt) (typeUnusedSubstAbove c s pkg lt fr ppkg) (typeUnusedSubstAbove c s e lt fr pe)
typeUnusedSubstAbove c s (EPrivateField t e pkg) lt fr (TUPrivateField pt pe ppkg) =
    TUPrivateField (freshSubstTy c t lt fr pt) (typeUnusedSubstAbove c s e lt fr pe) (typeUnusedSubstAbove c s pkg lt fr ppkg)
typeUnusedSubstAbove c s (EUnpackNested t1 p t2 arms) lt fr (TUUnpackNested pt1 pp pt2 parms) =
    TUUnpackNested
        (freshSubstTy c t1 lt fr pt1)
        (typeUnusedSubstAbove c s p lt fr pp)
        (freshSubstTy c t2 lt fr pt2)
        (typeUnusedSubstAboveEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) arms (LESucc (LESucc lt)) (freshShiftRepl (freshShiftRepl fr)) parms)
typeUnusedSubstAbove c s (EUnpackCase t1 pkg t2 arms) lt fr (TUUnpackCase pt1 ppkg pt2 parms) =
    TUUnpackCase
        (freshSubstTy c t1 lt fr pt1)
        (typeUnusedSubstAbove c s pkg lt fr ppkg)
        (freshSubstTy c t2 lt fr pt2)
        (typeUnusedSubstAboveEs (Succ c) (shiftRepl Zero s) arms (LESucc lt) (freshShiftRepl fr) parms)
typeUnusedSubstAbove c s (EUnpackPack pi t1 w e body) lt fr (TUUnpackPack ppi pt1 pw pe pbody) =
    TUUnpackPack
        (freshSubstTy c pi lt fr ppi)
        (freshSubstTy c t1 lt fr pt1)
        (freshSubstTy c w lt fr pw)
        (typeUnusedSubstAbove c s e lt fr pe)
        (typeUnusedSubstAbove (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) body (LESucc (LESucc lt)) (freshShiftRepl (freshShiftRepl fr)) pbody)
typeUnusedSubstAbove c s (ECoApp e co) lt fr (TUCoApp pe pco) =
    TUCoApp (typeUnusedSubstAbove c s e lt fr pe) (freshSubstCo c co lt fr pco)
typeUnusedSubstAbove c s (ECoAppR e rco) lt fr (TUCoAppR pe prco) =
    TUCoAppR (typeUnusedSubstAbove c s e lt fr pe) (freshSubstRCo c rco lt fr prco)
typeUnusedSubstAbove c s (ECast e co) lt fr (TUCast pe pco) =
    TUCast (typeUnusedSubstAbove c s e lt fr pe) (freshSubstCo c co lt fr pco)
typeUnusedSubstAbove c s (ECastR e rco) lt fr (TUCastR pe prco) =
    TUCastR (typeUnusedSubstAbove c s e lt fr pe) (freshSubstRCo c rco lt fr prco)
typeUnusedSubstAbove c s (ESubMult e sc) lt fr (TUSubMult pe psc) =
    TUSubMult (typeUnusedSubstAbove c s e lt fr pe) (freshSubstSubMultCo c sc lt fr psc)
typeUnusedSubstAbove c s (ESizeOrdLam p b) lt fr (TUSizeOrdLam pp pb) =
    TUSizeOrdLam
        (freshSubstTy c p lt fr pp)
        (typeUnusedSubstAbove (Succ c) (shiftRepl Zero s) b (LESucc lt) (freshShiftRepl fr) pb)
typeUnusedSubstAbove c s (ESizeSubLam a b e) lt fr (TUSizeSubLam pa pb pe) =
    TUSizeSubLam
        (freshSubstTy c a lt fr pa)
        (freshSubstTy c b lt fr pb)
        (typeUnusedSubstAbove (Succ c) (shiftRepl Zero s) e (LESucc lt) (freshShiftRepl fr) pe)
typeUnusedSubstAbove c s (ESizeOrdApp f ev) lt fr (TUSizeOrdApp pf pev) =
    TUSizeOrdApp (typeUnusedSubstAbove c s f lt fr pf) (freshSubstSizeOrd c ev lt fr pev)
typeUnusedSubstAbove c s (ESizeSubApp f ev) lt fr (TUSizeSubApp pf pev) =
    TUSizeSubApp (typeUnusedSubstAbove c s f lt fr pf) (freshSubstSizeSub c ev lt fr pev)
typeUnusedSubstAbove c s (EDelay _ i f g) lt fr (TUDelay pi pf pg) =
    TUDelay (freshSubstTy c i lt fr pi) (freshSubstTy c f lt fr pf) (typeUnusedSubstAbove c s g lt fr pg)
typeUnusedSubstAbove c s (EForce j ev d) lt fr (TUForce pj pev pd) =
    TUForce (freshSubstTy c j lt fr pj) (freshSubstSizeOrd c ev lt fr pev) (typeUnusedSubstAbove c s d lt fr pd)
typeUnusedSubstAbove c s (ECoerceSize e ev) lt fr (TUCoerceSize pe pev) =
    TUCoerceSize (typeUnusedSubstAbove c s e lt fr pe) (freshSubstSizeSub c ev lt fr pev)
typeUnusedSubstAbove c s (ECon _ _ ts _ xs kos es) lt fr (TUCon pts pxs pkos pes) =
    TUCon
        (freshSubstTys c ts lt fr pts)
        (freshSubstTys c xs lt fr pxs)
        (freshSubstRArgs c kos lt fr pkos)
        (typeUnusedSubstAboveEs c s es lt fr pes)
typeUnusedSubstAbove c s (ECaseLit e r _ alts def) lt fr (TUCaseLit pe pr palts pdef) =
    TUCaseLit
        (typeUnusedSubstAbove c s e lt fr pe)
        (freshSubstTy c r lt fr pr)
        (typeUnusedSubstAboveEs (Succ c) (shiftRepl Zero s) alts (LESucc lt) (freshShiftRepl fr) palts)
        (typeUnusedSubstAbove (Succ c) (shiftRepl Zero s) def (LESucc lt) (freshShiftRepl fr) pdef)
typeUnusedSubstAbove c s (ECase q e r alts) lt fr (TUCase pq pe pr palts) =
    TUCase
        (freshSubstTy c q lt fr pq)
        (typeUnusedSubstAbove c s e lt fr pe)
        (freshSubstTy c r lt fr pr)
        (typeUnusedSubstAboveEs c s alts lt fr palts)
typeUnusedSubstAbove c s (ECaseMatch e r m u) lt fr (TUCaseMatch pe pr pm pu) =
    TUCaseMatch
        (typeUnusedSubstAbove c s e lt fr pe)
        (freshSubstTy c r lt fr pr)
        (typeUnusedSubstAbove c s m lt fr pm)
        (typeUnusedSubstAbove c s u lt fr pu)
typeUnusedSubstAbove c s (ECaseR q i e co r alts) lt fr (TUCaseR pq pi pe pco pr palts) =
    TUCaseR
        (freshSubstTy c q lt fr pq)
        (freshSubstTy c i lt fr pi)
        (typeUnusedSubstAbove c s e lt fr pe)
        (freshSubstCo c co lt fr pco)
        (freshSubstTy c r lt fr pr)
        (typeUnusedSubstAboveEs c s alts lt fr palts)
typeUnusedSubstAbove c s (ELet pi a e b) lt fr (TULet ppi pa pe pb) =
    TULet
        (freshSubstTy c pi lt fr ppi)
        (freshSubstTy c a lt fr pa)
        (typeUnusedSubstAbove c s e lt fr pe)
        (typeUnusedSubstAbove (Succ c) (shiftRepl Zero s) b (LESucc lt) (freshShiftRepl fr) pb)
typeUnusedSubstAbove c s (EFix a e) lt fr (TUFix pa pe) =
    TUFix
        (freshSubstTy c a lt fr pa)
        (typeUnusedSubstAbove (Succ c) (shiftRepl Zero s) e (LESucc lt) (freshShiftRepl fr) pe)
typeUnusedSubstAbove _ _ (ELit _) _ _ TULit = TULit
typeUnusedSubstAbove c s (ETy t) lt fr (TUTy pt) = TUTy (freshSubstTy c t lt fr pt)
typeUnusedSubstAbove c s (EAbsurd r co) lt fr (TUAbsurd pr pco) =
    TUAbsurd (freshSubstTy c r lt fr pr) (freshSubstCo c co lt fr pco)

-- | 'typeUnusedSubstAbove' on a list of expressions.
typeUnusedSubstAboveEs ::
    forall x.
    foreach (c :: Nat) (s :: Repl) (es :: List Expr) ->
    LTNat x c ->
    FreshRepl x s ->
    TypeUnusedEs x es ->
    TypeUnusedEs x (substEs c s es)
typeUnusedSubstAboveEs _ _ [] _ _ TUNil = TUNil
typeUnusedSubstAboveEs c s (e : es) lt fr (TUCons pe pes) =
    TUCons (typeUnusedSubstAbove c s e lt fr pe) (typeUnusedSubstAboveEs c s es lt fr pes)

substShiftAdjK :: foreach (c :: Nat) (s :: Repl) (t :: Kind) -> FreshK c t -> substKind c s (shiftKind (Succ c) t) :~: t
substShiftAdjK c s t ft = case adjacentShiftK ft of Refl -> substShiftK c s t

substShiftAdjTy :: foreach (c :: Nat) (s :: Repl) (t :: Ty) -> FreshTy c t -> substTy c s (shiftTy (Succ c) t) :~: t
substShiftAdjTy c s t ft = case adjacentShiftTy ft of Refl -> substShiftTy c s t

substShiftAdjTys :: foreach (c :: Nat) (s :: Repl) (t :: List Ty) -> FreshTys c t -> substTys c s (shiftTys (Succ c) t) :~: t
substShiftAdjTys c s t ft = case adjacentShiftTys ft of Refl -> substShiftTys c s t

substShiftAdjCo :: foreach (c :: Nat) (s :: Repl) (t :: Co) -> FreshCo c t -> substCo c s (shiftCo (Succ c) t) :~: t
substShiftAdjCo c s t ft = case adjacentShiftCo ft of Refl -> substShiftCo c s t

substShiftAdjRCo :: foreach (c :: Nat) (s :: Repl) (t :: RCo) -> FreshRCo c t -> substRCo c s (shiftRCo (Succ c) t) :~: t
substShiftAdjRCo c s t ft = case adjacentShiftRCo ft of Refl -> substShiftRCo c s t

substShiftAdjRArgs :: foreach (c :: Nat) (s :: Repl) (t :: List RArg) -> FreshRArgs c t -> substRArgs c s (shiftRArgs (Succ c) t) :~: t
substShiftAdjRArgs c s t ft = case adjacentShiftRArgs ft of Refl -> substShiftRArgs c s t

substShiftAdjSubMultCo :: foreach (c :: Nat) (s :: Repl) (t :: SubMultCo) -> FreshSubMultCo c t -> substSubMultCo c s (shiftSubMultCo (Succ c) t) :~: t
substShiftAdjSubMultCo c s t ft = case adjacentShiftSubMultCo ft of Refl -> substShiftSubMultCo c s t

substShiftAdjSizeOrd :: foreach (c :: Nat) (s :: Repl) (t :: SizeOrdEv) -> FreshSizeOrd c t -> substSizeOrd c s (shiftSizeOrd (Succ c) t) :~: t
substShiftAdjSizeOrd c s t ft = case adjacentShiftSizeOrd ft of Refl -> substShiftSizeOrd c s t

substShiftAdjSizeSub :: foreach (c :: Nat) (s :: Repl) (t :: SizeSubEv) -> FreshSizeSub c t -> substSizeSub c s (shiftSizeSub (Succ c) t) :~: t
substShiftAdjSizeSub c s t ft = case adjacentShiftSizeSub ft of Refl -> substShiftSizeSub c s t

typeUnusedAdjustVar ::
    foreach (c :: Nat) (co :: Co) (y :: Nat) (r :: Maybe Nat) ->
    FreshCo c co ->
    thick c (shiftVar (Succ c) y) :~: r ->
    TypeUnusedE c (substEVar (termRepl (ECast (EVar c) co)) r)
typeUnusedAdjustVar _ _ _ Nothing fco _ = TUCast TUVar fco
typeUnusedAdjustVar _ _ _ (Just _) _ _ = TUVar

-- | Generalized 'adjustLamBody' invariance for 'TypeUnusedE'.
typeUnusedAdjustAt ::
    foreach (c :: Nat) (co :: Co) (e :: Expr) ->
    FreshCo c co ->
    TypeUnusedE c e ->
    TypeUnusedE c (substE c (termRepl (ECast (EVar c) co)) (shiftE (Succ c) e))
typeUnusedAdjustAt c co (EVar y) fco TUVar = typeUnusedAdjustVar c co y (thick c (shiftVar (Succ c) y)) fco Refl
typeUnusedAdjustAt _ _ (EMatch _) _ TUMatch = TUMatch
typeUnusedAdjustAt _ _ EMultOne _ TUMultOne = TUMultOne
typeUnusedAdjustAt _ _ EMultMany _ TUMultMany = TUMultMany
typeUnusedAdjustAt c co (EMultMul p q) fco (TUMultMul pp pq) =
    TUMultMul (typeUnusedAdjustAt c co p fco pp) (typeUnusedAdjustAt c co q fco pq)
typeUnusedAdjustAt _ _ ESize0 _ TUSize0 = TUSize0
typeUnusedAdjustAt c co (ESizeUp i) fco (TUSizeUp pi0) =
    TUSizeUp (typeUnusedAdjustAt c co i fco pi0)
typeUnusedAdjustAt c co (ESolo i) fco (TUSolo pi0) =
    TUSolo (typeUnusedAdjustAt c co i fco pi0)
typeUnusedAdjustAt c co (ESizeMax i j) fco (TUSizeMax pi0 pj0) =
    TUSizeMax (typeUnusedAdjustAt c co i fco pi0) (typeUnusedAdjustAt c co j fco pj0)
typeUnusedAdjustAt c co (ESizeFin i) fco (TUSizeFin pi0) =
    TUSizeFin (typeUnusedAdjustAt c co i fco pi0)
typeUnusedAdjustAt _ _ ESizeInfty _ TUSizeInfty = TUSizeInfty
typeUnusedAdjustAt c co (ELam _ pi a b) fco (TULam ppi pa pb) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) pi ppi of
        Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) a pa of
            Refl -> TULam ppi pa (typeUnusedAdjustAt (Succ c) (shiftCo Zero co) b (freshShiftCo Zero fco) pb)
typeUnusedAdjustAt c co (ELamR _ _ pi a b) fco (TULamR ppi pa pb) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) pi ppi of
        Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) a pa of
            Refl -> TULamR ppi pa (typeUnusedAdjustAt (Succ c) (shiftCo Zero co) b (freshShiftCo Zero fco) pb)
typeUnusedAdjustAt c co (EIntAdd _ f a) fco (TUIntAdd pf pa) =
    TUIntAdd (typeUnusedAdjustAt c co f fco pf) (typeUnusedAdjustAt c co a fco pa)
typeUnusedAdjustAt c co (EApp f a) fco (TUApp pf pa) =
    TUApp (typeUnusedAdjustAt c co f fco pf) (typeUnusedAdjustAt c co a fco pa)
typeUnusedAdjustAt c co (ECaseSolo f a) fco (TUCaseSolo pf pa) =
    TUCaseSolo (typeUnusedAdjustAt c co f fco pf) (typeUnusedAdjustAt c co a fco pa)
typeUnusedAdjustAt c co (ETLam _ k b) fco (TUTLam pk pb) =
    case substShiftAdjK c (termRepl (ECast (EVar c) co)) k pk of
        Refl -> TUTLam pk (typeUnusedAdjustAt (Succ c) (shiftCo Zero co) b (freshShiftCo Zero fco) pb)
typeUnusedAdjustAt c co (ETApp e t) fco (TUTApp pe pt) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t pt of
        Refl -> TUTApp (typeUnusedAdjustAt c co e fco pe) pt
typeUnusedAdjustAt c co (ECoLam t1 t2 b) fco (TUCoLam p1 p2 pb) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t1 p1 of
        Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t2 p2 of
            Refl -> TUCoLam p1 p2 (typeUnusedAdjustAt (Succ c) (shiftCo Zero co) b (freshShiftCo Zero fco) pb)
typeUnusedAdjustAt c co (ECoLamR t1 t2 b) fco (TUCoLamR p1 p2 pb) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t1 p1 of
        Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t2 p2 of
            Refl -> TUCoLamR p1 p2 (typeUnusedAdjustAt (Succ c) (shiftCo Zero co) b (freshShiftCo Zero fco) pb)
typeUnusedAdjustAt c co (EPack t w e) fco (TUPack pt pw pe) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t pt of
        Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) w pw of
            Refl -> TUPack pt pw (typeUnusedAdjustAt c co e fco pe)
typeUnusedAdjustAt c co (EUnpack pi t1 pkg t2 body) fco (TUUnpack ppi pt1 ppkg pt2 pbody) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) pi ppi of
        Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t1 pt1 of
            Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t2 pt2 of
                Refl ->
                    TUUnpack
                        ppi
                        pt1
                        (typeUnusedAdjustAt c co pkg fco ppkg)
                        pt2
                        (typeUnusedAdjustAt (Succ (Succ c)) (shiftCo Zero (shiftCo Zero co)) body (freshShiftCo Zero (freshShiftCo Zero fco)) pbody)
typeUnusedAdjustAt c co (EObservedCase t1 orig cur t2 arms) fco (TUObservedCase pt1 porig pcur pt2 parms) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t1 pt1 of
        Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t2 pt2 of
            Refl ->
                TUObservedCase
                    pt1
                    (typeUnusedAdjustAt c co orig fco porig)
                    (typeUnusedAdjustAt c co cur fco pcur)
                    pt2
                    (typeUnusedAdjustAtEs (Succ (Succ c)) (shiftCo Zero (shiftCo Zero co)) arms (freshShiftCo Zero (freshShiftCo Zero fco)) parms)
typeUnusedAdjustAt c co (EObservedField t pkg e) fco (TUObservedField pt ppkg pe) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t pt of
        Refl -> TUObservedField pt (typeUnusedAdjustAt c co pkg fco ppkg) (typeUnusedAdjustAt c co e fco pe)
typeUnusedAdjustAt c co (EPrivateField t e pkg) fco (TUPrivateField pt pe ppkg) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t pt of
        Refl -> TUPrivateField pt (typeUnusedAdjustAt c co e fco pe) (typeUnusedAdjustAt c co pkg fco ppkg)
typeUnusedAdjustAt c co (EUnpackNested t1 p t2 arms) fco (TUUnpackNested pt1 pp pt2 parms) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t1 pt1 of
        Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t2 pt2 of
            Refl ->
                TUUnpackNested
                    pt1
                    (typeUnusedAdjustAt c co p fco pp)
                    pt2
                    (typeUnusedAdjustAtEs (Succ (Succ c)) (shiftCo Zero (shiftCo Zero co)) arms (freshShiftCo Zero (freshShiftCo Zero fco)) parms)
typeUnusedAdjustAt c co (EUnpackCase t1 pkg t2 arms) fco (TUUnpackCase pt1 ppkg pt2 parms) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t1 pt1 of
        Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t2 pt2 of
            Refl ->
                TUUnpackCase
                    pt1
                    (typeUnusedAdjustAt c co pkg fco ppkg)
                    pt2
                    (typeUnusedAdjustAtEs (Succ c) (shiftCo Zero co) arms (freshShiftCo Zero fco) parms)
typeUnusedAdjustAt c co (EUnpackPack pi t1 w e body) fco (TUUnpackPack ppi pt1 pw pe pbody) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) pi ppi of
        Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t1 pt1 of
            Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) w pw of
                Refl ->
                    TUUnpackPack
                        ppi
                        pt1
                        pw
                        (typeUnusedAdjustAt c co e fco pe)
                        (typeUnusedAdjustAt (Succ (Succ c)) (shiftCo Zero (shiftCo Zero co)) body (freshShiftCo Zero (freshShiftCo Zero fco)) pbody)
typeUnusedAdjustAt c co (ECoApp e k) fco (TUCoApp pe pk) =
    case substShiftAdjCo c (termRepl (ECast (EVar c) co)) k pk of
        Refl -> TUCoApp (typeUnusedAdjustAt c co e fco pe) pk
typeUnusedAdjustAt c co (ECoAppR e k) fco (TUCoAppR pe pk) =
    case substShiftAdjRCo c (termRepl (ECast (EVar c) co)) k pk of
        Refl -> TUCoAppR (typeUnusedAdjustAt c co e fco pe) pk
typeUnusedAdjustAt c co (ECast e k) fco (TUCast pe pk) =
    case substShiftAdjCo c (termRepl (ECast (EVar c) co)) k pk of
        Refl -> TUCast (typeUnusedAdjustAt c co e fco pe) pk
typeUnusedAdjustAt c co (ECastR e k) fco (TUCastR pe pk) =
    case substShiftAdjRCo c (termRepl (ECast (EVar c) co)) k pk of
        Refl -> TUCastR (typeUnusedAdjustAt c co e fco pe) pk
typeUnusedAdjustAt c co (ESubMult e sc) fco (TUSubMult pe psc) =
    case substShiftAdjSubMultCo c (termRepl (ECast (EVar c) co)) sc psc of
        Refl -> TUSubMult (typeUnusedAdjustAt c co e fco pe) psc
typeUnusedAdjustAt c co (ESizeOrdLam p b) fco (TUSizeOrdLam pp pb) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) p pp of
        Refl -> TUSizeOrdLam pp (typeUnusedAdjustAt (Succ c) (shiftCo Zero co) b (freshShiftCo Zero fco) pb)
typeUnusedAdjustAt c co (ESizeSubLam a b e) fco (TUSizeSubLam pa pb pe) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) a pa of
        Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) b pb of
            Refl -> TUSizeSubLam pa pb (typeUnusedAdjustAt (Succ c) (shiftCo Zero co) e (freshShiftCo Zero fco) pe)
typeUnusedAdjustAt c co (ESizeOrdApp f ev) fco (TUSizeOrdApp pf pev) =
    case substShiftAdjSizeOrd c (termRepl (ECast (EVar c) co)) ev pev of
        Refl -> TUSizeOrdApp (typeUnusedAdjustAt c co f fco pf) pev
typeUnusedAdjustAt c co (ESizeSubApp f ev) fco (TUSizeSubApp pf pev) =
    case substShiftAdjSizeSub c (termRepl (ECast (EVar c) co)) ev pev of
        Refl -> TUSizeSubApp (typeUnusedAdjustAt c co f fco pf) pev
typeUnusedAdjustAt c co (EDelay _ i f g) fco (TUDelay pi pf pg) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) i pi of
        Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) f pf of
            Refl -> TUDelay pi pf (typeUnusedAdjustAt c co g fco pg)
typeUnusedAdjustAt c co (EForce j ev d) fco (TUForce pj pev pd) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) j pj of
        Refl -> case substShiftAdjSizeOrd c (termRepl (ECast (EVar c) co)) ev pev of
            Refl -> TUForce pj pev (typeUnusedAdjustAt c co d fco pd)
typeUnusedAdjustAt c co (ECoerceSize e ev) fco (TUCoerceSize pe pev) =
    case substShiftAdjSizeSub c (termRepl (ECast (EVar c) co)) ev pev of
        Refl -> TUCoerceSize (typeUnusedAdjustAt c co e fco pe) pev
typeUnusedAdjustAt c co (ECon _ _ ts _ xs kos es) fco (TUCon pts pxs pkos pes) =
    case substShiftAdjTys c (termRepl (ECast (EVar c) co)) ts pts of
        Refl -> case substShiftAdjTys c (termRepl (ECast (EVar c) co)) xs pxs of
            Refl -> case substShiftAdjRArgs c (termRepl (ECast (EVar c) co)) kos pkos of
                Refl -> TUCon pts pxs pkos (typeUnusedAdjustAtEs c co es fco pes)
typeUnusedAdjustAt c co (ECaseLit e r _ alts def) fco (TUCaseLit pe pr palts pdef) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) r pr of
        Refl ->
            TUCaseLit
                (typeUnusedAdjustAt c co e fco pe)
                pr
                (typeUnusedAdjustAtEs (Succ c) (shiftCo Zero co) alts (freshShiftCo Zero fco) palts)
                (typeUnusedAdjustAt (Succ c) (shiftCo Zero co) def (freshShiftCo Zero fco) pdef)
typeUnusedAdjustAt c co (ECase q e r alts) fco (TUCase pq pe pr palts) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) q pq of
        Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) r pr of
            Refl -> TUCase pq (typeUnusedAdjustAt c co e fco pe) pr (typeUnusedAdjustAtEs c co alts fco palts)
typeUnusedAdjustAt c co (ECaseMatch e r m u) fco (TUCaseMatch pe pr pm pu) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) r pr of
        Refl -> TUCaseMatch (typeUnusedAdjustAt c co e fco pe) pr (typeUnusedAdjustAt c co m fco pm) (typeUnusedAdjustAt c co u fco pu)
typeUnusedAdjustAt c co (ECaseR q i e k r alts) fco (TUCaseR pq pi pe pk pr palts) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) q pq of
        Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) i pi of
            Refl -> case substShiftAdjCo c (termRepl (ECast (EVar c) co)) k pk of
                Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) r pr of
                    Refl -> TUCaseR pq pi (typeUnusedAdjustAt c co e fco pe) pk pr (typeUnusedAdjustAtEs c co alts fco palts)
typeUnusedAdjustAt c co (ELet pi a e b) fco (TULet ppi pa pe pb) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) pi ppi of
        Refl -> case substShiftAdjTy c (termRepl (ECast (EVar c) co)) a pa of
            Refl -> TULet ppi pa (typeUnusedAdjustAt c co e fco pe) (typeUnusedAdjustAt (Succ c) (shiftCo Zero co) b (freshShiftCo Zero fco) pb)
typeUnusedAdjustAt c co (EFix a e) fco (TUFix pa pe) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) a pa of
        Refl -> TUFix pa (typeUnusedAdjustAt (Succ c) (shiftCo Zero co) e (freshShiftCo Zero fco) pe)
typeUnusedAdjustAt _ _ (ELit _) _ TULit = TULit
typeUnusedAdjustAt c co (ETy t) fco (TUTy pt) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) t pt of
        Refl -> TUTy pt
typeUnusedAdjustAt c co (EAbsurd r k) fco (TUAbsurd pr pk) =
    case substShiftAdjTy c (termRepl (ECast (EVar c) co)) r pr of
        Refl -> case substShiftAdjCo c (termRepl (ECast (EVar c) co)) k pk of
            Refl -> TUAbsurd pr pk

-- | 'typeUnusedAdjustAt' on a list of expressions.
typeUnusedAdjustAtEs ::
    foreach (c :: Nat) (co :: Co) (es :: List Expr) ->
    FreshCo c co ->
    TypeUnusedEs c es ->
    TypeUnusedEs c (substEs c (termRepl (ECast (EVar c) co)) (shiftEs (Succ c) es))
typeUnusedAdjustAtEs _ _ [] _ TUNil = TUNil
typeUnusedAdjustAtEs c co (e : es) fco (TUCons pe pes) =
    TUCons (typeUnusedAdjustAt c co e fco pe) (typeUnusedAdjustAtEs c co es fco pes)

-- | 'adjustLamBody' preserves 'TypeUnusedE Zero'.
typeUnusedAdjustLamBody ::
    foreach (ca :: Co) (e :: Expr) ->
    TypeUnusedE Zero e ->
    TypeUnusedE Zero (adjustLamBody ca e)
typeUnusedAdjustLamBody ca e tu =
    typeUnusedAdjustAt Zero (CoSym (shiftCo Zero ca)) e (fCoCoSym (freshShiftedCo Zero ca)) tu

-- | Decide whether index @x@ is absent from all type, kind, and coercion children of @e@.
typeUnusedEDec :: foreach (x :: Nat) (e :: Expr) -> Maybe (TypeUnusedE x e)
typeUnusedEDec _ (EVar _) = Just TUVar
typeUnusedEDec _ (EMatch _) = Just TUMatch
typeUnusedEDec _ EMultOne = Just TUMultOne
typeUnusedEDec _ EMultMany = Just TUMultMany
typeUnusedEDec x (EMultMul p q) =
    typeUnusedEDec x p >>=? \pp -> typeUnusedEDec x q >>=? \pq -> Just (TUMultMul pp pq)
typeUnusedEDec _ ESize0 = Just TUSize0
typeUnusedEDec x (ESizeUp i) =
    typeUnusedEDec x i >>=? \pi0 -> Just (TUSizeUp pi0)
typeUnusedEDec x (ESolo i) =
    typeUnusedEDec x i >>=? \pi0 -> Just (TUSolo pi0)
typeUnusedEDec x (ESizeMax i j) =
    typeUnusedEDec x i >>=? \pi0 -> typeUnusedEDec x j >>=? \pj0 -> Just (TUSizeMax pi0 pj0)
typeUnusedEDec x (ESizeFin i) =
    typeUnusedEDec x i >>=? \pi0 -> Just (TUSizeFin pi0)
typeUnusedEDec _ ESizeInfty = Just TUSizeInfty
typeUnusedEDec x (ELam _ pi a b) =
    freshDecTy x pi >>=? \ppi ->
        freshDecTy x a >>=? \pa ->
            typeUnusedEDec (Succ x) b >>=? \pb -> Just (TULam ppi pa pb)
typeUnusedEDec x (ELamR _ _ pi a b) =
    freshDecTy x pi >>=? \ppi ->
        freshDecTy x a >>=? \pa ->
            typeUnusedEDec (Succ x) b >>=? \pb -> Just (TULamR ppi pa pb)
typeUnusedEDec x (EIntAdd _ f a) =
    typeUnusedEDec x f >>=? \pf -> typeUnusedEDec x a >>=? \pa -> Just (TUIntAdd pf pa)
typeUnusedEDec x (EApp f a) =
    typeUnusedEDec x f >>=? \pf -> typeUnusedEDec x a >>=? \pa -> Just (TUApp pf pa)
typeUnusedEDec x (ECaseSolo f a) =
    typeUnusedEDec x f >>=? \pf -> typeUnusedEDec x a >>=? \pa -> Just (TUCaseSolo pf pa)
typeUnusedEDec x (ETLam _ k b) =
    freshDecK x k >>=? \pk -> typeUnusedEDec (Succ x) b >>=? \pb -> Just (TUTLam pk pb)
typeUnusedEDec x (ETApp e t) =
    typeUnusedEDec x e >>=? \pe -> freshDecTy x t >>=? \pt -> Just (TUTApp pe pt)
typeUnusedEDec x (ECoLam t1 t2 b) =
    freshDecTy x t1 >>=? \p1 ->
        freshDecTy x t2 >>=? \p2 ->
            typeUnusedEDec (Succ x) b >>=? \pb -> Just (TUCoLam p1 p2 pb)
typeUnusedEDec x (ECoLamR t1 t2 b) =
    freshDecTy x t1 >>=? \p1 ->
        freshDecTy x t2 >>=? \p2 ->
            typeUnusedEDec (Succ x) b >>=? \pb -> Just (TUCoLamR p1 p2 pb)
typeUnusedEDec x (EPack t w e) =
    freshDecTy x t >>=? \pt ->
        freshDecTy x w >>=? \pw ->
            typeUnusedEDec x e >>=? \pe -> Just (TUPack pt pw pe)
typeUnusedEDec x (EUnpack pi t1 pkg t2 body) =
    freshDecTy x pi >>=? \ppi ->
        freshDecTy x t1 >>=? \pt1 ->
            typeUnusedEDec x pkg >>=? \ppkg ->
                freshDecTy x t2 >>=? \pt2 ->
                    typeUnusedEDec (Succ (Succ x)) body >>=? \pbody -> Just (TUUnpack ppi pt1 ppkg pt2 pbody)
typeUnusedEDec x (EObservedCase t1 orig cur t2 arms) =
    freshDecTy x t1 >>=? \pt1 ->
        typeUnusedEDec x orig >>=? \porig ->
            typeUnusedEDec x cur >>=? \pcur ->
                freshDecTy x t2 >>=? \pt2 ->
                    typeUnusedEsDec (Succ (Succ x)) arms >>=? \parms -> Just (TUObservedCase pt1 porig pcur pt2 parms)
typeUnusedEDec x (EObservedField t pkg e) =
    freshDecTy x t >>=? \pt ->
        typeUnusedEDec x pkg >>=? \ppkg ->
            typeUnusedEDec x e >>=? \pe -> Just (TUObservedField pt ppkg pe)
typeUnusedEDec x (EPrivateField t e pkg) =
    freshDecTy x t >>=? \pt ->
        typeUnusedEDec x e >>=? \pe ->
            typeUnusedEDec x pkg >>=? \ppkg -> Just (TUPrivateField pt pe ppkg)
typeUnusedEDec x (EUnpackNested t1 p t2 arms) =
    freshDecTy x t1 >>=? \pt1 ->
        typeUnusedEDec x p >>=? \pp ->
            freshDecTy x t2 >>=? \pt2 ->
                typeUnusedEsDec (Succ (Succ x)) arms >>=? \parms -> Just (TUUnpackNested pt1 pp pt2 parms)
typeUnusedEDec x (EUnpackCase t1 pkg t2 arms) =
    freshDecTy x t1 >>=? \pt1 ->
        typeUnusedEDec x pkg >>=? \ppkg ->
            freshDecTy x t2 >>=? \pt2 ->
                typeUnusedEsDec (Succ x) arms >>=? \parms -> Just (TUUnpackCase pt1 ppkg pt2 parms)
typeUnusedEDec x (EUnpackPack pi t1 w e body) =
    freshDecTy x pi >>=? \ppi ->
        freshDecTy x t1 >>=? \pt1 ->
            freshDecTy x w >>=? \pw ->
                typeUnusedEDec x e >>=? \pe ->
                    typeUnusedEDec (Succ (Succ x)) body >>=? \pbody -> Just (TUUnpackPack ppi pt1 pw pe pbody)
typeUnusedEDec x (ECoApp e co) =
    typeUnusedEDec x e >>=? \pe -> freshDecCo x co >>=? \pco -> Just (TUCoApp pe pco)
typeUnusedEDec x (ECoAppR e rco) =
    typeUnusedEDec x e >>=? \pe -> freshDecRCo x rco >>=? \prco -> Just (TUCoAppR pe prco)
typeUnusedEDec x (ECast e co) =
    typeUnusedEDec x e >>=? \pe -> freshDecCo x co >>=? \pco -> Just (TUCast pe pco)
typeUnusedEDec x (ECastR e rco) =
    typeUnusedEDec x e >>=? \pe -> freshDecRCo x rco >>=? \prco -> Just (TUCastR pe prco)
typeUnusedEDec x (ESubMult e sc) =
    typeUnusedEDec x e >>=? \pe -> freshDecSubMultCo x sc >>=? \psc -> Just (TUSubMult pe psc)
typeUnusedEDec x (ESizeOrdLam p b) =
    freshDecTy x p >>=? \pp -> typeUnusedEDec (Succ x) b >>=? \pb -> Just (TUSizeOrdLam pp pb)
typeUnusedEDec x (ESizeSubLam a b e) =
    freshDecTy x a >>=? \pa ->
        freshDecTy x b >>=? \pb ->
            typeUnusedEDec (Succ x) e >>=? \pe -> Just (TUSizeSubLam pa pb pe)
typeUnusedEDec x (ESizeOrdApp f ev) =
    typeUnusedEDec x f >>=? \pf -> freshDecSizeOrd x ev >>=? \pev -> Just (TUSizeOrdApp pf pev)
typeUnusedEDec x (ESizeSubApp f ev) =
    typeUnusedEDec x f >>=? \pf -> freshDecSizeSub x ev >>=? \pev -> Just (TUSizeSubApp pf pev)
typeUnusedEDec x (EDelay _ i f g) =
    freshDecTy x i >>=? \pi ->
        freshDecTy x f >>=? \pf ->
            typeUnusedEDec x g >>=? \pg -> Just (TUDelay pi pf pg)
typeUnusedEDec x (EForce j ev d) =
    freshDecTy x j >>=? \pj ->
        freshDecSizeOrd x ev >>=? \pev ->
            typeUnusedEDec x d >>=? \pd -> Just (TUForce pj pev pd)
typeUnusedEDec x (ECoerceSize e ev) =
    typeUnusedEDec x e >>=? \pe -> freshDecSizeSub x ev >>=? \pev -> Just (TUCoerceSize pe pev)
typeUnusedEDec x (ECon _ _ ts _ xs kos es) =
    freshDecTys x ts >>=? \pts ->
        freshDecTys x xs >>=? \pxs ->
            freshDecRArgs x kos >>=? \pkos ->
                typeUnusedEsDec x es >>=? \pes -> Just (TUCon pts pxs pkos pes)
typeUnusedEDec x (ECaseLit e r _ alts def) =
    typeUnusedEDec x e >>=? \pe ->
        freshDecTy x r >>=? \pr ->
            typeUnusedEsDec (Succ x) alts >>=? \palts ->
                typeUnusedEDec (Succ x) def >>=? \pdef -> Just (TUCaseLit pe pr palts pdef)
typeUnusedEDec x (ECase q e r alts) =
    freshDecTy x q >>=? \pq ->
        typeUnusedEDec x e >>=? \pe ->
            freshDecTy x r >>=? \pr ->
                typeUnusedEsDec x alts >>=? \palts -> Just (TUCase pq pe pr palts)
typeUnusedEDec x (ECaseMatch e r m u) =
    typeUnusedEDec x e >>=? \pe ->
        freshDecTy x r >>=? \pr ->
            typeUnusedEDec x m >>=? \pm ->
                typeUnusedEDec x u >>=? \pu -> Just (TUCaseMatch pe pr pm pu)
typeUnusedEDec x (ECaseR q i e co r alts) =
    freshDecTy x q >>=? \pq ->
        freshDecTy x i >>=? \pi ->
            typeUnusedEDec x e >>=? \pe ->
                freshDecCo x co >>=? \pco ->
                    freshDecTy x r >>=? \pr ->
                        typeUnusedEsDec x alts >>=? \palts -> Just (TUCaseR pq pi pe pco pr palts)
typeUnusedEDec x (ELet pi a e b) =
    freshDecTy x pi >>=? \ppi ->
        freshDecTy x a >>=? \pa ->
            typeUnusedEDec x e >>=? \pe ->
                typeUnusedEDec (Succ x) b >>=? \pb -> Just (TULet ppi pa pe pb)
typeUnusedEDec x (EFix a e) =
    freshDecTy x a >>=? \pa -> typeUnusedEDec (Succ x) e >>=? \pe -> Just (TUFix pa pe)
typeUnusedEDec _ (ELit _) = Just TULit
typeUnusedEDec x (ETy t) = freshDecTy x t >>=? \pt -> Just (TUTy pt)
typeUnusedEDec x (EAbsurd r co) =
    freshDecTy x r >>=? \pr -> freshDecCo x co >>=? \pco -> Just (TUAbsurd pr pco)

-- | Decide 'TypeUnusedEs' on a list of expressions.
typeUnusedEsDec :: foreach (x :: Nat) (es :: List Expr) -> Maybe (TypeUnusedEs x es)
typeUnusedEsDec _ [] = Just TUNil
typeUnusedEsDec x (e : es) =
    typeUnusedEDec x e >>=? \pe -> typeUnusedEsDec x es >>=? \pes -> Just (TUCons pe pes)

-- | See Note [Linear let-bound term-variable index restriction].
type LetIndexOk :: Ty -> Expr -> Type
data LetIndexOk mp body where
    LetIndexMany :: LetIndexOk TMultMany body
    LetIndexFresh :: TypeUnusedE Zero body -> LetIndexOk mp body

-- | Weakening preserves 'LetIndexOk'.
letIndexShift ::
    foreach (c :: Nat) (pi :: Ty) (body :: Expr) ->
    LetIndexOk pi body ->
    LetIndexOk (shiftTy c pi) (shiftE (Succ c) body)
letIndexShift _ _ _ LetIndexMany = LetIndexMany
letIndexShift c _ _ (LetIndexFresh tu) = LetIndexFresh (typeUnusedShiftE (Succ c) tu)

-- | Substitution preserves 'LetIndexOk'.
letIndexSubst ::
    foreach (c :: Nat) (s :: Repl) (pi :: Ty) (body :: Expr) ->
    LetIndexOk pi body ->
    LetIndexOk (substTy c s pi) (substE (Succ c) (shiftRepl Zero s) body)
letIndexSubst _ _ _ _ LetIndexMany = LetIndexMany
letIndexSubst c s _ body (LetIndexFresh tu) =
    LetIndexFresh (typeUnusedSubstAbove (Succ c) (shiftRepl Zero s) body ltZeroSucc (freshShiftedRepl s) tu)

-- | 'adjustLamBody' preserves 'LetIndexOk'.
letIndexAdjustLamBody ::
    foreach (ca :: Co) (pi :: Ty) (body :: Expr) ->
    LetIndexOk pi body ->
    LetIndexOk pi (adjustLamBody ca body)
letIndexAdjustLamBody _ _ _ LetIndexMany = LetIndexMany
letIndexAdjustLamBody ca _ body (LetIndexFresh tu) = LetIndexFresh (typeUnusedAdjustLamBody ca body tu)

-- | Decide 'LetIndexOk' with an O(1) fast path for 'TMultMany'.
letIndexDec :: foreach (pi :: Ty) (body :: Expr) -> Maybe (LetIndexOk pi body)
letIndexDec TMultMany _ = Just LetIndexMany
letIndexDec _ body = typeUnusedEDec Zero body >>=? \tu -> Just (LetIndexFresh tu)
