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
) where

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
    toSubstTy,
    toSubstTys,
 )
import DHCore.Type (maybeSucc (..), shiftVar (..), thick (..))
import Data.Decision (Dec (..), absurd)
import Data.Kind (Type)
import Data.List.Thinning.Dependent (shiftVarMonoLtE)
import Data.Nat.Dependent (LE (..), LTNat, Nat (..))
import Data.Nat.Order.Dependent (Neq (..), decNeq, invLTSucc, ltZeroSucc)
import qualified Data.Nat.Order.Dependent as Ord
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

-- | Irreflexivity of 'Neq', polymorphic in the result type.
neqIrrefl :: Neq x x -> a
neqIrrefl p = absurd (Ord.neqIrrefl p)

-- | A shift keeps two variables different.
neqShift :: foreach (c :: Nat) -> Neq x y -> Neq (shiftVar c x) (shiftVar c y)
neqShift c (NeqLt p) = NeqLt (shiftVarMonoLtE c p)
neqShift c (NeqGt p) = NeqGt (shiftVarMonoLtE c p)

-- | The result of 'thick' at another variable.
type Thicked :: Nat -> Nat -> Type
data Thicked c y where
    Thicked :: thick c y :~: Just z -> Thicked c y

-- | A shift at @c@ moves every variable away from @c@.
neqShifted :: foreach (c :: Nat) (y :: Nat) -> Neq c (shiftVar c y)
neqShifted Zero _ = NeqLt ltZeroSucc
neqShifted (Succ _) Zero = NeqGt ltZeroSucc
neqShifted (Succ c) (Succ y) = case neqShifted c y of
    NeqLt p -> NeqLt (LESucc p)
    NeqGt p -> NeqGt (LESucc p)

-- | 'thick' keeps a variable that is not the cutoff.
neqThick :: Neq c y -> Thicked c y
neqThick (NeqLt (LESucc LEZero)) = Thicked Refl
neqThick (NeqLt (LESucc (LESucc p))) = case neqThick (NeqLt (LESucc p)) of
    Thicked Refl -> Thicked Refl
neqThick (NeqGt (LESucc LEZero)) = Thicked Refl
neqThick (NeqGt (LESucc (LESucc p))) = case neqThick (NeqGt (LESucc p)) of
    Thicked Refl -> Thicked Refl

-- | Decide whether two variables are different.
neqDec :: foreach (x :: Nat) (y :: Nat) -> Maybe (Neq x y)
neqDec x y = case decNeq x y of
    Yes n -> Just n
    No _ -> Nothing

-- | Two different variables, one level down.
neqPred :: Neq (Succ x) (Succ y) -> Neq x y
neqPred (NeqLt p) = NeqLt (invLTSucc p)
neqPred (NeqGt p) = NeqGt (invLTSucc p)

{- | The result of 'thick' at a variable different from @x@: the substituted
variable, or a variable different from @x@.
-}
type ThickNeq :: Nat -> Maybe Nat -> Type
data ThickNeq x r where
    TNNothing :: ThickNeq x Nothing
    TNJust :: Neq x z -> ThickNeq x (Just z)

-- | 'maybeSucc' never gives the variable zero.
thickNeqZero :: foreach (r :: Maybe Nat) -> ThickNeq Zero (maybeSucc r)
thickNeqZero Nothing = TNNothing
thickNeqZero (Just _) = TNJust (NeqLt ltZeroSucc)

-- | 'ThickNeq' one level up.
thickNeqSucc :: ThickNeq x r -> ThickNeq (Succ x) (maybeSucc r)
thickNeqSucc TNNothing = TNNothing
thickNeqSucc (TNJust (NeqLt p)) = TNJust (NeqLt (LESucc p))
thickNeqSucc (TNJust (NeqGt p)) = TNJust (NeqGt (LESucc p))

-- | A substitution at @c@ above @x@ keeps a variable different from @x@.
thickNeq :: forall x. foreach (c :: Nat) (y :: Nat) -> LTNat x c -> Neq x y -> ThickNeq x (thick c y)
thickNeq Zero _ lt _ = case lt of {}
thickNeq (Succ _) Zero _ n = TNJust n
thickNeq (Succ c) (Succ y) (LESucc LEZero) _ = thickNeqZero (thick c y)
thickNeq (Succ c) (Succ y) (LESucc (LESucc lt)) n = thickNeqSucc (thickNeq c y (LESucc lt) (neqPred n))

-- | Shifting at two adjacent cutoffs agrees on a variable distinct from @c@.
adjacentShiftVar :: Neq c y -> shiftVar (Succ c) y :~: shiftVar c y
adjacentShiftVar (NeqLt (LESucc LEZero)) = Refl
adjacentShiftVar (NeqLt (LESucc (LESucc p))) = case adjacentShiftVar (NeqLt (LESucc p)) of Refl -> Refl
adjacentShiftVar (NeqGt (LESucc LEZero)) = Refl
adjacentShiftVar (NeqGt (LESucc (LESucc p))) = case adjacentShiftVar (NeqGt (LESucc p)) of Refl -> Refl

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

-- | Construct 'FreshTy' for 'TArr'.
fTyTArr :: FreshTy x a0 -> FreshTy x a1 -> FreshTy x a2 -> FreshTy x (TArr a0 a1 a2)
fTyTArr fr0 fr1 fr2 = case freshTyView fr0 of
    FreshTyView a0 p0 -> case freshTyView fr1 of
        FreshTyView a1 p1 -> case freshTyView fr2 of
            FreshTyView a2 p2 ->
                FreshTy
                    (TArr a0 a1 a2)
                    (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrOne4 p1) (FrArgsCons4 (FrOne4 p2) FrArgsNil4))))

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
fEETLam :: FreshK x a0 -> FreshE (Succ x) a1 -> FreshE x (ETLam a0 a1)
fEETLam (FreshK a0 p0) (FreshE a1 p1) =
    FreshE (ETLam a0 a1) (FrCon4 (FrArgsCons4 (FrOne4 p0) (FrArgsCons4 (FrUnder4 (FrOne4 p1)) FrArgsNil4)))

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
                                        (FrOne4 (FrVar4 (NeqGt (LESucc LEZero))))
                                        (FrArgsCons4 (FrOne4 (FrVar4 (NeqGt (LESucc LEZero)))) FrArgsNil4)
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
        forall x s rt rco rrco re.
        foreach (s' :: Repl) ->
        s :~: s' ->
        toDescRepl s' :~: 'Repl4 rt rco rrco re ->
        FreshRepl4 x rt rco rrco re ->
        FreshRepl4View x s

toFreshRepl4 :: FreshRepl x s -> FreshRepl4View x s
toFreshRepl4 (FreshRepl frt (FreshRArg (RANom k) (FrCon4 (FrArgsCons4 (FrOne4 pk) FrArgsNil4))) (FreshE e pe)) =
    case freshTyView frt of
        FreshTyView t pt -> FreshRepl4View (Repl t (RANom k) e) Refl Refl (FreshRepl4 pt pk (FrCon4 (FrArgsCons4 (FrOne4 pk) FrArgsNil4)) pe)
toFreshRepl4 (FreshRepl frt (FreshRArg (RARep r) (FrCon4 (FrArgsCons4 (FrOne4 pr) FrArgsNil4))) (FreshE e pe)) =
    case freshTyView frt of
        FreshTyView t pt -> FreshRepl4View (Repl t (RARep r) e) Refl Refl (FreshRepl4 pt freshDummyCo4 pr pe)
toFreshRepl4 (FreshRepl frt (FreshRArg (RAPhant a b) _) (FreshE e pe)) =
    case freshTyView frt of
        FreshTyView t pt -> FreshRepl4View (Repl t (RAPhant a b) e) Refl Refl (FreshRepl4 pt freshDummyCo4 freshDummyRCo4 pe)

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
freshFlagTy x (THidden a0) = freshFlagE x a0
freshFlagTy x (TArr a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagTy x a2))
freshFlagTy x (TAll a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagK x a1) (freshFlagTy (Succ x) a2))
freshFlagTy x (TExists _ a1 a2) = freshBoth (freshFlagK x a1) (freshFlagTy (Succ x) a2)
freshFlagTy x (TPi _ a1 a2) = freshBoth (freshFlagTy x a1) (freshFlagTy (Succ x) a2)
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
freshFlagCo x (CoCase a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagCo x a1) (freshFlagCos x a2))
freshFlagCo x (CoCaseR a0 a1 a2 a3 a4 a5) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagCo x a1) (freshBoth (freshFlagCo x a2) (freshBoth (freshFlagCo x a3) (freshBoth (freshFlagCo x a4) (freshFlagCos x a5)))))
freshFlagCo x (CoFieldR _ _ a2 a3 a4 a5) = freshBoth (freshFlagTys x a2) (freshBoth (freshFlagRArgs x a3) (freshBoth (freshFlagEs x a4) (freshFlagRCo x a5)))
freshFlagCo x (CoCoArrL a0) = freshFlagRCo x a0
freshFlagCo x (CoCoArrR a0) = freshFlagRCo x a0
freshFlagCo x (CoKindDom a0) = freshFlagKCo x a0
freshFlagCo x (CoArr a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagCo x a1) (freshFlagCo x a2))
freshFlagCo x (CoAll a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagK x a1) (freshFlagCo (Succ x) a2))
freshFlagCo x (CoAllD a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagKCo x a1) (freshFlagCo (Succ x) a2))
freshFlagCo x (CoExists _ a1) = freshFlagCo x a1
freshFlagCo x (CoPi _ _ a2 a3) = freshBoth (freshFlagTy x a2) (freshFlagCo (Succ x) a3)
freshFlagCo x (CoPiD _ _ a2 a3) = freshBoth (freshFlagCo x a2) (freshFlagCo (Succ x) a3)
freshFlagCo x (CoCoArr a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagCo x a1) (freshFlagCo (Succ x) a2))
freshFlagCo x (CoPiDom a0) = freshFlagCo x a0
freshFlagCo x (CoDom a0) = freshFlagCo x a0
freshFlagCo x (CoCod a0) = freshFlagCo x a0
freshFlagCo x (CoInst a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoInstR a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoCoInst a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagCo x a1) (freshFlagCo x a2))
freshFlagCo x (CoGRefl a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagCo x a1)
freshFlagCo x (CoGReflFun a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagKCo x a1)
freshFlagCo x (CoLam a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo (Succ x) a1)
freshFlagCo x (CoLamR _ _ a2 a3) = freshBoth (freshFlagCo x a2) (freshFlagCo (Succ x) a3)
freshFlagCo x (CoTLam a0 a1) = freshBoth (freshFlagKCo x a0) (freshFlagCo (Succ x) a1)
freshFlagCo x (CoCoLam a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagCo x a1) (freshFlagCo (Succ x) a2))
freshFlagCo x (CoFix a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo (Succ x) a1)
freshFlagCo x (CoLet a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagCo x a1) (freshFlagCo (Succ x) a2))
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
freshFlagRCo x (RCoArr a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagRCo x a1) (freshFlagRCo x a2))
freshFlagRCo x (RCoAll a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagK x a1) (freshFlagRCo (Succ x) a2))
freshFlagRCo x (RCoAllD a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagKCo x a1) (freshFlagRCo (Succ x) a2))
freshFlagRCo x (RCoExists _ a1) = freshFlagRCo x a1
freshFlagRCo x (RCoPi _ _ a2 a3) = freshBoth (freshFlagTy x a2) (freshFlagRCo (Succ x) a3)
freshFlagRCo x (RCoPiD _ _ a2 a3) = freshBoth (freshFlagCo x a2) (freshFlagRCo (Succ x) a3)
freshFlagRCo x (RCoCon _ a1) = freshFlagRArgs x a1
freshFlagRCo x (RCoApp a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagCo x a1)
freshFlagRCo x (RCoDom a0) = freshFlagRCo x a0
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

-- | The free-variable test for 'RArg'.
freshFlagRArg :: Nat -> RArg -> Bool
freshFlagRArg x (RANom a0) = freshFlagCo x a0
freshFlagRArg x (RARep a0) = freshFlagRCo x a0
freshFlagRArg x (RAPhant a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagTy x a1)

-- | The free-variable test for 'List RArg'.
freshFlagRArgs :: Nat -> List RArg -> Bool
freshFlagRArgs _ [] = True
freshFlagRArgs x (a : as) = freshBoth (freshFlagRArg x a) (freshFlagRArgs x as)

-- | The free-variable test for 'Expr'.
freshFlagE :: Nat -> Expr -> Bool
freshFlagE x (EVar y) = freshIndex x y
freshFlagE _ (EMatch _) = True
freshFlagE x (ELam a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagE (Succ x) a1)
freshFlagE x (ELamR _ a1 a2) = freshBoth (freshFlagTy x a1) (freshFlagE (Succ x) a2)
freshFlagE x (EApp a0 a1) = freshBoth (freshFlagE x a0) (freshFlagE x a1)
freshFlagE x (ETLam a0 a1) = freshBoth (freshFlagK x a0) (freshFlagE (Succ x) a1)
freshFlagE x (ETApp a0 a1) = freshBoth (freshFlagE x a0) (freshFlagTy x a1)
freshFlagE x (ECoLam a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagE (Succ x) a2))
freshFlagE x (ECoLamR a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagE (Succ x) a2))
freshFlagE x (EPack a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagE x a2))
freshFlagE x (EUnpack a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshBoth (freshFlagTy x a2) (freshFlagE (Succ (Succ x)) a3)))
freshFlagE x (EObservedCase a0 a1 a2 a3 a4) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshBoth (freshFlagE x a2) (freshBoth (freshFlagTy x a3) (freshFlagEs (Succ (Succ x)) a4))))
freshFlagE x (EObservedField a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshFlagE x a2))
freshFlagE x (EPrivateField a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshFlagE x a2))
freshFlagE x (EUnpackNested a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshBoth (freshFlagTy x a2) (freshFlagEs (Succ (Succ x)) a3)))
freshFlagE x (EUnpackCase a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshBoth (freshFlagTy x a2) (freshFlagEs (Succ x) a3)))
freshFlagE x (EUnpackPack a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagE x a2) (freshFlagE (Succ (Succ x)) a3)))
freshFlagE x (ECoApp a0 a1) = freshBoth (freshFlagE x a0) (freshFlagCo x a1)
freshFlagE x (ECoAppR a0 a1) = freshBoth (freshFlagE x a0) (freshFlagRCo x a1)
freshFlagE x (ECast a0 a1) = freshBoth (freshFlagE x a0) (freshFlagCo x a1)
freshFlagE x (ECastR a0 a1) = freshBoth (freshFlagE x a0) (freshFlagRCo x a1)
freshFlagE x (ECon _ _ a2 _ a4 a5 a6) = freshBoth (freshFlagTys x a2) (freshBoth (freshFlagTys x a4) (freshBoth (freshFlagRArgs x a5) (freshFlagEs x a6)))
freshFlagE x (ECaseLit a0 a1 _ a3 a4) = freshBoth (freshFlagE x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagEs (Succ x) a3) (freshFlagE (Succ x) a4)))
freshFlagE x (ECase a0 a1 a2) = freshBoth (freshFlagE x a0) (freshBoth (freshFlagTy x a1) (freshFlagEs x a2))
freshFlagE x (ECaseMatch a0 a1 a2 a3) = freshBoth (freshFlagE x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagE x a2) (freshFlagE x a3)))
freshFlagE x (ECaseR a0 a1 a2 a3 a4) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshBoth (freshFlagCo x a2) (freshBoth (freshFlagTy x a3) (freshFlagEs x a4))))
freshFlagE x (ELet a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshFlagE (Succ x) a2))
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
freshFlagToDescTy x (THidden a0) = case freshFlagToDescE x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a0)) of Refl -> Refl
freshFlagToDescTy x (TArr a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescTy x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlag4 x (toDescTy a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshFlag4 x (toDescTy a2))) of Refl -> Refl
freshFlagToDescTy x (TAll a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescK x a1 of Refl -> case freshFlagToDescTy (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescTy a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescTy a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescTy a2))) of Refl -> Refl
freshFlagToDescTy x (TExists _ a1 a2) = case freshFlagToDescK x a1 of Refl -> case freshFlagToDescTy (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescTy a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescTy a2)) of Refl -> Refl
freshFlagToDescTy x (TPi _ a1 a2) = case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescTy (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescTy a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescTy a2)) of Refl -> Refl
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
freshFlagToDescCo x (CoCase a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCos x a2 of Refl -> case freshBoth4True (freshFlagList4 x (toDescCos a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshFlagList4 x (toDescCos a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshFlagList4 x (toDescCos a2))) of Refl -> Refl
freshFlagToDescCo x (CoCaseR a0 a1 a2 a3 a4 a5) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo x a2 of Refl -> case freshFlagToDescCo x a3 of Refl -> case freshFlagToDescCo x a4 of Refl -> case freshFlagToDescCos x a5 of Refl -> case freshBoth4True (freshFlagList4 x (toDescCos a5)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a4)) (freshFlagList4 x (toDescCos a5)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a3)) (freshBoth4 (freshFlag4 x (toDescCo a4)) (freshFlagList4 x (toDescCos a5))) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a2)) (freshBoth4 (freshFlag4 x (toDescCo a3)) (freshBoth4 (freshFlag4 x (toDescCo a4)) (freshFlagList4 x (toDescCos a5)))) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshBoth4 (freshFlag4 x (toDescCo a2)) (freshBoth4 (freshFlag4 x (toDescCo a3)) (freshBoth4 (freshFlag4 x (toDescCo a4)) (freshFlagList4 x (toDescCos a5))))) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshBoth4 (freshFlag4 x (toDescCo a2)) (freshBoth4 (freshFlag4 x (toDescCo a3)) (freshBoth4 (freshFlag4 x (toDescCo a4)) (freshFlagList4 x (toDescCos a5)))))) of Refl -> Refl
freshFlagToDescCo x (CoFieldR _ _ a2 a3 a4 a5) = case freshFlagToDescTys x a2 of Refl -> case freshFlagToDescRArgs x a3 of Refl -> case freshFlagToDescEs x a4 of Refl -> case freshFlagToDescRCo x a5 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a5)) of Refl -> case freshBothEq (freshFlagList4 x (toDescEs a4)) (freshFlag4 x (toDescRCo a5)) of Refl -> case freshBothEq (freshFlagList4 x (toDescRArgs a3)) (freshBoth4 (freshFlagList4 x (toDescEs a4)) (freshFlag4 x (toDescRCo a5))) of Refl -> case freshBothEq (freshFlagList4 x (toDescTys a2)) (freshBoth4 (freshFlagList4 x (toDescRArgs a3)) (freshBoth4 (freshFlagList4 x (toDescEs a4)) (freshFlag4 x (toDescRCo a5)))) of Refl -> Refl
freshFlagToDescCo x (CoCoArrL a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoCoArrR a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoKindDom a0) = case freshFlagToDescKCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescKCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoArr a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshFlag4 x (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshFlag4 x (toDescCo a2))) of Refl -> Refl
freshFlagToDescCo x (CoAll a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescK x a1 of Refl -> case freshFlagToDescCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescCo a2))) of Refl -> Refl
freshFlagToDescCo x (CoAllD a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescKCo x a1 of Refl -> case freshFlagToDescCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescKCo a1)) (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescKCo a1)) (freshFlag4 (Succ x) (toDescCo a2))) of Refl -> Refl
freshFlagToDescCo x (CoExists _ a1) = case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoPi _ _ a2 a3) = case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescCo (Succ x) a3 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshFlag4 (Succ x) (toDescCo a3)) of Refl -> Refl
freshFlagToDescCo x (CoPiD _ _ a2 a3) = case freshFlagToDescCo x a2 of Refl -> case freshFlagToDescCo (Succ x) a3 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a2)) (freshFlag4 (Succ x) (toDescCo a3)) of Refl -> Refl
freshFlagToDescCo x (CoCoArr a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshFlag4 (Succ x) (toDescCo a2))) of Refl -> Refl
freshFlagToDescCo x (CoPiDom a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoDom a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoCod a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescCo x (CoInst a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoInstR a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoCoInst a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshFlag4 x (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshFlag4 x (toDescCo a2))) of Refl -> Refl
freshFlagToDescCo x (CoGRefl a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoGReflFun a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescKCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescKCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescKCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoLam a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo (Succ x) a1 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 (Succ x) (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoLamR _ _ a2 a3) = case freshFlagToDescCo x a2 of Refl -> case freshFlagToDescCo (Succ x) a3 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a2)) (freshFlag4 (Succ x) (toDescCo a3)) of Refl -> Refl
freshFlagToDescCo x (CoTLam a0 a1) = case freshFlagToDescKCo x a0 of Refl -> case freshFlagToDescCo (Succ x) a1 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescKCo a0)) (freshFlag4 (Succ x) (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoCoLam a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshFlag4 (Succ x) (toDescCo a2))) of Refl -> Refl
freshFlagToDescCo x (CoFix a0 a1) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo (Succ x) a1 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshFlag4 (Succ x) (toDescCo a1)) of Refl -> Refl
freshFlagToDescCo x (CoLet a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshFlagToDescCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a1)) (freshFlag4 (Succ x) (toDescCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescCo a1)) (freshFlag4 (Succ x) (toDescCo a2))) of Refl -> Refl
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
freshFlagToDescRCo x (RCoArr a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescRCo x a1 of Refl -> case freshFlagToDescRCo x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescRCo a1)) (freshFlag4 x (toDescRCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescRCo a1)) (freshFlag4 x (toDescRCo a2))) of Refl -> Refl
freshFlagToDescRCo x (RCoAll a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescK x a1 of Refl -> case freshFlagToDescRCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescRCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescRCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescK a1)) (freshFlag4 (Succ x) (toDescRCo a2))) of Refl -> Refl
freshFlagToDescRCo x (RCoAllD a0 a1 a2) = case freshFlagToDescCo x a0 of Refl -> case freshFlagToDescKCo x a1 of Refl -> case freshFlagToDescRCo (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescRCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescKCo a1)) (freshFlag4 (Succ x) (toDescRCo a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a0)) (freshBoth4 (freshFlag4 x (toDescKCo a1)) (freshFlag4 (Succ x) (toDescRCo a2))) of Refl -> Refl
freshFlagToDescRCo x (RCoExists _ a1) = case freshFlagToDescRCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoPi _ _ a2 a3) = case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescRCo (Succ x) a3 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescRCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshFlag4 (Succ x) (toDescRCo a3)) of Refl -> Refl
freshFlagToDescRCo x (RCoPiD _ _ a2 a3) = case freshFlagToDescCo x a2 of Refl -> case freshFlagToDescRCo (Succ x) a3 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescRCo a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a2)) (freshFlag4 (Succ x) (toDescRCo a3)) of Refl -> Refl
freshFlagToDescRCo x (RCoCon _ a1) = case freshFlagToDescRArgs x a1 of Refl -> case freshBoth4True (freshFlagList4 x (toDescRArgs a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoApp a0 a1) = case freshFlagToDescRCo x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescRCo a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescRCo x (RCoDom a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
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

freshFlagToDescRArg :: foreach (x :: Nat) (t :: RArg) -> freshFlagRArg x t :~: freshFlag4 x (toDescRArg t)
freshFlagToDescRArg x (RANom a0) = case freshFlagToDescCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a0)) of Refl -> Refl
freshFlagToDescRArg x (RARep a0) = case freshFlagToDescRCo x a0 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a0)) of Refl -> Refl
freshFlagToDescRArg x (RAPhant a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl

freshFlagToDescRArgs :: foreach (x :: Nat) (t :: List RArg) -> freshFlagRArgs x t :~: freshFlagList4 x (toDescRArgs t)
freshFlagToDescRArgs _ [] = Refl
freshFlagToDescRArgs x (a : as) = case freshFlagToDescRArg x a of Refl -> case freshFlagToDescRArgs x as of Refl -> freshBothEq (freshFlag4 x (toDescRArg a)) (freshFlagList4 x (toDescRArgs as))

freshFlagToDescE :: foreach (x :: Nat) (t :: Expr) -> freshFlagE x t :~: freshFlag4 x (toDescE t)
freshFlagToDescE x (EVar y) = freshIndexEq x y
freshFlagToDescE _ (EMatch _) = Refl
freshFlagToDescE x (ELam a0 a1) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE (Succ x) a1 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshFlag4 (Succ x) (toDescE a1)) of Refl -> Refl
freshFlagToDescE x (ELamR _ a1 a2) = case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescE a2)) of Refl -> Refl
freshFlagToDescE x (EApp a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescE a1)) of Refl -> Refl
freshFlagToDescE x (ETLam a0 a1) = case freshFlagToDescK x a0 of Refl -> case freshFlagToDescE (Succ x) a1 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescK a0)) (freshFlag4 (Succ x) (toDescE a1)) of Refl -> Refl
freshFlagToDescE x (ETApp a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescTy a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescTy a1)) of Refl -> Refl
freshFlagToDescE x (ECoLam a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescE a2))) of Refl -> Refl
freshFlagToDescE x (ECoLamR a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshFlag4 (Succ x) (toDescE a2))) of Refl -> Refl
freshFlagToDescE x (EPack a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshFlag4 x (toDescE a2))) of Refl -> Refl
freshFlagToDescE x (EUnpack a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescE (Succ (Succ x)) a3 of Refl -> case freshBoth4True (freshFlag4 (Succ (Succ x)) (toDescE a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshFlag4 (Succ (Succ x)) (toDescE a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlag4 (Succ (Succ x)) (toDescE a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlag4 (Succ (Succ x)) (toDescE a3)))) of Refl -> Refl
freshFlagToDescE x (EObservedCase a0 a1 a2 a3 a4) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshFlagToDescTy x a3 of Refl -> case freshFlagToDescEs (Succ (Succ x)) a4 of Refl -> case freshBoth4True (freshFlagList4 (Succ (Succ x)) (toDescEs a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a3)) (freshFlagList4 (Succ (Succ x)) (toDescEs a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshFlagList4 (Succ (Succ x)) (toDescEs a4))) of Refl -> case freshBothEq (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshFlagList4 (Succ (Succ x)) (toDescEs a4)))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshFlagList4 (Succ (Succ x)) (toDescEs a4))))) of Refl -> Refl
freshFlagToDescE x (EObservedField a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a1)) (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescE a1)) (freshFlag4 x (toDescE a2))) of Refl -> Refl
freshFlagToDescE x (EPrivateField a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a1)) (freshFlag4 x (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescE a1)) (freshFlag4 x (toDescE a2))) of Refl -> Refl
freshFlagToDescE x (EUnpackNested a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescEs (Succ (Succ x)) a3 of Refl -> case freshBoth4True (freshFlagList4 (Succ (Succ x)) (toDescEs a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshFlagList4 (Succ (Succ x)) (toDescEs a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlagList4 (Succ (Succ x)) (toDescEs a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlagList4 (Succ (Succ x)) (toDescEs a3)))) of Refl -> Refl
freshFlagToDescE x (EUnpackCase a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshFlagToDescTy x a2 of Refl -> case freshFlagToDescEs (Succ x) a3 of Refl -> case freshBoth4True (freshFlagList4 (Succ x) (toDescEs a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a2)) (freshFlagList4 (Succ x) (toDescEs a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlagList4 (Succ x) (toDescEs a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescTy a2)) (freshFlagList4 (Succ x) (toDescEs a3)))) of Refl -> Refl
freshFlagToDescE x (EUnpackPack a0 a1 a2 a3) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshFlagToDescE (Succ (Succ x)) a3 of Refl -> case freshBoth4True (freshFlag4 (Succ (Succ x)) (toDescE a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a2)) (freshFlag4 (Succ (Succ x)) (toDescE a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshFlag4 (Succ (Succ x)) (toDescE a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshFlag4 (Succ (Succ x)) (toDescE a3)))) of Refl -> Refl
freshFlagToDescE x (ECoApp a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescE x (ECoAppR a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescRCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescRCo a1)) of Refl -> Refl
freshFlagToDescE x (ECast a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescCo a1)) of Refl -> Refl
freshFlagToDescE x (ECastR a0 a1) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescRCo x a1 of Refl -> case freshBoth4True (freshFlag4 x (toDescRCo a1)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshFlag4 x (toDescRCo a1)) of Refl -> Refl
freshFlagToDescE x (ECon _ _ a2 _ a4 a5 a6) = case freshFlagToDescTys x a2 of Refl -> case freshFlagToDescTys x a4 of Refl -> case freshFlagToDescRArgs x a5 of Refl -> case freshFlagToDescEs x a6 of Refl -> case freshBoth4True (freshFlagList4 x (toDescEs a6)) of Refl -> case freshBothEq (freshFlagList4 x (toDescRArgs a5)) (freshFlagList4 x (toDescEs a6)) of Refl -> case freshBothEq (freshFlagList4 x (toDescTys a4)) (freshBoth4 (freshFlagList4 x (toDescRArgs a5)) (freshFlagList4 x (toDescEs a6))) of Refl -> case freshBothEq (freshFlagList4 x (toDescTys a2)) (freshBoth4 (freshFlagList4 x (toDescTys a4)) (freshBoth4 (freshFlagList4 x (toDescRArgs a5)) (freshFlagList4 x (toDescEs a6)))) of Refl -> Refl
freshFlagToDescE x (ECaseLit a0 a1 _ a3 a4) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescEs (Succ x) a3 of Refl -> case freshFlagToDescE (Succ x) a4 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a4)) of Refl -> case freshBothEq (freshFlagList4 (Succ x) (toDescEs a3)) (freshFlag4 (Succ x) (toDescE a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlagList4 (Succ x) (toDescEs a3)) (freshFlag4 (Succ x) (toDescE a4))) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlagList4 (Succ x) (toDescEs a3)) (freshFlag4 (Succ x) (toDescE a4)))) of Refl -> Refl
freshFlagToDescE x (ECase a0 a1 a2) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescEs x a2 of Refl -> case freshBoth4True (freshFlagList4 x (toDescEs a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshFlagList4 x (toDescEs a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshFlagList4 x (toDescEs a2))) of Refl -> Refl
freshFlagToDescE x (ECaseMatch a0 a1 a2 a3) = case freshFlagToDescE x a0 of Refl -> case freshFlagToDescTy x a1 of Refl -> case freshFlagToDescE x a2 of Refl -> case freshFlagToDescE x a3 of Refl -> case freshBoth4True (freshFlag4 x (toDescE a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a2)) (freshFlag4 x (toDescE a3)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshFlag4 x (toDescE a3))) of Refl -> case freshBothEq (freshFlag4 x (toDescE a0)) (freshBoth4 (freshFlag4 x (toDescTy a1)) (freshBoth4 (freshFlag4 x (toDescE a2)) (freshFlag4 x (toDescE a3)))) of Refl -> Refl
freshFlagToDescE x (ECaseR a0 a1 a2 a3 a4) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshFlagToDescCo x a2 of Refl -> case freshFlagToDescTy x a3 of Refl -> case freshFlagToDescEs x a4 of Refl -> case freshBoth4True (freshFlagList4 x (toDescEs a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a3)) (freshFlagList4 x (toDescEs a4)) of Refl -> case freshBothEq (freshFlag4 x (toDescCo a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshFlagList4 x (toDescEs a4))) of Refl -> case freshBothEq (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescCo a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshFlagList4 x (toDescEs a4)))) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescE a1)) (freshBoth4 (freshFlag4 x (toDescCo a2)) (freshBoth4 (freshFlag4 x (toDescTy a3)) (freshFlagList4 x (toDescEs a4))))) of Refl -> Refl
freshFlagToDescE x (ELet a0 a1 a2) = case freshFlagToDescTy x a0 of Refl -> case freshFlagToDescE x a1 of Refl -> case freshFlagToDescE (Succ x) a2 of Refl -> case freshBoth4True (freshFlag4 (Succ x) (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescE a1)) (freshFlag4 (Succ x) (toDescE a2)) of Refl -> case freshBothEq (freshFlag4 x (toDescTy a0)) (freshBoth4 (freshFlag4 x (toDescE a1)) (freshFlag4 (Succ x) (toDescE a2))) of Refl -> Refl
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

-- | Reflect freshness below a substitution cutoff in 'Expr'.
unsubstFreshE :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: Expr) -> LTNat x c -> FreshE x (substE c s t) -> FreshE x t
unsubstFreshE x c s t lt (FreshE _ p) = case toSubstE c s t of
    Refl -> FreshE t (unsubstFresh4 x c (toDescRepl s) (toDescE t) lt p)

-- | Reflect freshness below a substitution cutoff in 'List Expr'.
unsubstFreshEs :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: List Expr) -> LTNat x c -> FreshEs x (substEs c s t) -> FreshEs x t
unsubstFreshEs x c s t lt (FreshEs _ p) = case toSubstEs c s t of
    Refl -> FreshEs t (unsubstFreshList4 x c (toDescRepl s) (toDescEs t) lt p)
