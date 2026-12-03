{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The judgment that a variable does not occur free, for the types,
coercions and expressions of the second kernel. The rules 'TyLam' and
'TyLet' of "DHCore.Dep.Typing" use it: in slice 1b a variable of an index
datatype type can occur in a type, and the body type of an ordinary
function must not mention its binder. The substitution lemma keeps this
side condition with 'freshSubstTy'.

scripts/gen-dep-fresh.py generates this module from a table of the
constructors.
-}
module DHCore.Dep.Fresh (
    module DHCore.Dep.Fresh,
    Neq (..),
) where

import DHCore.Dep.Syntax
import DHCore.Type (maybeSucc (..), shiftVar (..), thick (..))
import Data.Decision (Dec (..), absurd)
import Data.Kind (Type)
import Data.List.Thinning.Dependent (shiftVarMonoLtE)
import Data.Nat.Dependent (LE (..), LTNat, Nat (..))
import Data.Nat.Order.Dependent (Neq (..), decNeq, invLTSucc, ltZeroSucc)
import qualified Data.Nat.Order.Dependent as Ord
import Data.Type.Equality ((:~:) (Refl))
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

-- | The replacements of a substitution do not mention the variable @x@.
type FreshRepl :: Nat -> Repl -> Type
data FreshRepl x s where
    FreshRepl :: FreshTy x t -> FreshCo x k -> FreshE x e -> FreshRepl x ('Repl t k e)

-- | 'freshShiftTy' for replacements, at the cutoff zero.
freshShiftRepl :: FreshRepl x s -> FreshRepl (Succ x) (shiftRepl Zero s)
freshShiftRepl (FreshRepl p q r) = FreshRepl (freshShiftTy Zero p) (freshShiftCo Zero q) (freshShiftE Zero r)

-- | 'freshShiftedTy' for replacements, at the cutoff zero.
freshShiftedRepl :: foreach (s :: Repl) -> FreshRepl Zero (shiftRepl Zero s)
freshShiftedRepl (Repl t k e) = FreshRepl (freshShiftedTy Zero t) (freshShiftedCo Zero k) (freshShiftedE Zero e)

-- | The variable case of 'freshSubstTy'.
freshVarTy :: FreshRepl x s -> ThickNeq x r -> FreshTy x (substVar s r)
freshVarTy (FreshRepl p _ _) TNNothing = p
freshVarTy _ (TNJust n) = FTyVar n

-- | The variable case of 'freshSubstCo'.
freshVarCo :: FreshRepl x s -> ThickNeq x r -> FreshCo x (substCoVar s r)
freshVarCo (FreshRepl _ p _) TNNothing = p
freshVarCo _ (TNJust n) = FCoVar n

-- | The variable case of 'freshSubstE'.
freshVarE :: FreshRepl x s -> ThickNeq x r -> FreshE x (substEVar s r)
freshVarE (FreshRepl _ _ p) TNNothing = p
freshVarE _ (TNJust n) = FEVar n

-- | See 'FreshTy'.
type FreshK :: Nat -> Kind -> Type
data FreshK x t where
    FKKType :: FreshK x KType
    FKKTy :: FreshTy x a0 -> FreshK x (KTy a0)
    FKKFun :: FreshTy x a0 -> FreshK x a1 -> FreshK (Succ x) a2 -> FreshK x (KFun a0 a1 a2)

-- | @FreshTy x t@: the variable @x@ does not occur free in @t@.
type FreshTy :: Nat -> Ty -> Type
data FreshTy x t where
    FTyVar :: Neq x y -> FreshTy x (TVar y)
    FTyTMatchability :: FreshTy x TMatchability
    FTyTArr :: FreshTy x a0 -> FreshTy x a1 -> FreshTy x a2 -> FreshTy x (TArr a0 a1 a2)
    FTyTAll :: FreshTy x a0 -> FreshK x a1 -> FreshTy (Succ x) a2 -> FreshTy x (TAll a0 a1 a2)
    FTyTExists :: FreshK x a1 -> FreshTy (Succ x) a2 -> FreshTy x (TExists a0 a1 a2)
    FTyTPi :: FreshTy x a0 -> FreshTy (Succ x) a1 -> FreshTy x (TPi a0 a1)
    FTyTCoArr :: FreshTy x a0 -> FreshTy x a1 -> FreshTy (Succ x) a2 -> FreshTy x (TCoArr a0 a1 a2)
    FTyTCon :: FreshTy x (TCon a0)
    FTyTApp :: FreshTy x a0 -> FreshTy x a1 -> FreshTy x (TApp a0 a1)
    FTyTCast :: FreshTy x a0 -> FreshRCo x a1 -> FreshTy x (TCast a0 a1)
    FTyTPro :: FreshTys x a2 -> FreshTys x a3 -> FreshTy x (TPro a0 a1 a2 a3)
    FTyTTm :: FreshE x a0 -> FreshTy x (TTm a0)

-- | See 'FreshTy'.
type FreshTys :: Nat -> List Ty -> Type
data FreshTys x t where
    TysNil :: FreshTys x []
    TysCons :: FreshTy x a -> FreshTys x as -> FreshTys x (a : as)

-- | See 'FreshTy'.
type FreshCo :: Nat -> Co -> Type
data FreshCo x t where
    FCoVar :: Neq x y -> FreshCo x (CoVar y)
    FCoCoRefl :: FreshTy x a0 -> FreshCo x (CoRefl a0)
    FCoCoSym :: FreshCo x a0 -> FreshCo x (CoSym a0)
    FCoCoTrans :: FreshCo x a0 -> FreshCo x a1 -> FreshCo x (CoTrans a0 a1)
    FCoCoCon :: FreshCos x a1 -> FreshCo x (CoCon a0 a1)
    FCoCoApp :: FreshCo x a0 -> FreshCo x a1 -> FreshCo x (CoApp a0 a1)
    FCoCoAppL :: FreshCo x a0 -> FreshCo x (CoAppL a0)
    FCoCoAppR :: FreshCo x a0 -> FreshCo x (CoAppR a0)
    FCoCoPro :: FreshTys x a2 -> FreshCos x a3 -> FreshCo x (CoPro a0 a1 a2 a3)
    FCoCoStep :: FreshE x a0 -> FreshE x a1 -> FreshCo x (CoStep a0 a1)
    FCoCoNth :: FreshCo x a1 -> FreshCo x (CoNth a0 a1)
    FCoCoField :: FreshTys x a2 -> FreshCos x a3 -> FreshEs x a4 -> FreshCo x a5 -> FreshCo x (CoField a0 a1 a2 a3 a4 a5)
    FCoCoCall :: FreshE x a0 -> FreshCos x a1 -> FreshCo x (CoCall a0 a1)
    FCoCoFieldR :: FreshTys x a2 -> FreshCos x a3 -> FreshEs x a4 -> FreshRCo x a5 -> FreshCo x (CoFieldR a0 a1 a2 a3 a4 a5)
    FCoCoCoArrL :: FreshRCo x a0 -> FreshCo x (CoCoArrL a0)
    FCoCoCoArrR :: FreshRCo x a0 -> FreshCo x (CoCoArrR a0)
    FCoCoAllDom :: FreshRCo x a0 -> FreshCo x (CoAllDom a0)
    FCoCoArr :: FreshTy x a0 -> FreshCo x a1 -> FreshCo x a2 -> FreshCo x (CoArr a0 a1 a2)
    FCoCoAll :: FreshTy x a0 -> FreshK x a1 -> FreshCo (Succ x) a2 -> FreshCo x (CoAll a0 a1 a2)
    FCoCoExists :: FreshCo x a1 -> FreshCo x (CoExists a0 a1)
    FCoCoPi :: FreshTy x a0 -> FreshCo (Succ x) a1 -> FreshCo x (CoPi a0 a1)
    FCoCoPiD :: FreshCo x a0 -> FreshCo (Succ x) a1 -> FreshCo x (CoPiD a0 a1)
    FCoCoPiDom :: FreshCo x a0 -> FreshCo x (CoPiDom a0)
    FCoCoDom :: FreshCo x a0 -> FreshCo x (CoDom a0)
    FCoCoCod :: FreshCo x a0 -> FreshCo x (CoCod a0)
    FCoCoInst :: FreshCo x a0 -> FreshTy x a1 -> FreshCo x (CoInst a0 a1)
    FCoCoGRefl :: FreshTy x a0 -> FreshCo x a1 -> FreshCo x (CoGRefl a0 a1)

-- | See 'FreshTy'.
type FreshCos :: Nat -> List Co -> Type
data FreshCos x t where
    CosNil :: FreshCos x []
    CosCons :: FreshCo x a -> FreshCos x as -> FreshCos x (a : as)

-- | See 'FreshTy'.
type FreshRCo :: Nat -> RCo -> Type
data FreshRCo x t where
    FRCoRCoRefl :: FreshTy x a0 -> FreshRCo x (RCoRefl a0)
    FRCoRCoSym :: FreshRCo x a0 -> FreshRCo x (RCoSym a0)
    FRCoRCoTrans :: FreshRCo x a0 -> FreshRCo x a1 -> FreshRCo x (RCoTrans a0 a1)
    FRCoRCoSub :: FreshCo x a0 -> FreshRCo x (RCoSub a0)
    FRCoRCoNew :: FreshTys x a1 -> FreshRCo x (RCoNew a0 a1)
    FRCoRCoArr :: FreshTy x a0 -> FreshRCo x a1 -> FreshRCo x a2 -> FreshRCo x (RCoArr a0 a1 a2)
    FRCoRCoAll :: FreshTy x a0 -> FreshK x a1 -> FreshRCo (Succ x) a2 -> FreshRCo x (RCoAll a0 a1 a2)
    FRCoRCoExists :: FreshRCo x a1 -> FreshRCo x (RCoExists a0 a1)
    FRCoRCoPi :: FreshTy x a0 -> FreshRCo (Succ x) a1 -> FreshRCo x (RCoPi a0 a1)
    FRCoRCoPiD :: FreshRCo x a0 -> FreshRCo (Succ x) a1 -> FreshRCo x (RCoPiD a0 a1)
    FRCoRCoCon :: FreshRArgs x a1 -> FreshRCo x (RCoCon a0 a1)
    FRCoRCoApp :: FreshRCo x a0 -> FreshCo x a1 -> FreshRCo x (RCoApp a0 a1)
    FRCoRCoDom :: FreshRCo x a0 -> FreshRCo x (RCoDom a0)
    FRCoRCoCod :: FreshRCo x a0 -> FreshRCo x (RCoCod a0)
    FRCoRCoInst :: FreshRCo x a0 -> FreshTy x a1 -> FreshRCo x (RCoInst a0 a1)
    FRCoRCoInstK :: FreshRCo x a0 -> FreshTy x a1 -> FreshRCo x (RCoInstK a0 a1)
    FRCoRCoInstArr :: FreshRCo x a0 -> FreshTy x a1 -> FreshRCo x (RCoInstArr a0 a1)
    FRCoRCoPiDom :: FreshRCo x a0 -> FreshRCo x (RCoPiDom a0)
    FRCoRCoInstR :: FreshRCo x a0 -> FreshE x a1 -> FreshRCo x (RCoInstR a0 a1)
    FRCoRCoCoInst :: FreshRCo x a0 -> FreshCo x a1 -> FreshRCo x (RCoCoInst a0 a1)
    FRCoRCoField :: FreshTys x a2 -> FreshCos x a3 -> FreshEs x a4 -> FreshRCo x a5 -> FreshRCo x (RCoField a0 a1 a2 a3 a4 a5)

-- | See 'FreshTy'.
type FreshRArg :: Nat -> RArg -> Type
data FreshRArg x t where
    FRArgRANom :: FreshCo x a0 -> FreshRArg x (RANom a0)
    FRArgRARep :: FreshRCo x a0 -> FreshRArg x (RARep a0)
    FRArgRAPhant :: FreshTy x a0 -> FreshTy x a1 -> FreshRArg x (RAPhant a0 a1)

-- | See 'FreshTy'.
type FreshRArgs :: Nat -> List RArg -> Type
data FreshRArgs x t where
    RArgsNil :: FreshRArgs x []
    RArgsCons :: FreshRArg x a -> FreshRArgs x as -> FreshRArgs x (a : as)

-- | See 'FreshTy'.
type FreshE :: Nat -> Expr -> Type
data FreshE x t where
    FEVar :: Neq x y -> FreshE x (EVar y)
    FEEMatch :: FreshE x (EMatch a0)
    FEELam :: FreshTy x a0 -> FreshE (Succ x) a1 -> FreshE x (ELam a0 a1)
    FEELamR :: FreshTy x a0 -> FreshE (Succ x) a1 -> FreshE x (ELamR a0 a1)
    FEEApp :: FreshE x a0 -> FreshE x a1 -> FreshE x (EApp a0 a1)
    FEETLam :: FreshK x a0 -> FreshE (Succ x) a1 -> FreshE x (ETLam a0 a1)
    FEETApp :: FreshE x a0 -> FreshTy x a1 -> FreshE x (ETApp a0 a1)
    FEECoLam :: FreshTy x a0 -> FreshTy x a1 -> FreshE (Succ x) a2 -> FreshE x (ECoLam a0 a1 a2)
    FEEPack :: FreshTy x a0 -> FreshTy x a1 -> FreshE x a2 -> FreshE x (EPack a0 a1 a2)
    FEEUnpackPack :: FreshTy x a0 -> FreshTy x a1 -> FreshE x a2 -> FreshE (Succ (Succ x)) a3 -> FreshE x (EUnpackPack a0 a1 a2 a3)
    FEECoApp :: FreshE x a0 -> FreshCo x a1 -> FreshE x (ECoApp a0 a1)
    FEECast :: FreshE x a0 -> FreshCo x a1 -> FreshE x (ECast a0 a1)
    FEECastR :: FreshE x a0 -> FreshRCo x a1 -> FreshE x (ECastR a0 a1)
    FEECon :: FreshTys x a2 -> FreshTys x a4 -> FreshCos x a5 -> FreshEs x a6 -> FreshE x (ECon a0 a1 a2 a3 a4 a5 a6)
    FEECase :: FreshE x a0 -> FreshTy x a1 -> FreshEs x a2 -> FreshE x (ECase a0 a1 a2)
    FEECaseMatch :: FreshE x a0 -> FreshTy x a1 -> FreshE x a2 -> FreshE x a3 -> FreshE x (ECaseMatch a0 a1 a2 a3)
    FEECaseR :: FreshTy x a0 -> FreshE x a1 -> FreshCo x a2 -> FreshTy x a3 -> FreshEs x a4 -> FreshE x (ECaseR a0 a1 a2 a3 a4)
    FEELet :: FreshTy x a0 -> FreshE x a1 -> FreshE (Succ x) a2 -> FreshE x (ELet a0 a1 a2)
    FEEFix :: FreshTy x a0 -> FreshE (Succ x) a1 -> FreshE x (EFix a0 a1)
    FEETy :: FreshTy x a0 -> FreshE x (ETy a0)
    FEEAbsurd :: FreshTy x a0 -> FreshCo x a1 -> FreshE x (EAbsurd a0 a1)

-- | See 'FreshTy'.
type FreshEs :: Nat -> List Expr -> Type
data FreshEs x t where
    EsNil :: FreshEs x []
    EsCons :: FreshE x a -> FreshEs x as -> FreshEs x (a : as)

-- | 'freshShiftTy' for Kind.
freshShiftK :: forall x t. foreach (c :: Nat) -> FreshK x t -> FreshK (shiftVar c x) (shiftKind c t)
freshShiftK c FKKType = FKKType
freshShiftK c (FKKTy p0) = FKKTy (freshShiftTy c p0)
freshShiftK c (FKKFun p0 p1 p2) = FKKFun (freshShiftTy c p0) (freshShiftK c p1) (freshShiftK (Succ c) p2)

-- | A shift keeps freshness.
freshShiftTy :: forall x t. foreach (c :: Nat) -> FreshTy x t -> FreshTy (shiftVar c x) (shiftTy c t)
freshShiftTy c (FTyVar n) = FTyVar (neqShift c n)
freshShiftTy c FTyTMatchability = FTyTMatchability
freshShiftTy c (FTyTArr p0 p1 p2) = FTyTArr (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftTy c p2)
freshShiftTy c (FTyTAll p0 p1 p2) = FTyTAll (freshShiftTy c p0) (freshShiftK c p1) (freshShiftTy (Succ c) p2)
freshShiftTy c (FTyTExists p1 p2) = FTyTExists (freshShiftK c p1) (freshShiftTy (Succ c) p2)
freshShiftTy c (FTyTPi p0 p1) = FTyTPi (freshShiftTy c p0) (freshShiftTy (Succ c) p1)
freshShiftTy c (FTyTCoArr p0 p1 p2) = FTyTCoArr (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftTy (Succ c) p2)
freshShiftTy c FTyTCon = FTyTCon
freshShiftTy c (FTyTApp p0 p1) = FTyTApp (freshShiftTy c p0) (freshShiftTy c p1)
freshShiftTy c (FTyTCast p0 p1) = FTyTCast (freshShiftTy c p0) (freshShiftRCo c p1)
freshShiftTy c (FTyTPro p2 p3) = FTyTPro (freshShiftTys c p2) (freshShiftTys c p3)
freshShiftTy c (FTyTTm p0) = FTyTTm (freshShiftE c p0)

-- | 'freshShiftTy' for List Ty.
freshShiftTys :: forall x t. foreach (c :: Nat) -> FreshTys x t -> FreshTys (shiftVar c x) (shiftTys c t)
freshShiftTys c TysNil = TysNil
freshShiftTys c (TysCons p q) = TysCons (freshShiftTy c p) (freshShiftTys c q)

-- | 'freshShiftTy' for Co.
freshShiftCo :: forall x t. foreach (c :: Nat) -> FreshCo x t -> FreshCo (shiftVar c x) (shiftCo c t)
freshShiftCo c (FCoVar n) = FCoVar (neqShift c n)
freshShiftCo c (FCoCoRefl p0) = FCoCoRefl (freshShiftTy c p0)
freshShiftCo c (FCoCoSym p0) = FCoCoSym (freshShiftCo c p0)
freshShiftCo c (FCoCoTrans p0 p1) = FCoCoTrans (freshShiftCo c p0) (freshShiftCo c p1)
freshShiftCo c (FCoCoCon p1) = FCoCoCon (freshShiftCos c p1)
freshShiftCo c (FCoCoApp p0 p1) = FCoCoApp (freshShiftCo c p0) (freshShiftCo c p1)
freshShiftCo c (FCoCoAppL p0) = FCoCoAppL (freshShiftCo c p0)
freshShiftCo c (FCoCoAppR p0) = FCoCoAppR (freshShiftCo c p0)
freshShiftCo c (FCoCoPro p2 p3) = FCoCoPro (freshShiftTys c p2) (freshShiftCos c p3)
freshShiftCo c (FCoCoStep p0 p1) = FCoCoStep (freshShiftE c p0) (freshShiftE c p1)
freshShiftCo c (FCoCoNth p1) = FCoCoNth (freshShiftCo c p1)
freshShiftCo c (FCoCoField p2 p3 p4 p5) = FCoCoField (freshShiftTys c p2) (freshShiftCos c p3) (freshShiftEs c p4) (freshShiftCo c p5)
freshShiftCo c (FCoCoCall p0 p1) = FCoCoCall (freshShiftE c p0) (freshShiftCos c p1)
freshShiftCo c (FCoCoFieldR p2 p3 p4 p5) = FCoCoFieldR (freshShiftTys c p2) (freshShiftCos c p3) (freshShiftEs c p4) (freshShiftRCo c p5)
freshShiftCo c (FCoCoCoArrL p0) = FCoCoCoArrL (freshShiftRCo c p0)
freshShiftCo c (FCoCoCoArrR p0) = FCoCoCoArrR (freshShiftRCo c p0)
freshShiftCo c (FCoCoAllDom p0) = FCoCoAllDom (freshShiftRCo c p0)
freshShiftCo c (FCoCoArr p0 p1 p2) = FCoCoArr (freshShiftTy c p0) (freshShiftCo c p1) (freshShiftCo c p2)
freshShiftCo c (FCoCoAll p0 p1 p2) = FCoCoAll (freshShiftTy c p0) (freshShiftK c p1) (freshShiftCo (Succ c) p2)
freshShiftCo c (FCoCoExists p1) = FCoCoExists (freshShiftCo c p1)
freshShiftCo c (FCoCoPi p0 p1) = FCoCoPi (freshShiftTy c p0) (freshShiftCo (Succ c) p1)
freshShiftCo c (FCoCoPiD p0 p1) = FCoCoPiD (freshShiftCo c p0) (freshShiftCo (Succ c) p1)
freshShiftCo c (FCoCoPiDom p0) = FCoCoPiDom (freshShiftCo c p0)
freshShiftCo c (FCoCoDom p0) = FCoCoDom (freshShiftCo c p0)
freshShiftCo c (FCoCoCod p0) = FCoCoCod (freshShiftCo c p0)
freshShiftCo c (FCoCoInst p0 p1) = FCoCoInst (freshShiftCo c p0) (freshShiftTy c p1)
freshShiftCo c (FCoCoGRefl p0 p1) = FCoCoGRefl (freshShiftTy c p0) (freshShiftCo c p1)

-- | 'freshShiftTy' for List Co.
freshShiftCos :: forall x t. foreach (c :: Nat) -> FreshCos x t -> FreshCos (shiftVar c x) (shiftCos c t)
freshShiftCos c CosNil = CosNil
freshShiftCos c (CosCons p q) = CosCons (freshShiftCo c p) (freshShiftCos c q)

-- | 'freshShiftTy' for RCo.
freshShiftRCo :: forall x t. foreach (c :: Nat) -> FreshRCo x t -> FreshRCo (shiftVar c x) (shiftRCo c t)
freshShiftRCo c (FRCoRCoRefl p0) = FRCoRCoRefl (freshShiftTy c p0)
freshShiftRCo c (FRCoRCoSym p0) = FRCoRCoSym (freshShiftRCo c p0)
freshShiftRCo c (FRCoRCoTrans p0 p1) = FRCoRCoTrans (freshShiftRCo c p0) (freshShiftRCo c p1)
freshShiftRCo c (FRCoRCoSub p0) = FRCoRCoSub (freshShiftCo c p0)
freshShiftRCo c (FRCoRCoNew p1) = FRCoRCoNew (freshShiftTys c p1)
freshShiftRCo c (FRCoRCoArr p0 p1 p2) = FRCoRCoArr (freshShiftTy c p0) (freshShiftRCo c p1) (freshShiftRCo c p2)
freshShiftRCo c (FRCoRCoAll p0 p1 p2) = FRCoRCoAll (freshShiftTy c p0) (freshShiftK c p1) (freshShiftRCo (Succ c) p2)
freshShiftRCo c (FRCoRCoExists p1) = FRCoRCoExists (freshShiftRCo c p1)
freshShiftRCo c (FRCoRCoPi p0 p1) = FRCoRCoPi (freshShiftTy c p0) (freshShiftRCo (Succ c) p1)
freshShiftRCo c (FRCoRCoPiD p0 p1) = FRCoRCoPiD (freshShiftRCo c p0) (freshShiftRCo (Succ c) p1)
freshShiftRCo c (FRCoRCoCon p1) = FRCoRCoCon (freshShiftRArgs c p1)
freshShiftRCo c (FRCoRCoApp p0 p1) = FRCoRCoApp (freshShiftRCo c p0) (freshShiftCo c p1)
freshShiftRCo c (FRCoRCoDom p0) = FRCoRCoDom (freshShiftRCo c p0)
freshShiftRCo c (FRCoRCoCod p0) = FRCoRCoCod (freshShiftRCo c p0)
freshShiftRCo c (FRCoRCoInst p0 p1) = FRCoRCoInst (freshShiftRCo c p0) (freshShiftTy c p1)
freshShiftRCo c (FRCoRCoInstK p0 p1) = FRCoRCoInstK (freshShiftRCo c p0) (freshShiftTy c p1)
freshShiftRCo c (FRCoRCoInstArr p0 p1) = FRCoRCoInstArr (freshShiftRCo c p0) (freshShiftTy c p1)
freshShiftRCo c (FRCoRCoPiDom p0) = FRCoRCoPiDom (freshShiftRCo c p0)
freshShiftRCo c (FRCoRCoInstR p0 p1) = FRCoRCoInstR (freshShiftRCo c p0) (freshShiftE c p1)
freshShiftRCo c (FRCoRCoCoInst p0 p1) = FRCoRCoCoInst (freshShiftRCo c p0) (freshShiftCo c p1)
freshShiftRCo c (FRCoRCoField p2 p3 p4 p5) = FRCoRCoField (freshShiftTys c p2) (freshShiftCos c p3) (freshShiftEs c p4) (freshShiftRCo c p5)

-- | 'freshShiftTy' for RArg.
freshShiftRArg :: forall x t. foreach (c :: Nat) -> FreshRArg x t -> FreshRArg (shiftVar c x) (shiftRArg c t)
freshShiftRArg c (FRArgRANom p0) = FRArgRANom (freshShiftCo c p0)
freshShiftRArg c (FRArgRARep p0) = FRArgRARep (freshShiftRCo c p0)
freshShiftRArg c (FRArgRAPhant p0 p1) = FRArgRAPhant (freshShiftTy c p0) (freshShiftTy c p1)

-- | 'freshShiftTy' for List RArg.
freshShiftRArgs :: forall x t. foreach (c :: Nat) -> FreshRArgs x t -> FreshRArgs (shiftVar c x) (shiftRArgs c t)
freshShiftRArgs c RArgsNil = RArgsNil
freshShiftRArgs c (RArgsCons p q) = RArgsCons (freshShiftRArg c p) (freshShiftRArgs c q)

-- | 'freshShiftTy' for Expr.
freshShiftE :: forall x t. foreach (c :: Nat) -> FreshE x t -> FreshE (shiftVar c x) (shiftE c t)
freshShiftE c (FEVar n) = FEVar (neqShift c n)
freshShiftE c FEEMatch = FEEMatch
freshShiftE c (FEELam p0 p1) = FEELam (freshShiftTy c p0) (freshShiftE (Succ c) p1)
freshShiftE c (FEELamR p0 p1) = FEELamR (freshShiftTy c p0) (freshShiftE (Succ c) p1)
freshShiftE c (FEEApp p0 p1) = FEEApp (freshShiftE c p0) (freshShiftE c p1)
freshShiftE c (FEETLam p0 p1) = FEETLam (freshShiftK c p0) (freshShiftE (Succ c) p1)
freshShiftE c (FEETApp p0 p1) = FEETApp (freshShiftE c p0) (freshShiftTy c p1)
freshShiftE c (FEECoLam p0 p1 p2) = FEECoLam (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftE (Succ c) p2)
freshShiftE c (FEEPack p0 p1 p2) = FEEPack (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftE c p2)
freshShiftE c (FEEUnpackPack p0 p1 p2 p3) = FEEUnpackPack (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftE c p2) (freshShiftE (Succ (Succ c)) p3)
freshShiftE c (FEECoApp p0 p1) = FEECoApp (freshShiftE c p0) (freshShiftCo c p1)
freshShiftE c (FEECast p0 p1) = FEECast (freshShiftE c p0) (freshShiftCo c p1)
freshShiftE c (FEECastR p0 p1) = FEECastR (freshShiftE c p0) (freshShiftRCo c p1)
freshShiftE c (FEECon p2 p4 p5 p6) = FEECon (freshShiftTys c p2) (freshShiftTys c p4) (freshShiftCos c p5) (freshShiftEs c p6)
freshShiftE c (FEECase p0 p1 p2) = FEECase (freshShiftE c p0) (freshShiftTy c p1) (freshShiftEs c p2)
freshShiftE c (FEECaseMatch p0 p1 p2 p3) = FEECaseMatch (freshShiftE c p0) (freshShiftTy c p1) (freshShiftE c p2) (freshShiftE c p3)
freshShiftE c (FEECaseR p0 p1 p2 p3 p4) = FEECaseR (freshShiftTy c p0) (freshShiftE c p1) (freshShiftCo c p2) (freshShiftTy c p3) (freshShiftEs c p4)
freshShiftE c (FEELet p0 p1 p2) = FEELet (freshShiftTy c p0) (freshShiftE c p1) (freshShiftE (Succ c) p2)
freshShiftE c (FEEFix p0 p1) = FEEFix (freshShiftTy c p0) (freshShiftE (Succ c) p1)
freshShiftE c (FEETy p0) = FEETy (freshShiftTy c p0)
freshShiftE c (FEEAbsurd p0 p1) = FEEAbsurd (freshShiftTy c p0) (freshShiftCo c p1)

-- | 'freshShiftTy' for List Expr.
freshShiftEs :: forall x t. foreach (c :: Nat) -> FreshEs x t -> FreshEs (shiftVar c x) (shiftEs c t)
freshShiftEs c EsNil = EsNil
freshShiftEs c (EsCons p q) = EsCons (freshShiftE c p) (freshShiftEs c q)

-- | 'freshIndepTy' for Kind.
freshIndepK :: forall s s' c t. FreshK c t -> substKind c s t :~: substKind c s' t
freshIndepK FKKType = Refl
freshIndepK (FKKTy p0) = case freshIndepTy @s @s' p0 of
    Refl -> Refl
freshIndepK (FKKFun p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepK @s @s' p1 of
        Refl -> case freshIndepK @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl

-- | A substitution at a fresh variable does not depend on the replacements.
freshIndepTy :: forall s s' c t. FreshTy c t -> substTy c s t :~: substTy c s' t
freshIndepTy (FTyVar n) = case neqThick n of
    Thicked Refl -> Refl
freshIndepTy FTyTMatchability = Refl
freshIndepTy (FTyTArr p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepTy @s @s' p2 of
            Refl -> Refl
freshIndepTy (FTyTAll p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepK @s @s' p1 of
        Refl -> case freshIndepTy @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepTy (FTyTExists p1 p2) = case freshIndepK @s @s' p1 of
    Refl -> case freshIndepTy @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
        Refl -> Refl
freshIndepTy (FTyTPi p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
        Refl -> Refl
freshIndepTy (FTyTCoArr p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepTy @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepTy FTyTCon = Refl
freshIndepTy (FTyTApp p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> Refl
freshIndepTy (FTyTCast p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepRCo @s @s' p1 of
        Refl -> Refl
freshIndepTy (FTyTPro p2 p3) = case freshIndepTys @s @s' p2 of
    Refl -> case freshIndepTys @s @s' p3 of
        Refl -> Refl
freshIndepTy (FTyTTm p0) = case freshIndepE @s @s' p0 of
    Refl -> Refl

-- | 'freshIndepTy' for List Ty.
freshIndepTys :: forall s s' c t. FreshTys c t -> substTys c s t :~: substTys c s' t
freshIndepTys TysNil = Refl
freshIndepTys (TysCons p q) = case freshIndepTy @s @s' p of
    Refl -> case freshIndepTys @s @s' q of
        Refl -> Refl

-- | 'freshIndepTy' for Co.
freshIndepCo :: forall s s' c t. FreshCo c t -> substCo c s t :~: substCo c s' t
freshIndepCo (FCoVar n) = case neqThick n of
    Thicked Refl -> Refl
freshIndepCo (FCoCoRefl p0) = case freshIndepTy @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoSym p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoTrans p0 p1) = case freshIndepCo @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepCo (FCoCoCon p1) = case freshIndepCos @s @s' p1 of
    Refl -> Refl
freshIndepCo (FCoCoApp p0 p1) = case freshIndepCo @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepCo (FCoCoAppL p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoAppR p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoPro p2 p3) = case freshIndepTys @s @s' p2 of
    Refl -> case freshIndepCos @s @s' p3 of
        Refl -> Refl
freshIndepCo (FCoCoStep p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> Refl
freshIndepCo (FCoCoNth p1) = case freshIndepCo @s @s' p1 of
    Refl -> Refl
freshIndepCo (FCoCoField p2 p3 p4 p5) = case freshIndepTys @s @s' p2 of
    Refl -> case freshIndepCos @s @s' p3 of
        Refl -> case freshIndepEs @s @s' p4 of
            Refl -> case freshIndepCo @s @s' p5 of
                Refl -> Refl
freshIndepCo (FCoCoCall p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepCos @s @s' p1 of
        Refl -> Refl
freshIndepCo (FCoCoFieldR p2 p3 p4 p5) = case freshIndepTys @s @s' p2 of
    Refl -> case freshIndepCos @s @s' p3 of
        Refl -> case freshIndepEs @s @s' p4 of
            Refl -> case freshIndepRCo @s @s' p5 of
                Refl -> Refl
freshIndepCo (FCoCoCoArrL p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoCoArrR p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoAllDom p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoArr p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> case freshIndepCo @s @s' p2 of
            Refl -> Refl
freshIndepCo (FCoCoAll p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepK @s @s' p1 of
        Refl -> case freshIndepCo @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepCo (FCoCoExists p1) = case freshIndepCo @s @s' p1 of
    Refl -> Refl
freshIndepCo (FCoCoPi p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepCo @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
        Refl -> Refl
freshIndepCo (FCoCoPiD p0 p1) = case freshIndepCo @s @s' p0 of
    Refl -> case freshIndepCo @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
        Refl -> Refl
freshIndepCo (FCoCoPiDom p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoDom p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoCod p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoInst p0 p1) = case freshIndepCo @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> Refl
freshIndepCo (FCoCoGRefl p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl

-- | 'freshIndepTy' for List Co.
freshIndepCos :: forall s s' c t. FreshCos c t -> substCos c s t :~: substCos c s' t
freshIndepCos CosNil = Refl
freshIndepCos (CosCons p q) = case freshIndepCo @s @s' p of
    Refl -> case freshIndepCos @s @s' q of
        Refl -> Refl

-- | 'freshIndepTy' for RCo.
freshIndepRCo :: forall s s' c t. FreshRCo c t -> substRCo c s t :~: substRCo c s' t
freshIndepRCo (FRCoRCoRefl p0) = case freshIndepTy @s @s' p0 of
    Refl -> Refl
freshIndepRCo (FRCoRCoSym p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepRCo (FRCoRCoTrans p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepRCo @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoSub p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepRCo (FRCoRCoNew p1) = case freshIndepTys @s @s' p1 of
    Refl -> Refl
freshIndepRCo (FRCoRCoArr p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepRCo @s @s' p1 of
        Refl -> case freshIndepRCo @s @s' p2 of
            Refl -> Refl
freshIndepRCo (FRCoRCoAll p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepK @s @s' p1 of
        Refl -> case freshIndepRCo @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepRCo (FRCoRCoExists p1) = case freshIndepRCo @s @s' p1 of
    Refl -> Refl
freshIndepRCo (FRCoRCoPi p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepRCo @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoPiD p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepRCo @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoCon p1) = case freshIndepRArgs @s @s' p1 of
    Refl -> Refl
freshIndepRCo (FRCoRCoApp p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoDom p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepRCo (FRCoRCoCod p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepRCo (FRCoRCoInst p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoInstK p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoInstArr p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoPiDom p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepRCo (FRCoRCoInstR p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoCoInst p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoField p2 p3 p4 p5) = case freshIndepTys @s @s' p2 of
    Refl -> case freshIndepCos @s @s' p3 of
        Refl -> case freshIndepEs @s @s' p4 of
            Refl -> case freshIndepRCo @s @s' p5 of
                Refl -> Refl

-- | 'freshIndepTy' for RArg.
freshIndepRArg :: forall s s' c t. FreshRArg c t -> substRArg c s t :~: substRArg c s' t
freshIndepRArg (FRArgRANom p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepRArg (FRArgRARep p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepRArg (FRArgRAPhant p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> Refl

-- | 'freshIndepTy' for List RArg.
freshIndepRArgs :: forall s s' c t. FreshRArgs c t -> substRArgs c s t :~: substRArgs c s' t
freshIndepRArgs RArgsNil = Refl
freshIndepRArgs (RArgsCons p q) = case freshIndepRArg @s @s' p of
    Refl -> case freshIndepRArgs @s @s' q of
        Refl -> Refl

-- | 'freshIndepTy' for Expr.
freshIndepE :: forall s s' c t. FreshE c t -> substE c s t :~: substE c s' t
freshIndepE (FEVar n) = case neqThick n of
    Thicked Refl -> Refl
freshIndepE FEEMatch = Refl
freshIndepE (FEELam p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
        Refl -> Refl
freshIndepE (FEELamR p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
        Refl -> Refl
freshIndepE (FEEApp p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> Refl
freshIndepE (FEETLam p0 p1) = case freshIndepK @s @s' p0 of
    Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
        Refl -> Refl
freshIndepE (FEETApp p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> Refl
freshIndepE (FEECoLam p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepE (FEEPack p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepE @s @s' p2 of
            Refl -> Refl
freshIndepE (FEEUnpackPack p0 p1 p2 p3) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepE @s @s' p2 of
            Refl -> case freshIndepE @(shiftRepl Zero (shiftRepl Zero s)) @(shiftRepl Zero (shiftRepl Zero s')) p3 of
                Refl -> Refl
freshIndepE (FEECoApp p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepE (FEECast p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepE (FEECastR p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepRCo @s @s' p1 of
        Refl -> Refl
freshIndepE (FEECon p2 p4 p5 p6) = case freshIndepTys @s @s' p2 of
    Refl -> case freshIndepTys @s @s' p4 of
        Refl -> case freshIndepCos @s @s' p5 of
            Refl -> case freshIndepEs @s @s' p6 of
                Refl -> Refl
freshIndepE (FEECase p0 p1 p2) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepEs @s @s' p2 of
            Refl -> Refl
freshIndepE (FEECaseMatch p0 p1 p2 p3) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepE @s @s' p2 of
            Refl -> case freshIndepE @s @s' p3 of
                Refl -> Refl
freshIndepE (FEECaseR p0 p1 p2 p3 p4) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> case freshIndepCo @s @s' p2 of
            Refl -> case freshIndepTy @s @s' p3 of
                Refl -> case freshIndepEs @s @s' p4 of
                    Refl -> Refl
freshIndepE (FEELet p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepE (FEEFix p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
        Refl -> Refl
freshIndepE (FEETy p0) = case freshIndepTy @s @s' p0 of
    Refl -> Refl
freshIndepE (FEEAbsurd p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl

-- | 'freshIndepTy' for List Expr.
freshIndepEs :: forall s s' c t. FreshEs c t -> substEs c s t :~: substEs c s' t
freshIndepEs EsNil = Refl
freshIndepEs (EsCons p q) = case freshIndepE @s @s' p of
    Refl -> case freshIndepEs @s @s' q of
        Refl -> Refl

-- | 'freshShiftedTy' for Kind.
freshShiftedK :: foreach (c :: Nat) (t :: Kind) -> FreshK c (shiftKind c t)
freshShiftedK c KType = FKKType
freshShiftedK c (KTy a0) = FKKTy (freshShiftedTy c a0)
freshShiftedK c (KFun a0 a1 a2) = FKKFun (freshShiftedTy c a0) (freshShiftedK c a1) (freshShiftedK (Succ c) a2)

-- | A shift at @c@ leaves the variable @c@ fresh.
freshShiftedTy :: foreach (c :: Nat) (t :: Ty) -> FreshTy c (shiftTy c t)
freshShiftedTy c (TVar y) = FTyVar (neqShifted c y)
freshShiftedTy c TMatchability = FTyTMatchability
freshShiftedTy c (TArr a0 a1 a2) = FTyTArr (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedTy c a2)
freshShiftedTy c (TAll a0 a1 a2) = FTyTAll (freshShiftedTy c a0) (freshShiftedK c a1) (freshShiftedTy (Succ c) a2)
freshShiftedTy c (TExists _ a1 a2) = FTyTExists (freshShiftedK c a1) (freshShiftedTy (Succ c) a2)
freshShiftedTy c (TPi a0 a1) = FTyTPi (freshShiftedTy c a0) (freshShiftedTy (Succ c) a1)
freshShiftedTy c (TCoArr a0 a1 a2) = FTyTCoArr (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedTy (Succ c) a2)
freshShiftedTy c (TCon _) = FTyTCon
freshShiftedTy c (TApp a0 a1) = FTyTApp (freshShiftedTy c a0) (freshShiftedTy c a1)
freshShiftedTy c (TCast a0 a1) = FTyTCast (freshShiftedTy c a0) (freshShiftedRCo c a1)
freshShiftedTy c (TPro _ _ a2 a3) = FTyTPro (freshShiftedTys c a2) (freshShiftedTys c a3)
freshShiftedTy c (TTm a0) = FTyTTm (freshShiftedE c a0)

-- | 'freshShiftedTy' for List Ty.
freshShiftedTys :: foreach (c :: Nat) (t :: List Ty) -> FreshTys c (shiftTys c t)
freshShiftedTys _ [] = TysNil
freshShiftedTys c (a : as) = TysCons (freshShiftedTy c a) (freshShiftedTys c as)

-- | 'freshShiftedTy' for Co.
freshShiftedCo :: foreach (c :: Nat) (t :: Co) -> FreshCo c (shiftCo c t)
freshShiftedCo c (CoVar y) = FCoVar (neqShifted c y)
freshShiftedCo c (CoRefl a0) = FCoCoRefl (freshShiftedTy c a0)
freshShiftedCo c (CoSym a0) = FCoCoSym (freshShiftedCo c a0)
freshShiftedCo c (CoTrans a0 a1) = FCoCoTrans (freshShiftedCo c a0) (freshShiftedCo c a1)
freshShiftedCo c (CoCon _ a1) = FCoCoCon (freshShiftedCos c a1)
freshShiftedCo c (CoApp a0 a1) = FCoCoApp (freshShiftedCo c a0) (freshShiftedCo c a1)
freshShiftedCo c (CoAppL a0) = FCoCoAppL (freshShiftedCo c a0)
freshShiftedCo c (CoAppR a0) = FCoCoAppR (freshShiftedCo c a0)
freshShiftedCo c (CoPro _ _ a2 a3) = FCoCoPro (freshShiftedTys c a2) (freshShiftedCos c a3)
freshShiftedCo c (CoStep a0 a1) = FCoCoStep (freshShiftedE c a0) (freshShiftedE c a1)
freshShiftedCo c (CoNth _ a1) = FCoCoNth (freshShiftedCo c a1)
freshShiftedCo c (CoField _ _ a2 a3 a4 a5) = FCoCoField (freshShiftedTys c a2) (freshShiftedCos c a3) (freshShiftedEs c a4) (freshShiftedCo c a5)
freshShiftedCo c (CoCall a0 a1) = FCoCoCall (freshShiftedE c a0) (freshShiftedCos c a1)
freshShiftedCo c (CoFieldR _ _ a2 a3 a4 a5) = FCoCoFieldR (freshShiftedTys c a2) (freshShiftedCos c a3) (freshShiftedEs c a4) (freshShiftedRCo c a5)
freshShiftedCo c (CoCoArrL a0) = FCoCoCoArrL (freshShiftedRCo c a0)
freshShiftedCo c (CoCoArrR a0) = FCoCoCoArrR (freshShiftedRCo c a0)
freshShiftedCo c (CoAllDom a0) = FCoCoAllDom (freshShiftedRCo c a0)
freshShiftedCo c (CoArr a0 a1 a2) = FCoCoArr (freshShiftedTy c a0) (freshShiftedCo c a1) (freshShiftedCo c a2)
freshShiftedCo c (CoAll a0 a1 a2) = FCoCoAll (freshShiftedTy c a0) (freshShiftedK c a1) (freshShiftedCo (Succ c) a2)
freshShiftedCo c (CoExists _ a1) = FCoCoExists (freshShiftedCo c a1)
freshShiftedCo c (CoPi a0 a1) = FCoCoPi (freshShiftedTy c a0) (freshShiftedCo (Succ c) a1)
freshShiftedCo c (CoPiD a0 a1) = FCoCoPiD (freshShiftedCo c a0) (freshShiftedCo (Succ c) a1)
freshShiftedCo c (CoPiDom a0) = FCoCoPiDom (freshShiftedCo c a0)
freshShiftedCo c (CoDom a0) = FCoCoDom (freshShiftedCo c a0)
freshShiftedCo c (CoCod a0) = FCoCoCod (freshShiftedCo c a0)
freshShiftedCo c (CoInst a0 a1) = FCoCoInst (freshShiftedCo c a0) (freshShiftedTy c a1)
freshShiftedCo c (CoGRefl a0 a1) = FCoCoGRefl (freshShiftedTy c a0) (freshShiftedCo c a1)

-- | 'freshShiftedTy' for List Co.
freshShiftedCos :: foreach (c :: Nat) (t :: List Co) -> FreshCos c (shiftCos c t)
freshShiftedCos _ [] = CosNil
freshShiftedCos c (a : as) = CosCons (freshShiftedCo c a) (freshShiftedCos c as)

-- | 'freshShiftedTy' for RCo.
freshShiftedRCo :: foreach (c :: Nat) (t :: RCo) -> FreshRCo c (shiftRCo c t)
freshShiftedRCo c (RCoRefl a0) = FRCoRCoRefl (freshShiftedTy c a0)
freshShiftedRCo c (RCoSym a0) = FRCoRCoSym (freshShiftedRCo c a0)
freshShiftedRCo c (RCoTrans a0 a1) = FRCoRCoTrans (freshShiftedRCo c a0) (freshShiftedRCo c a1)
freshShiftedRCo c (RCoSub a0) = FRCoRCoSub (freshShiftedCo c a0)
freshShiftedRCo c (RCoNew _ a1) = FRCoRCoNew (freshShiftedTys c a1)
freshShiftedRCo c (RCoArr a0 a1 a2) = FRCoRCoArr (freshShiftedTy c a0) (freshShiftedRCo c a1) (freshShiftedRCo c a2)
freshShiftedRCo c (RCoAll a0 a1 a2) = FRCoRCoAll (freshShiftedTy c a0) (freshShiftedK c a1) (freshShiftedRCo (Succ c) a2)
freshShiftedRCo c (RCoExists _ a1) = FRCoRCoExists (freshShiftedRCo c a1)
freshShiftedRCo c (RCoPi a0 a1) = FRCoRCoPi (freshShiftedTy c a0) (freshShiftedRCo (Succ c) a1)
freshShiftedRCo c (RCoPiD a0 a1) = FRCoRCoPiD (freshShiftedRCo c a0) (freshShiftedRCo (Succ c) a1)
freshShiftedRCo c (RCoCon _ a1) = FRCoRCoCon (freshShiftedRArgs c a1)
freshShiftedRCo c (RCoApp a0 a1) = FRCoRCoApp (freshShiftedRCo c a0) (freshShiftedCo c a1)
freshShiftedRCo c (RCoDom a0) = FRCoRCoDom (freshShiftedRCo c a0)
freshShiftedRCo c (RCoCod a0) = FRCoRCoCod (freshShiftedRCo c a0)
freshShiftedRCo c (RCoInst a0 a1) = FRCoRCoInst (freshShiftedRCo c a0) (freshShiftedTy c a1)
freshShiftedRCo c (RCoInstK a0 a1) = FRCoRCoInstK (freshShiftedRCo c a0) (freshShiftedTy c a1)
freshShiftedRCo c (RCoInstArr a0 a1) = FRCoRCoInstArr (freshShiftedRCo c a0) (freshShiftedTy c a1)
freshShiftedRCo c (RCoPiDom a0) = FRCoRCoPiDom (freshShiftedRCo c a0)
freshShiftedRCo c (RCoInstR a0 a1) = FRCoRCoInstR (freshShiftedRCo c a0) (freshShiftedE c a1)
freshShiftedRCo c (RCoCoInst a0 a1) = FRCoRCoCoInst (freshShiftedRCo c a0) (freshShiftedCo c a1)
freshShiftedRCo c (RCoField _ _ a2 a3 a4 a5) = FRCoRCoField (freshShiftedTys c a2) (freshShiftedCos c a3) (freshShiftedEs c a4) (freshShiftedRCo c a5)

-- | 'freshShiftedTy' for RArg.
freshShiftedRArg :: foreach (c :: Nat) (t :: RArg) -> FreshRArg c (shiftRArg c t)
freshShiftedRArg c (RANom a0) = FRArgRANom (freshShiftedCo c a0)
freshShiftedRArg c (RARep a0) = FRArgRARep (freshShiftedRCo c a0)
freshShiftedRArg c (RAPhant a0 a1) = FRArgRAPhant (freshShiftedTy c a0) (freshShiftedTy c a1)

-- | 'freshShiftedTy' for List RArg.
freshShiftedRArgs :: foreach (c :: Nat) (t :: List RArg) -> FreshRArgs c (shiftRArgs c t)
freshShiftedRArgs _ [] = RArgsNil
freshShiftedRArgs c (a : as) = RArgsCons (freshShiftedRArg c a) (freshShiftedRArgs c as)

-- | 'freshShiftedTy' for Expr.
freshShiftedE :: foreach (c :: Nat) (t :: Expr) -> FreshE c (shiftE c t)
freshShiftedE c (EVar y) = FEVar (neqShifted c y)
freshShiftedE c (EMatch _) = FEEMatch
freshShiftedE c (ELam a0 a1) = FEELam (freshShiftedTy c a0) (freshShiftedE (Succ c) a1)
freshShiftedE c (ELamR a0 a1) = FEELamR (freshShiftedTy c a0) (freshShiftedE (Succ c) a1)
freshShiftedE c (EApp a0 a1) = FEEApp (freshShiftedE c a0) (freshShiftedE c a1)
freshShiftedE c (ETLam a0 a1) = FEETLam (freshShiftedK c a0) (freshShiftedE (Succ c) a1)
freshShiftedE c (ETApp a0 a1) = FEETApp (freshShiftedE c a0) (freshShiftedTy c a1)
freshShiftedE c (ECoLam a0 a1 a2) = FEECoLam (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedE (Succ c) a2)
freshShiftedE c (EPack a0 a1 a2) = FEEPack (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedE c a2)
freshShiftedE c (EUnpackPack a0 a1 a2 a3) = FEEUnpackPack (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedE c a2) (freshShiftedE (Succ (Succ c)) a3)
freshShiftedE c (ECoApp a0 a1) = FEECoApp (freshShiftedE c a0) (freshShiftedCo c a1)
freshShiftedE c (ECast a0 a1) = FEECast (freshShiftedE c a0) (freshShiftedCo c a1)
freshShiftedE c (ECastR a0 a1) = FEECastR (freshShiftedE c a0) (freshShiftedRCo c a1)
freshShiftedE c (ECon _ _ a2 _ a4 a5 a6) = FEECon (freshShiftedTys c a2) (freshShiftedTys c a4) (freshShiftedCos c a5) (freshShiftedEs c a6)
freshShiftedE c (ECase a0 a1 a2) = FEECase (freshShiftedE c a0) (freshShiftedTy c a1) (freshShiftedEs c a2)
freshShiftedE c (ECaseMatch a0 a1 a2 a3) = FEECaseMatch (freshShiftedE c a0) (freshShiftedTy c a1) (freshShiftedE c a2) (freshShiftedE c a3)
freshShiftedE c (ECaseR a0 a1 a2 a3 a4) = FEECaseR (freshShiftedTy c a0) (freshShiftedE c a1) (freshShiftedCo c a2) (freshShiftedTy c a3) (freshShiftedEs c a4)
freshShiftedE c (ELet a0 a1 a2) = FEELet (freshShiftedTy c a0) (freshShiftedE c a1) (freshShiftedE (Succ c) a2)
freshShiftedE c (EFix a0 a1) = FEEFix (freshShiftedTy c a0) (freshShiftedE (Succ c) a1)
freshShiftedE c (ETy a0) = FEETy (freshShiftedTy c a0)
freshShiftedE c (EAbsurd a0 a1) = FEEAbsurd (freshShiftedTy c a0) (freshShiftedCo c a1)

-- | 'freshShiftedTy' for List Expr.
freshShiftedEs :: foreach (c :: Nat) (t :: List Expr) -> FreshEs c (shiftEs c t)
freshShiftedEs _ [] = EsNil
freshShiftedEs c (a : as) = EsCons (freshShiftedE c a) (freshShiftedEs c as)

-- | 'freshSubstTy' for Kind.
freshSubstK :: forall x s. foreach (c :: Nat) (t :: Kind) -> LTNat x c -> FreshRepl x s -> FreshK x t -> FreshK x (substKind c s t)
freshSubstK c KType lt fr FKKType = FKKType
freshSubstK c (KTy a0) lt fr (FKKTy p0) = FKKTy (freshSubstTy c a0 lt fr p0)
freshSubstK c (KFun a0 a1 a2) lt fr (FKKFun p0 p1 p2) = FKKFun (freshSubstTy c a0 lt fr p0) (freshSubstK c a1 lt fr p1) (freshSubstK (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)

-- | A substitution above @x@ with replacements that do not mention @x@ keeps @x@ fresh.
freshSubstTy :: forall x s. foreach (c :: Nat) (t :: Ty) -> LTNat x c -> FreshRepl x s -> FreshTy x t -> FreshTy x (substTy c s t)
freshSubstTy c (TVar y) lt fr (FTyVar n) = freshVarTy fr (thickNeq c y lt n)
freshSubstTy c TMatchability lt fr FTyTMatchability = FTyTMatchability
freshSubstTy c (TArr a0 a1 a2) lt fr (FTyTArr p0 p1 p2) = FTyTArr (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstTy c a2 lt fr p2)
freshSubstTy c (TAll a0 a1 a2) lt fr (FTyTAll p0 p1 p2) = FTyTAll (freshSubstTy c a0 lt fr p0) (freshSubstK c a1 lt fr p1) (freshSubstTy (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstTy c (TExists _ a1 a2) lt fr (FTyTExists p1 p2) = FTyTExists (freshSubstK c a1 lt fr p1) (freshSubstTy (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstTy c (TPi a0 a1) lt fr (FTyTPi p0 p1) = FTyTPi (freshSubstTy c a0 lt fr p0) (freshSubstTy (Succ c) a1 (LESucc lt) (freshShiftRepl fr) p1)
freshSubstTy c (TCoArr a0 a1 a2) lt fr (FTyTCoArr p0 p1 p2) = FTyTCoArr (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstTy (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstTy c (TCon _) lt fr FTyTCon = FTyTCon
freshSubstTy c (TApp a0 a1) lt fr (FTyTApp p0 p1) = FTyTApp (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1)
freshSubstTy c (TCast a0 a1) lt fr (FTyTCast p0 p1) = FTyTCast (freshSubstTy c a0 lt fr p0) (freshSubstRCo c a1 lt fr p1)
freshSubstTy c (TPro _ _ a2 a3) lt fr (FTyTPro p2 p3) = FTyTPro (freshSubstTys c a2 lt fr p2) (freshSubstTys c a3 lt fr p3)
freshSubstTy c (TTm a0) lt fr (FTyTTm p0) = FTyTTm (freshSubstE c a0 lt fr p0)

-- | 'freshSubstTy' for List Ty.
freshSubstTys :: forall x s. foreach (c :: Nat) (t :: List Ty) -> LTNat x c -> FreshRepl x s -> FreshTys x t -> FreshTys x (substTys c s t)
freshSubstTys _ [] _ _ TysNil = TysNil
freshSubstTys c (a : as) lt fr (TysCons p q) = TysCons (freshSubstTy c a lt fr p) (freshSubstTys c as lt fr q)

-- | 'freshSubstTy' for Co.
freshSubstCo :: forall x s. foreach (c :: Nat) (t :: Co) -> LTNat x c -> FreshRepl x s -> FreshCo x t -> FreshCo x (substCo c s t)
freshSubstCo c (CoVar y) lt fr (FCoVar n) = freshVarCo fr (thickNeq c y lt n)
freshSubstCo c (CoRefl a0) lt fr (FCoCoRefl p0) = FCoCoRefl (freshSubstTy c a0 lt fr p0)
freshSubstCo c (CoSym a0) lt fr (FCoCoSym p0) = FCoCoSym (freshSubstCo c a0 lt fr p0)
freshSubstCo c (CoTrans a0 a1) lt fr (FCoCoTrans p0 p1) = FCoCoTrans (freshSubstCo c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstCo c (CoCon _ a1) lt fr (FCoCoCon p1) = FCoCoCon (freshSubstCos c a1 lt fr p1)
freshSubstCo c (CoApp a0 a1) lt fr (FCoCoApp p0 p1) = FCoCoApp (freshSubstCo c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstCo c (CoAppL a0) lt fr (FCoCoAppL p0) = FCoCoAppL (freshSubstCo c a0 lt fr p0)
freshSubstCo c (CoAppR a0) lt fr (FCoCoAppR p0) = FCoCoAppR (freshSubstCo c a0 lt fr p0)
freshSubstCo c (CoPro _ _ a2 a3) lt fr (FCoCoPro p2 p3) = FCoCoPro (freshSubstTys c a2 lt fr p2) (freshSubstCos c a3 lt fr p3)
freshSubstCo c (CoStep a0 a1) lt fr (FCoCoStep p0 p1) = FCoCoStep (freshSubstE c a0 lt fr p0) (freshSubstE c a1 lt fr p1)
freshSubstCo c (CoNth _ a1) lt fr (FCoCoNth p1) = FCoCoNth (freshSubstCo c a1 lt fr p1)
freshSubstCo c (CoField _ _ a2 a3 a4 a5) lt fr (FCoCoField p2 p3 p4 p5) = FCoCoField (freshSubstTys c a2 lt fr p2) (freshSubstCos c a3 lt fr p3) (freshSubstEs c a4 lt fr p4) (freshSubstCo c a5 lt fr p5)
freshSubstCo c (CoCall a0 a1) lt fr (FCoCoCall p0 p1) = FCoCoCall (freshSubstE c a0 lt fr p0) (freshSubstCos c a1 lt fr p1)
freshSubstCo c (CoFieldR _ _ a2 a3 a4 a5) lt fr (FCoCoFieldR p2 p3 p4 p5) = FCoCoFieldR (freshSubstTys c a2 lt fr p2) (freshSubstCos c a3 lt fr p3) (freshSubstEs c a4 lt fr p4) (freshSubstRCo c a5 lt fr p5)
freshSubstCo c (CoCoArrL a0) lt fr (FCoCoCoArrL p0) = FCoCoCoArrL (freshSubstRCo c a0 lt fr p0)
freshSubstCo c (CoCoArrR a0) lt fr (FCoCoCoArrR p0) = FCoCoCoArrR (freshSubstRCo c a0 lt fr p0)
freshSubstCo c (CoAllDom a0) lt fr (FCoCoAllDom p0) = FCoCoAllDom (freshSubstRCo c a0 lt fr p0)
freshSubstCo c (CoArr a0 a1 a2) lt fr (FCoCoArr p0 p1 p2) = FCoCoArr (freshSubstTy c a0 lt fr p0) (freshSubstCo c a1 lt fr p1) (freshSubstCo c a2 lt fr p2)
freshSubstCo c (CoAll a0 a1 a2) lt fr (FCoCoAll p0 p1 p2) = FCoCoAll (freshSubstTy c a0 lt fr p0) (freshSubstK c a1 lt fr p1) (freshSubstCo (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstCo c (CoExists _ a1) lt fr (FCoCoExists p1) = FCoCoExists (freshSubstCo c a1 lt fr p1)
freshSubstCo c (CoPi a0 a1) lt fr (FCoCoPi p0 p1) = FCoCoPi (freshSubstTy c a0 lt fr p0) (freshSubstCo (Succ c) a1 (LESucc lt) (freshShiftRepl fr) p1)
freshSubstCo c (CoPiD a0 a1) lt fr (FCoCoPiD p0 p1) = FCoCoPiD (freshSubstCo c a0 lt fr p0) (freshSubstCo (Succ c) a1 (LESucc lt) (freshShiftRepl fr) p1)
freshSubstCo c (CoPiDom a0) lt fr (FCoCoPiDom p0) = FCoCoPiDom (freshSubstCo c a0 lt fr p0)
freshSubstCo c (CoDom a0) lt fr (FCoCoDom p0) = FCoCoDom (freshSubstCo c a0 lt fr p0)
freshSubstCo c (CoCod a0) lt fr (FCoCoCod p0) = FCoCoCod (freshSubstCo c a0 lt fr p0)
freshSubstCo c (CoInst a0 a1) lt fr (FCoCoInst p0 p1) = FCoCoInst (freshSubstCo c a0 lt fr p0) (freshSubstTy c a1 lt fr p1)
freshSubstCo c (CoGRefl a0 a1) lt fr (FCoCoGRefl p0 p1) = FCoCoGRefl (freshSubstTy c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)

-- | 'freshSubstTy' for List Co.
freshSubstCos :: forall x s. foreach (c :: Nat) (t :: List Co) -> LTNat x c -> FreshRepl x s -> FreshCos x t -> FreshCos x (substCos c s t)
freshSubstCos _ [] _ _ CosNil = CosNil
freshSubstCos c (a : as) lt fr (CosCons p q) = CosCons (freshSubstCo c a lt fr p) (freshSubstCos c as lt fr q)

-- | 'freshSubstTy' for RCo.
freshSubstRCo :: forall x s. foreach (c :: Nat) (t :: RCo) -> LTNat x c -> FreshRepl x s -> FreshRCo x t -> FreshRCo x (substRCo c s t)
freshSubstRCo c (RCoRefl a0) lt fr (FRCoRCoRefl p0) = FRCoRCoRefl (freshSubstTy c a0 lt fr p0)
freshSubstRCo c (RCoSym a0) lt fr (FRCoRCoSym p0) = FRCoRCoSym (freshSubstRCo c a0 lt fr p0)
freshSubstRCo c (RCoTrans a0 a1) lt fr (FRCoRCoTrans p0 p1) = FRCoRCoTrans (freshSubstRCo c a0 lt fr p0) (freshSubstRCo c a1 lt fr p1)
freshSubstRCo c (RCoSub a0) lt fr (FRCoRCoSub p0) = FRCoRCoSub (freshSubstCo c a0 lt fr p0)
freshSubstRCo c (RCoNew _ a1) lt fr (FRCoRCoNew p1) = FRCoRCoNew (freshSubstTys c a1 lt fr p1)
freshSubstRCo c (RCoArr a0 a1 a2) lt fr (FRCoRCoArr p0 p1 p2) = FRCoRCoArr (freshSubstTy c a0 lt fr p0) (freshSubstRCo c a1 lt fr p1) (freshSubstRCo c a2 lt fr p2)
freshSubstRCo c (RCoAll a0 a1 a2) lt fr (FRCoRCoAll p0 p1 p2) = FRCoRCoAll (freshSubstTy c a0 lt fr p0) (freshSubstK c a1 lt fr p1) (freshSubstRCo (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstRCo c (RCoExists _ a1) lt fr (FRCoRCoExists p1) = FRCoRCoExists (freshSubstRCo c a1 lt fr p1)
freshSubstRCo c (RCoPi a0 a1) lt fr (FRCoRCoPi p0 p1) = FRCoRCoPi (freshSubstTy c a0 lt fr p0) (freshSubstRCo (Succ c) a1 (LESucc lt) (freshShiftRepl fr) p1)
freshSubstRCo c (RCoPiD a0 a1) lt fr (FRCoRCoPiD p0 p1) = FRCoRCoPiD (freshSubstRCo c a0 lt fr p0) (freshSubstRCo (Succ c) a1 (LESucc lt) (freshShiftRepl fr) p1)
freshSubstRCo c (RCoCon _ a1) lt fr (FRCoRCoCon p1) = FRCoRCoCon (freshSubstRArgs c a1 lt fr p1)
freshSubstRCo c (RCoApp a0 a1) lt fr (FRCoRCoApp p0 p1) = FRCoRCoApp (freshSubstRCo c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstRCo c (RCoDom a0) lt fr (FRCoRCoDom p0) = FRCoRCoDom (freshSubstRCo c a0 lt fr p0)
freshSubstRCo c (RCoCod a0) lt fr (FRCoRCoCod p0) = FRCoRCoCod (freshSubstRCo c a0 lt fr p0)
freshSubstRCo c (RCoInst a0 a1) lt fr (FRCoRCoInst p0 p1) = FRCoRCoInst (freshSubstRCo c a0 lt fr p0) (freshSubstTy c a1 lt fr p1)
freshSubstRCo c (RCoInstK a0 a1) lt fr (FRCoRCoInstK p0 p1) = FRCoRCoInstK (freshSubstRCo c a0 lt fr p0) (freshSubstTy c a1 lt fr p1)
freshSubstRCo c (RCoInstArr a0 a1) lt fr (FRCoRCoInstArr p0 p1) = FRCoRCoInstArr (freshSubstRCo c a0 lt fr p0) (freshSubstTy c a1 lt fr p1)
freshSubstRCo c (RCoPiDom a0) lt fr (FRCoRCoPiDom p0) = FRCoRCoPiDom (freshSubstRCo c a0 lt fr p0)
freshSubstRCo c (RCoInstR a0 a1) lt fr (FRCoRCoInstR p0 p1) = FRCoRCoInstR (freshSubstRCo c a0 lt fr p0) (freshSubstE c a1 lt fr p1)
freshSubstRCo c (RCoCoInst a0 a1) lt fr (FRCoRCoCoInst p0 p1) = FRCoRCoCoInst (freshSubstRCo c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstRCo c (RCoField _ _ a2 a3 a4 a5) lt fr (FRCoRCoField p2 p3 p4 p5) = FRCoRCoField (freshSubstTys c a2 lt fr p2) (freshSubstCos c a3 lt fr p3) (freshSubstEs c a4 lt fr p4) (freshSubstRCo c a5 lt fr p5)

-- | 'freshSubstTy' for RArg.
freshSubstRArg :: forall x s. foreach (c :: Nat) (t :: RArg) -> LTNat x c -> FreshRepl x s -> FreshRArg x t -> FreshRArg x (substRArg c s t)
freshSubstRArg c (RANom a0) lt fr (FRArgRANom p0) = FRArgRANom (freshSubstCo c a0 lt fr p0)
freshSubstRArg c (RARep a0) lt fr (FRArgRARep p0) = FRArgRARep (freshSubstRCo c a0 lt fr p0)
freshSubstRArg c (RAPhant a0 a1) lt fr (FRArgRAPhant p0 p1) = FRArgRAPhant (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1)

-- | 'freshSubstTy' for List RArg.
freshSubstRArgs :: forall x s. foreach (c :: Nat) (t :: List RArg) -> LTNat x c -> FreshRepl x s -> FreshRArgs x t -> FreshRArgs x (substRArgs c s t)
freshSubstRArgs _ [] _ _ RArgsNil = RArgsNil
freshSubstRArgs c (a : as) lt fr (RArgsCons p q) = RArgsCons (freshSubstRArg c a lt fr p) (freshSubstRArgs c as lt fr q)

-- | 'freshSubstTy' for Expr.
freshSubstE :: forall x s. foreach (c :: Nat) (t :: Expr) -> LTNat x c -> FreshRepl x s -> FreshE x t -> FreshE x (substE c s t)
freshSubstE c (EVar y) lt fr (FEVar n) = freshVarE fr (thickNeq c y lt n)
freshSubstE c (EMatch _) lt fr FEEMatch = FEEMatch
freshSubstE c (ELam a0 a1) lt fr (FEELam p0 p1) = FEELam (freshSubstTy c a0 lt fr p0) (freshSubstE (Succ c) a1 (LESucc lt) (freshShiftRepl fr) p1)
freshSubstE c (ELamR a0 a1) lt fr (FEELamR p0 p1) = FEELamR (freshSubstTy c a0 lt fr p0) (freshSubstE (Succ c) a1 (LESucc lt) (freshShiftRepl fr) p1)
freshSubstE c (EApp a0 a1) lt fr (FEEApp p0 p1) = FEEApp (freshSubstE c a0 lt fr p0) (freshSubstE c a1 lt fr p1)
freshSubstE c (ETLam a0 a1) lt fr (FEETLam p0 p1) = FEETLam (freshSubstK c a0 lt fr p0) (freshSubstE (Succ c) a1 (LESucc lt) (freshShiftRepl fr) p1)
freshSubstE c (ETApp a0 a1) lt fr (FEETApp p0 p1) = FEETApp (freshSubstE c a0 lt fr p0) (freshSubstTy c a1 lt fr p1)
freshSubstE c (ECoLam a0 a1 a2) lt fr (FEECoLam p0 p1 p2) = FEECoLam (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstE (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstE c (EPack a0 a1 a2) lt fr (FEEPack p0 p1 p2) = FEEPack (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstE c a2 lt fr p2)
freshSubstE c (EUnpackPack a0 a1 a2 a3) lt fr (FEEUnpackPack p0 p1 p2 p3) = FEEUnpackPack (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstE c a2 lt fr p2) (freshSubstE (Succ (Succ c)) a3 (LESucc (LESucc lt)) (freshShiftRepl (freshShiftRepl fr)) p3)
freshSubstE c (ECoApp a0 a1) lt fr (FEECoApp p0 p1) = FEECoApp (freshSubstE c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstE c (ECast a0 a1) lt fr (FEECast p0 p1) = FEECast (freshSubstE c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstE c (ECastR a0 a1) lt fr (FEECastR p0 p1) = FEECastR (freshSubstE c a0 lt fr p0) (freshSubstRCo c a1 lt fr p1)
freshSubstE c (ECon _ _ a2 _ a4 a5 a6) lt fr (FEECon p2 p4 p5 p6) = FEECon (freshSubstTys c a2 lt fr p2) (freshSubstTys c a4 lt fr p4) (freshSubstCos c a5 lt fr p5) (freshSubstEs c a6 lt fr p6)
freshSubstE c (ECase a0 a1 a2) lt fr (FEECase p0 p1 p2) = FEECase (freshSubstE c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstEs c a2 lt fr p2)
freshSubstE c (ECaseMatch a0 a1 a2 a3) lt fr (FEECaseMatch p0 p1 p2 p3) = FEECaseMatch (freshSubstE c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstE c a2 lt fr p2) (freshSubstE c a3 lt fr p3)
freshSubstE c (ECaseR a0 a1 a2 a3 a4) lt fr (FEECaseR p0 p1 p2 p3 p4) = FEECaseR (freshSubstTy c a0 lt fr p0) (freshSubstE c a1 lt fr p1) (freshSubstCo c a2 lt fr p2) (freshSubstTy c a3 lt fr p3) (freshSubstEs c a4 lt fr p4)
freshSubstE c (ELet a0 a1 a2) lt fr (FEELet p0 p1 p2) = FEELet (freshSubstTy c a0 lt fr p0) (freshSubstE c a1 lt fr p1) (freshSubstE (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstE c (EFix a0 a1) lt fr (FEEFix p0 p1) = FEEFix (freshSubstTy c a0 lt fr p0) (freshSubstE (Succ c) a1 (LESucc lt) (freshShiftRepl fr) p1)
freshSubstE c (ETy a0) lt fr (FEETy p0) = FEETy (freshSubstTy c a0 lt fr p0)
freshSubstE c (EAbsurd a0 a1) lt fr (FEEAbsurd p0 p1) = FEEAbsurd (freshSubstTy c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)

-- | 'freshSubstTy' for List Expr.
freshSubstEs :: forall x s. foreach (c :: Nat) (t :: List Expr) -> LTNat x c -> FreshRepl x s -> FreshEs x t -> FreshEs x (substEs c s t)
freshSubstEs _ [] _ _ EsNil = EsNil
freshSubstEs c (a : as) lt fr (EsCons p q) = EsCons (freshSubstE c a lt fr p) (freshSubstEs c as lt fr q)

-- | 'freshDecTy' for Kind.
freshDecK :: foreach (x :: Nat) (t :: Kind) -> Maybe (FreshK x t)
freshDecK x KType = Just FKKType
freshDecK x (KTy a0) = case freshDecTy x a0 of
    Just p0 -> Just (FKKTy p0)
    Nothing -> Nothing
freshDecK x (KFun a0 a1 a2) = case freshDecTy x a0 of
    Just p0 -> case freshDecK x a1 of
        Just p1 -> case freshDecK (Succ x) a2 of
            Just p2 -> Just (FKKFun p0 p1 p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing

-- | Decide whether a variable is fresh.
freshDecTy :: foreach (x :: Nat) (t :: Ty) -> Maybe (FreshTy x t)
freshDecTy x (TVar y) = case neqDec x y of
    Just n -> Just (FTyVar n)
    Nothing -> Nothing
freshDecTy x TMatchability = Just FTyTMatchability
freshDecTy x (TArr a0 a1 a2) = case freshDecTy x a0 of
    Just p0 -> case freshDecTy x a1 of
        Just p1 -> case freshDecTy x a2 of
            Just p2 -> Just (FTyTArr p0 p1 p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecTy x (TAll a0 a1 a2) = case freshDecTy x a0 of
    Just p0 -> case freshDecK x a1 of
        Just p1 -> case freshDecTy (Succ x) a2 of
            Just p2 -> Just (FTyTAll p0 p1 p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecTy x (TExists _ a1 a2) = case freshDecK x a1 of
    Just p1 -> case freshDecTy (Succ x) a2 of
        Just p2 -> Just (FTyTExists p1 p2)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecTy x (TPi a0 a1) = case freshDecTy x a0 of
    Just p0 -> case freshDecTy (Succ x) a1 of
        Just p1 -> Just (FTyTPi p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecTy x (TCoArr a0 a1 a2) = case freshDecTy x a0 of
    Just p0 -> case freshDecTy x a1 of
        Just p1 -> case freshDecTy (Succ x) a2 of
            Just p2 -> Just (FTyTCoArr p0 p1 p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecTy x (TCon _) = Just FTyTCon
freshDecTy x (TApp a0 a1) = case freshDecTy x a0 of
    Just p0 -> case freshDecTy x a1 of
        Just p1 -> Just (FTyTApp p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecTy x (TCast a0 a1) = case freshDecTy x a0 of
    Just p0 -> case freshDecRCo x a1 of
        Just p1 -> Just (FTyTCast p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecTy x (TPro _ _ a2 a3) = case freshDecTys x a2 of
    Just p2 -> case freshDecTys x a3 of
        Just p3 -> Just (FTyTPro p2 p3)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecTy x (TTm a0) = case freshDecE x a0 of
    Just p0 -> Just (FTyTTm p0)
    Nothing -> Nothing

-- | 'freshDecTy' for List Ty.
freshDecTys :: foreach (x :: Nat) (t :: List Ty) -> Maybe (FreshTys x t)
freshDecTys _ [] = Just TysNil
freshDecTys x (a : as) = case freshDecTy x a of
    Just p -> case freshDecTys x as of
        Just q -> Just (TysCons p q)
        Nothing -> Nothing
    Nothing -> Nothing

-- | 'freshDecTy' for Co.
freshDecCo :: foreach (x :: Nat) (t :: Co) -> Maybe (FreshCo x t)
freshDecCo x (CoVar y) = case neqDec x y of
    Just n -> Just (FCoVar n)
    Nothing -> Nothing
freshDecCo x (CoRefl a0) = case freshDecTy x a0 of
    Just p0 -> Just (FCoCoRefl p0)
    Nothing -> Nothing
freshDecCo x (CoSym a0) = case freshDecCo x a0 of
    Just p0 -> Just (FCoCoSym p0)
    Nothing -> Nothing
freshDecCo x (CoTrans a0 a1) = case freshDecCo x a0 of
    Just p0 -> case freshDecCo x a1 of
        Just p1 -> Just (FCoCoTrans p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecCo x (CoCon _ a1) = case freshDecCos x a1 of
    Just p1 -> Just (FCoCoCon p1)
    Nothing -> Nothing
freshDecCo x (CoApp a0 a1) = case freshDecCo x a0 of
    Just p0 -> case freshDecCo x a1 of
        Just p1 -> Just (FCoCoApp p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecCo x (CoAppL a0) = case freshDecCo x a0 of
    Just p0 -> Just (FCoCoAppL p0)
    Nothing -> Nothing
freshDecCo x (CoAppR a0) = case freshDecCo x a0 of
    Just p0 -> Just (FCoCoAppR p0)
    Nothing -> Nothing
freshDecCo x (CoPro _ _ a2 a3) = case freshDecTys x a2 of
    Just p2 -> case freshDecCos x a3 of
        Just p3 -> Just (FCoCoPro p2 p3)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecCo x (CoStep a0 a1) = case freshDecE x a0 of
    Just p0 -> case freshDecE x a1 of
        Just p1 -> Just (FCoCoStep p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecCo x (CoNth _ a1) = case freshDecCo x a1 of
    Just p1 -> Just (FCoCoNth p1)
    Nothing -> Nothing
freshDecCo x (CoField _ _ a2 a3 a4 a5) = case freshDecTys x a2 of
    Just p2 -> case freshDecCos x a3 of
        Just p3 -> case freshDecEs x a4 of
            Just p4 -> case freshDecCo x a5 of
                Just p5 -> Just (FCoCoField p2 p3 p4 p5)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecCo x (CoCall a0 a1) = case freshDecE x a0 of
    Just p0 -> case freshDecCos x a1 of
        Just p1 -> Just (FCoCoCall p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecCo x (CoFieldR _ _ a2 a3 a4 a5) = case freshDecTys x a2 of
    Just p2 -> case freshDecCos x a3 of
        Just p3 -> case freshDecEs x a4 of
            Just p4 -> case freshDecRCo x a5 of
                Just p5 -> Just (FCoCoFieldR p2 p3 p4 p5)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecCo x (CoCoArrL a0) = case freshDecRCo x a0 of
    Just p0 -> Just (FCoCoCoArrL p0)
    Nothing -> Nothing
freshDecCo x (CoCoArrR a0) = case freshDecRCo x a0 of
    Just p0 -> Just (FCoCoCoArrR p0)
    Nothing -> Nothing
freshDecCo x (CoAllDom a0) = case freshDecRCo x a0 of
    Just p0 -> Just (FCoCoAllDom p0)
    Nothing -> Nothing
freshDecCo x (CoArr a0 a1 a2) = case freshDecTy x a0 of
    Just p0 -> case freshDecCo x a1 of
        Just p1 -> case freshDecCo x a2 of
            Just p2 -> Just (FCoCoArr p0 p1 p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecCo x (CoAll a0 a1 a2) = case freshDecTy x a0 of
    Just p0 -> case freshDecK x a1 of
        Just p1 -> case freshDecCo (Succ x) a2 of
            Just p2 -> Just (FCoCoAll p0 p1 p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecCo x (CoExists _ a1) = case freshDecCo x a1 of
    Just p1 -> Just (FCoCoExists p1)
    Nothing -> Nothing
freshDecCo x (CoPi a0 a1) = case freshDecTy x a0 of
    Just p0 -> case freshDecCo (Succ x) a1 of
        Just p1 -> Just (FCoCoPi p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecCo x (CoPiD a0 a1) = case freshDecCo x a0 of
    Just p0 -> case freshDecCo (Succ x) a1 of
        Just p1 -> Just (FCoCoPiD p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecCo x (CoPiDom a0) = case freshDecCo x a0 of
    Just p0 -> Just (FCoCoPiDom p0)
    Nothing -> Nothing
freshDecCo x (CoDom a0) = case freshDecCo x a0 of
    Just p0 -> Just (FCoCoDom p0)
    Nothing -> Nothing
freshDecCo x (CoCod a0) = case freshDecCo x a0 of
    Just p0 -> Just (FCoCoCod p0)
    Nothing -> Nothing
freshDecCo x (CoInst a0 a1) = case freshDecCo x a0 of
    Just p0 -> case freshDecTy x a1 of
        Just p1 -> Just (FCoCoInst p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecCo x (CoGRefl a0 a1) = case freshDecTy x a0 of
    Just p0 -> case freshDecCo x a1 of
        Just p1 -> Just (FCoCoGRefl p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing

-- | 'freshDecTy' for List Co.
freshDecCos :: foreach (x :: Nat) (t :: List Co) -> Maybe (FreshCos x t)
freshDecCos _ [] = Just CosNil
freshDecCos x (a : as) = case freshDecCo x a of
    Just p -> case freshDecCos x as of
        Just q -> Just (CosCons p q)
        Nothing -> Nothing
    Nothing -> Nothing

-- | 'freshDecTy' for RCo.
freshDecRCo :: foreach (x :: Nat) (t :: RCo) -> Maybe (FreshRCo x t)
freshDecRCo x (RCoRefl a0) = case freshDecTy x a0 of
    Just p0 -> Just (FRCoRCoRefl p0)
    Nothing -> Nothing
freshDecRCo x (RCoSym a0) = case freshDecRCo x a0 of
    Just p0 -> Just (FRCoRCoSym p0)
    Nothing -> Nothing
freshDecRCo x (RCoTrans a0 a1) = case freshDecRCo x a0 of
    Just p0 -> case freshDecRCo x a1 of
        Just p1 -> Just (FRCoRCoTrans p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecRCo x (RCoSub a0) = case freshDecCo x a0 of
    Just p0 -> Just (FRCoRCoSub p0)
    Nothing -> Nothing
freshDecRCo x (RCoNew _ a1) = case freshDecTys x a1 of
    Just p1 -> Just (FRCoRCoNew p1)
    Nothing -> Nothing
freshDecRCo x (RCoArr a0 a1 a2) = case freshDecTy x a0 of
    Just p0 -> case freshDecRCo x a1 of
        Just p1 -> case freshDecRCo x a2 of
            Just p2 -> Just (FRCoRCoArr p0 p1 p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecRCo x (RCoAll a0 a1 a2) = case freshDecTy x a0 of
    Just p0 -> case freshDecK x a1 of
        Just p1 -> case freshDecRCo (Succ x) a2 of
            Just p2 -> Just (FRCoRCoAll p0 p1 p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecRCo x (RCoExists _ a1) = case freshDecRCo x a1 of
    Just p1 -> Just (FRCoRCoExists p1)
    Nothing -> Nothing
freshDecRCo x (RCoPi a0 a1) = case freshDecTy x a0 of
    Just p0 -> case freshDecRCo (Succ x) a1 of
        Just p1 -> Just (FRCoRCoPi p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecRCo x (RCoPiD a0 a1) = case freshDecRCo x a0 of
    Just p0 -> case freshDecRCo (Succ x) a1 of
        Just p1 -> Just (FRCoRCoPiD p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecRCo x (RCoCon _ a1) = case freshDecRArgs x a1 of
    Just p1 -> Just (FRCoRCoCon p1)
    Nothing -> Nothing
freshDecRCo x (RCoApp a0 a1) = case freshDecRCo x a0 of
    Just p0 -> case freshDecCo x a1 of
        Just p1 -> Just (FRCoRCoApp p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecRCo x (RCoDom a0) = case freshDecRCo x a0 of
    Just p0 -> Just (FRCoRCoDom p0)
    Nothing -> Nothing
freshDecRCo x (RCoCod a0) = case freshDecRCo x a0 of
    Just p0 -> Just (FRCoRCoCod p0)
    Nothing -> Nothing
freshDecRCo x (RCoInst a0 a1) = case freshDecRCo x a0 of
    Just p0 -> case freshDecTy x a1 of
        Just p1 -> Just (FRCoRCoInst p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecRCo x (RCoInstK a0 a1) = case freshDecRCo x a0 of
    Just p0 -> case freshDecTy x a1 of
        Just p1 -> Just (FRCoRCoInstK p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecRCo x (RCoInstArr a0 a1) = case freshDecRCo x a0 of
    Just p0 -> case freshDecTy x a1 of
        Just p1 -> Just (FRCoRCoInstArr p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecRCo x (RCoPiDom a0) = case freshDecRCo x a0 of
    Just p0 -> Just (FRCoRCoPiDom p0)
    Nothing -> Nothing
freshDecRCo x (RCoInstR a0 a1) = case freshDecRCo x a0 of
    Just p0 -> case freshDecE x a1 of
        Just p1 -> Just (FRCoRCoInstR p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecRCo x (RCoCoInst a0 a1) = case freshDecRCo x a0 of
    Just p0 -> case freshDecCo x a1 of
        Just p1 -> Just (FRCoRCoCoInst p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecRCo x (RCoField _ _ a2 a3 a4 a5) = case freshDecTys x a2 of
    Just p2 -> case freshDecCos x a3 of
        Just p3 -> case freshDecEs x a4 of
            Just p4 -> case freshDecRCo x a5 of
                Just p5 -> Just (FRCoRCoField p2 p3 p4 p5)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing

-- | 'freshDecTy' for RArg.
freshDecRArg :: foreach (x :: Nat) (t :: RArg) -> Maybe (FreshRArg x t)
freshDecRArg x (RANom a0) = case freshDecCo x a0 of
    Just p0 -> Just (FRArgRANom p0)
    Nothing -> Nothing
freshDecRArg x (RARep a0) = case freshDecRCo x a0 of
    Just p0 -> Just (FRArgRARep p0)
    Nothing -> Nothing
freshDecRArg x (RAPhant a0 a1) = case freshDecTy x a0 of
    Just p0 -> case freshDecTy x a1 of
        Just p1 -> Just (FRArgRAPhant p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing

-- | 'freshDecTy' for List RArg.
freshDecRArgs :: foreach (x :: Nat) (t :: List RArg) -> Maybe (FreshRArgs x t)
freshDecRArgs _ [] = Just RArgsNil
freshDecRArgs x (a : as) = case freshDecRArg x a of
    Just p -> case freshDecRArgs x as of
        Just q -> Just (RArgsCons p q)
        Nothing -> Nothing
    Nothing -> Nothing

-- | 'freshDecTy' for Expr.
freshDecE :: foreach (x :: Nat) (t :: Expr) -> Maybe (FreshE x t)
freshDecE x (EVar y) = case neqDec x y of
    Just n -> Just (FEVar n)
    Nothing -> Nothing
freshDecE x (EMatch _) = Just FEEMatch
freshDecE x (ELam a0 a1) = case freshDecTy x a0 of
    Just p0 -> case freshDecE (Succ x) a1 of
        Just p1 -> Just (FEELam p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (ELamR a0 a1) = case freshDecTy x a0 of
    Just p0 -> case freshDecE (Succ x) a1 of
        Just p1 -> Just (FEELamR p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (EApp a0 a1) = case freshDecE x a0 of
    Just p0 -> case freshDecE x a1 of
        Just p1 -> Just (FEEApp p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (ETLam a0 a1) = case freshDecK x a0 of
    Just p0 -> case freshDecE (Succ x) a1 of
        Just p1 -> Just (FEETLam p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (ETApp a0 a1) = case freshDecE x a0 of
    Just p0 -> case freshDecTy x a1 of
        Just p1 -> Just (FEETApp p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (ECoLam a0 a1 a2) = case freshDecTy x a0 of
    Just p0 -> case freshDecTy x a1 of
        Just p1 -> case freshDecE (Succ x) a2 of
            Just p2 -> Just (FEECoLam p0 p1 p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (EPack a0 a1 a2) = case freshDecTy x a0 of
    Just p0 -> case freshDecTy x a1 of
        Just p1 -> case freshDecE x a2 of
            Just p2 -> Just (FEEPack p0 p1 p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (EUnpackPack a0 a1 a2 a3) = case freshDecTy x a0 of
    Just p0 -> case freshDecTy x a1 of
        Just p1 -> case freshDecE x a2 of
            Just p2 -> case freshDecE (Succ (Succ x)) a3 of
                Just p3 -> Just (FEEUnpackPack p0 p1 p2 p3)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (ECoApp a0 a1) = case freshDecE x a0 of
    Just p0 -> case freshDecCo x a1 of
        Just p1 -> Just (FEECoApp p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (ECast a0 a1) = case freshDecE x a0 of
    Just p0 -> case freshDecCo x a1 of
        Just p1 -> Just (FEECast p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (ECastR a0 a1) = case freshDecE x a0 of
    Just p0 -> case freshDecRCo x a1 of
        Just p1 -> Just (FEECastR p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (ECon _ _ a2 _ a4 a5 a6) = case freshDecTys x a2 of
    Just p2 -> case freshDecTys x a4 of
        Just p4 -> case freshDecCos x a5 of
            Just p5 -> case freshDecEs x a6 of
                Just p6 -> Just (FEECon p2 p4 p5 p6)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (ECase a0 a1 a2) = case freshDecE x a0 of
    Just p0 -> case freshDecTy x a1 of
        Just p1 -> case freshDecEs x a2 of
            Just p2 -> Just (FEECase p0 p1 p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (ECaseMatch a0 a1 a2 a3) = case freshDecE x a0 of
    Just p0 -> case freshDecTy x a1 of
        Just p1 -> case freshDecE x a2 of
            Just p2 -> case freshDecE x a3 of
                Just p3 -> Just (FEECaseMatch p0 p1 p2 p3)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (ECaseR a0 a1 a2 a3 a4) = case freshDecTy x a0 of
    Just p0 -> case freshDecE x a1 of
        Just p1 -> case freshDecCo x a2 of
            Just p2 -> case freshDecTy x a3 of
                Just p3 -> case freshDecEs x a4 of
                    Just p4 -> Just (FEECaseR p0 p1 p2 p3 p4)
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (ELet a0 a1 a2) = case freshDecTy x a0 of
    Just p0 -> case freshDecE x a1 of
        Just p1 -> case freshDecE (Succ x) a2 of
            Just p2 -> Just (FEELet p0 p1 p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (EFix a0 a1) = case freshDecTy x a0 of
    Just p0 -> case freshDecE (Succ x) a1 of
        Just p1 -> Just (FEEFix p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecE x (ETy a0) = case freshDecTy x a0 of
    Just p0 -> Just (FEETy p0)
    Nothing -> Nothing
freshDecE x (EAbsurd a0 a1) = case freshDecTy x a0 of
    Just p0 -> case freshDecCo x a1 of
        Just p1 -> Just (FEEAbsurd p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing

-- | 'freshDecTy' for List Expr.
freshDecEs :: foreach (x :: Nat) (t :: List Expr) -> Maybe (FreshEs x t)
freshDecEs _ [] = Just EsNil
freshDecEs x (a : as) = case freshDecE x a of
    Just p -> case freshDecEs x as of
        Just q -> Just (EsCons p q)
        Nothing -> Nothing
    Nothing -> Nothing
