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
module DHCore.Dep.Fresh where

import DHCore.Dep.Syntax
import DHCore.Type (shiftVar, thick, thickSucc)
import DHCore.Typing (Lt (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Two different variables.
type Neq :: Nat -> Nat -> Type
data Neq x y where
    NeqLt :: Lt y x -> Neq x y
    NeqGt :: Lt x y -> Neq x y

-- | A shift keeps the order of variables.
ltShift :: foreach (c :: Nat) -> Lt a b -> Lt (shiftVar c a) (shiftVar c b)
ltShift Zero p = LtSucc p
ltShift (Succ _) LtZero = LtZero
ltShift (Succ c) (LtSucc p) = LtSucc (ltShift c p)

-- | A shift keeps two variables different.
neqShift :: foreach (c :: Nat) -> Neq x y -> Neq (shiftVar c x) (shiftVar c y)
neqShift c (NeqLt p) = NeqLt (ltShift c p)
neqShift c (NeqGt p) = NeqGt (ltShift c p)

-- | The result of 'thick' at another variable.
type Thicked :: Nat -> Nat -> Type
data Thicked c y where
    Thicked :: thick c y :~: Just z -> Thicked c y

-- | A shift at @c@ moves every variable away from @c@.
neqShifted :: foreach (c :: Nat) (y :: Nat) -> Neq c (shiftVar c y)
neqShifted Zero _ = NeqGt LtZero
neqShifted (Succ _) Zero = NeqLt LtZero
neqShifted (Succ c) (Succ y) = case neqShifted c y of
    NeqLt p -> NeqLt (LtSucc p)
    NeqGt p -> NeqGt (LtSucc p)

-- | 'thick' keeps a variable that is not the cutoff.
neqThick :: Neq c y -> Thicked c y
neqThick (NeqLt LtZero) = Thicked Refl
neqThick (NeqLt (LtSucc p)) = case neqThick (NeqLt p) of
    Thicked Refl -> Thicked Refl
neqThick (NeqGt LtZero) = Thicked Refl
neqThick (NeqGt (LtSucc p)) = case neqThick (NeqGt p) of
    Thicked Refl -> Thicked Refl

-- | Decide whether two variables are different.
neqDec :: foreach (x :: Nat) (y :: Nat) -> Maybe (Neq x y)
neqDec Zero Zero = Nothing
neqDec Zero (Succ _) = Just (NeqGt LtZero)
neqDec (Succ _) Zero = Just (NeqLt LtZero)
neqDec (Succ x) (Succ y) = case neqDec x y of
    Just (NeqLt p) -> Just (NeqLt (LtSucc p))
    Just (NeqGt p) -> Just (NeqGt (LtSucc p))
    Nothing -> Nothing

-- | Two different variables, one level down.
neqPred :: Neq (Succ x) (Succ y) -> Neq x y
neqPred (NeqLt (LtSucc p)) = NeqLt p
neqPred (NeqGt (LtSucc p)) = NeqGt p

{- | The result of 'thick' at a variable different from @x@: the substituted
variable, or a variable different from @x@.
-}
type ThickNeq :: Nat -> Maybe Nat -> Type
data ThickNeq x r where
    TNNothing :: ThickNeq x Nothing
    TNJust :: Neq x z -> ThickNeq x (Just z)

-- | 'thickSucc' never gives the variable zero.
thickNeqZero :: foreach (r :: Maybe Nat) -> ThickNeq Zero (thickSucc r)
thickNeqZero Nothing = TNNothing
thickNeqZero (Just _) = TNJust (NeqGt LtZero)

-- | 'ThickNeq' one level up.
thickNeqSucc :: ThickNeq x r -> ThickNeq (Succ x) (thickSucc r)
thickNeqSucc TNNothing = TNNothing
thickNeqSucc (TNJust (NeqLt p)) = TNJust (NeqLt (LtSucc p))
thickNeqSucc (TNJust (NeqGt p)) = TNJust (NeqGt (LtSucc p))

-- | A substitution at @c@ above @x@ keeps a variable different from @x@.
thickNeq :: forall x. foreach (c :: Nat) (y :: Nat) -> Lt x c -> Neq x y -> ThickNeq x (thick c y)
thickNeq Zero Zero lt _ = case lt of {}
thickNeq Zero (Succ _) lt _ = case lt of {}
thickNeq (Succ _) Zero _ n = TNJust n
thickNeq (Succ c) (Succ y) LtZero _ = thickNeqZero (thick c y)
thickNeq (Succ c) (Succ y) (LtSucc lt) n = thickNeqSucc (thickNeq c y lt (neqPred n))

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

-- | @FreshTy x t@: the variable @x@ does not occur free in @t@.
type FreshTy :: Nat -> Ty -> Type
data FreshTy x t where
    FTyVar :: Neq x y -> FreshTy x (TVar y)
    FTyTArr :: FreshTy x a0 -> FreshTy x a1 -> FreshTy x (TArr a0 a1)
    FTyTAll :: FreshTy (Succ x) a1 -> FreshTy x (TAll a0 a1)
    FTyTPi :: FreshTy x a0 -> FreshTy (Succ x) a1 -> FreshTy x (TPi a0 a1)
    FTyTCoArr :: FreshTy x a0 -> FreshTy x a1 -> FreshTy (Succ x) a2 -> FreshTy x (TCoArr a0 a1 a2)
    FTyTCon :: FreshTys x a1 -> FreshTy x (TCon a0 a1)
    FTyTPro :: FreshTys x a2 -> FreshTy x (TPro a0 a1 a2)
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
    FCoCoPro :: FreshCos x a2 -> FreshCo x (CoPro a0 a1 a2)
    FCoCoStep :: FreshE x a0 -> FreshE x a1 -> FreshCo x (CoStep a0 a1)
    FCoCoNth :: FreshCo x a1 -> FreshCo x (CoNth a0 a1)
    FCoCoField :: FreshTys x a2 -> FreshCos x a3 -> FreshEs x a4 -> FreshCo x a5 -> FreshCo x (CoField a0 a1 a2 a3 a4 a5)
    FCoCoCall :: FreshE x a0 -> FreshCos x a1 -> FreshCo x (CoCall a0 a1)

-- | See 'FreshTy'.
type FreshCos :: Nat -> List Co -> Type
data FreshCos x t where
    CosNil :: FreshCos x []
    CosCons :: FreshCo x a -> FreshCos x as -> FreshCos x (a : as)

-- | See 'FreshTy'.
type FreshE :: Nat -> Expr -> Type
data FreshE x t where
    FEVar :: Neq x y -> FreshE x (EVar y)
    FEELam :: FreshTy x a0 -> FreshE (Succ x) a1 -> FreshE x (ELam a0 a1)
    FEELamR :: FreshTy x a0 -> FreshE (Succ x) a1 -> FreshE x (ELamR a0 a1)
    FEEApp :: FreshE x a0 -> FreshE x a1 -> FreshE x (EApp a0 a1)
    FEETLam :: FreshE (Succ x) a1 -> FreshE x (ETLam a0 a1)
    FEETApp :: FreshE x a0 -> FreshTy x a1 -> FreshE x (ETApp a0 a1)
    FEECoLam :: FreshTy x a0 -> FreshTy x a1 -> FreshE (Succ x) a2 -> FreshE x (ECoLam a0 a1 a2)
    FEECoApp :: FreshE x a0 -> FreshCo x a1 -> FreshE x (ECoApp a0 a1)
    FEECast :: FreshE x a0 -> FreshCo x a1 -> FreshE x (ECast a0 a1)
    FEECon :: FreshTys x a2 -> FreshTys x a4 -> FreshCos x a5 -> FreshEs x a6 -> FreshE x (ECon a0 a1 a2 a3 a4 a5 a6)
    FEECase :: FreshE x a0 -> FreshTy x a1 -> FreshEs x a2 -> FreshE x (ECase a0 a1 a2)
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

-- | A shift keeps freshness.
freshShiftTy :: forall x t. foreach (c :: Nat) -> FreshTy x t -> FreshTy (shiftVar c x) (shiftTy c t)
freshShiftTy c (FTyVar n) = FTyVar (neqShift c n)
freshShiftTy c (FTyTArr p0 p1) = FTyTArr (freshShiftTy c p0) (freshShiftTy c p1)
freshShiftTy c (FTyTAll p1) = FTyTAll (freshShiftTy (Succ c) p1)
freshShiftTy c (FTyTPi p0 p1) = FTyTPi (freshShiftTy c p0) (freshShiftTy (Succ c) p1)
freshShiftTy c (FTyTCoArr p0 p1 p2) = FTyTCoArr (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftTy (Succ c) p2)
freshShiftTy c (FTyTCon p1) = FTyTCon (freshShiftTys c p1)
freshShiftTy c (FTyTPro p2) = FTyTPro (freshShiftTys c p2)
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
freshShiftCo c (FCoCoPro p2) = FCoCoPro (freshShiftCos c p2)
freshShiftCo c (FCoCoStep p0 p1) = FCoCoStep (freshShiftE c p0) (freshShiftE c p1)
freshShiftCo c (FCoCoNth p1) = FCoCoNth (freshShiftCo c p1)
freshShiftCo c (FCoCoField p2 p3 p4 p5) = FCoCoField (freshShiftTys c p2) (freshShiftCos c p3) (freshShiftEs c p4) (freshShiftCo c p5)
freshShiftCo c (FCoCoCall p0 p1) = FCoCoCall (freshShiftE c p0) (freshShiftCos c p1)

-- | 'freshShiftTy' for List Co.
freshShiftCos :: forall x t. foreach (c :: Nat) -> FreshCos x t -> FreshCos (shiftVar c x) (shiftCos c t)
freshShiftCos c CosNil = CosNil
freshShiftCos c (CosCons p q) = CosCons (freshShiftCo c p) (freshShiftCos c q)

-- | 'freshShiftTy' for Expr.
freshShiftE :: forall x t. foreach (c :: Nat) -> FreshE x t -> FreshE (shiftVar c x) (shiftE c t)
freshShiftE c (FEVar n) = FEVar (neqShift c n)
freshShiftE c (FEELam p0 p1) = FEELam (freshShiftTy c p0) (freshShiftE (Succ c) p1)
freshShiftE c (FEELamR p0 p1) = FEELamR (freshShiftTy c p0) (freshShiftE (Succ c) p1)
freshShiftE c (FEEApp p0 p1) = FEEApp (freshShiftE c p0) (freshShiftE c p1)
freshShiftE c (FEETLam p1) = FEETLam (freshShiftE (Succ c) p1)
freshShiftE c (FEETApp p0 p1) = FEETApp (freshShiftE c p0) (freshShiftTy c p1)
freshShiftE c (FEECoLam p0 p1 p2) = FEECoLam (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftE (Succ c) p2)
freshShiftE c (FEECoApp p0 p1) = FEECoApp (freshShiftE c p0) (freshShiftCo c p1)
freshShiftE c (FEECast p0 p1) = FEECast (freshShiftE c p0) (freshShiftCo c p1)
freshShiftE c (FEECon p2 p4 p5 p6) = FEECon (freshShiftTys c p2) (freshShiftTys c p4) (freshShiftCos c p5) (freshShiftEs c p6)
freshShiftE c (FEECase p0 p1 p2) = FEECase (freshShiftE c p0) (freshShiftTy c p1) (freshShiftEs c p2)
freshShiftE c (FEECaseR p0 p1 p2 p3 p4) = FEECaseR (freshShiftTy c p0) (freshShiftE c p1) (freshShiftCo c p2) (freshShiftTy c p3) (freshShiftEs c p4)
freshShiftE c (FEELet p0 p1 p2) = FEELet (freshShiftTy c p0) (freshShiftE c p1) (freshShiftE (Succ c) p2)
freshShiftE c (FEEFix p0 p1) = FEEFix (freshShiftTy c p0) (freshShiftE (Succ c) p1)
freshShiftE c (FEETy p0) = FEETy (freshShiftTy c p0)
freshShiftE c (FEEAbsurd p0 p1) = FEEAbsurd (freshShiftTy c p0) (freshShiftCo c p1)

-- | 'freshShiftTy' for List Expr.
freshShiftEs :: forall x t. foreach (c :: Nat) -> FreshEs x t -> FreshEs (shiftVar c x) (shiftEs c t)
freshShiftEs c EsNil = EsNil
freshShiftEs c (EsCons p q) = EsCons (freshShiftE c p) (freshShiftEs c q)

-- | A substitution at a fresh variable does not depend on the replacements.
freshIndepTy :: forall s s' c t. FreshTy c t -> substTy c s t :~: substTy c s' t
freshIndepTy (FTyVar n) = case neqThick n of
    Thicked Refl -> Refl
freshIndepTy (FTyTArr p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> Refl
freshIndepTy (FTyTAll p1) = case freshIndepTy @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
    Refl -> Refl
freshIndepTy (FTyTPi p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
        Refl -> Refl
freshIndepTy (FTyTCoArr p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepTy @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepTy (FTyTCon p1) = case freshIndepTys @s @s' p1 of
    Refl -> Refl
freshIndepTy (FTyTPro p2) = case freshIndepTys @s @s' p2 of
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
freshIndepCo (FCoCoPro p2) = case freshIndepCos @s @s' p2 of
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

-- | 'freshIndepTy' for List Co.
freshIndepCos :: forall s s' c t. FreshCos c t -> substCos c s t :~: substCos c s' t
freshIndepCos CosNil = Refl
freshIndepCos (CosCons p q) = case freshIndepCo @s @s' p of
    Refl -> case freshIndepCos @s @s' q of
        Refl -> Refl

-- | 'freshIndepTy' for Expr.
freshIndepE :: forall s s' c t. FreshE c t -> substE c s t :~: substE c s' t
freshIndepE (FEVar n) = case neqThick n of
    Thicked Refl -> Refl
freshIndepE (FEELam p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
        Refl -> Refl
freshIndepE (FEELamR p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
        Refl -> Refl
freshIndepE (FEEApp p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> Refl
freshIndepE (FEETLam p1) = case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
    Refl -> Refl
freshIndepE (FEETApp p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> Refl
freshIndepE (FEECoLam p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepE (FEECoApp p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepE (FEECast p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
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

-- | A shift at @c@ leaves the variable @c@ fresh.
freshShiftedTy :: foreach (c :: Nat) (t :: Ty) -> FreshTy c (shiftTy c t)
freshShiftedTy c (TVar y) = FTyVar (neqShifted c y)
freshShiftedTy c (TArr a0 a1) = FTyTArr (freshShiftedTy c a0) (freshShiftedTy c a1)
freshShiftedTy c (TAll _ a1) = FTyTAll (freshShiftedTy (Succ c) a1)
freshShiftedTy c (TPi a0 a1) = FTyTPi (freshShiftedTy c a0) (freshShiftedTy (Succ c) a1)
freshShiftedTy c (TCoArr a0 a1 a2) = FTyTCoArr (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedTy (Succ c) a2)
freshShiftedTy c (TCon _ a1) = FTyTCon (freshShiftedTys c a1)
freshShiftedTy c (TPro _ _ a2) = FTyTPro (freshShiftedTys c a2)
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
freshShiftedCo c (CoPro _ _ a2) = FCoCoPro (freshShiftedCos c a2)
freshShiftedCo c (CoStep a0 a1) = FCoCoStep (freshShiftedE c a0) (freshShiftedE c a1)
freshShiftedCo c (CoNth _ a1) = FCoCoNth (freshShiftedCo c a1)
freshShiftedCo c (CoField _ _ a2 a3 a4 a5) = FCoCoField (freshShiftedTys c a2) (freshShiftedCos c a3) (freshShiftedEs c a4) (freshShiftedCo c a5)
freshShiftedCo c (CoCall a0 a1) = FCoCoCall (freshShiftedE c a0) (freshShiftedCos c a1)

-- | 'freshShiftedTy' for List Co.
freshShiftedCos :: foreach (c :: Nat) (t :: List Co) -> FreshCos c (shiftCos c t)
freshShiftedCos _ [] = CosNil
freshShiftedCos c (a : as) = CosCons (freshShiftedCo c a) (freshShiftedCos c as)

-- | 'freshShiftedTy' for Expr.
freshShiftedE :: foreach (c :: Nat) (t :: Expr) -> FreshE c (shiftE c t)
freshShiftedE c (EVar y) = FEVar (neqShifted c y)
freshShiftedE c (ELam a0 a1) = FEELam (freshShiftedTy c a0) (freshShiftedE (Succ c) a1)
freshShiftedE c (ELamR a0 a1) = FEELamR (freshShiftedTy c a0) (freshShiftedE (Succ c) a1)
freshShiftedE c (EApp a0 a1) = FEEApp (freshShiftedE c a0) (freshShiftedE c a1)
freshShiftedE c (ETLam _ a1) = FEETLam (freshShiftedE (Succ c) a1)
freshShiftedE c (ETApp a0 a1) = FEETApp (freshShiftedE c a0) (freshShiftedTy c a1)
freshShiftedE c (ECoLam a0 a1 a2) = FEECoLam (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedE (Succ c) a2)
freshShiftedE c (ECoApp a0 a1) = FEECoApp (freshShiftedE c a0) (freshShiftedCo c a1)
freshShiftedE c (ECast a0 a1) = FEECast (freshShiftedE c a0) (freshShiftedCo c a1)
freshShiftedE c (ECon _ _ a2 _ a4 a5 a6) = FEECon (freshShiftedTys c a2) (freshShiftedTys c a4) (freshShiftedCos c a5) (freshShiftedEs c a6)
freshShiftedE c (ECase a0 a1 a2) = FEECase (freshShiftedE c a0) (freshShiftedTy c a1) (freshShiftedEs c a2)
freshShiftedE c (ECaseR a0 a1 a2 a3 a4) = FEECaseR (freshShiftedTy c a0) (freshShiftedE c a1) (freshShiftedCo c a2) (freshShiftedTy c a3) (freshShiftedEs c a4)
freshShiftedE c (ELet a0 a1 a2) = FEELet (freshShiftedTy c a0) (freshShiftedE c a1) (freshShiftedE (Succ c) a2)
freshShiftedE c (EFix a0 a1) = FEEFix (freshShiftedTy c a0) (freshShiftedE (Succ c) a1)
freshShiftedE c (ETy a0) = FEETy (freshShiftedTy c a0)
freshShiftedE c (EAbsurd a0 a1) = FEEAbsurd (freshShiftedTy c a0) (freshShiftedCo c a1)

-- | 'freshShiftedTy' for List Expr.
freshShiftedEs :: foreach (c :: Nat) (t :: List Expr) -> FreshEs c (shiftEs c t)
freshShiftedEs _ [] = EsNil
freshShiftedEs c (a : as) = EsCons (freshShiftedE c a) (freshShiftedEs c as)

-- | A substitution above @x@ with replacements that do not mention @x@ keeps @x@ fresh.
freshSubstTy :: forall x s. foreach (c :: Nat) (t :: Ty) -> Lt x c -> FreshRepl x s -> FreshTy x t -> FreshTy x (substTy c s t)
freshSubstTy c (TVar y) lt fr (FTyVar n) = freshVarTy fr (thickNeq c y lt n)
freshSubstTy c (TArr a0 a1) lt fr (FTyTArr p0 p1) = FTyTArr (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1)
freshSubstTy c (TAll _ a1) lt fr (FTyTAll p1) = FTyTAll (freshSubstTy (Succ c) a1 (LtSucc lt) (freshShiftRepl fr) p1)
freshSubstTy c (TPi a0 a1) lt fr (FTyTPi p0 p1) = FTyTPi (freshSubstTy c a0 lt fr p0) (freshSubstTy (Succ c) a1 (LtSucc lt) (freshShiftRepl fr) p1)
freshSubstTy c (TCoArr a0 a1 a2) lt fr (FTyTCoArr p0 p1 p2) = FTyTCoArr (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstTy (Succ c) a2 (LtSucc lt) (freshShiftRepl fr) p2)
freshSubstTy c (TCon _ a1) lt fr (FTyTCon p1) = FTyTCon (freshSubstTys c a1 lt fr p1)
freshSubstTy c (TPro _ _ a2) lt fr (FTyTPro p2) = FTyTPro (freshSubstTys c a2 lt fr p2)
freshSubstTy c (TTm a0) lt fr (FTyTTm p0) = FTyTTm (freshSubstE c a0 lt fr p0)

-- | 'freshSubstTy' for List Ty.
freshSubstTys :: forall x s. foreach (c :: Nat) (t :: List Ty) -> Lt x c -> FreshRepl x s -> FreshTys x t -> FreshTys x (substTys c s t)
freshSubstTys _ [] _ _ TysNil = TysNil
freshSubstTys c (a : as) lt fr (TysCons p q) = TysCons (freshSubstTy c a lt fr p) (freshSubstTys c as lt fr q)

-- | 'freshSubstTy' for Co.
freshSubstCo :: forall x s. foreach (c :: Nat) (t :: Co) -> Lt x c -> FreshRepl x s -> FreshCo x t -> FreshCo x (substCo c s t)
freshSubstCo c (CoVar y) lt fr (FCoVar n) = freshVarCo fr (thickNeq c y lt n)
freshSubstCo c (CoRefl a0) lt fr (FCoCoRefl p0) = FCoCoRefl (freshSubstTy c a0 lt fr p0)
freshSubstCo c (CoSym a0) lt fr (FCoCoSym p0) = FCoCoSym (freshSubstCo c a0 lt fr p0)
freshSubstCo c (CoTrans a0 a1) lt fr (FCoCoTrans p0 p1) = FCoCoTrans (freshSubstCo c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstCo c (CoCon _ a1) lt fr (FCoCoCon p1) = FCoCoCon (freshSubstCos c a1 lt fr p1)
freshSubstCo c (CoPro _ _ a2) lt fr (FCoCoPro p2) = FCoCoPro (freshSubstCos c a2 lt fr p2)
freshSubstCo c (CoStep a0 a1) lt fr (FCoCoStep p0 p1) = FCoCoStep (freshSubstE c a0 lt fr p0) (freshSubstE c a1 lt fr p1)
freshSubstCo c (CoNth _ a1) lt fr (FCoCoNth p1) = FCoCoNth (freshSubstCo c a1 lt fr p1)
freshSubstCo c (CoField _ _ a2 a3 a4 a5) lt fr (FCoCoField p2 p3 p4 p5) = FCoCoField (freshSubstTys c a2 lt fr p2) (freshSubstCos c a3 lt fr p3) (freshSubstEs c a4 lt fr p4) (freshSubstCo c a5 lt fr p5)
freshSubstCo c (CoCall a0 a1) lt fr (FCoCoCall p0 p1) = FCoCoCall (freshSubstE c a0 lt fr p0) (freshSubstCos c a1 lt fr p1)

-- | 'freshSubstTy' for List Co.
freshSubstCos :: forall x s. foreach (c :: Nat) (t :: List Co) -> Lt x c -> FreshRepl x s -> FreshCos x t -> FreshCos x (substCos c s t)
freshSubstCos _ [] _ _ CosNil = CosNil
freshSubstCos c (a : as) lt fr (CosCons p q) = CosCons (freshSubstCo c a lt fr p) (freshSubstCos c as lt fr q)

-- | 'freshSubstTy' for Expr.
freshSubstE :: forall x s. foreach (c :: Nat) (t :: Expr) -> Lt x c -> FreshRepl x s -> FreshE x t -> FreshE x (substE c s t)
freshSubstE c (EVar y) lt fr (FEVar n) = freshVarE fr (thickNeq c y lt n)
freshSubstE c (ELam a0 a1) lt fr (FEELam p0 p1) = FEELam (freshSubstTy c a0 lt fr p0) (freshSubstE (Succ c) a1 (LtSucc lt) (freshShiftRepl fr) p1)
freshSubstE c (ELamR a0 a1) lt fr (FEELamR p0 p1) = FEELamR (freshSubstTy c a0 lt fr p0) (freshSubstE (Succ c) a1 (LtSucc lt) (freshShiftRepl fr) p1)
freshSubstE c (EApp a0 a1) lt fr (FEEApp p0 p1) = FEEApp (freshSubstE c a0 lt fr p0) (freshSubstE c a1 lt fr p1)
freshSubstE c (ETLam _ a1) lt fr (FEETLam p1) = FEETLam (freshSubstE (Succ c) a1 (LtSucc lt) (freshShiftRepl fr) p1)
freshSubstE c (ETApp a0 a1) lt fr (FEETApp p0 p1) = FEETApp (freshSubstE c a0 lt fr p0) (freshSubstTy c a1 lt fr p1)
freshSubstE c (ECoLam a0 a1 a2) lt fr (FEECoLam p0 p1 p2) = FEECoLam (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstE (Succ c) a2 (LtSucc lt) (freshShiftRepl fr) p2)
freshSubstE c (ECoApp a0 a1) lt fr (FEECoApp p0 p1) = FEECoApp (freshSubstE c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstE c (ECast a0 a1) lt fr (FEECast p0 p1) = FEECast (freshSubstE c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstE c (ECon _ _ a2 _ a4 a5 a6) lt fr (FEECon p2 p4 p5 p6) = FEECon (freshSubstTys c a2 lt fr p2) (freshSubstTys c a4 lt fr p4) (freshSubstCos c a5 lt fr p5) (freshSubstEs c a6 lt fr p6)
freshSubstE c (ECase a0 a1 a2) lt fr (FEECase p0 p1 p2) = FEECase (freshSubstE c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstEs c a2 lt fr p2)
freshSubstE c (ECaseR a0 a1 a2 a3 a4) lt fr (FEECaseR p0 p1 p2 p3 p4) = FEECaseR (freshSubstTy c a0 lt fr p0) (freshSubstE c a1 lt fr p1) (freshSubstCo c a2 lt fr p2) (freshSubstTy c a3 lt fr p3) (freshSubstEs c a4 lt fr p4)
freshSubstE c (ELet a0 a1 a2) lt fr (FEELet p0 p1 p2) = FEELet (freshSubstTy c a0 lt fr p0) (freshSubstE c a1 lt fr p1) (freshSubstE (Succ c) a2 (LtSucc lt) (freshShiftRepl fr) p2)
freshSubstE c (EFix a0 a1) lt fr (FEEFix p0 p1) = FEEFix (freshSubstTy c a0 lt fr p0) (freshSubstE (Succ c) a1 (LtSucc lt) (freshShiftRepl fr) p1)
freshSubstE c (ETy a0) lt fr (FEETy p0) = FEETy (freshSubstTy c a0 lt fr p0)
freshSubstE c (EAbsurd a0 a1) lt fr (FEEAbsurd p0 p1) = FEEAbsurd (freshSubstTy c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)

-- | 'freshSubstTy' for List Expr.
freshSubstEs :: forall x s. foreach (c :: Nat) (t :: List Expr) -> Lt x c -> FreshRepl x s -> FreshEs x t -> FreshEs x (substEs c s t)
freshSubstEs _ [] _ _ EsNil = EsNil
freshSubstEs c (a : as) lt fr (EsCons p q) = EsCons (freshSubstE c a lt fr p) (freshSubstEs c as lt fr q)

-- | Decide whether a variable is fresh.
freshDecTy :: foreach (x :: Nat) (t :: Ty) -> Maybe (FreshTy x t)
freshDecTy x (TVar y) = case neqDec x y of
    Just n -> Just (FTyVar n)
    Nothing -> Nothing
freshDecTy x (TArr a0 a1) = case freshDecTy x a0 of
    Just p0 -> case freshDecTy x a1 of
        Just p1 -> Just (FTyTArr p0 p1)
        Nothing -> Nothing
    Nothing -> Nothing
freshDecTy x (TAll _ a1) = case freshDecTy (Succ x) a1 of
    Just p1 -> Just (FTyTAll p1)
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
freshDecTy x (TCon _ a1) = case freshDecTys x a1 of
    Just p1 -> Just (FTyTCon p1)
    Nothing -> Nothing
freshDecTy x (TPro _ _ a2) = case freshDecTys x a2 of
    Just p2 -> Just (FTyTPro p2)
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
freshDecCo x (CoPro _ _ a2) = case freshDecCos x a2 of
    Just p2 -> Just (FCoCoPro p2)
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

-- | 'freshDecTy' for List Co.
freshDecCos :: foreach (x :: Nat) (t :: List Co) -> Maybe (FreshCos x t)
freshDecCos _ [] = Just CosNil
freshDecCos x (a : as) = case freshDecCo x a of
    Just p -> case freshDecCos x as of
        Just q -> Just (CosCons p q)
        Nothing -> Nothing
    Nothing -> Nothing

-- | 'freshDecTy' for Expr.
freshDecE :: foreach (x :: Nat) (t :: Expr) -> Maybe (FreshE x t)
freshDecE x (EVar y) = case neqDec x y of
    Just n -> Just (FEVar n)
    Nothing -> Nothing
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
freshDecE x (ETLam _ a1) = case freshDecE (Succ x) a1 of
    Just p1 -> Just (FEETLam p1)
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
