{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Reflection of types as expressions at a finite scope.
module DHCore.Dep.Indexed.Reflect where

import DHCore.Dep.Indexed
import qualified DHCore.Dep.Syntax as R
import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Recover a type argument as an expression in its original scope.
unreflect :: forall {d :: Nat} {n :: Nat}. Ty (Bounds d n) -> Expr (Bounds d n)
unreflect (THidden p) = ETy (THidden p)
unreflect TMatchability = ETy TMatchability
unreflect TMultiplicity = ETy TMultiplicity
unreflect TMultOne = EMultOne
unreflect TMultMany = EMultMany
unreflect (TMultMul p q) = EMultMul (unreflect p) (unreflect q)
unreflect TSize = ETy TSize
unreflect TExtSize = ETy TExtSize
unreflect TSize0 = ESize0
unreflect (TSolo a) = ETy (TSolo a)
unreflect (TSizeUp i) = ESizeUp (unreflect i)
unreflect (TSizeMax i j) = ESizeMax (unreflect i) (unreflect j)
unreflect (TSizeFin i) = ESizeFin (unreflect i)
unreflect TSizeInfty = ESizeInfty
unreflect (TSizeLt s i j) = ETy (TSizeLt s i j)
unreflect (TSizeLe s i j) = ETy (TSizeLe s i j)
unreflect (TSizeSub a b) = ETy (TSizeSub a b)
unreflect (TDelayed s i f) = ETy (TDelayed s i f)
unreflect (TSizeArr p b) = ETy (TSizeArr p b)
unreflect (TVar x) = EVar x
unreflect (TPro d i ts fs) = ECon d i ts (R.tagsTmTys (forgetTys fs)) [] [] (unreflects fs)
unreflect (TTm e) = e
unreflect (TArr tm mf pi a b) = ETy (TArr tm mf pi a b)
unreflect (TAll tm mf k b) = ETy (TAll tm mf k b)
unreflect (TExists flag k b) = ETy (TExists flag k b)
unreflect (TPi tm vis pi a b) = ETy (TPi tm vis pi a b)
unreflect (TCoArr t1 t2 b) = ETy (TCoArr t1 t2 b)
unreflect (TCoArrR t1 t2 b) = ETy (TCoArrR t1 t2 b)
unreflect (TFam f args) = ETy (TFam f args)
unreflect (TCon d) = ETy (TCon d)
unreflect (TPrim p) = ETy (TPrim p)
unreflect (TApp f a) = ETy (TApp f a)
unreflect (TCast t rco) = ETy (TCast t rco)
unreflect (TCApp f co) = ETy (TCApp f co)

unreflects :: forall {d :: Nat} {n :: Nat}. List (Ty (Bounds d n)) -> List (Expr (Bounds d n))
unreflects [] = []
unreflects (t : ts) = unreflect t : unreflects ts

-- | Finite type arguments produce the same expression as their raw projection.
forgetUnreflect :: forall {d :: Nat} {n :: Nat}. foreach (t :: Ty (Bounds d n)) -> forgetE (unreflect t) :~: R.unreflect (forgetTy t)
forgetUnreflect (THidden _) = Refl
forgetUnreflect TMatchability = Refl
forgetUnreflect TMultiplicity = Refl
forgetUnreflect TMultOne = Refl
forgetUnreflect TMultMany = Refl
forgetUnreflect (TMultMul p q) = case forgetUnreflect p of Refl -> case forgetUnreflect q of Refl -> Refl
forgetUnreflect TSize = Refl
forgetUnreflect TExtSize = Refl
forgetUnreflect TSize0 = Refl
forgetUnreflect (TSolo _) = Refl
forgetUnreflect (TSizeUp i) = case forgetUnreflect i of Refl -> Refl
forgetUnreflect (TSizeMax i j) = case forgetUnreflect i of Refl -> case forgetUnreflect j of Refl -> Refl
forgetUnreflect (TSizeFin i) = case forgetUnreflect i of Refl -> Refl
forgetUnreflect TSizeInfty = Refl
forgetUnreflect (TSizeLt _ _ _) = Refl
forgetUnreflect (TSizeLe _ _ _) = Refl
forgetUnreflect (TSizeSub _ _) = Refl
forgetUnreflect (TDelayed _ _ _) = Refl
forgetUnreflect (TSizeArr _ _) = Refl
forgetUnreflect (TVar x) = Refl
forgetUnreflect (TPro d i ts fs) = case forgetUnreflects fs of Refl -> Refl
forgetUnreflect (TTm e) = Refl
forgetUnreflect (TArr tm mf pi a b) = Refl
forgetUnreflect (TAll tm mf k b) = Refl
forgetUnreflect (TExists flag k b) = Refl
forgetUnreflect (TPi tm vis pi a b) = Refl
forgetUnreflect (TCoArr t1 t2 b) = Refl
forgetUnreflect (TCoArrR t1 t2 b) = Refl
forgetUnreflect (TFam _ _) = Refl
forgetUnreflect (TCon d) = Refl
forgetUnreflect (TPrim p) = Refl
forgetUnreflect (TApp f a) = Refl
forgetUnreflect (TCast t rco) = Refl
forgetUnreflect (TCApp f co) = Refl

forgetUnreflects :: forall {d :: Nat} {n :: Nat}. foreach (ts :: List (Ty (Bounds d n))) -> forgetEs (unreflects ts) :~: R.unreflects (forgetTys ts)
forgetUnreflects [] = Refl
forgetUnreflects (t : ts) = case forgetUnreflect t of Refl -> case forgetUnreflects ts of Refl -> Refl

-- | The dummy type has the same projection in every telescope.
data UnitAt (s :: Scope) where
    UnitAt :: foreach (t :: Ty s) -> forgetTy t :~: R.unitBody -> UnitAt s

unitAt :: forall {d :: Nat} {n :: Nat}. UnitAt (Bounds d n)
unitAt = UnitAt (TAll R.ModeP (TTm (EMatch R.Unmatchable)) KType (TArr R.ModeP (TTm (EMatch R.Unmatchable)) TMultMany (TVar FZ) (TVar FZ))) Refl
