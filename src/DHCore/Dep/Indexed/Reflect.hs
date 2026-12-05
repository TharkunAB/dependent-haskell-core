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
unreflect (TVar x) = EVar x
unreflect (TPro d i ts fs) = ECon d i ts (R.tagsTmTys (forgetTys fs)) [] [] (unreflects fs)
unreflect (TTm e) = e
unreflect (TArr mf a b) = ETy (TArr mf a b)
unreflect (TAll mf k b) = ETy (TAll mf k b)
unreflect (TExists flag k b) = ETy (TExists flag k b)
unreflect (TPi vis a b) = ETy (TPi vis a b)
unreflect (TCoArr t1 t2 b) = ETy (TCoArr t1 t2 b)
unreflect (TCoArrR t1 t2 b) = ETy (TCoArrR t1 t2 b)
unreflect (TFam f args) = ETy (TFam f args)
unreflect (TCon d) = ETy (TCon d)
unreflect (TPrim p) = ETy (TPrim p)
unreflect (TApp f a) = ETy (TApp f a)
unreflect (TCast t rco) = ETy (TCast t rco)
unreflect (TCo co) = ETy (TCo co)

unreflects :: forall {d :: Nat} {n :: Nat}. List (Ty (Bounds d n)) -> List (Expr (Bounds d n))
unreflects [] = []
unreflects (t : ts) = unreflect t : unreflects ts

-- | Finite type arguments produce the same expression as their raw projection.
forgetUnreflect :: forall {d :: Nat} {n :: Nat}. foreach (t :: Ty (Bounds d n)) -> forgetE (unreflect t) :~: R.unreflect (forgetTy t)
forgetUnreflect (THidden _) = Refl
forgetUnreflect TMatchability = Refl
forgetUnreflect (TVar x) = Refl
forgetUnreflect (TPro d i ts fs) = case forgetUnreflects fs of Refl -> Refl
forgetUnreflect (TTm e) = Refl
forgetUnreflect (TArr mf a b) = Refl
forgetUnreflect (TAll mf k b) = Refl
forgetUnreflect (TExists flag k b) = Refl
forgetUnreflect (TPi vis a b) = Refl
forgetUnreflect (TCoArr t1 t2 b) = Refl
forgetUnreflect (TCoArrR t1 t2 b) = Refl
forgetUnreflect (TFam _ _) = Refl
forgetUnreflect (TCon d) = Refl
forgetUnreflect (TPrim p) = Refl
forgetUnreflect (TApp f a) = Refl
forgetUnreflect (TCast t rco) = Refl
forgetUnreflect (TCo co) = Refl

forgetUnreflects :: forall {d :: Nat} {n :: Nat}. foreach (ts :: List (Ty (Bounds d n))) -> forgetEs (unreflects ts) :~: R.unreflects (forgetTys ts)
forgetUnreflects [] = Refl
forgetUnreflects (t : ts) = case forgetUnreflect t of Refl -> case forgetUnreflects ts of Refl -> Refl

-- | The dummy type has the same projection in every telescope.
data UnitAt (s :: Scope) where
    UnitAt :: foreach (t :: Ty s) -> forgetTy t :~: (R.TAll (R.TTm (R.EMatch R.Unmatchable)) R.KType (R.TArr (R.TTm (R.EMatch R.Unmatchable)) (R.TVar Zero) (R.TVar Zero))) -> UnitAt s

unitAt :: forall {d :: Nat} {n :: Nat}. UnitAt (Bounds d n)
unitAt = UnitAt (TAll (TTm (EMatch R.Unmatchable)) KType (TArr (TTm (EMatch R.Unmatchable)) (TVar FZ) (TVar FZ))) Refl
