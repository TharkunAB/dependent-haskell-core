{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Select and apply finite case alternatives in telescope order.
module DHCore.Dep.Indexed.Reduce.Arm (Arm (..), lookupArm, applyArm, forgetBranch) where

import DHCore.Dep.Indexed
import qualified DHCore.Dep.Indexed.Operations as O
import DHCore.Dep.PrimCase (branchAt (..))
import DHCore.Dep.Sig (Is (..), Lookup (..))
import qualified DHCore.Dep.Step as R
import DHCore.Dep.Syntax (SlotTag (..))
import qualified DHCore.Dep.Syntax as R
import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A selected finite arm and its position in the raw alternatives.
type Arm :: Scope -> List R.Expr -> Nat -> Type
data Arm s arms i where
    Arm :: foreach (a :: Expr s) -> Lookup arms i (forgetE a) -> Arm s arms i

lookupArm :: forall {s}. foreach (arms :: List (Expr s)) (i :: Nat) -> Maybe (Arm s (forgetEs arms) i)
lookupArm [] _ = Nothing
lookupArm (a : _) Zero = Just (Arm a LHere)
lookupArm (_ : as) (Succ i) = do
    Arm a l <- lookupArm as i
    pure (Arm a (LThere l))

-- | Selection commutes with the projection, including the default branch.
forgetBranch :: forall {s}. foreach (i :: Maybe Nat) (as :: List (Expr s)) (def :: Expr s) -> forgetE (branchAt i as def) :~: branchAt i (forgetEs as) (forgetE def)
forgetBranch Nothing _ _ = Refl
forgetBranch (Just _) [] _ = Refl
forgetBranch (Just Zero) (_ : _) _ = Refl
forgetBranch (Just (Succ i)) (_ : as) def = forgetBranch (Just i) as def

-- | Apply finite type, evidence, and term arguments to an arm.
applyArm :: forall {d :: Nat} {n :: Nat}. foreach (ord :: List SlotTag) (f :: Expr (Bounds d n)) (xs :: List (Ty (Bounds d n))) (ks :: List (RArg (Bounds d n))) (es :: List (Expr (Bounds d n))) -> ImageE (Bounds d n) (R.applyOrd ord (forgetE f) (forgetTys xs) (forgetRArgs ks) (forgetEs es))
applyArm tags f xs ks es = case tags of
    [] -> ImageE (Is f) Refl
    tag : ord -> case tag of
        TagTy -> case xs of
            x : ts -> applyArm ord (ETApp f x) ts ks es
            [] -> ImageE (Is f) Refl
        TagTyK -> case xs of
            x : ts -> applyArm ord (ETApp f x) ts ks es
            [] -> ImageE (Is f) Refl
        TagTyArr -> case xs of
            x : ts -> applyArm ord (ETApp f x) ts ks es
            [] -> ImageE (Is f) Refl
        TagCo -> case ks of
            [] -> ImageE (Is f) Refl
            c : cs -> case c of
                RANom k -> applyArm ord (ECoApp f k) xs cs es
                RARep k -> applyArm ord (ECoAppR f k) xs cs es
                RAPhant t _ -> applyArm ord (ECoAppR f (RCoRefl t)) xs cs es
                RASizeOrd ev -> applyArm ord (ESizeOrdApp f ev) xs cs es
                RASizeSub sc -> applyArm ord (ESizeSubApp f sc) xs cs es
        TagTm -> case es of
            [] -> ImageE (Is f) Refl
            x : rest -> applyArm ord (EApp f x) xs ks rest
        TagPrim -> case es of
            [] -> ImageE (Is f) Refl
            x : rest -> case O.forgetShiftE FZ FZ Refl x of
                Refl -> applyArm ord (EApp f (ELam R.ModeP TMultMany TMatchability (O.shiftE FZ FZ x))) xs ks rest
