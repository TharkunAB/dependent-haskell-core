{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Closed and open reducibility of one structural fixed-point application.
module DHCore.Dep.Logical.FixDataApplication (ClosedCall (..), OpenCall (..)) where

import DHCore.Dep.Logical.NbE (Red0)
import qualified DHCore.Dep.Logical.Open.Relation as O
import DHCore.Dep.Logical.Skeleton (SkelTy)
import DHCore.Dep.Sig (RoleTable, Sig)
import DHCore.Dep.Syntax (Expr (..))
import DHCore.Dep.Typing (Entry)
import Data.Kind (Type)
import GHC.List (List)

-- | A recursive result in the closed model, before and after unfolding.
type ClosedCall :: Sig -> RoleTable -> SkelTy -> Expr -> Expr -> Expr -> Type
data ClosedCall sig rt sk f lam e where
    ClosedCall :: Red0 sig rt sk (EApp f e) -> Red0 sig rt sk (EApp lam e) -> ClosedCall sig rt sk f lam e

-- | A recursive result at an open world, before and after unfolding.
type OpenCall :: Sig -> RoleTable -> SkelTy -> List Entry -> Expr -> Expr -> Expr -> Type
data OpenCall sig rt sk g f lam e where
    OpenCall :: O.Red0O sig rt sk g (EApp f e) -> O.Red0O sig rt sk g (EApp lam e) -> OpenCall sig rt sk g f lam e
