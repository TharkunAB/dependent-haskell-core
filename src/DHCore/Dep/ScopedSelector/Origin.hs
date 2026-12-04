{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Connect an erased field demand to the package and typing that introduced it.
module DHCore.Dep.ScopedSelector.Origin (FieldFrame (..), Origin (..), origin (..)) where

import DHCore.Dep.EraseThm.Step (RTerm, eraseTerm (..))
import DHCore.Dep.ScopedSelector.Closing (closeFrames (..))
import DHCore.Dep.ScopedSelector.Demand (PackageAt (..))
import DHCore.Dep.ScopedSelector.Nesting (Frames (..))
import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Syntax (Expr, Ty (..))
import DHCore.Dep.Typing (Entry, HasType, Sig)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | A term field points to its original package in a strictly shorter stack.
data FieldFrame (ps :: List Expr) (i :: Nat) (p :: Expr) (parents :: List Expr) where
    ThisField :: FieldFrame (p : ps) Zero p ps
    OuterField :: FieldFrame ps i p parents -> FieldFrame (q : ps) (Succ (Succ i)) p parents

-- | The runtime package is exactly the original term closed under its own parents.
data Origin (sig :: Sig) (g :: List Entry) (r :: Ty) (ps :: List Expr) (i :: Nat) (value :: RTerm) where
    Origin ::
        Is parents -> Is p ->
        FieldFrame ps i p parents ->
        Frames sig g r parents local t ->
        HasType sig local p (TExists f k a) ->
        Origin sig g r ps i (closeFrames parents (eraseTerm p))

-- | Recover the precise typed producer selected by the runtime decomposition.
origin :: foreach (ps :: List Expr) -> Frames sig g r ps local t -> PackageAt ps i value -> Origin sig g r ps i value
origin [] Base at = case at of {}
origin (p : ps) (Push dp frames) Innermost = Origin (Is ps) (Is p) ThisField frames dp
origin (_ : ps) (Push _ frames) (Enclosing at) = case origin ps frames at of
    Origin parents p selected original dp -> Origin parents p (OuterField selected) original dp
