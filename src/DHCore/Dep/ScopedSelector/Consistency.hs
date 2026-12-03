{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | A lexical case observer preserves the exact nominal consistency image.
module DHCore.Dep.ScopedSelector.Consistency (plugConsistency) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Erase (eraseE (..), eraseShiftE, eraseSubstE)
import DHCore.Dep.ScopedSelector.Scope (Plug)
import DHCore.Dep.Syntax
import DHCore.Dep.Untyped
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

slide ::
    foreach (c :: Nat) (s :: U) (x :: U) (f :: U) ->
    substU c s (substU Zero x (shiftU (Succ c) f)) :~: substU Zero (substU c s x) f
slide c s x f = case substSubstU Zero c LEZero s x (shiftU (Succ c) f) of
    Refl -> case substShiftU (Succ c) (shiftU Zero s) f of Refl -> Refl

raiseFrame ::
    foreach (f :: Expr) ->
    eraseE (shiftE (Succ Zero) (shiftE (Succ Zero) f)) :~: shiftU (Succ (Succ Zero)) (eraseE (shiftE (Succ Zero) f))
raiseFrame f = case eraseShiftE (Succ Zero) (shiftE (Succ Zero) f) of
    Refl -> case eraseShiftE (Succ Zero) f of
        Refl -> case shiftShiftU @(Succ Zero) @(Succ Zero) (LESucc LEZero) (eraseE f) of Refl -> Refl

-- | This holds for arbitrary lexical witness and field images, including stuck projections.
plugConsistency ::
    foreach (w :: U) (x :: U) (e :: Expr) (f :: Expr) ->
    openU w x (eraseE (Plug e f)) :~: substU Zero (openU w x (eraseE e)) (eraseE f)
plugConsistency w x e f = case eraseSubstE Zero (RANom (CoRefl unitBody)) e (shiftE (Succ Zero) (shiftE (Succ Zero) f)) of
    Refl -> case raiseFrame f of
        Refl -> case slide (Succ Zero) (shiftU Zero w) (eraseE e) (eraseE (shiftE (Succ Zero) f)) of
            Refl -> case eraseShiftE (Succ Zero) f of
                Refl -> slide Zero x (substU (Succ Zero) (shiftU Zero w) (eraseE e)) (eraseE f)
