{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Scope preservation for every raw step from a finite local input.
module DHCore.Dep.Indexed.Reduce.Lift (liftStep) where

import DHCore.Dep.Indexed
import DHCore.Dep.Indexed.Fixed (fixedE, recoverE)
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Step (Step, stepUnique)
import DHCore.Dep.StepLemmas (stepShift)
import qualified DHCore.Dep.Syntax as R
import Data.Nat.Dependent (Nat)
import Data.Type.Equality ((:~:) (Refl))

{- Note [Recovering the finite target of a step]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A shift above the local context fixes the source. Shifting the given
step therefore produces a second step from the same raw source.
Determinism makes the shifted target equal to the original target.
The fixed-point witness recovers that target in the local context.
-}
liftStep :: foreach (n :: Nat) (sig :: Sig) (source :: Expr (Bounds n n)) (target :: R.Expr) -> Step sig (forgetE source) target -> ImageE (Bounds n n) target
liftStep n sig source target st = case fixedE n source of
    Refl -> recoverE n target (stepUnique (stepShift sig n (forgetE source) st) st)
