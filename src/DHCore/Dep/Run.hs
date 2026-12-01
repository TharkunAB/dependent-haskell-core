{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | A fuel-bounded evaluator for closed typed expressions of the second
kernel. Its type states that the result has the type of the input: the
evaluator takes a step with 'DHCore.Dep.Eval.progress', and keeps the typing
derivation with 'DHCore.Dep.Preserve.preserve'.
-}
module DHCore.Dep.Run (
    EvalResult (..),
    eval (..),
) where

import DHCore.Dep.Eval (Progress (..), progress)
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Step (Step, StepsTo (..), Value)
import DHCore.Dep.Syntax (Expr, Ty)
import DHCore.Dep.Typing (HasType, Sig, WfSig)
import Data.Nat.Dependent (Nat (..))

{- | The result of evaluation, with the trace of reduction steps and a
typing derivation for the final expression.

The parameters are in the order of their first use in the fields. In
another order, a match on a constructor fails Core Lint
(repros/RetainedFieldOrderLint.hs).
-}
data EvalResult (sig :: Sig) (e :: Expr) (a :: Ty) where
    -- | Evaluation reached a value.
    Evaluated ::
        foreach (v :: Expr) -> StepsTo sig e v -> Value sig v -> HasType sig [] v a -> EvalResult sig e a
    -- | The fuel ran out.
    OutOfFuel ::
        foreach (e' :: Expr) -> StepsTo sig e e' -> HasType sig [] e' a -> EvalResult sig e a

-- | Add a first step to a result.
consResult :: Step sig e e1 -> EvalResult sig e1 a -> EvalResult sig e a
consResult s (Evaluated v ss val d) = Evaluated v (StepsCons s ss) val d
consResult s (OutOfFuel e' ss d) = OutOfFuel e' (StepsCons s ss) d

-- | Evaluate a closed typed expression for at most @fuel@ steps.
eval ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    Nat ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    EvalResult sig e a
eval _ _ Zero e d = OutOfFuel e StepsRefl d
eval sig ws (Succ fuel) e d = case progress sig ws e d of
    Done v -> Evaluated e StepsRefl v d
    Next e' s -> consResult s (eval sig ws fuel e' (preserve sig ws e d s))
