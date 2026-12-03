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
    FiniteResult (..),
    evalFinite (..),
) where

import DHCore.Dep.Eval (Progress (..), progress)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as C
import qualified DHCore.Dep.Indexed.Reduce as I
import DHCore.Dep.Indexed.Reduce.Lift (liftStep)
import qualified DHCore.Dep.Indexed.Typing as T
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Step (Star (..), Step, StepsTo, Value)
import DHCore.Dep.Syntax (Expr, Ty)
import DHCore.Dep.Typing (HasType, Sig, WfSig)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

{- | The result of evaluation, with the trace of reduction steps and a
typing derivation for the final expression.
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
consResult s (Evaluated v ss val d) = Evaluated v (StarStep s ss) val d
consResult s (OutOfFuel e' ss d) = OutOfFuel e' (StarStep s ss) d

-- | Evaluate a closed typed expression for at most @fuel@ steps.
eval ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    Nat ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    EvalResult sig e a
eval _ _ Zero e d = OutOfFuel e StarRefl d
eval sig ws (Succ fuel) e d = case progress sig ws e d of
    Done v -> Evaluated e StarRefl v d
    Next e' s -> consResult s (eval sig ws fuel e' (preserve sig ws e d s))

-- | Each final expression is closed and has the same bounded type as the input.
data FiniteResult (sig :: Sig) (e :: I.Expr (C.Local Zero)) (a :: I.Ty (C.Local Zero)) where
    FiniteValue :: Is v -> StepsTo sig (I.forgetE e) (I.forgetE v) -> Value sig (I.forgetE v) -> T.HasType sig C.Empty v a -> FiniteResult sig e a
    FiniteLimit :: Is target -> StepsTo sig (I.forgetE e) (I.forgetE target) -> T.HasType sig C.Empty target a -> FiniteResult sig e a

-- | Prepend a step without changing the finite result type or the final expression.
consFinite :: forall sig (e :: I.Expr (C.Local Zero)) (next :: I.Expr (C.Local Zero)) a. Step sig (I.forgetE e) (I.forgetE next) -> FiniteResult sig next a -> FiniteResult sig e a
consFinite st (FiniteValue v steps val d) = FiniteValue v (StarStep st steps) val d
consFinite st (FiniteLimit v steps d) = FiniteLimit v (StarStep st steps) d

-- | Evaluate checked finite syntax. Each recursive call uses a bounded reduct.
evalFinite ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    Nat ->
    foreach (e :: I.Expr (C.Local Zero)) (a :: I.Ty (C.Local Zero)) ->
    T.HasType sig C.Empty e a -> FiniteResult sig e a
evalFinite _ _ Zero e _ d = FiniteLimit (Is e) StarRefl d
evalFinite sig ws (Succ fuel) e a d = case I.reduce Zero Zero sig e of
    Just (I.Reduced target st) -> consFinite st (evalFinite sig ws fuel target a (T.preserveClosed sig ws e target a d st))
    Nothing -> case progress sig ws (I.forgetE e) d of
        Done v -> FiniteValue (Is e) StarRefl v d
        Next raw st -> case liftStep Zero sig e raw st of
            I.ImageE (Is target) Refl -> consFinite st (evalFinite sig ws fuel target a (T.preserveClosed sig ws e target a d st))
