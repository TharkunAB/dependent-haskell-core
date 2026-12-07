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
    evalFastWith (..),
    evalFast (..),
) where

import DHCore.Dep.Context (typeOfD)
import DHCore.Dep.Eval (Progress (..), progress)
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Indexed.Eval (FiniteResult (..), evalFast (..), evalFastWith (..), evalFinite (..))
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
        foreach (v :: Expr) -> StepsTo sig [] e v -> Value sig [] v -> HasType sig [] v a -> EvalResult sig e a
    -- | The fuel ran out.
    OutOfFuel ::
        foreach (e' :: Expr) -> StepsTo sig [] e e' -> HasType sig [] e' a -> EvalResult sig e a

-- | Add a first step to a result.
consResult :: Step sig [] e e1 -> EvalResult sig e1 a -> EvalResult sig e a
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
eval sig ws fuel@(Succ _) e d = case I.elaborateE Zero Zero e of
    Just (I.ImageE (Is term) Refl) -> case typeOfD sig [] e d of
        Is ty -> case I.elaborateTy Zero Zero ty of
            Just (I.ImageTy (Is a) Refl) -> case evalFinite sig ws fuel term a d of
                FiniteValue (Is v) steps val proof -> Evaluated (I.forgetE v) steps val proof
                FiniteLimit (Is target) steps proof -> OutOfFuel (I.forgetE target) steps proof
            Nothing -> evalRaw sig ws fuel e d
    Nothing -> evalRaw sig ws fuel e d

-- | Interpret a raw derivation whose unchecked annotations have no finite image.
evalRaw ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    Nat ->
    foreach (e :: Expr) -> HasType sig [] e a -> EvalResult sig e a
evalRaw _ _ Zero e d = OutOfFuel e StarRefl d
evalRaw sig ws (Succ fuel) e d = case progress sig ws e d of
    Done v -> Evaluated e StarRefl v d
    Next e' st -> consResult st (evalRaw sig ws fuel e' (preserve sig ws e d st))
