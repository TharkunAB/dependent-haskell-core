{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Progress and type-preserving evaluation in the closed finite telescope.
module DHCore.Dep.Indexed.Eval (FiniteProgress (..), progressFinite, FiniteResult (..), evalFinite (..)) where

import DHCore.Dep.Eval (Progress (..), progress)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as C
import qualified DHCore.Dep.Indexed.Reduce as I
import DHCore.Dep.Indexed.Reduce.Lift (ScopedCtx (..), liftStep)
import qualified DHCore.Dep.Indexed.Typing as T
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Step (Star (..), Step, StepsTo, Value)
import DHCore.Dep.Typing (WfSig)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | A closed term is a value or steps to another finite expression.
data FiniteProgress (sig :: Sig) (e :: I.Expr (C.Local Zero)) where
    BoundedValue :: Value sig [] (I.forgetE e) -> FiniteProgress sig e
    BoundedStep :: Is (target :: I.Expr (C.Local Zero)) -> Step sig [] (I.forgetE e) (I.forgetE target) -> FiniteProgress sig e

-- | Establish progress without a scope check on the result.
progressFinite ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: I.Expr (C.Local Zero)) (a :: I.Ty (C.Local Zero)) ->
    T.HasType sig C.Empty e a -> FiniteProgress sig e
progressFinite sig ws e _ d = case I.reduce Zero Zero sig e of
    Just (I.Reduced target st) -> BoundedStep (Is target) st
    Nothing -> case progress sig ws (I.forgetE e) d of
        Done v -> BoundedValue v
        Next raw st -> case liftStep Zero sig [] Refl ScopedNil e raw st of
            I.ImageE (Is target) Refl -> BoundedStep (Is target) st

-- | Each final expression is closed and has the same bounded type as the input.
data FiniteResult (sig :: Sig) (e :: I.Expr (C.Local Zero)) (a :: I.Ty (C.Local Zero)) where
    FiniteValue :: Is v -> StepsTo sig [] (I.forgetE e) (I.forgetE v) -> Value sig [] (I.forgetE v) -> T.HasType sig C.Empty v a -> FiniteResult sig e a
    FiniteLimit :: Is target -> StepsTo sig [] (I.forgetE e) (I.forgetE target) -> T.HasType sig C.Empty target a -> FiniteResult sig e a

-- | Prepend a step without changing the finite result type or the final expression.
consFinite :: forall sig (e :: I.Expr (C.Local Zero)) (next :: I.Expr (C.Local Zero)) a. Step sig [] (I.forgetE e) (I.forgetE next) -> FiniteResult sig next a -> FiniteResult sig e a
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
evalFinite sig ws (Succ fuel) e a d = case progressFinite sig ws e a d of
    BoundedValue v -> FiniteValue (Is e) StarRefl v d
    BoundedStep (Is target) st -> consFinite st (evalFinite sig ws fuel target a (T.preserveClosed sig ws e target a d st))
