{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Progress and type-preserving evaluation in the closed finite telescope.
module DHCore.Dep.Indexed.Eval (
    FiniteProgress (..),
    progressFinite,
    FiniteResult (..),
    evalFinite (..),
    evalFastWith (..),
    evalFast (..),
) where

import DHCore.Dep.Check (CheckRoles, checkIn, checkedRolesOf)
import DHCore.Dep.Eval (Progress (..), progress)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as C
import qualified DHCore.Dep.Indexed.Reduce as I
import DHCore.Dep.Indexed.Reduce.Lift (ScopedCtx (..), liftStep)
import qualified DHCore.Dep.Indexed.Typing as T
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Step (Star (..), Step, StepsTo, Value, stepTarget)
import DHCore.Dep.Syntax (Expr, Ty)
import DHCore.Dep.Typing (Entry, HasType, WfSig)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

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

{- Note [Burst evaluation with boundary rechecking]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'evalFinite' transports the typing derivation through 'T.preserveClosed' at
every reduction step. Premise-free reductions ('I.reduce') do not inspect any
typing derivation. 'evalFastWith' runs premise-free steps in a tight burst
accumulating a snoc-list of 'Step' proofs, then establishes typing once at the
value, cast-push, or fuel boundary via 'checkIn' (falling back to
'preserveSteps' when 'checkIn' returns 'Nothing'). Soundness and completeness
match 'evalFinite' identically because the return type is the same
'FiniteResult'.
-}

-- | Snoc-list of reduction steps for O(1) accumulation during a burst.
data RevSteps (sig :: Sig) (g :: List Entry) (start :: Expr) (cur :: Expr) where
    RevNil :: RevSteps sig g e e
    RevSnoc :: RevSteps sig g e1 e2 -> Step sig g e2 e3 -> RevSteps sig g e1 e3

-- | Reverse accumulated steps onto a forward 'StepsTo' trace in linear time.
revToSteps ::
    forall sig g e1 e2 e3.
    RevSteps sig g e1 e2 ->
    StepsTo sig g e2 e3 ->
    StepsTo sig g e1 e3
revToSteps RevNil acc = acc
revToSteps (RevSnoc rs st) acc = revToSteps rs (StarStep st acc)

-- | Prepend reversed steps onto a 'FiniteResult'.
prependRev ::
    forall sig (e1 :: I.Expr (C.Local Zero)) (e2 :: I.Expr (C.Local Zero)) a.
    RevSteps sig [] (I.forgetE e1) (I.forgetE e2) ->
    FiniteResult sig e2 a ->
    FiniteResult sig e1 a
prependRev rev (FiniteValue v ss val dv) = FiniteValue v (revToSteps rev ss) val dv
prependRev rev (FiniteLimit v ss dv) = FiniteLimit v (revToSteps rev ss) dv

-- | Transport a closed typing derivation across a multi-step reduction trace.
preserveSteps ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e1 :: Expr) (e2 :: Expr) (a :: Ty) ->
    HasType sig [] e1 a ->
    StepsTo sig [] e1 e2 ->
    HasType sig [] e2 a
preserveSteps _ _ _ _ _ d StarRefl = d
preserveSteps sig ws e1 e3 a d (StarStep st rest) = case stepTarget sig [] e1 st of
    Is e2 -> preserveSteps sig ws e2 e3 a (preserve sig ws e1 d st) rest

-- | Recover typing for a burst target via one-shot 'checkIn' with a complete fallback.
recoverTyping ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    CheckRoles sig ->
    foreach (anchor :: I.Expr (C.Local Zero)) (cur :: I.Expr (C.Local Zero)) (a :: I.Ty (C.Local Zero)) ->
    T.HasType sig C.Empty anchor a ->
    StepsTo sig [] (I.forgetE anchor) (I.forgetE cur) ->
    T.HasType sig C.Empty cur a
recoverTyping _ _ _ _ _ _ da StarRefl = da
recoverTyping sig ws cr anchor cur a da steps = case checkIn sig cr C.Empty cur a of
    Just dCur -> dCur
    Nothing -> preserveSteps sig ws (I.forgetE anchor) (I.forgetE cur) (I.forgetTy a) da steps

-- | Evaluate checked finite syntax in premise-free bursts using a precomputed role table.
evalFastWith ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    CheckRoles sig ->
    Nat ->
    foreach (e :: I.Expr (C.Local Zero)) (a :: I.Ty (C.Local Zero)) ->
    T.HasType sig C.Empty e a ->
    FiniteResult sig e a
evalFastWith sig ws cr fuel e a d = go fuel e d e RevNil
  where
    go ::
        Nat ->
        foreach (anchor :: I.Expr (C.Local Zero)) ->
        T.HasType sig C.Empty anchor a ->
        foreach (cur :: I.Expr (C.Local Zero)) ->
        RevSteps sig [] (I.forgetE anchor) (I.forgetE cur) ->
        FiniteResult sig anchor a
    go Zero anchor da cur rev =
        let steps = revToSteps rev StarRefl
         in FiniteLimit (Is cur) steps (recoverTyping sig ws cr anchor cur a da steps)
    go (Succ rest) anchor da cur rev = case I.reduce Zero Zero sig cur of
        Just (I.Reduced next st) -> go rest anchor da next (RevSnoc rev st)
        Nothing ->
            let steps = revToSteps rev StarRefl
                dCur = recoverTyping sig ws cr anchor cur a da steps
             in case progressFinite sig ws cur a dCur of
                    BoundedValue v -> FiniteValue (Is cur) steps v dCur
                    BoundedStep (Is next) st ->
                        let dNext = T.preserveClosed sig ws cur next a dCur st
                         in prependRev (RevSnoc rev st) (go rest next dNext next RevNil)

-- | Evaluate checked finite syntax in premise-free bursts with one-shot boundary rechecking.
evalFast ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    Nat ->
    foreach (e :: I.Expr (C.Local Zero)) (a :: I.Ty (C.Local Zero)) ->
    T.HasType sig C.Empty e a ->
    FiniteResult sig e a
evalFast sig ws = evalFastWith sig ws (checkedRolesOf sig ws)
