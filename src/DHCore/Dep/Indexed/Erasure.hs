{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Forward and converse runtime simulation for finite Core.
module DHCore.Dep.Indexed.Erasure (
    eraseFiniteSteps,
    Reflected (..),
    reflectFiniteSteps,
) where

import qualified DHCore.Dep.EraseThm as E
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Indexed.Context (Context (..), Local)
import DHCore.Dep.Indexed.Reduce.Lift (ScopedCtx (..), liftStep)
import qualified DHCore.Dep.Indexed.Typing as T
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Step (Star (..), StepsTo, stepTarget)
import qualified DHCore.Dep.Syntax as R
import DHCore.Dep.Typing (WfSig)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | A trace between finite closed terms erases to a runtime trace.
eraseFiniteSteps ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: I.Expr (Local Zero)) (a :: I.Ty (Local Zero)) (target :: I.Expr (Local Zero)) ->
    T.HasType sig Empty e a ->
    StepsTo sig [] (I.forgetE e) (I.forgetE target) ->
    E.RStepsTo (E.eraseTerm (I.forgetE e)) (E.eraseTerm (I.forgetE target))
eraseFiniteSteps sig ws e _ _ d = E.eraseSteps sig ws (I.forgetE e) d

-- | Carry scope and typing across each step of a raw trace.
data EndOfTrace (sig :: Sig) (raw :: R.Expr) (a :: I.Ty (Local Zero)) where
    EndOfTrace :: Is (t :: I.Expr (Local Zero)) -> I.forgetE t :~: raw -> T.HasType sig Empty t a -> EndOfTrace sig raw a

endOfTrace ::
    forall raw.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: I.Expr (Local Zero)) (a :: I.Ty (Local Zero)) ->
    T.HasType sig Empty e a -> StepsTo sig [] (I.forgetE e) raw -> EndOfTrace sig raw a
endOfTrace _ _ e _ d StarRefl = EndOfTrace (Is e) Refl d
endOfTrace sig ws e a d (StarStep st rest) = case stepTarget sig [] (I.forgetE e) st of
    Is raw -> case liftStep Zero sig [] Refl ScopedNil e raw st of
        I.ImageE (Is target) Refl -> endOfTrace sig ws target a (T.preserveClosed sig ws e target a d st) rest

-- | The finite target has the source type and erases to the observed runtime result.
data Reflected (sig :: Sig) (e :: I.Expr (Local Zero)) (a :: I.Ty (Local Zero)) (r :: E.RTerm) where
    Reflected ::
        Is (target :: I.Expr (Local Zero)) ->
        StepsTo sig [] (I.forgetE e) (I.forgetE target) ->
        E.eraseTerm (I.forgetE target) :~: r ->
        T.HasType sig Empty target a ->
        Reflected sig e a r

-- | Reflect a finite sequence of runtime steps, including typed steps that erase to zero.
reflectFiniteSteps ::
    forall r.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: I.Expr (Local Zero)) (a :: I.Ty (Local Zero)) ->
    T.HasType sig Empty e a ->
    E.RStepsTo (E.eraseTerm (I.forgetE e)) r ->
    Reflected sig e a r
reflectFiniteSteps sig ws e a d runtime = case E.reflectSteps sig ws (I.forgetE e) d runtime of
    E.ReflectSteps _ steps Refl -> case endOfTrace sig ws e a d steps of
        EndOfTrace t Refl proof -> Reflected t steps Refl proof
