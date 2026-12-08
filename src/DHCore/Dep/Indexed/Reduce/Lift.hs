{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Scope preservation for every raw step from a finite local input.
module DHCore.Dep.Indexed.Reduce.Lift (ScopedCtx (..), checkScopedCtx, liftStep) where

import DHCore.Dep.Eq (eqKind, eqTy)
import DHCore.Dep.Indexed
import DHCore.Dep.Indexed.Fixed (fixedE, recoverE)
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Step (Step, stepUnique)
import qualified DHCore.Dep.Syntax as R
import DHCore.Dep.Typing (Entry (..), lenCtx (..), shiftEntry (..))
import DHCore.Dep.Weaken (ScopedCtx (..), insertAtEnd, snocStep, stepWk)
import Data.Nat.Dependent (Nat)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Check that one context entry has no free variables at or above depth @n@.
checkScopedEntry :: foreach (n :: Nat) (en :: Entry) -> Maybe (shiftEntry n en :~: en)
checkScopedEntry n (EType k) = case eqKind (R.shiftKind n k) k of
    Just Refl -> Just Refl
    Nothing -> Nothing
checkScopedEntry n (ETerm a) = case eqTy (R.shiftTy n a) a of
    Just Refl -> Just Refl
    Nothing -> Nothing
checkScopedEntry n (ERet a) = case eqTy (R.shiftTy n a) a of
    Just Refl -> Just Refl
    Nothing -> Nothing
checkScopedEntry n (ETypeR d) = case eqTy (R.shiftTy n d) d of
    Just Refl -> Just Refl
    Nothing -> Nothing
checkScopedEntry n (ECoer a b) = case eqTy (R.shiftTy n a) a of
    Just Refl -> case eqTy (R.shiftTy n b) b of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedEntry n (ECoerR a b) = case eqTy (R.shiftTy n a) a of
    Just Refl -> case eqTy (R.shiftTy n b) b of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedEntry n (ESizeOrd p) = case eqTy (R.shiftTy n p) p of
    Just Refl -> Just Refl
    Nothing -> Nothing
checkScopedEntry n (ESizeSub a b) = case eqTy (R.shiftTy n a) a of
    Just Refl -> case eqTy (R.shiftTy n b) b of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing

-- | Check that every entry of a context is scoped in the entries below it.
checkScopedCtx :: foreach (g :: List Entry) -> Maybe (ScopedCtx g)
checkScopedCtx [] = Just ScopedNil
checkScopedCtx (en : g) = case checkScopedEntry (lenCtx g) en of
    Just eq -> case checkScopedCtx g of
        Just sc -> Just (ScopedCons eq sc)
        Nothing -> Nothing
    Nothing -> Nothing

{- Note [Recovering the finite target of a step]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A shift above a scoped local context fixes both the source expression and
every context entry. Shifting the given step at the bottom of @g@ produces a
second step in @snocCtx g (EType KType)@ from the same raw source, and
appending the unused bottom entry without shifting lifts the original step
into the same context. Determinism makes the shifted target equal to the
original target. The fixed-point witness recovers that target in the local
context.
-}
liftStep ::
    foreach (n :: Nat) (sig :: Sig) (g :: List Entry) ->
    lenCtx g :~: n ->
    ScopedCtx g ->
    foreach (source :: Expr (Bounds n n)) (target :: R.Expr) ->
    Step sig g (forgetE source) target ->
    ImageE (Bounds n n) target
liftStep n sig g Refl sc source target st = case fixedE n source of
    Refl ->
        recoverE
            n
            target
            ( stepUnique
                (stepWk sig (lenCtx g) g (forgetE source) (insertAtEnd sc (EType R.KType)) st)
                (snocStep g (EType R.KType) st)
            )
