{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Moving an observer into a lexical scope preserves its exact runtime term.
module DHCore.Dep.ScopedSelector.Runtime (cancel, plugErasure) where

import DHCore.Arith (LE (..))
import DHCore.Dep.EraseThm.RuntimeLemmas (shiftShiftRTerm, substSubstRTerm)
import DHCore.Dep.EraseThm.Step
import DHCore.Dep.Lemmas (substShiftE)
import DHCore.Dep.ScopedSelector.Scope (ClosedR, Plug)
import DHCore.Dep.Syntax
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | An erasure inserted at a fresh position cancels the raised index.
cancel ::
    foreach (c :: Nat) (s :: Expr) (e :: Expr) ->
    substRTerm c (eraseTerm s) (shiftRTerm c (eraseTerm e)) :~: eraseTerm e
cancel c s e = case substShiftE c (termRepl s) e of
    Refl -> case eraseSubst c (termRepl s) (shiftE c e) of
        Refl -> case eraseShift c e of Refl -> Refl

-- | Substitute a field through a context that was raised for its local payload.
slide ::
    foreach (c :: Nat) (s :: RTerm) (e :: RTerm) (f :: RTerm) ->
    substRTerm (Succ c) (shiftRTerm Zero s) (shiftRTerm (Succ c) f) :~: f ->
    substRTerm c s (substRTerm Zero e (shiftRTerm (Succ c) f)) :~: substRTerm Zero (substRTerm c s e) f
slide c s e f cancelFresh = case substSubstRTerm Zero c LEZero s e (shiftRTerm (Succ c) f) of
    Refl -> case cancelFresh of Refl -> Refl

-- | Inserting two private binders below the same hole preserves the first binder's position.
raiseFrame ::
    foreach (f :: Expr) ->
    eraseTerm (shiftE (Succ Zero) (shiftE (Succ Zero) f)) :~: shiftRTerm (Succ (Succ Zero)) (eraseTerm (shiftE (Succ Zero) f))
raiseFrame f = case eraseShift (Succ Zero) (shiftE (Succ Zero) f) of
    Refl -> case eraseShift (Succ Zero) f of
        Refl -> case shiftShiftRTerm @(Succ Zero) @(Succ Zero) (LESucc LEZero) (eraseTerm f) of Refl -> Refl

-- | The caller sees the original field in each erased occurrence.
plugErasure ::
    foreach (p :: Expr) (e :: Expr) (frame :: Expr) ->
    ClosedR p (Plug e frame) :~: substRTerm Zero (ClosedR p e) (eraseTerm frame)
plugErasure p e f = case eraseSubst Zero (termRepl e) (shiftE (Succ Zero) (shiftE (Succ Zero) f)) of
    Refl -> case raiseFrame f of
        Refl -> case slide (Succ Zero) RAbsurd (eraseTerm e) (eraseTerm (shiftE (Succ Zero) f)) (cancel (Succ (Succ Zero)) (ETy TMatchability) (shiftE (Succ Zero) f)) of
            Refl -> case eraseShift (Succ Zero) f of
                Refl -> case eraseShift Zero p of
                    Refl -> slide Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm e)) (eraseTerm f) (cancel (Succ Zero) (shiftE Zero p) f)
