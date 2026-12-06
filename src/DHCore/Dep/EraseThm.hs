{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Type erasure for the second kernel (Eisenberg's thesis, section 5.11).

The runtime calculus and the single-step proofs are in
"DHCore.Dep.EraseThm.Step". This module exports those results and proves
multi-step simulation using progress and preservation.

  * 'irrelSubst': well-typed expressions do not depend at run time on
    erased type variables ('EType') or coercion variables ('ECoer');
  * 'eraseStep' (Theorem C.83, simulation): every typed step either
    simulates as one 'RStep' or erases to zero steps (all cast and push
    rules erase silently);
  * 'eraseSteps': multi-step simulation over 'StepsTo';
  * 'rStepNotValue' (Lemma C.84, expression redexes);
  * 'typesDoNotBlock' (Theorem C.86, types do not prevent evaluation);
  * 'reflectStep' and 'reflectSteps' (converse erasure simulation, System DC
    Lemma 5.13): every erased step or multi-step trace from @eraseTerm e@ is
    matched by a finite typed reduction sequence @StepsTo sig e e'@ whose
    target erases to the same runtime term.

See Note [Type erasure with value type lambdas] in "DHCore.Dep.EraseThm.Step".
-}
module DHCore.Dep.EraseThm (
    RTerm (..),
    eraseTerm (..),
    eraseTerms (..),
    shiftRTerm (..),
    shiftRTerms (..),
    substRVar (..),
    substRTerm (..),
    substRTerms (..),
    rApplyOrd (..),
    RValue (..),
    RStep (..),
    Star (..),
    RStepsTo,
    AtIrrel (..),
    OptStep (..),
    SimStep,
    SimStepW (..),
    ReflectStep (..),
    ReflectSteps (..),
    doubleNat (..),
    headCastWeight (..),
    eraseShift (..),
    eraseShiftEs (..),
    eraseSubst (..),
    eraseSubstEs (..),
    irrelSubst (..),
    eraseValue (..),
    rValueNoStep (..),
    rStepUnique (..),
    eraseStepW (..),
    eraseStep (..),
    eraseSteps (..),
    rStepNotValue (..),
    typesDoNotBlock (..),
    reflectStepBound (..),
    reflectStep (..),
    reflectSteps (..),
    rStepOf (..),
    evalRTerm (..),
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.EraseThm.Step (
    Absurd,
    AtIrrel (..),
    RStep (..),
    RStepsTo,
    RTerm (..),
    RValue (..),
    SimStep,
    SimStepW (..),
    doubleNat (..),
    eraseShift (..),
    eraseShiftEs (..),
    eraseStep (..),
    eraseStepW (..),
    eraseSubst (..),
    eraseSubstEs (..),
    eraseTerm (..),
    eraseTerms (..),
    eraseValue (..),
    evalRTerm (..),
    headCastWeight (..),
    irrelSubst (..),
    rApplyOrd (..),
    rStepOf (..),
    rStepUnique (..),
    rValueNoStep (..),
    shiftRTerm (..),
    shiftRTerms (..),
    substRTerm (..),
    substRTerms (..),
    substRVar (..),
 )
import DHCore.Dep.Eval (Progress (..), progress)
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Step (Step, StepsTo, Value, stepTarget)
import DHCore.Dep.Syntax (Expr)
import DHCore.Dep.Typing (HasType, Sig, WfSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE, leRefl, ltLeTrans, ltSuccToLe, notLtZero)
import Data.Relation.Rewriting.Dependent (OptStep (..), Star (..), starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))

-- | Multi-step simulation: a typed reduction sequence erases to a runtime reduction sequence.
eraseSteps ::
    forall a e'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    StepsTo sig [] e e' ->
    RStepsTo (eraseTerm e) (eraseTerm e')
eraseSteps _ _ _ _ StarRefl = StarRefl
eraseSteps sig ws e de (StarStep st rest) = case stepTarget sig [] e st of
    Is e1 -> case preserve sig ws e de st of
        de1 -> case eraseStep sig e de st of
            OptZero -> eraseSteps sig ws e1 de1 rest
            OptOne rs -> StarStep rs (eraseSteps sig ws e1 de1 rest)

-- | Lemma C.84 (Expression redexes): if the erased term steps, the typed expression is not a value.
rStepNotValue ::
    RStep (eraseTerm e) r' ->
    Value sig g e ->
    Absurd
rStepNotValue rs v = rValueNoStep (eraseValue v) rs

-- | Outcome of Theorem C.86: a typed step either performs the runtime step or clears a cast/push.
type ReflectStep :: Sig -> Expr -> RTerm -> Type
data ReflectStep sig e r' where
    ReflectZero :: foreach (e' :: Expr) -> Step sig [] e e' -> eraseTerm e' :~: eraseTerm e -> ReflectStep sig e r'
    ReflectOne :: foreach (e' :: Expr) -> Step sig [] e e' -> eraseTerm e' :~: r' -> ReflectStep sig e r'

{- | Theorem C.86 (Types do not prevent evaluation): if a closed well-typed
expression erases to a term that steps to @r'@, then the typed expression
takes a step @e -> e'@ whose erasure is either @r'@ or still @eraseTerm e@.
-}
typesDoNotBlock ::
    forall a r'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    RStep (eraseTerm e) r' ->
    ReflectStep sig e r'
typesDoNotBlock sig ws e d rs = case progress sig ws e d of
    Done v -> case rStepNotValue rs v of {}
    Next e' st -> case eraseStep sig e d st of
        OptZero -> ReflectZero e' st Refl
        OptOne rs' -> case rStepUnique rs' rs of
            Refl -> ReflectOne e' st Refl

-- | Outcome of converse erasure simulation: a finite typed reduction matching an erased target.
type ReflectSteps :: Sig -> Expr -> RTerm -> Type
data ReflectSteps sig e r' where
    ReflectSteps :: foreach (e' :: Expr) -> StepsTo sig [] e e' -> eraseTerm e' :~: r' -> ReflectSteps sig e r'

-- | Multi-step preservation along a 'StepsTo' trace.
preserveSteps ::
    forall a e'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    StepsTo sig [] e e' ->
    HasType sig [] e' a
preserveSteps _ _ _ d StarRefl = d
preserveSteps sig ws e d (StarStep st rest) = case stepTarget sig [] e st of
    Is e1 -> preserveSteps sig ws e1 (preserve sig ws e d st) rest

{- | Weight-bounded converse erasure simulation. Structurally recursive on the
upper bound @n@ of 'headCastWeight e'.
See Note [Head cast weight for converse erasure simulation] in "DHCore.Dep.EraseThm.Step".
-}
reflectStepBound ::
    forall a r'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (n :: Nat) (e :: Expr) ->
    LE (headCastWeight e) n ->
    HasType sig [] e a ->
    RStep (eraseTerm e) r' ->
    ReflectSteps sig e r'
reflectStepBound sig ws n e bound d rs = case progress sig ws e d of
    Done v -> case rStepNotValue rs v of {}
    Next e' st -> case eraseStepW sig e d st of
        SimOneW rs' -> case rStepUnique rs' rs of
            Refl -> ReflectSteps e' (starSingle st) Refl
        SimZeroW eq lt -> case n of
            Zero -> case notLtZero (ltLeTrans lt bound) of {}
            Succ n' ->
                let d' = preserve sig ws e d st
                    bound' = ltSuccToLe (ltLeTrans lt bound)
                 in case eq of
                        Refl -> case reflectStepBound sig ws n' e' bound' d' rs of
                            ReflectSteps e2 ss2 eq2 -> ReflectSteps e2 (StarStep st ss2) eq2

{- | Single-step converse erasure simulation (System DC, Lemma 5.13): if the
erasure of a closed well-typed expression takes a runtime step to @r'@, then
the typed expression reduces in finitely many steps to an expression whose
erasure is @r'@.
-}
reflectStep ::
    forall a r'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    RStep (eraseTerm e) r' ->
    ReflectSteps sig e r'
reflectStep sig ws e d rs =
    reflectStepBound sig ws (headCastWeight e) e (leRefl (headCastWeight e)) d rs

{- | Multi-step converse erasure simulation: every finite erased reduction
sequence from @eraseTerm e@ is matched by a finite typed reduction sequence
from @e@ ending at the same erased term.
-}
reflectSteps ::
    forall a r'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    RStepsTo (eraseTerm e) r' ->
    ReflectSteps sig e r'
reflectSteps _ _ e _ StarRefl = ReflectSteps e StarRefl Refl
reflectSteps sig ws e d (StarStep rs rest) =
    case reflectStep sig ws e d rs of
        ReflectSteps e1 ss1 Refl ->
            let d1 = preserveSteps sig ws e d ss1
             in case reflectSteps sig ws e1 d1 rest of
                    ReflectSteps e2 ss2 eq2 -> ReflectSteps e2 (starTrans ss1 ss2) eq2
