{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Metatheory and runtime erasure bridge for elaborated surface programs.

This module composes sound-by-construction surface elaboration
("DHCore.Dep.Surface.Elaborate") with the verified kernel operational semantics
("DHCore.Dep.Preserve", "DHCore.Dep.Run", "DHCore.Dep.EraseThm"). Every
elaborated surface program inherits type preservation, progress, forward type
erasure ('surfaceEraseSteps'), and converse type erasure
('surfaceReflectSteps'), and exposes its verified closed @(sig, WfSig sig, e, a,
HasType sig [] e a)@ witness ready for MicroHs combinator and Barker Iota
compilation.

See Note [Slice 9b-1 Step 4 step-alias isolation].
-}
module DHCore.Dep.Surface.Bridge (
    -- * Isolated closed step aliases
    ClosedStep,
    ClosedSteps,

    -- * Verified surface evaluation with erasure certificate
    SurfaceEval (..),
    surfacePreserve (..),
    surfaceEraseSteps (..),
    surfaceReflectSteps (..),
    surfaceEvalWithErasure (..),
    surfaceEvalErased (..),
    surfaceErasedTerm (..),
) where

import DHCore.Dep.EraseThm (
    RStepsTo,
    RTerm,
    RValue,
    ReflectSteps,
    eraseSteps,
    eraseTerm (..),
    eraseValue,
    evalRTerm,
    reflectSteps,
 )
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Step (Step, StepsTo)
import DHCore.Dep.Surface.Elaborate (ElaboratedProgram (..))
import DHCore.Dep.Syntax (Expr, Ty)
import DHCore.Dep.Typing (HasType, WfSig)
import Data.Nat.Dependent (Nat)

{- Note [Slice 9b-1 Step 4 step-alias isolation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Slice 9b-1 Step 4 generalizes 'Step' and 'StepsTo' from closed judgments
@Step sig e e'@ to contextual judgments @Step sig g e e'@. Every type signature
in this module refers to closed reduction exclusively through the two local
aliases 'ClosedStep' and 'ClosedSteps' so rebasing across Step 4 requires a
single-line alias update.
-}

-- | Closed single-step reduction alias isolating surface signatures from Slice 9b-1 Step 4.
type ClosedStep sig e e' = Step sig e e'

-- | Closed multi-step reduction alias isolating surface signatures from Slice 9b-1 Step 4.
type ClosedSteps sig e e' = StepsTo sig e e'

-- | Fuel-bounded typed evaluation paired with its verified runtime erasure simulation.
data SurfaceEval where
    SurfaceEvaluated ::
        foreach (sig :: Sig) (e :: Expr) (v :: Expr) (a :: Ty) ->
        WfSig sig ->
        HasType sig [] e a ->
        HasType sig [] v a ->
        ClosedSteps sig e v ->
        RStepsTo (eraseTerm e) (eraseTerm v) ->
        RValue (eraseTerm v) ->
        SurfaceEval
    SurfaceOutOfFuel ::
        foreach (sig :: Sig) (e :: Expr) (e' :: Expr) (a :: Ty) ->
        WfSig sig ->
        HasType sig [] e a ->
        HasType sig [] e' a ->
        ClosedSteps sig e e' ->
        RStepsTo (eraseTerm e) (eraseTerm e') ->
        SurfaceEval

-- | Single-step preservation on any closed elaborated surface program.
surfacePreserve ::
    forall a e'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    ClosedStep sig e e' ->
    HasType sig [] e' a
surfacePreserve sig ws e d st = preserve sig ws e d st

-- | Forward multi-step erasure simulation for an elaborated surface program.
surfaceEraseSteps ::
    forall a e'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    ClosedSteps sig e e' ->
    RStepsTo (eraseTerm e) (eraseTerm e')
surfaceEraseSteps sig ws e d steps = eraseSteps sig ws e d steps

-- | Converse multi-step erasure simulation for an elaborated surface program.
surfaceReflectSteps ::
    forall a r'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    RStepsTo (eraseTerm e) r' ->
    ReflectSteps sig e r'
surfaceReflectSteps sig ws e d rsteps = reflectSteps sig ws e d rsteps

-- | Evaluate an elaborated surface program and pair the trace with its erased simulation.
surfaceEvalWithErasure :: Nat -> ElaboratedProgram -> SurfaceEval
surfaceEvalWithErasure fuel (ElaboratedProgram sig e a ws d) =
    case eval sig ws fuel e d of
        Evaluated v steps val dv ->
            SurfaceEvaluated sig e v a ws d dv steps (eraseSteps sig ws e d steps) (eraseValue val)
        OutOfFuel e' steps de' ->
            SurfaceOutOfFuel sig e e' a ws d de' steps (eraseSteps sig ws e d steps)

-- | Extract the type-erased runtime term of an elaborated surface program.
surfaceErasedTerm :: ElaboratedProgram -> RTerm
surfaceErasedTerm (ElaboratedProgram _ e _ _ _) = eraseTerm e

-- | Evaluate the type-erased runtime term of an elaborated surface program.
surfaceEvalErased :: Nat -> ElaboratedProgram -> Maybe RTerm
surfaceEvalErased fuel prog = evalRTerm fuel (surfaceErasedTerm prog)
