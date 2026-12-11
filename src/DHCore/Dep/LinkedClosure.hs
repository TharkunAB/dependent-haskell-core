{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Close linked value and equation slots with ordinary Core redexes.
module DHCore.Dep.LinkedClosure (
    opaqueClosure (..),
    transparentClosure (..),
    closeValue (..),
    aliasApplicationSteps,
    forwardApplicationSteps,
    continueAfterSteps,
) where

import DHCore.Arith (LE (LEZero))
import DHCore.Dep.Lemmas (shiftSubstE, substShiftE)
import DHCore.Dep.Logical.DeclaredPremises (Actual (ActualL), ReturnsNullary (ReturnsNullary))
import DHCore.Dep.Logical.Open.Steps (stepsTrans)
import DHCore.Dep.Sig (Is (Is))
import DHCore.Dep.Step (Star (..), Step (SBetaR, SCoAppL, SCoBeta, SLet), StepsTo)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (HasType)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

{- Note [Closing a linked binding]
   An opaque row adds one value slot. A transparent row adds the value
   slot first and then an equation slot. The retained lambda binds the
   value. The coercion lambda binds its equation.

   The transparent closure reduces by value substitution through the
   coercion binder and then equation substitution. A body weakened by
   one slot has no occurrence of that equation. The shift and
   substitution lemmas then give the same result as the opaque closure.
-}

-- | Bind a regular value with the evaluator's opaque closure.
opaqueClosure :: Ty -> Expr -> Expr -> Expr
opaqueClosure ty rhs body = ELet TMultMany ty rhs body

-- | Bind a retained value and its equation with the evaluator's transparent closure.
transparentClosure :: Ty -> Expr -> Expr -> Expr
transparentClosure ty rhs body =
    ECoApp
        (EApp (ELamR ModeP Specified TMultMany ty (ECoLam (TVar Zero) (shiftTy Zero (reflect rhs)) body)) rhs)
        (CoRefl (reflect rhs))

-- | The opaque wrapper substitutes the definition in one step.
opaqueClosureSteps ::
    foreach (ty :: Ty) (rhs :: Expr) (body :: Expr) ->
    StepsTo sig g (opaqueClosure ty rhs body) (substE Zero (termRepl rhs) body)
opaqueClosureSteps _ _ _ = StarStep SLet StarRefl

-- | The transparent wrapper substitutes the value before the equation.
transparentClosureSteps ::
    foreach (ty :: Ty) (rhs :: Expr) (body :: Expr) ->
    StepsTo
        sig
        g
        (transparentClosure ty rhs body)
        (substE Zero (coerRepl (CoRefl (reflect rhs))) (substE (Succ Zero) (shiftRepl Zero (termRepl rhs)) body))
transparentClosureSteps _ _ _ = StarStep (SCoAppL SBetaR) (StarStep SCoBeta StarRefl)

-- | In an equation-free body the transparent wrapper substitutes the value.
transparentValueSteps ::
    foreach (ty :: Ty) (rhs :: Expr) (body :: Expr) ->
    StepsTo sig g (transparentClosure ty rhs (shiftE Zero body)) (substE Zero (termRepl rhs) body)
transparentValueSteps ty rhs body =
    case shiftSubstE Zero Zero LEZero (termRepl rhs) body of
        Refl -> case substShiftE Zero (coerRepl (CoRefl (reflect rhs))) (substE Zero (termRepl rhs) body) of
            Refl -> transparentClosureSteps ty rhs (shiftE Zero body)

-- | Close a value used without its optional equation slot.
closeValue :: Bool -> Ty -> Expr -> Expr -> Expr
closeValue False ty rhs body = opaqueClosure ty rhs body
closeValue True ty rhs body = transparentClosure ty rhs (shiftE Zero body)

-- | Both value wrappers perform the same substitution.
closeValueSteps ::
    foreach (withEquation :: Bool) (ty :: Ty) (rhs :: Expr) (body :: Expr) ->
    StepsTo sig g (closeValue withEquation ty rhs body) (substE Zero (termRepl rhs) body)
closeValueSteps False ty rhs body = opaqueClosureSteps ty rhs body
closeValueSteps True ty rhs body = transparentValueSteps ty rhs body

-- | Closing an alias applies the substituted provider to the original operand.
aliasApplicationSteps ::
    foreach (withEquation :: Bool) (ty :: Ty) (rhs :: Expr) (arg :: Expr) ->
    StepsTo sig g (closeValue withEquation ty rhs (EApp (EVar Zero) (shiftE Zero arg))) (EApp rhs arg)
aliasApplicationSteps withEquation ty rhs arg = case substShiftE Zero (termRepl rhs) arg of
    Refl -> closeValueSteps withEquation ty rhs (EApp (EVar Zero) (shiftE Zero arg))

-- | Closing a forwarder applies the substituted lambda to the original operand.
forwardApplicationSteps ::
    foreach (withEquation :: Bool) (ty :: Ty) (tm :: TermMode) (a :: Nat) (rhs :: Expr) (arg :: Expr) ->
    StepsTo
        sig
        g
        (closeValue withEquation ty rhs (EApp (ELam tm TMultMany (TCon a) (EApp (EVar (Succ Zero)) (EVar Zero))) (shiftE Zero arg)))
        (EApp (ELam tm TMultMany (TCon a) (EApp (shiftE Zero rhs) (EVar Zero))) arg)
forwardApplicationSteps withEquation ty tm a rhs arg = case substShiftE Zero (termRepl rhs) arg of
    Refl -> closeValueSteps withEquation ty rhs (EApp (ELam tm TMultMany (TCon a) (EApp (EVar (Succ Zero)) (EVar Zero))) (shiftE Zero arg))

-- | Transfer a certified result along a checked reduction prefix.
continueAfterSteps ::
    foreach (start :: Expr) ->
    HasType sig [] start (TCon b) ->
    StepsTo sig [] start result ->
    Actual sig ModeL b result ->
    Actual sig ModeL b start
continueAfterSteps start ty prefix (ActualL _ _ (ReturnsNullary alg con steps)) =
    ActualL (Is start) ty (ReturnsNullary alg con (stepsTrans prefix steps))
