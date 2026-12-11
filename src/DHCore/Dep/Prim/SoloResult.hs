{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Lift a retained case result that has a native singleton representation.
module DHCore.Dep.Prim.SoloResult (
    soloResultThunkTy (..),
    delaySoloResult (..),
    forceSoloResult (..),
    kindSoloResultThunk,
    typeDelaySoloResult,
    typeForceSoloResult,
    substDelaySoloResult,
    forceDelaySoloResult,
    eraseForceDelaySoloResult,
    selectSoloNullary,
    selectSoloUnary,
    selectSoloCase,
) where

import DHCore.Arith (LE (LEZero))
import DHCore.Dep.Context (Insert (InsZ))
import DHCore.Dep.EraseThm.RuntimeLemmas (substShiftRTerm)
import DHCore.Dep.EraseThm.Step (RStep (..), RStepsTo, RTerm (..), eraseShift, eraseTerm (..), rApplyOrd (..))
import DHCore.Dep.Fresh (freshShiftedTy)
import DHCore.Dep.Lemmas (shiftSubstE, substShiftE, substShiftTy)
import DHCore.Dep.Sig (Lookup)
import DHCore.Dep.Step (Star (..), Step (..), StepsTo)
import DHCore.Dep.StrictFields (FieldsReady (ReadyEnd, ReadyLazy), LazySlot (LazyTm))
import DHCore.Dep.Syntax hiding (RCoApp)
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (tyWk)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (starSingle)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Retained cases that return a native singleton]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Retained case alternatives end in a coercion abstraction. This
abstraction requires a lifted result. To import a native singleton
result, keep the field and coercion binders of each alternative.
Put a lifted function around the body of the coercion abstraction.
The case selects this function. Apply it immediately to a fixed tag.

Shift the body under the new binder. Substitution for a field or
coercion then commutes with the added function. Its argument is fresh
and unrestricted. The extra application reaches the same selected body
before demanding the singleton or its field. The case retains the
original index, scrutinee and coercions.
-}

-- | The lifted case result for a singleton with the given component type.
soloResultThunkTy :: Ty -> Ty
soloResultThunkTy field = TArr ModeP unmatchableTy TMultMany TMatchability (TSolo field)

-- | Delay the selected producer under a fresh binder.
delaySoloResult :: Expr -> Expr
delaySoloResult body = ELam ModeP TMultMany TMatchability (shiftE Zero body)

-- | Demand the case and enter the selected producer.
forceSoloResult :: Expr -> Expr
forceSoloResult e = EApp e (EMatch Matchable)

-- | The new case result is lifted whenever its component type is lifted.
kindSoloResultThunk :: HasKind sig g field KType -> HasKind sig g (soloResultThunkTy field) KType
kindSoloResultThunk = KArrSolo (KTm TyMatch Refl) KMultMany KMatchability

-- | Moving a typed producer under the new binder keeps its original type.
typeDelaySoloResult ::
    foreach (sig :: Sig) (g :: List Entry) (field :: Ty) (body :: Expr) ->
    HasType sig g body (TSolo field) ->
    HasType sig g (delaySoloResult body) (soloResultThunkTy field)
typeDelaySoloResult sig g field body ht =
    case substShiftTy Zero (coerRepl (CoRefl unitBody)) (TSolo field) of
        Refl -> TyLam KMultMany KMatchability (tyWk sig Zero g body InsZ ht) (freshShiftedTy Zero (TSolo field))

-- | Immediate application gives the original native result type.
typeForceSoloResult ::
    HasType sig g e (soloResultThunkTy field) ->
    HasType sig g (forceSoloResult e) (TSolo field)
typeForceSoloResult ht = TyApp ht TyMatch

-- | Substituting a source branch binder commutes with delaying its body.
substDelaySoloResult ::
    foreach (c :: Nat) (s :: Repl) (body :: Expr) ->
    substE c s (delaySoloResult body) :~: delaySoloResult (substE c s body)
substDelaySoloResult c s body = case shiftSubstE Zero c LEZero s body of
    Refl -> Refl

-- | Applying the delay recovers the original body in any context.
forceDelaySoloResult ::
    foreach (body :: Expr) ->
    Step sig g (forceSoloResult (delaySoloResult body)) body
forceDelaySoloResult body = case substShiftE Zero (termRepl (EMatch Matchable)) body of
    Refl -> SBeta

-- | Erasing the adapter preserves the beta step and every open capture.
eraseForceDelaySoloResult ::
    foreach (body :: Expr) ->
    RStep (eraseTerm (forceSoloResult (delaySoloResult body))) (eraseTerm body)
eraseForceDelaySoloResult body = case eraseShift Zero body of
    Refl -> case substShiftRTerm Zero (eraseTerm (EMatch Matchable)) (eraseTerm body) of
        Refl -> RSBeta

-- | A selected nullary branch consumes the original equality evidence.
selectSoloNullary ::
    foreach (body :: Expr) (co :: Co) ->
    Lookup alts tag (ECoLam lhs rhs (delaySoloResult body)) ->
    StepsTo
        sig
        g
        (forceSoloResult (ECaseR q i (ECon d tag ts [] [] [] []) co (soloResultThunkTy field) alts))
        (substE Zero (coerRepl co) body)
selectSoloNullary body co chosen =
    StarStep (SAppL (SCaseR ReadyEnd chosen)) (forceSoloBranch body co)

-- | A selected unary branch substitutes its retained field before its equality.
selectSoloUnary ::
    foreach (body :: Expr) (arg :: Expr) (co :: Co) ->
    Lookup alts tag (ELamR ModeP Required mp domain (ECoLam lhs rhs (delaySoloResult body))) ->
    StepsTo
        sig
        g
        (forceSoloResult (ECaseR q i (ECon d tag ts [TagTm] [] [] [arg]) co (soloResultThunkTy field) alts))
        (substE Zero (coerRepl co) (substE (Succ Zero) (shiftRepl Zero (termRepl arg)) body))
selectSoloUnary body arg co chosen =
    case substDelaySoloResult (Succ Zero) (shiftRepl Zero (termRepl arg)) body of
        Refl ->
            StarStep
                (SAppL (SCaseR (ReadyLazy LazyTm ReadyEnd) chosen))
                (StarStep (SAppL (SCoAppL SBetaR)) (forceSoloBranch (substE (Succ Zero) (shiftRepl Zero (termRepl arg)) body) co))

-- | The branch's coercion application precedes the adapter application.
forceSoloBranch ::
    foreach (body :: Expr) (co :: Co) ->
    StepsTo
        sig
        g
        (forceSoloResult (ECoApp (ECoLam lhs rhs (delaySoloResult body)) co))
        (substE Zero (coerRepl co) body)
forceSoloBranch body co = case substDelaySoloResult Zero (coerRepl co) body of
    Refl -> StarStep (SAppL SCoBeta) (starSingle (forceDelaySoloResult (substE Zero (coerRepl co) body)))

-- | Evaluate the scrutinee before entering the selected erased producer.
selectSoloCase ::
    foreach (body :: Expr) ->
    RStepsTo scrut (RCon d tag ord es) ->
    FieldsReady RLit ord es ->
    Lookup alts tag alt ->
    RStepsTo (RCoApp (rApplyOrd ord alt es)) (eraseTerm (delaySoloResult body)) ->
    RStepsTo (RApp (RCaseR scrut alts) (eraseTerm (EMatch Matchable))) (eraseTerm body)
selectSoloCase body StarRefl ready chosen branch =
    StarStep (RSAppL (RSCaseR ready chosen)) (finishSoloCase body branch)
selectSoloCase body (StarStep s rest) ready chosen branch =
    StarStep (RSAppL (RSCaseRScrut s)) (selectSoloCase body rest ready chosen branch)

-- | Apply the selected function after all its source binders have been supplied.
finishSoloCase ::
    foreach (body :: Expr) ->
    RStepsTo e (eraseTerm (delaySoloResult body)) ->
    RStepsTo (RApp e (eraseTerm (EMatch Matchable))) (eraseTerm body)
finishSoloCase body StarRefl = starSingle (eraseForceDelaySoloResult body)
finishSoloCase body (StarStep s rest) = StarStep (RSAppL s) (finishSoloCase body rest)
