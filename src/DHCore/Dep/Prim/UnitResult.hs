{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Strict elimination and the lifted singleton-case adapter for native unit.
module DHCore.Dep.Prim.UnitResult (
    consumeUnitResult (..),
    typeConsumeUnitResult,
    selectUnitResult,
    eraseUnitResult,
    unitResultThunkTy (..),
    typeDelayUnitResult,
    unitSoloCase (..),
    typeUnitSoloCase,
    selectUnitSoloCase,
) where

import DHCore.Dep.Context (Insert (InsZ))
import DHCore.Dep.EraseThm (eraseSteps)
import DHCore.Dep.EraseThm.Step (RStepsTo, eraseTerm (..))
import DHCore.Dep.Fresh (FreshTy (FreshTyFlag))
import DHCore.Dep.Lemmas (substShiftE)
import DHCore.Dep.Logical.Open.Steps (ncsToSteps, stepsCaseLitScrut)
import DHCore.Dep.Prim.SoloResult (delaySoloResult (..), forceDelaySoloResult, substDelaySoloResult)
import DHCore.Dep.Step (Star (..), Step (..), StepsTo)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (tyWk)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Fixed unboxed unit results]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The wired Unit# has native representation TupleRep []. PUnit is its
primitive type. Its only literal is LUnit. ZeroBitRep describes its
representation and the representation of size evidence. A well-kinded
size arrow can mention PUnit at that representation. A size-order
abstraction still requires IsSizeOrdPred, and a size-order application
requires SizeOrdHas. Size subtyping fixes the predicate to TSizeSub.
LUnit supplies none of that evidence. An ordinary function still needs
a lifted domain.

A strict default-only primitive case consumes the unit. It shifts
the selected arm under the unused case binder. A unit-returning
singleton case uses a lifted function as its internal result. It
forces that function immediately after the case. The surrounding
worker retains the original PUnit result type. The extra application
does not change when the producer or selected arm is demanded.
-}

-- | Demand the unit computation, then enter its original case arm.
consumeUnitResult :: Expr -> Ty -> Expr -> Expr
consumeUnitResult producer result arm =
    ECaseLit producer result [] [] (shiftE Zero arm)

-- | The default branch keeps its result type under the unit case binder.
typeConsumeUnitResult ::
    foreach (sig :: Sig) (g :: List Entry) (arm :: Expr) ->
    RuntimeType sig g r ->
    HasType sig g producer (TPrim PUnit) ->
    HasType sig g arm r ->
    HasType sig g (consumeUnitResult producer r arm) r
typeConsumeUnitResult sig g arm kr dp da =
    TyCaseLit dp kr Refl LBNil (tyWk sig Zero g arm InsZ da)

-- | Select the arm only after the producer returns the wired unit value.
selectUnitResult ::
    foreach (arm :: Expr) ->
    StepsTo sig g producer (ELit LUnit) ->
    StepsTo sig g (consumeUnitResult producer r arm) arm
selectUnitResult arm trace = case substShiftE Zero (termRepl (ELit LUnit)) arm of
    Refl -> starTrans (ncsToSteps (stepsCaseLitScrut trace)) (starSingle SLitCase)

-- | The existing simulation retains the unit demand and the branch step.
eraseUnitResult ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (producer :: Expr) (r :: Ty) (arm :: Expr) ->
    RuntimeType sig [] r ->
    HasType sig [] producer (TPrim PUnit) ->
    HasType sig [] arm r ->
    StepsTo sig [] producer (ELit LUnit) ->
    RStepsTo (eraseTerm (consumeUnitResult producer r arm)) (eraseTerm arm)
eraseUnitResult sig ws producer r arm kr dp da trace =
    eraseSteps sig ws (consumeUnitResult producer r arm) (typeConsumeUnitResult sig [] arm kr dp da) (selectUnitResult arm trace)

-- | The lifted function used as a unit-returning singleton case's internal result.
unitResultThunkTy :: Ty
unitResultThunkTy = TArr ModeP unmatchableTy TMultMany TMatchability (TPrim PUnit)

-- | The fresh argument of the added function does not change the unit type.
typeDelayUnitResult ::
    foreach (sig :: Sig) (g :: List Entry) (body :: Expr) ->
    HasType sig g body (TPrim PUnit) ->
    HasType sig g (delaySoloResult body) unitResultThunkTy
typeDelayUnitResult sig g body d =
    TyLam KMultMany KMatchability (tyWk sig Zero g body InsZ d) (FreshTyFlag Zero (TPrim PUnit) Refl)

-- | Demand the singleton, then apply its selected lifted result.
unitSoloCase :: Expr -> Expr -> Expr
unitSoloCase producer arm = EApp (ECaseSolo producer arm) (EMatch Matchable)

-- | The adapted singleton case returns the original fixed unit type.
typeUnitSoloCase ::
    SoloArmMult q ->
    HasType sig g producer (TSolo field) ->
    HasType sig g arm (TArr ModeP unmatchableTy q field unitResultThunkTy) ->
    HasType sig g (unitSoloCase producer arm) (TPrim PUnit)
typeUnitSoloCase mult dp da =
    TyApp (TyCaseSolo mult dp da (KArrPrim (KTm TyMatch Refl) KMultMany KMatchability)) TyMatch

-- | A ready singleton supplies its lazy field before the extra beta.
selectUnitSoloCase ::
    foreach (field :: Expr) (body :: Expr) ->
    StepsTo
        sig
        g
        (EApp (ECaseSolo (ESolo field) (ELam ModeP q fieldTy (delaySoloResult body))) (EMatch Matchable))
        (substE Zero (termRepl field) body)
selectUnitSoloCase field body = case substDelaySoloResult Zero (termRepl field) body of
    Refl ->
        StarStep
            (SAppL SCaseSolo)
            (StarStep (SAppL SBeta) (starSingle (forceDelaySoloResult (substE Zero (termRepl field) body))))
