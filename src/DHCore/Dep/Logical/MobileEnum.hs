{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Specialization and demand for case branches with nullary constructor aliases.
module DHCore.Dep.Logical.MobileEnum (
    enumLogicalConstructor,
    specializeEnumAlias,
    specializeEnumCase,
    enumCaseDemand,
    enumSingletonBottom,
    enumSingletonBottomNoValue,
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.EraseThm.Step (Absurd, RStep (..), RStepsTo, RTerm (..), RValue, eraseLookup, eraseSubst (..), eraseTerm (..), eraseTerms (..), rStepUnique, rValueNoStep)
import DHCore.Dep.Logical.Typing (Level (L0), LogicalHasType (LTyCon), LogicalKArgs (LKArgsNil), LogicalSlotsOk (LSlotsNil), logicalToHasType)
import DHCore.Dep.Preserve (preserveOpen)
import DHCore.Dep.Sig (Con (MkCon), Decl (MkDecl), Lookup, Sig)
import DHCore.Dep.Step (Star (..), Step (..), StepsTo, stepUnique)
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Subst (Hit (..), SubstAt (..), kindSubst, tySubst)
import DHCore.Dep.Syntax (Expr (..), RArg (..), Ty (..), replCo (..), substE (..), substKind (..), substTy (..), termRepl (..))
import DHCore.Dep.Typing (Entry (..), HasKind, HasType, WfSig)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (..))
import GHC.List (List)
import GHC.Tuple (Tuple2, Tuple3)

{- Note [Enumeration aliases]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC b0335c21c5 gives an outer enumeration as-pattern a logical view of
its alias. See Note [Desugaring evaluated enumeration aliases] in
GHC.HsToCore.Match. Desugaring places one constructor let in the corresponding
arm of the ordinary case on the original input. The let uses the alias
at both type and term positions. Specialization uses one substitution for
all occurrences. Its expression component inserts the selected constructor.
Its type component inserts the reflection of that constructor. Erasure
removes the type payload and still evaluates the outer scrutinee.

These lemmas start from kernel typing derivations. The source type checker
establishes eligibility for the rewrite. The constructor has no type
parameters, existential binders, coercions, or fields.
-}

-- | The selected inductive nullary constructor is a logical argument.
enumLogicalConstructor ::
    Lookup sig d (MkDecl [] cs) ->
    Lookup cs tag (MkCon []) ->
    LogicalHasType sig g L0 (ECon d tag [] [] [] [] []) (TCon d)
enumLogicalConstructor decl con = LTyCon decl con LKArgsNil LSlotsNil

-- | Substitute the selected constructor in the body, its type, and an index.
specializeEnumAlias ::
    forall r k.
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) (tag :: Nat) (body :: Expr) (index :: Ty) ->
    LogicalHasType sig g L0 (ECon d tag [] [] [] [] []) (TCon d) ->
    HasType sig (ETerm (TCon d) : g) body r ->
    HasKind sig (ETerm (TCon d) : g) index k ->
    Tuple2
        (HasType sig g (substE Zero (termRepl (ECon d tag [] [] [] [] [])) body) (substTy Zero (termRepl (ECon d tag [] [] [] [] [])) r))
        (HasKind sig g (substTy Zero (termRepl (ECon d tag [] [] [] [] [])) index) (substKind Zero (termRepl (ECon d tag [] [] [] [] [])) k))
specializeEnumAlias sig g d tag body index selected typed kinded =
    let a = TCon d
        con = ECon d tag [] [] [] [] []
        evidence = RANom (replCo (termRepl con))
        sub = SZ (Is (ETerm a)) (HitTerm (Is con) (logicalToHasType sig selected))
     in ( tySubst sig Zero (ETerm a : g) g evidence con body sub typed
        , kindSubst sig Zero (ETerm a : g) g evidence con index sub kinded
        )

-- | Select the arm and substitute its alias. Both calculi take a case step and a let step.
specializeEnumCase ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (q :: Ty) (d :: Nat) (tag :: Nat) (r :: Ty) (arms :: List Expr) (mp :: Ty) (body :: Expr) ->
    Lookup arms tag (ELet mp (TCon d) (ECon d tag [] [] [] [] []) body) ->
    HasType sig g (ECase q (ECon d tag [] [] [] [] []) r arms) r ->
    Tuple3
        (HasType sig g (substE Zero (termRepl (ECon d tag [] [] [] [] [])) body) r)
        (StepsTo sig g (ECase q (ECon d tag [] [] [] [] []) r arms) (substE Zero (termRepl (ECon d tag [] [] [] [] [])) body))
        (RStepsTo (eraseTerm (ECase q (ECon d tag [] [] [] [] []) r arms)) (eraseTerm (substE Zero (termRepl (ECon d tag [] [] [] [] [])) body)))
specializeEnumCase sig g wf q d tag r arms mp body pick typed =
    let con = ECon d tag [] [] [] [] []
        arm = ELet mp (TCon d) con body
        afterCase = preserveOpen sig g wf (ECase q con r arms) typed (SCase ReadyEnd pick)
        afterLet = preserveOpen sig g wf arm afterCase SLet
     in case eraseSubst Zero (termRepl con) body of
            Refl ->
                ( afterLet
                , StarStep (SCase ReadyEnd pick) (StarStep SLet StarRefl)
                , StarStep (RSCase ReadyEnd (eraseLookup arms pick)) (StarStep RSLet StarRefl)
                )

-- | While the input steps, the two cases can only step their inputs.
enumCaseDemand ::
    forall sig g q r arms input next result runtimeNext runtimeResult.
    Step sig g input next ->
    Step sig g (ECase q input r arms) result ->
    RStep (eraseTerm input) runtimeNext ->
    RStep (RCase (eraseTerm input) (eraseTerms arms)) runtimeResult ->
    Tuple2 (result :~: ECase q next r arms) (runtimeResult :~: RCase runtimeNext (eraseTerms arms))
enumCaseDemand step actual erased erasedActual =
    (stepUnique actual (SCaseScrut step), rStepUnique erasedActual (RSCaseScrut erased))

-- | A recursive input takes a self-step under the case, even with one arm.
enumSingletonBottom ::
    forall sig g q d r arm.
    Tuple2
        (Step sig g (ECase q (EFix (TCon d) (EVar Zero)) r [arm]) (ECase q (EFix (TCon d) (EVar Zero)) r [arm]))
        (RStep (RCase (RFix (RVar Zero)) [eraseTerm arm]) (RCase (RFix (RVar Zero)) [eraseTerm arm]))
enumSingletonBottom = (SCaseScrut SFix, RSCaseScrut RSFix)

-- | No finite erased evaluation of the one-arm case with a recursive input reaches a value.
enumSingletonBottomNoValue :: RStepsTo (RCase (RFix (RVar Zero)) [arm]) v -> RValue v -> Absurd
enumSingletonBottomNoValue StarRefl value = rValueNoStep value (RSCaseScrut RSFix)
enumSingletonBottomNoValue (StarStep step rest) value = case rStepUnique step (RSCaseScrut RSFix) of
    Refl -> enumSingletonBottomNoValue rest value
