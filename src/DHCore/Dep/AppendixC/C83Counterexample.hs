{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Machine-checked disproof of the untyped statement of Theorem C.83
(Eisenberg's thesis, Appendix C, page 262).

See Note [Untyped Theorem C.83 is false].
-}
module DHCore.Dep.AppendixC.C83Counterexample (
    c83BadExpr (..),
    c83BadExpr' (..),
    c83UntypedStep (..),
    c83IllTyped (..),
    c83EraseNotEq (..),
    c83EraseNotStep (..),
    c83EraseNotStepsTo (..),
    c83UntypedC83False (..),
) where

import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (
    Absurd,
    RStep (..),
    RStepsTo,
    RValue (..),
    eraseTerm (..),
    rStepUnique,
    rValueNoStep,
 )
import DHCore.Dep.Step (Step (..))
import DHCore.Dep.Syntax (Expr (..), Kind (..), MatchFlag (..), Ty (..))
import DHCore.Dep.Typing (HasType (..), LookupEntry (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (OptStep (..), Star (..))
import Data.Type.Equality ((:~:) (Refl))

{- Note [Untyped Theorem C.83 is false]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In Eisenberg's thesis (Appendix C, pages 100, 131, 261, and 262):

  * Rule S_BetaIrrel (section 5.7.2, page 100) reduces
    @(\a:_Irrel k. v1) {s2} -> v1[s2/a]@ with no typing premise.
  * Theorem C.83 (Type erasure, page 262) states: if @S; G |-s t -> t'@,
    then @[[t]] -> [[t']]@ or @[[t]] = [[t']]@, with no typing premise on @t@.
  * The proof of case S_BetaIrrel invokes Lemma C.81 (Irrelevant expression
    substitution, page 261), which requires @S; G |-ty t : k@ so that rule
    Ty_Var excludes the irrelevant variable @a@ from runtime positions.
  * Without the typing premise, the ill-typed Pico term
    @(\a:_Irrel Type. \b:_Rel Type. a) {Type}@ steps by S_BetaIrrel to
    @\b:_Rel Type. Type@. Under Figure 5.19 (page 131), the source erases
    to the value @\b. a@ (which cannot step by Lemma C.85), while the target
    erases to @\b. Type@, which is distinct.

This module mechanizes the exact kernel counterpart using untyped 'STBeta'
and 'eraseTerm':

  * 'c83BadExpr' applies an irrelevant type lambda @/\(a :: Type). \(b :: Matchability). a@
    to @TTm (EMatch Matchable)@. The body illegally uses the irrelevant type
    binder at runtime index @Succ Zero@.
  * 'c83UntypedStep' shows @Step sig c83BadExpr c83BadExpr'@ unconditionally
    via 'STBeta', where 'c83BadExpr'' is @\(b :: Matchability). Matchable@.
  * 'c83IllTyped' shows that 'c83BadExpr' has no typing derivation in the
    empty context for any signature or type.
  * 'eraseTerm c83BadExpr' is @RUnbox (RBox (RLam (RVar (Succ Zero))))@,
    which steps uniquely by 'RSUnbox' to the runtime value @RLam RAbsurd@.
  * 'eraseTerm c83BadExpr'' is @RLam (RCon Zero Zero [] [])@, which is
    neither equal to 'eraseTerm c83BadExpr' ('c83EraseNotEq'), nor its
    one-step reduct ('c83EraseNotStep'), nor reachable in any number of
    erased steps ('c83EraseNotStepsTo').
  * 'c83UntypedC83False' directly refutes the untyped forward-simulation
    statement, proving that the 'HasType' premise on
    "DHCore.Dep.EraseThm.Step".'DHCore.Dep.EraseThm.Step.eraseStep' is
    strictly necessary.
-}

-- | Ill-typed term whose irrelevant type binder occurs at runtime index @1@.
c83BadExpr :: Expr
c83BadExpr = ETApp (ETLam KType (ELam TMatchability (EVar (Succ Zero)))) (TTm (EMatch Matchable))

-- | Reduct of 'c83BadExpr' under untyped 'STBeta'.
c83BadExpr' :: Expr
c83BadExpr' = ELam TMatchability (EMatch Matchable)

-- | Untyped 'STBeta' reduces 'c83BadExpr' to 'c83BadExpr'' in every signature.
c83UntypedStep :: Step sig c83BadExpr c83BadExpr'
c83UntypedStep = STBeta

-- | 'c83BadExpr' has no typing derivation in the empty context.
c83IllTyped :: HasType sig [] c83BadExpr a -> Absurd
c83IllTyped (TyTApp (TyTLam _ _ (TyLam _ dv _)) _) = case dv of
    TyVar (EThere l) -> case l of {}
    TyVarR (EThere l) -> case l of {}
    TyVarTR (EThere l) -> case l of {}

-- | The source and target of 'c83UntypedStep' do not have equal erasures.
c83EraseNotEq :: eraseTerm c83BadExpr :~: eraseTerm c83BadExpr' -> Absurd
c83EraseNotEq eq = case eq of {}

-- | The erased source does not step in one 'RStep' to the erased target.
c83EraseNotStep :: RStep (eraseTerm c83BadExpr) (eraseTerm c83BadExpr') -> Absurd
c83EraseNotStep rs = case rStepUnique RSUnbox rs of {}

-- | The erased source cannot reach the erased target in zero or more 'RStep' steps.
c83EraseNotStepsTo :: RStepsTo (eraseTerm c83BadExpr) (eraseTerm c83BadExpr') -> Absurd
c83EraseNotStepsTo StarRefl = c83EraseNotEq Refl
c83EraseNotStepsTo (StarStep rs1 rest) = case rStepUnique RSUnbox rs1 of
    Refl -> case rest of
        StarRefl -> case (Refl :: RLam RAbsurd :~: RLam (RCon Zero Zero [] [])) of {}
        StarStep rs2 _ -> rValueNoStep RVLam rs2

-- | The untyped forward-simulation statement of Theorem C.83 is false.
c83UntypedC83False ::
    (forall e e'. Step [] e e' -> OptStep RStep (eraseTerm e) (eraseTerm e')) ->
    Absurd
c83UntypedC83False untypedC83 = case untypedC83 c83UntypedStep of
    OptZero -> c83EraseNotEq Refl
    OptOne rs -> c83EraseNotStep rs
