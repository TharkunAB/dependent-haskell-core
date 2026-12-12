{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Typed usage preservation for call-by-need allocation and head dereference.
module DHCore.Dep.Linear.TypedNeed (
    SpentOneLet (..),
    preserveNeedBeta,
    preserveNeedHeadDeref,
    spentOneLetNotHeadDemanded,
) where

import DHCore.Dep.Context (Insert (InsZ))
import DHCore.Dep.EraseThm.CallByNeed (NeedCtx (NCHole), NeedCtxReady (NCRHole), NeedStep (NBeta, NDeref))
import DHCore.Dep.EraseThm.Runtime (RTerm (RVar))
import DHCore.Dep.EraseThm.Step (RValue, eraseShift, eraseTerm (..))
import DHCore.Dep.Fresh (LetIndexOk (LetIndexFresh), freshShiftedE, freshToTypeUnusedE)
import DHCore.Dep.Linear.LambdaBeta (lambdaTypedUsage, weakenLambda)
import DHCore.Dep.Linear.Mult (Mult (MOne), SubMult (SMRefl), SubUsage (SUMult), Usage (UZero))
import DHCore.Dep.Linear.Preserve (sameLenR, scaleUOneCtx)
import DHCore.Dep.Linear.Tier (LambdaUsage (..))
import DHCore.Dep.Linear.TypedUsage (MultOfTy (..), TypedUsageOk (..), letIndexToTermVarOk, typedUsageLen)
import DHCore.Dep.Linear.Usage (SameLen, UsageCtx, addCtx (..), addCtxZeroL, scaleCtx (..), scaleUCtxMultEq, zeroCtx (..))
import DHCore.Dep.Sig (Is (Is), Sig)
import DHCore.Dep.Syntax (Expr (..), Ty (..), lowerTy (..), shiftE (..))
import DHCore.Dep.Typing (Entry (..), HasType (..), LookupEntry (EHere))
import DHCore.Dep.Weaken (tyWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple3)

-- | The same annotation and binder depth determine the same grade.
multOfTyUnique :: MultOfTy depth mp p -> MultOfTy depth mp q -> p :~: q
multOfTyUnique MOOne MOOne = Refl
multOfTyUnique MOMany MOMany = Refl
multOfTyUnique MOVar MOVar = Refl
multOfTyUnique (MOMul p q) (MOMul p' q') = case multOfTyUnique p p' of
    Refl -> case multOfTyUnique q q' of
        Refl -> Refl

{- | Allocate an ordinary beta argument as an unevaluated let binding.
The new let needs its own index premise. The type and usage vector agree
with the application, including any uses charged to its argument.
-}
preserveNeedBeta ::
    HasType sig g (EApp (ELam mode mp dom body) arg) a ->
    TypedUsageOk sig g (EApp (ELam mode mp dom body) arg) a delta ->
    LetIndexOk mp body ->
    Tuple3
        (HasType sig g (ELet mp dom arg body) a)
        (TypedUsageOk sig g (ELet mp dom arg body) a delta)
        (NeedStep (eraseTerm (EApp (ELam mode mp dom body) arg)) (eraseTerm (ELet mp dom arg body)))
preserveNeedBeta (TyApp (TyLam kmp ka body fresh) arg) (TUOApp pm grade (TUOLam _ binderGrade usage use) argUsage) index =
    case multOfTyUnique grade binderGrade of
        Refl -> (TyLet kmp ka arg body fresh index, TUOLet pm grade argUsage usage use (letIndexToTermVarOk grade index), NBeta)
preserveNeedBeta (TyAppR f _) _ _ = case f of {}
preserveNeedBeta _ (TUOAppR _ _ f _) _ = case f of {}

{- | A spent One let in the ordinary lambda fragment. The retained RHS has
value and typing evidence. Only the body contributes usage.
-}
type SpentOneLet :: Sig -> List Entry -> Ty -> Expr -> Expr -> Ty -> UsageCtx -> Type
data SpentOneLet sig g dom value body a delta where
    SpentOneLet ::
        RValue (eraseTerm value) ->
        HasType sig g (ELet TMultOne dom value body) (lowerTy r) ->
        LambdaUsage True (ETerm dom : g) body r (UZero : delta) ->
        SpentOneLet sig g dom value body (lowerTy r) delta

-- | The live identity body charges the argument's budget once.
identityLetBudget :: SameLen g d -> addCtx (zeroCtx g) (scaleCtx MOne d) :~: d
identityLetBudget len = case sameLenR len of
    Is d -> case scaleUCtxMultEq MOne d of
        Refl -> case scaleUOneCtx d of
            Refl -> addCtxZeroL len

{- | Dereference the identity body of an open One let in the ordinary
lambda fragment. The live usage and the spent usage have the same budget.
-}
preserveNeedHeadDeref ::
    forall a delta.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (value :: Expr) ->
    HasType sig g (ELet TMultOne dom value (EVar Zero)) a ->
    LambdaUsage True g value dom delta ->
    RValue (eraseTerm value) ->
    Tuple3
        (TypedUsageOk sig g (ELet TMultOne dom value (EVar Zero)) a delta)
        (SpentOneLet sig g dom value (shiftE Zero value) a delta)
        (NeedStep (eraseTerm (ELet TMultOne dom value (EVar Zero))) (eraseTerm (ELet TMultOne dom value (shiftE Zero value))))
preserveNeedHeadDeref sig g dom value (TyLet kmp kdom typed (TyVar EHere) fresh sourceIndex) fragment ready =
    let used :: TypedUsageOk sig g value dom delta
        used = lambdaTypedUsage g value fragment
     in case identityLetBudget (typedUsageLen used) of
            Refl -> case eraseShift Zero value of
                Refl ->
                    let live = TUOLet (Is MOne) MOOne used (TUOVar (Is (ETerm dom : g)) (Is Zero) EHere) (SUMult SMRefl) (letIndexToTermVarOk MOOne sourceIndex)
                        body = tyWk sig Zero g value InsZ typed
                        index = LetIndexFresh (freshToTypeUnusedE (freshShiftedE Zero value))
                        target = TyLet kmp kdom typed body fresh index
                        usage = weakenLambda Zero g (ETerm dom : g) value InsZ fragment
                     in (live, SpentOneLet ready target usage, NDeref (Is NCHole) ready NCRHole)
preserveNeedHeadDeref _ _ _ _ (TyLet _ _ _ (TyVarR at) _ _) _ _ = case at of {}
preserveNeedHeadDeref _ _ _ _ (TyLet _ _ _ (TyVarTR at) _ _) _ _ = case at of {}

{- | The body of a spent let cannot demand its binder at the head hole.
An occurrence at index zero requires One in that slot.
-}
spentOneLetNotHeadDemanded ::
    foreach (body :: Expr) ->
    SpentOneLet sig g dom value body a delta ->
    eraseTerm body :~: RVar Zero ->
    Void
spentOneLetNotHeadDemanded body (SpentOneLet _ _ used) same = case used of
    LUVar _ -> case body of
        EVar Zero -> case used of {}
        EVar (Succ _) -> case same of {}
    LULam _ _ _ _ -> case same of {}
    LUApp _ _ _ _ -> case same of {}
