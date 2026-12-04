{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Kinding of normalized retained function endpoints in an arbitrary context.
module DHCore.Dep.Check.RetainedKinds (retainedKind, castBodyKind, domainKind) where

import DHCore.Dep.Context (Insert (..))
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.Retained (FunView (..), RetFunView (..), lowerFresh, mkRetFun (..), retFunView)
import DHCore.Dep.Subst (Hit (..), SubstAt (..), kindSubst)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (coWk, kindWk)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A term inhabitant discharges the unused binder. Freshness cancels its substitution.
lowerKind ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (b :: Ty) ->
    HasKind sig g a KType -> HasKind sig (ERet a : g) (shiftTy Zero b) KType -> HasKind sig g b KType
lowerKind sig g a b ka kb =
    let e = EFix a (EVar Zero)
        dummy = RANom (replCo (termRepl e))
     in case substShiftTy Zero (cohEvidence dummy e) b of
            Refl ->
                kindSubst
                    sig
                    Zero
                    (ERet a : g)
                    g
                    dummy
                    e
                    (shiftTy Zero b)
                    (SZ (Is (ERet a)) (HitRet (Is e) (TyFix ka (TyVar EHere))))
                    kb

-- | Normalize an unused required binder to an ordinary arrow.
retainedKind ::
    foreach (sig :: Sig) (g :: List Entry) (vis :: RetVis) (a :: Ty) (b :: Ty) ->
    HasKind sig g a KType -> HasKind sig (ERet a : g) b KType -> HasKind sig g (mkRetFun vis a b) KType
retainedKind sig g vis a b ka kb = case retFunView vis a b of
    RequiredUnused fresh -> case lowerFresh b fresh of
        Refl -> KArr (KTm TyMatch Refl) ka (lowerKind sig g a (lowerTy b) ka kb)
    KeptRetained -> KPi Refl ka kb

-- | Type the right codomain of a PiD in its own context. Cast the local argument to the left domain.
castBodyKind ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (a' :: Ty) (c :: Co) (b :: Ty) ->
    CoHas sig g c a a' ->
    HasKind sig g a KType ->
    HasKind sig (ERet a : g) b KType ->
    HasKind sig (ERet a' : g) (instTm (shiftTy (Succ Zero) b) (ECast (EVar Zero) (CoSym (shiftCo Zero c)))) KType
castBodyKind sig g a a' c b dc ka kb =
    let ctx = ERet a' : g
        e = ECast (EVar Zero) (CoSym (shiftCo Zero c))
        dummy = RANom (replCo (termRepl e))
        de = TyCast (TyVarR EHere) (CSym (coWk @(ERet a') sig Zero g c InsZ dc)) (kindWk @(ERet a') sig Zero g a InsZ ka)
        wk = kindWk @(ERet a') sig (Succ Zero) (ERet a : g) b (InsS InsZ) kb
     in kindSubst
            sig
            Zero
            (ERet (shiftTy Zero a) : ctx)
            ctx
            dummy
            e
            (shiftTy (Succ Zero) b)
            (SZ (Is (ERet (shiftTy Zero a))) (HitRet (Is e) de))
            wk

-- | Ordinary and retained functions both have a lifted domain.
domainKind :: FunView t a b -> HasKind sig g t k -> HasKind sig g a KType
domainKind OrdinaryFun (KArr _ a _) = a
domainKind OrdinaryFun (KArrPrim _ a) = a
domainKind RetainedFun (KPi _ a _) = a
