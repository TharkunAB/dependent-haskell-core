{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Kinding of normalized retained function endpoints in an arbitrary context.
module DHCore.Dep.Check.RetainedKinds (retainedKind, castBodyKind, castCoArrBodyKind, domainKind, multKind) where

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
    foreach (sig :: Sig) (g :: List Entry) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    HasKind sig g mp (KTy TMultiplicity) ->
    HasKind sig g a KType ->
    HasKind sig (ERet a : g) b KType ->
    HasKind sig g (mkRetFun tm vis mp a b) KType
retainedKind sig g tm vis mp a b kmp ka kb = case retFunView tm vis mp a b of
    RequiredUnused fresh -> case lowerFresh b fresh of
        Refl -> KArr (KTm TyMatch Refl) kmp ka (lowerKind sig g a (lowerTy b) ka kb)
    KeptRetained -> KPi Refl kmp ka kb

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

-- | Type the right codomain of a 'CCoArr' in its own context by transporting the local coercion variable.
castCoArrBodyKind ::
    foreach (sig :: Sig) (g :: List Entry) (t1 :: Ty) (s1 :: Ty) (t2 :: Ty) (s2 :: Ty) (e1 :: Co) (e2 :: Co) (b :: Ty) ->
    CoHas sig g e1 t1 t2 ->
    CoHas sig g e2 s1 s2 ->
    HasKind sig (ECoer t1 s1 : g) b KType ->
    HasKind sig (ECoer t2 s2 : g) (instCo (shiftTy (Succ Zero) b) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))) KType
castCoArrBodyKind sig g t1 s1 t2 s2 e1 e2 b d1 d2 kb =
    let ctx = ECoer t2 s2 : g
        eta = CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))
        deta = CTrans (CTrans (coWk @(ECoer t2 s2) sig Zero g e1 InsZ d1) (CVar EHere)) (CSym (coWk @(ECoer t2 s2) sig Zero g e2 InsZ d2))
        wk = kindWk @(ECoer t2 s2) sig (Succ Zero) (ECoer t1 s1 : g) b (InsS InsZ) kb
     in kindSubst
            sig
            Zero
            (ECoer (shiftTy Zero t1) (shiftTy Zero s1) : ctx)
            ctx
            (RANom eta)
            (replE (coerRepl eta))
            (shiftTy (Succ Zero) b)
            (SZ (Is (ECoer (shiftTy Zero t1) (shiftTy Zero s1))) (HitCoer (Is eta) deta))
            wk

-- | Ordinary and retained functions both have a lifted domain.
domainKind :: FunView t tm mp a b -> HasKind sig g t k -> HasKind sig g a KType
domainKind OrdinaryFun (KArr _ _ a _) = a
domainKind OrdinaryFun (KArrSolo _ _ a _) = a
domainKind OrdinaryFun (KArrPrim _ _ a) = a
domainKind RetainedFun (KPi _ _ a _) = a

-- | Ordinary and retained functions both have a well-kinded multiplicity.
multKind :: FunView t tm mp a b -> HasKind sig g t k -> HasKind sig g mp (KTy TMultiplicity)
multKind OrdinaryFun (KArr _ mp _ _) = mp
multKind OrdinaryFun (KArrSolo _ mp _ _) = mp
multKind OrdinaryFun (KArrPrim _ mp _) = mp
multKind RetainedFun (KPi _ mp _ _) = mp
