{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Instantiation of ordinary case alternatives under a private type binder.
module DHCore.Dep.Preserve.PackageCase (openCaseAtWitness (..)) where

import DHCore.Dep.Lemmas (substShiftTy (..))
import DHCore.Dep.StepLemmas (substApplyTyArgs (..))
import DHCore.Dep.Subst (Hit (..), SubstAt (..), altsSubst (..), kargsSubst (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Instantiate all the alternatives at the actual witness of a package.
openCaseAtWitness ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (k :: Kind)
        (d :: Nat)
        (ts :: List Ty)
        (ks :: List Kind)
        (cs :: List Con)
        (w :: Ty)
        (field :: Expr)
        (r :: Ty)
        (arms :: List Expr) ->
    HasKind sig g w k ->
    HasType sig g field (instTy (tConApp d ts) w) ->
    Lookup sig d (MkDecl ks cs) ->
    KArgs sig (EType k : g) ts ks [] ->
    RuntimeType sig g r ->
    AltsOk sig (EType k : g) arms cs ts (shiftTy Zero r) ->
    HasType sig g (ECase field r (substEs Zero (typeRepl w) arms)) r
openCaseAtWitness sig g k d ts ks cs w _ r arms kw de ld ka kr alts =
    let sub = SZ (Is (EType k)) (HitType (Is w) kw)
     in case substApplyTyArgs Zero (typeRepl w) (TCon d) ts of
            Refl -> case substShiftTy Zero (typeRepl w) r of
                Refl ->
                    TyCase
                        de
                        ld
                        (kargsSubst sig Zero (EType k : g) g (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) (unreflect w) ts ks [] sub ka)
                        kr
                        (altsSubst sig Zero (EType k : g) g (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) (unreflect w) arms cs ts (shiftTy Zero r) sub alts)
