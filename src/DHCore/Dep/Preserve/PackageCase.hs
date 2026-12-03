{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Instantiation of ordinary case alternatives under a private type binder.
module DHCore.Dep.Preserve.PackageCase (openCaseAtWitness (..), openNestedAtWitness (..)) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Lemmas (shiftSubstTy, substShiftTy (..))
import DHCore.Dep.Reflect (shiftCohEvidence)
import DHCore.Dep.StepLemmas (substApplyTyArgs (..))
import DHCore.Dep.Subst (Hit (..), SubstAt (..), altsSubst (..), kargsSubst (..), kindSubst, under)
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

-- | Reveal the outer witness and retain the inner witness in each alternative.
openNestedAtWitness ::
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (k1 :: Kind)
        (f :: ExistsFlag)
        (k2 :: Kind)
        (d :: Nat)
        (ts :: List Ty)
        (ks :: List Kind)
        (cs :: List Con)
        (w :: Ty)
        (field :: Expr)
        (r :: Ty)
        (arms :: List Expr) ->
    HasKind sig (EType k1 : g) (TExists f k2 (tConApp d ts)) KType ->
    HasKind sig g w k1 ->
    HasType sig g field (instTy (TExists f k2 (tConApp d ts)) w) ->
    Lookup sig d (MkDecl ks cs) ->
    KArgs sig (EType k2 : EType k1 : g) ts ks [] ->
    RuntimeType sig g r ->
    AltsOk sig (EType k2 : EType k1 : g) arms cs ts (shiftTy Zero (shiftTy Zero r)) ->
    HasType sig g (EUnpackCase (instTy (TExists f k2 (tConApp d ts)) w) field r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms)) r
openNestedAtWitness sig g k1 f k2 d ts ks cs w _ r arms ki kw de ld ka kr alts =
    let one = Succ Zero
        co = RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))
        wr = typeRepl w
        lifted = shiftRepl Zero wr
        g0 = EType k1 : g
        g1 = EType k2 : g0
        g2 = EType (substKind Zero wr k2) : g
        sub = SZ (Is (EType k1)) (HitType (Is w) kw)
     in case shiftCohEvidence Zero co (unreflect w) of
            Refl -> case substApplyTyArgs one lifted (TCon d) ts of
                Refl -> case shiftSubstTy Zero Zero LEZero wr (shiftTy Zero r) of
                    Refl -> case substShiftTy Zero wr r of
                        Refl ->
                            TyUnpackCase
                                (Is d)
                                (Is (substTys one lifted ts))
                                (kindSubst sig Zero g0 g co (unreflect w) (TExists f k2 (tConApp d ts)) sub ki)
                                de
                                ld
                                (kargsSubst sig one g1 g2 (shiftRArg Zero co) (shiftE Zero (unreflect w)) ts ks [] (under sig Zero g sub) ka)
                                kr
                                (altsSubst sig one g1 g2 (shiftRArg Zero co) (shiftE Zero (unreflect w)) arms cs ts (shiftTy Zero (shiftTy Zero r)) (under sig Zero g sub) alts)
