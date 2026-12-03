{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Construct retained function endpoints with their source visibility.
module DHCore.Dep.Retained (
    SameRetVis (..),
    sameRetVis (..),
    isDictionary (..),
    sameDictionary (..),
    FunView (..),
    SomeFun (..),
    someFun (..),
    retFunction (..),
    shiftFunView (..),
    substFunView (..),
    mkRetFun (..),
    RetFunView (..),
    retFunView (..),
    canonicalRetained (..),
    lowerFresh (..),
    shiftRetFun (..),
    substRetFun (..),
    retHeadTag (..),
) where

import DHCore.Dep.Fresh (FreshDecision (..), FreshTy, adjacentShiftTy (..), freshDecisionTy (..), freshFlagTy (..), freshShiftTy (..), freshShiftedRepl (..), freshSubstTy (..), unsubstFreshTy (..))
import DHCore.Dep.Lemmas (shiftInstTy (..), shiftShiftTy (..), shiftSubstTy (..), substShiftTy (..), substSubstTy (..))
import DHCore.Dep.Syntax
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Nat.Order.Dependent (ltZeroSucc)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (absurd)

-- | Nominal retained equality compares required and invisible binders.
type SameRetVis :: RetVis -> RetVis -> Type
data SameRetVis l r where
    BothDictionary :: SameRetVis Dictionary Dictionary
    BothRequired :: SameRetVis Required Required
    BothSpecified :: SameRetVis Specified Specified
    BothInferred :: SameRetVis Inferred Inferred
    SpecifiedInferred :: SameRetVis Specified Inferred
    InferredSpecified :: SameRetVis Inferred Specified

-- | Decide nominal compatibility of two retained binder visibilities.
sameRetVis :: foreach (l :: RetVis) (r :: RetVis) -> Maybe (SameRetVis l r)
sameRetVis Dictionary Dictionary = Just BothDictionary
sameRetVis Required Required = Just BothRequired
sameRetVis Specified Specified = Just BothSpecified
sameRetVis Inferred Inferred = Just BothInferred
sameRetVis Specified Inferred = Just SpecifiedInferred
sameRetVis Inferred Specified = Just InferredSpecified
sameRetVis _ _ = Nothing

-- | Test the origin of a dependent dictionary binder.
isDictionary :: RetVis -> Bool
isDictionary Dictionary = True
isDictionary _ = False

-- | Require equal binder origins before applying representational congruence.
sameDictionary :: foreach (l :: RetVis) (r :: RetVis) -> Maybe (isDictionary l :~: isDictionary r)
sameDictionary l r = equalBool (isDictionary l) (isDictionary r)

equalBool :: foreach (a :: Bool) (b :: Bool) -> Maybe (a :~: b)
equalBool True True = Just Refl
equalBool False False = Just Refl
equalBool _ _ = Nothing

-- | A term function endpoint with its domain and codomain under one binder.
type FunView :: Ty -> Ty -> Ty -> Type
data FunView t a b where
    OrdinaryFun :: FunView (TArr mf a t) a (shiftTy Zero t)
    RetainedFun :: FunView (TPi vis a b) a b

-- | View a canonical retained endpoint. A lowered body is fresh at index zero.
type RetFunView :: RetVis -> Ty -> Ty -> Ty -> Type
data RetFunView vis a b t where
    RequiredUnused :: FreshTy Zero b -> RetFunView Required a b (TArr (TTm (EMatch Unmatchable)) a (lowerTy b))
    KeptRetained :: RetFunView vis a b (TPi vis a b)

-- | Build a function endpoint. Only an unused required binder collapses.
mkRetFun :: RetVis -> Ty -> Ty -> Ty
mkRetFun Required a b = requiredFun a b (freshFlagTy Zero b)
mkRetFun Specified a b = TPi Specified a b
mkRetFun Inferred a b = TPi Inferred a b
mkRetFun Dictionary a b = TPi Dictionary a b

-- | Choose the form of a required binder from its freshness decision.
requiredFun :: Ty -> Ty -> Bool -> Ty
requiredFun a b True = TArr (TTm (EMatch Unmatchable)) a (lowerTy b)
requiredFun a b False = TPi Required a b

-- | Recover the formation evidence for a canonical endpoint.
retFunView :: foreach (v :: RetVis) (a :: Ty) (b :: Ty) -> RetFunView v a b (mkRetFun v a b)
retFunView Required _ b = case freshDecisionTy Zero b of
    ProvenFresh f -> RequiredUnused f
    Mentioned _ -> KeptRetained
retFunView Specified _ _ = KeptRetained
retFunView Inferred _ _ = KeptRetained
retFunView Dictionary _ _ = KeptRetained

-- | Check the Core Lint invariant for a raw retained function type.
canonicalRetained :: foreach (vis :: RetVis) (a :: Ty) (b :: Ty) -> Maybe (mkRetFun vis a b :~: TPi vis a b)
canonicalRetained vis a b = case retFunView vis a b of
    RequiredUnused _ -> Nothing
    KeptRetained -> Just Refl

-- | Restoring an unused binder recovers the original scoped body.
lowerFresh :: foreach (b :: Ty) -> FreshTy Zero b -> shiftTy Zero (lowerTy b) :~: b
lowerFresh b fresh = case shiftInstTy Zero Zero LEZero (coerRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) b of
    Refl -> case adjacentShiftTy fresh of
        Refl -> substShiftTy Zero (shiftRepl Zero (coerRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))))) b

-- | The nominal head is shared by ordinary and visible retained functions.
retHeadTag :: RetVis -> Nat
retHeadTag Required = Zero
retHeadTag Specified = Succ (Succ Zero)
retHeadTag Inferred = Succ (Succ Zero)
retHeadTag Dictionary = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))

-- | Equivalent freshness judgments give the same Boolean answer.
sameFresh :: (p -> q) -> (q -> p) -> FreshDecision bp p -> FreshDecision bq q -> bp :~: bq
sameFresh _ _ (ProvenFresh _) (ProvenFresh _) = Refl
sameFresh f _ (ProvenFresh p) (Mentioned nq) = absurd (nq (f p))
sameFresh _ g (Mentioned np) (ProvenFresh q) = absurd (np (g q))
sameFresh _ _ (Mentioned _) (Mentioned _) = Refl

-- | Undo a shift with a closed replacement to recover binder freshness.
recoverShiftFresh :: foreach (c :: Nat) (b :: Ty) -> FreshTy Zero (shiftTy (Succ c) b) -> FreshTy Zero b
recoverShiftFresh c b fresh = case substShiftTy (Succ c) (Repl TMatchability (RANom (CoRefl TMatchability)) (EMatch Unmatchable)) b of
    Refl -> freshSubstTy (Succ c) (shiftTy (Succ c) b) ltZeroSucc (freshShiftedRepl (Repl TMatchability (RANom (CoRefl TMatchability)) (EMatch Unmatchable))) fresh

-- | Moving outer variables leaves the use of the retained binder unchanged.
shiftRetFun ::
    foreach (c :: Nat) (v :: RetVis) (a :: Ty) (b :: Ty) ->
    shiftTy c (mkRetFun v a b) :~: mkRetFun v (shiftTy c a) (shiftTy (Succ c) b)
shiftRetFun _ Specified _ _ = Refl
shiftRetFun _ Inferred _ _ = Refl
shiftRetFun _ Dictionary _ _ = Refl
shiftRetFun c Required _ b = case sameFresh (freshShiftTy (Succ c)) (recoverShiftFresh c b) (freshDecisionTy Zero b) (freshDecisionTy Zero (shiftTy (Succ c) b)) of
    Refl -> case freshDecisionTy Zero b of
        Mentioned _ -> Refl
        ProvenFresh _ -> case shiftInstTy Zero c LEZero (coerRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) b of Refl -> Refl

-- | Substitution in the outer context preserves the retained binder's use.
substRetFun ::
    foreach (c :: Nat) (s :: Repl) (v :: RetVis) (a :: Ty) (b :: Ty) ->
    substTy c s (mkRetFun v a b) :~: mkRetFun v (substTy c s a) (substTy (Succ c) (shiftRepl Zero s) b)
substRetFun _ _ Specified _ _ = Refl
substRetFun _ _ Inferred _ _ = Refl
substRetFun _ _ Dictionary _ _ = Refl
substRetFun c s Required _ b = case sameFresh (freshSubstTy (Succ c) b ltZeroSucc (freshShiftedRepl s)) (unsubstFreshTy Zero (Succ c) (shiftRepl Zero s) b ltZeroSucc) (freshDecisionTy Zero b) (freshDecisionTy Zero (substTy (Succ c) (shiftRepl Zero s) b)) of
    Refl -> case freshDecisionTy Zero b of
        Mentioned _ -> Refl
        ProvenFresh _ -> case substSubstTy Zero c LEZero s (coerRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) b of Refl -> Refl

-- | Retain the domain and scoped codomain of a function.
data SomeFun (t :: Ty) where
    SomeFun :: foreach (a :: Ty) (b :: Ty) -> FunView t a b -> SomeFun t

-- | Decide whether an endpoint denotes a term function.
someFun :: foreach (t :: Ty) -> Maybe (SomeFun t)
someFun (TArr _ a b) = Just (SomeFun a (shiftTy Zero b) OrdinaryFun)
someFun (TPi _ a b) = Just (SomeFun a b RetainedFun)
someFun _ = Nothing

-- | A normalized retained endpoint has its original scoped codomain.
retFunction :: foreach (vis :: RetVis) (a :: Ty) (b :: Ty) -> FunView (mkRetFun vis a b) a b
retFunction vis a b = case retFunView vis a b of
    RequiredUnused fresh -> case lowerFresh b fresh of Refl -> OrdinaryFun
    KeptRetained -> RetainedFun

-- | Moving outer variables preserves the function view.
shiftFunView :: foreach (c :: Nat) (t :: Ty) -> FunView t a b -> FunView (shiftTy c t) (shiftTy c a) (shiftTy (Succ c) b)
shiftFunView c (TArr _ _ b) OrdinaryFun = case shiftShiftTy (LEZero :: LE Zero c) b of Refl -> OrdinaryFun
shiftFunView _ (TPi _ _ _) RetainedFun = RetainedFun

-- | Substitution in the outer scope preserves the function view.
substFunView :: foreach (c :: Nat) (s :: Repl) (t :: Ty) -> FunView t a b -> FunView (substTy c s t) (substTy c s a) (substTy (Succ c) (shiftRepl Zero s) b)
substFunView c s (TArr _ _ b) OrdinaryFun = case shiftSubstTy Zero c LEZero s b of Refl -> OrdinaryFun
substFunView _ _ (TPi _ _ _) RetainedFun = RetainedFun
