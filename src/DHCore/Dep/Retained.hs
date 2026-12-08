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

-- | A term function endpoint with its termination mode, multiplicity, domain, and codomain under one binder.
type FunView :: Ty -> TermMode -> Ty -> Ty -> Ty -> Type
data FunView t tm mp a b where
    OrdinaryFun :: FunView (TArr tm mf mp a t) tm mp a (shiftTy Zero t)
    RetainedFun :: FunView (TPi tm vis mp a b) tm mp a b

-- | View a canonical retained endpoint. A lowered body is fresh at index zero.
type RetFunView :: TermMode -> RetVis -> Ty -> Ty -> Ty -> Ty -> Type
data RetFunView tm vis mp a b t where
    RequiredUnused :: FreshTy Zero b -> RetFunView tm Required mp a b (TArr tm (TTm (EMatch Unmatchable)) mp a (lowerTy b))
    KeptRetained :: RetFunView tm vis mp a b (TPi tm vis mp a b)

-- | Build a function endpoint. Only an unused required binder collapses.
mkRetFun :: TermMode -> RetVis -> Ty -> Ty -> Ty -> Ty
mkRetFun tm Required pi a b = requiredFun tm pi a b (freshFlagTy Zero b)
mkRetFun tm Specified pi a b = TPi tm Specified pi a b
mkRetFun tm Inferred pi a b = TPi tm Inferred pi a b
mkRetFun tm Dictionary pi a b = TPi tm Dictionary pi a b

-- | Choose the form of a required binder from its freshness decision.
requiredFun :: TermMode -> Ty -> Ty -> Ty -> Bool -> Ty
requiredFun tm pi a b True = TArr tm (TTm (EMatch Unmatchable)) pi a (lowerTy b)
requiredFun tm pi a b False = TPi tm Required pi a b

-- | Recover the formation evidence for a canonical endpoint.
retFunView :: foreach (tm :: TermMode) (v :: RetVis) (pi :: Ty) (a :: Ty) (b :: Ty) -> RetFunView tm v pi a b (mkRetFun tm v pi a b)
retFunView _ Required _ _ b = case freshDecisionTy Zero b of
    ProvenFresh f -> RequiredUnused f
    Mentioned _ -> KeptRetained
retFunView _ Specified _ _ _ = KeptRetained
retFunView _ Inferred _ _ _ = KeptRetained
retFunView _ Dictionary _ _ _ = KeptRetained

-- | Check the Core Lint invariant for a raw retained function type.
canonicalRetained :: foreach (tm :: TermMode) (vis :: RetVis) (pi :: Ty) (a :: Ty) (b :: Ty) -> Maybe (mkRetFun tm vis pi a b :~: TPi tm vis pi a b)
canonicalRetained tm vis pi a b = case retFunView tm vis pi a b of
    RequiredUnused _ -> Nothing
    KeptRetained -> Just Refl

-- | Restoring an unused binder recovers the original scoped body.
lowerFresh :: foreach (b :: Ty) -> FreshTy Zero b -> shiftTy Zero (lowerTy b) :~: b
lowerFresh b fresh = case shiftInstTy Zero Zero LEZero (coerRepl (CoRefl unitBody)) b of
    Refl -> case adjacentShiftTy fresh of
        Refl -> substShiftTy Zero (shiftRepl Zero (coerRepl (CoRefl unitBody))) b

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
    foreach (c :: Nat) (tm :: TermMode) (v :: RetVis) (pi :: Ty) (a :: Ty) (b :: Ty) ->
    shiftTy c (mkRetFun tm v pi a b) :~: mkRetFun tm v (shiftTy c pi) (shiftTy c a) (shiftTy (Succ c) b)
shiftRetFun _ _ Specified _ _ _ = Refl
shiftRetFun _ _ Inferred _ _ _ = Refl
shiftRetFun _ _ Dictionary _ _ _ = Refl
shiftRetFun c _ Required _ _ b = case sameFresh (freshShiftTy (Succ c)) (recoverShiftFresh c b) (freshDecisionTy Zero b) (freshDecisionTy Zero (shiftTy (Succ c) b)) of
    Refl -> case freshDecisionTy Zero b of
        Mentioned _ -> Refl
        ProvenFresh _ -> case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) b of Refl -> Refl

-- | Substitution in the outer context preserves the retained binder's use.
substRetFun ::
    foreach (c :: Nat) (s :: Repl) (tm :: TermMode) (v :: RetVis) (pi :: Ty) (a :: Ty) (b :: Ty) ->
    substTy c s (mkRetFun tm v pi a b) :~: mkRetFun tm v (substTy c s pi) (substTy c s a) (substTy (Succ c) (shiftRepl Zero s) b)
substRetFun _ _ _ Specified _ _ _ = Refl
substRetFun _ _ _ Inferred _ _ _ = Refl
substRetFun _ _ _ Dictionary _ _ _ = Refl
substRetFun c s _ Required _ _ b = case sameFresh (freshSubstTy (Succ c) b ltZeroSucc (freshShiftedRepl s)) (unsubstFreshTy Zero (Succ c) (shiftRepl Zero s) b ltZeroSucc) (freshDecisionTy Zero b) (freshDecisionTy Zero (substTy (Succ c) (shiftRepl Zero s) b)) of
    Refl -> case freshDecisionTy Zero b of
        Mentioned _ -> Refl
        ProvenFresh _ -> case substSubstTy Zero c LEZero s (coerRepl (CoRefl unitBody)) b of Refl -> Refl

-- | Retain the termination mode, multiplicity, domain, and scoped codomain of a function.
data SomeFun (t :: Ty) where
    SomeFun :: foreach (tm :: TermMode) (pi :: Ty) (a :: Ty) (b :: Ty) -> FunView t tm pi a b -> SomeFun t

-- | Decide whether an endpoint denotes a term function.
someFun :: foreach (t :: Ty) -> Maybe (SomeFun t)
someFun (TArr tm _ pi a b) = Just (SomeFun tm pi a (shiftTy Zero b) OrdinaryFun)
someFun (TPi tm _ pi a b) = Just (SomeFun tm pi a b RetainedFun)
someFun _ = Nothing

-- | A normalized retained endpoint has its original scoped codomain.
retFunction :: foreach (tm :: TermMode) (vis :: RetVis) (pi :: Ty) (a :: Ty) (b :: Ty) -> FunView (mkRetFun tm vis pi a b) tm pi a b
retFunction tm vis pi a b = case retFunView tm vis pi a b of
    RequiredUnused fresh -> case lowerFresh b fresh of Refl -> OrdinaryFun
    KeptRetained -> RetainedFun

-- | Moving outer variables preserves the function view.
shiftFunView :: foreach (c :: Nat) (t :: Ty) -> FunView t tm mp a b -> FunView (shiftTy c t) tm (shiftTy c mp) (shiftTy c a) (shiftTy (Succ c) b)
shiftFunView c (TArr _ _ _ _ b) OrdinaryFun = case shiftShiftTy (LEZero :: LE Zero c) b of Refl -> OrdinaryFun
shiftFunView _ (TPi _ _ _ _ _) RetainedFun = RetainedFun

-- | Substitution in the outer scope preserves the function view.
substFunView :: foreach (c :: Nat) (s :: Repl) (t :: Ty) -> FunView t tm mp a b -> FunView (substTy c s t) tm (substTy c s mp) (substTy c s a) (substTy (Succ c) (shiftRepl Zero s) b)
substFunView c s (TArr _ _ _ _ b) OrdinaryFun = case shiftSubstTy Zero c LEZero s b of Refl -> OrdinaryFun
substFunView _ _ (TPi _ _ _ _ _) RetainedFun = RetainedFun
