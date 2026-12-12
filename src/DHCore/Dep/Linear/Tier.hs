{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Agreement between checked linear usage and pure lambda occurrence counts.
module DHCore.Dep.Linear.Tier (
    OneLambda (..),
    checkOneLambda,
    LambdaProjection,
    oneLambdaUsage,
    oneLambdaInBCI,
) where

import DHCore.Dep.Comb.Lambda (rtermToLam (..))
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Hilbert.Substructural (BinderOk (..), InTier (..))
import DHCore.Dep.Hilbert.SubstructuralSyntax (boolToNatP (..), countFreeP (..), ltermToPTerm (..))
import DHCore.Dep.Linear.Mult (
    Mult (..),
    SubUsage,
    Usage (..),
    countUsage (..),
    countUsageAdd,
    countUsageOne,
    uAdd (..),
 )
import DHCore.Dep.Linear.TypedUsage (MultOfTy (..), TypedUsageOk (..))
import DHCore.Dep.Linear.Usage (
    SameLen (..),
    UsageCtx,
    addCtx (..),
    addCtxLen,
    sameLenSym,
    sameLenTrans,
    scaleCtx (..),
    scaleCtxLen,
    singleCtx (..),
    singleCtxLen,
    usageAt (..),
    zeroCtx (..),
 )
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Syntax (Expr (..), MatchFlag (..), Ty (..), lowerTy (..))
import DHCore.Dep.Typing (Entry (..), LookupEntry (..))
import Data.Kind (Type)
import Data.Logic.Hilbert.Dependent (PTerm, Tier (..))
import Data.Nat.Dependent (Nat (..), eqNat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Ordinary variables, lambdas and applications with explicit One multiplicities.
type OneLambda :: List Entry -> Expr -> Ty -> UsageCtx -> Type
data OneLambda g e t d where
    OLVar :: LookupEntry g x (ETerm a) -> OneLambda g (EVar x) a (singleCtx g x)
    OLLam ::
        OneLambda (ETerm a : g) body r (use : d) ->
        SubUsage use (UMult MOne) ->
        OneLambda g (ELam mode TMultOne a body) (TArr mode (TTm (EMatch Unmatchable)) TMultOne a (lowerTy r)) d
    OLApp ::
        OneLambda g f (TArr mode mf TMultOne a b) df ->
        OneLambda g e a da ->
        OneLambda g (EApp f e) b (addCtx df (scaleCtx MOne da))

-- | Select the One lambda fragment from an existing checked usage derivation.
checkOneLambda :: TypedUsageOk sig g e a d -> Maybe (OneLambda g e a d)
checkOneLambda (TUOVar _ _ at) = Just (OLVar at)
checkOneLambda (TUOLam _ MOOne body use) = case checkOneLambda body of
    Just checked -> Just (OLLam checked use)
    Nothing -> Nothing
checkOneLambda (TUOApp _ MOOne f a) = case checkOneLambda f of
    Nothing -> Nothing
    Just cf -> case checkOneLambda a of
        Nothing -> Nothing
        Just ca -> Just (OLApp cf ca)
checkOneLambda _ = Nothing

-- | The erased term and the existing lambda encoding used for tier certification.
type LambdaProjection :: Sig -> Expr -> PTerm
type LambdaProjection sig e = ltermToPTerm (rtermToLam sig (eraseTerm e))

oneLambdaLen :: foreach (g :: List Entry) (e :: Expr) -> OneLambda g e t d -> SameLen g d
oneLambdaLen g (EVar x) (OLVar _) = singleCtxLen g x
oneLambdaLen g (ELam _ _ a b) (OLLam body _) = case oneLambdaLen (ETerm a : g) b body of
    SameLenCons _ _ l -> l
oneLambdaLen g (EApp f a) (OLApp cf ca) = addCtxLen (oneLambdaLen g f cf) (scaleCtxLen MOne (oneLambdaLen g a ca))

usageAtZero :: forall a. foreach (g :: List a) (x :: Nat) -> usageAt x (zeroCtx g) :~: UZero
usageAtZero [] _ = Refl
usageAtZero (_ : _) Zero = Refl
usageAtZero (_ : gs) (Succ x) = usageAtZero gs x

usageAtSingle ::
    foreach (g :: List Entry) (x :: Nat) (v :: Nat) ->
    LookupEntry g v entry ->
    usageAt x (singleCtx g v) :~: countUsage (boolToNatP (eqNat x v))
usageAtSingle [] _ _ at = case at of {}
usageAtSingle (_ : _) Zero Zero _ = Refl
usageAtSingle (_ : gs) (Succ x) Zero _ = usageAtZero gs x
usageAtSingle (_ : _) Zero (Succ _) _ = Refl
usageAtSingle (_ : gs) (Succ x) (Succ v) (EThere at) = usageAtSingle gs x v at

usageAtAdd ::
    foreach (x :: Nat) ->
    SameLen df da ->
    usageAt x (addCtx df da) :~: uAdd (usageAt x df) (usageAt x da)
usageAtAdd _ SameLenNil = Refl
usageAtAdd Zero (SameLenCons _ _ _) = Refl
usageAtAdd (Succ x) (SameLenCons _ _ l) = usageAtAdd x l

usageAtScaleOne :: foreach (x :: Nat) -> SameLen g d -> usageAt x (scaleCtx MOne d) :~: usageAt x d
usageAtScaleOne _ SameLenNil = Refl
usageAtScaleOne Zero (SameLenCons _ u _) = case u of
    UBot -> Refl
    UZero -> Refl
    UMult _ -> Refl
usageAtScaleOne (Succ x) (SameLenCons _ _ l) = usageAtScaleOne x l

-- | Each slot's checked usage is the saturated count in the actual lambda projection.
oneLambdaUsage ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) (e :: Expr) ->
    OneLambda g e t d ->
    usageAt x d :~: countUsage (countFreeP x (LambdaProjection sig e))
oneLambdaUsage _ g x (EVar v) (OLVar at) = usageAtSingle g x v at
oneLambdaUsage sig g x (ELam _ _ a b) (OLLam body _) = case oneLambdaLen (ETerm a : g) b body of
    SameLenCons _ _ _ -> oneLambdaUsage sig (ETerm a : g) (Succ x) b body
oneLambdaUsage sig g x (EApp f a) (OLApp cf ca) =
    let lf = oneLambdaLen g f cf
        la = oneLambdaLen g a ca
     in case usageAtAdd x (sameLenTrans (sameLenSym lf) (scaleCtxLen MOne la)) of
            Refl -> case usageAtScaleOne x la of
                Refl -> case oneLambdaUsage sig g x f cf of
                    Refl -> case oneLambdaUsage sig g x a ca of
                        Refl -> case countUsageAdd
                            (countFreeP x (ltermToPTerm (rtermToLam sig (eraseTerm f))))
                            (countFreeP x (ltermToPTerm (rtermToLam sig (eraseTerm a)))) of
                            Refl -> Refl

-- | In this fragment every One lambda binder occurs exactly once after erasure.
oneLambdaInBCI ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    OneLambda g e t d ->
    InTier TierBCI (LambdaProjection sig e)
oneLambdaInBCI _ _ (EVar _) (OLVar _) = ITVar
oneLambdaInBCI sig g (ELam _ _ a b) (OLLam body use) = case oneLambdaUsage sig (ETerm a : g) Zero b body of
    Refl -> case countUsageOne (countFreeP Zero (ltermToPTerm (rtermToLam sig (eraseTerm b)))) use of
        Refl -> ITLam BO_BCI (oneLambdaInBCI sig (ETerm a : g) b body)
oneLambdaInBCI sig g (EApp f a) (OLApp cf ca) = ITApp (oneLambdaInBCI sig g f cf) (oneLambdaInBCI sig g a ca)
