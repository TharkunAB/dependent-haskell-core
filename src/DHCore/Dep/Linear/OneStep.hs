{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Open reduction preserves typed usage in the ordinary One lambda fragment.
module DHCore.Dep.Linear.OneStep (
    OneStepResult (..),
    preserveOneStep,
    preserveOneSteps,
) where

import DHCore.Dep.Context (lookupEntryUnique)
import DHCore.Dep.Linear.Mult (Mult (MOne))
import DHCore.Dep.Linear.OneBeta (OneBetaResult (..), oneTyped, preserveOneBeta)
import DHCore.Dep.Linear.Preserve (sameLenR)
import DHCore.Dep.Linear.Tier (OneLambda (..))
import DHCore.Dep.Linear.TypedUsage (typedUsageLen)
import DHCore.Dep.Linear.Usage (SubCtx, UsageCtx, scaleCtx, subCtxAdd, subCtxRefl, subCtxTrans)
import DHCore.Dep.Preserve (preserveOpen)
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Step (Step (..), StepsTo, stepTarget)
import DHCore.Dep.Syntax (Expr (..), Ty)
import DHCore.Dep.Typing (Entry (..), HasType (..), WfSig)
import Data.Kind (Type)
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | In this fragment the usage derivation has the type of the typing derivation.
oneTypeMatches ::
    foreach (g :: List Entry) (e :: Expr) ->
    OneLambda g e a d ->
    HasType sig g e b ->
    a :~: b
oneTypeMatches _ (EVar _) (OLVar l) (TyVar r) = case lookupEntryUnique l r of
    Refl -> Refl
oneTypeMatches _ (EVar _) (OLVar l) (TyVarR r) = case lookupEntryUnique l r of {}
oneTypeMatches _ (EVar _) (OLVar l) (TyVarTR r) = case lookupEntryUnique l r of {}
oneTypeMatches g (ELam _ _ a b) (OLLam db _) (TyLam _ _ tb _) =
    case oneTypeMatches (ETerm a : g) b db tb of Refl -> Refl
oneTypeMatches g (EApp f _) (OLApp df _) (TyApp tf _) =
    case oneTypeMatches g f df tf of Refl -> Refl
oneTypeMatches g (EApp f _) (OLApp df _) (TyAppR tf _) = case oneTypeMatches g f df tf of {}

-- | A typed reduct in the One fragment within the original usage budget.
type OneStepResult :: Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data OneStepResult sig g e a bound where
    OneStepResult ::
        HasType sig g e a ->
        OneLambda g e a d ->
        SubCtx d bound ->
        OneStepResult sig g e a bound

{- Note [Reduction in the One fragment]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An ordinary lambda is a value. In an application the function can step,
or an ordinary lambda can consume its argument in a beta step. The other
application rules need a retained lambda, a cast, or a sub-multiplicity
or size coercion at the head. None of those heads has a OneLambda
derivation. Match the impossible head directly in each of those rules.
-}

-- | Preserve the One derivation and its usage bound across a Core step.
preserveOneStep ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfSig sig ->
    HasType sig g e a ->
    OneLambda g e a d ->
    Step sig g e e' ->
    OneStepResult sig g e' a d
preserveOneStep _ _ (EVar _) _ _ _ step = case step of {}
preserveOneStep _ _ (ELam _ _ _ _) _ _ _ step = case step of {}
preserveOneStep sig g (EApp (ELam mode mult dom body) arg) wf typed (OLApp df da) SBeta =
    case (typed, df) of
        (TyApp (TyLam _ _ tb fresh) ta, OLLam db use) ->
            case oneTypeMatches (ETerm dom : g) body db tb of
                Refl -> case preserveOneBeta sig g dom body arg fresh ta db use da of
                    OneBetaResult certificate _ below ->
                        let reduct = preserveOpen sig g wf (EApp (ELam mode mult dom body) arg) typed SBeta
                         in OneStepResult reduct certificate below
        (TyAppR tf _, _) -> case oneTypeMatches g (ELam mode mult dom body) df tf of {}
preserveOneStep sig g (EApp f a) wf typed (OLApp df da) (SAppL step) = case typed of
    TyApp tf ta -> case oneTypeMatches g f df tf of
        Refl -> case preserveOneStep sig g f wf tf df step of
            OneStepResult tf' df' below -> case sameLenR (typedUsageLen (oneTyped g a da)) of
                Is grade ->
                    OneStepResult (TyApp tf' ta) (OLApp df' da) (subCtxAdd below (subCtxRefl (scaleCtx MOne grade)))
    TyAppR tf _ -> case oneTypeMatches g f df tf of {}
preserveOneStep _ _ _ _ _ (OLApp f _) SBetaR = case f of {}
preserveOneStep _ _ _ _ _ (OLApp f _) (SSubMultAppOne _) = case f of {}
preserveOneStep _ _ _ _ _ (OLApp f _) (SSubMultAppArr _) = case f of {}
preserveOneStep _ _ _ _ _ (OLApp f _) (SSubMultAppPi _) = case f of {}
preserveOneStep _ _ _ _ _ (OLApp f _) SPushRApp = case f of {}
preserveOneStep _ _ _ _ _ (OLApp f _) SPushRAppR = case f of {}
preserveOneStep _ _ _ _ _ (OLApp f _) (SPushRAppSM _ _) = case f of {}
preserveOneStep _ _ _ _ _ (OLApp f _) (SPushRAppCS _) = case f of {}
preserveOneStep _ _ _ _ _ (OLApp f _) (SCoerceSizeAppFun _) = case f of {}

-- | Preserve the One derivation and its usage bound through a Core trace.
preserveOneSteps ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfSig sig ->
    HasType sig g e a ->
    OneLambda g e a d ->
    StepsTo sig g e e' ->
    OneStepResult sig g e' a d
preserveOneSteps _ g e _ typed certificate StarRefl =
    case sameLenR (typedUsageLen (oneTyped g e certificate)) of
        Is grade -> OneStepResult typed certificate (subCtxRefl grade)
preserveOneSteps sig g e wf typed certificate (StarStep step rest) =
    case preserveOneStep sig g e wf typed certificate step of
        OneStepResult typed' certificate' first -> case stepTarget sig g e step of
            Is mid -> case preserveOneSteps sig g mid wf typed' certificate' rest of
                OneStepResult typed'' certificate'' remaining ->
                    OneStepResult typed'' certificate'' (subCtxTrans remaining first)
