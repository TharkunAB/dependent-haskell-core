{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Open reduction preserves typed usage in the ordinary lambda fragment.
module DHCore.Dep.Linear.LambdaStep (
    LambdaStepResult (..),
    LambdaChainResult (..),
    lambdaTypeMatches,
    preserveLambdaChainStep,
    preserveLambdaChainSteps,
    preserveLambdaStep,
    preserveLambdaSteps,
) where

import DHCore.Dep.Context (lookupEntryUnique)
import DHCore.Dep.Linear.LambdaBeta (
    LambdaBetaResult (..),
    LambdaChain (..),
    LambdaChainCut (..),
    cutLambdaChain,
    lambdaChainTyped,
    lambdaTypedUsage,
    preserveLambdaBeta,
 )
import DHCore.Dep.Linear.Preserve (sameLenR)
import DHCore.Dep.Linear.Tier (LambdaMultiplicity (..), LambdaUsage (..))
import DHCore.Dep.Linear.TypedUsage (typedUsageLen)
import DHCore.Dep.Linear.Usage (SubCtx, UsageCtx, scaleCtx, subCtxAdd, subCtxRefl, subCtxTrans)
import DHCore.Dep.Preserve (preserveOpen)
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Step (Step (..), StepsTo, stepTarget)
import DHCore.Dep.Syntax (Expr (..), Ty (..))
import DHCore.Dep.Typing (Entry (..), HasType (..), WfSig)
import Data.Kind (Type)
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | In this fragment the usage derivation has the type of the typing derivation.
lambdaTypeMatches ::
    foreach (g :: List Entry) (e :: Expr) ->
    LambdaUsage allowMany g e a d ->
    HasType sig g e b ->
    a :~: b
lambdaTypeMatches _ (EVar _) (LUVar l) (TyVar r) = case lookupEntryUnique l r of
    Refl -> Refl
lambdaTypeMatches _ (EVar _) (LUVar l) (TyVarR r) = case lookupEntryUnique l r of {}
lambdaTypeMatches _ (EVar _) (LUVar l) (TyVarTR r) = case lookupEntryUnique l r of {}
lambdaTypeMatches g (ELam _ _ a b) (LULam _ _ db _) (TyLam _ _ tb _) =
    case lambdaTypeMatches (ETerm a : g) b db tb of Refl -> Refl
lambdaTypeMatches g (EApp f _) (LUApp _ _ df _) (TyApp tf _) =
    case lambdaTypeMatches g f df tf of Refl -> Refl
lambdaTypeMatches g (EApp f _) (LUApp _ _ df _) (TyAppR tf _) = case lambdaTypeMatches g f df tf of {}

-- | The closed arrow annotation determines its usage coefficient.
sameLambdaMultiplicity ::
    LambdaMultiplicity allowMany mp p ->
    LambdaMultiplicity allowMany mp q ->
    p :~: q
sameLambdaMultiplicity LambdaOne LambdaOne = Refl
sameLambdaMultiplicity LambdaMany LambdaMany = Refl

-- | A typed reduct in the ordinary lambda fragment within the original usage budget.
type LambdaStepResult :: Bool -> Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data LambdaStepResult allowMany sig g e a bound where
    LambdaStepResult ::
        HasType sig g e a ->
        LambdaUsage allowMany g e a d ->
        SubCtx d bound ->
        LambdaStepResult allowMany sig g e a bound

{- Note [Reduction in the ordinary lambda fragment]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An ordinary lambda is a value. In an application the function can step,
or an ordinary lambda can consume its argument in a beta step. The other
application rules need a retained lambda, a cast, or a sub-multiplicity
or size coercion at the head. None of those heads has a LambdaUsage
derivation. Match the impossible head directly in each of those rules.
-}

-- | Preserve the ordinary lambda derivation and its usage bound across a Core step.
preserveLambdaStep ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfSig sig ->
    HasType sig g e a ->
    LambdaUsage allowMany g e a d ->
    Step sig g e e' ->
    LambdaStepResult allowMany sig g e' a d
preserveLambdaStep _ _ (EVar _) _ _ _ step = case step of {}
preserveLambdaStep _ _ (ELam _ _ _ _) _ _ _ step = case step of {}
preserveLambdaStep sig g (EApp (ELam mode mult dom body) arg) wf typed (LUApp p grade df da) SBeta =
    case (typed, df) of
        (TyApp (TyLam _ _ tb fresh) ta, LULam _ binderGrade db use) ->
            case sameLambdaMultiplicity grade binderGrade of
                Refl -> case lambdaTypeMatches (ETerm dom : g) body db tb of
                    Refl -> case preserveLambdaBeta sig g dom body arg p fresh ta db use da of
                        LambdaBetaResult certificate _ below ->
                            let reduct = preserveOpen sig g wf (EApp (ELam mode mult dom body) arg) typed SBeta
                             in LambdaStepResult reduct certificate below
        (TyAppR tf _, _) -> case lambdaTypeMatches g (ELam mode mult dom body) df tf of {}
preserveLambdaStep sig g (EApp f a) wf typed (LUApp p mult df da) (SAppL step) = case typed of
    TyApp tf ta -> case lambdaTypeMatches g f df tf of
        Refl -> case preserveLambdaStep sig g f wf tf df step of
            LambdaStepResult tf' df' below -> case sameLenR (typedUsageLen (lambdaTypedUsage g a da)) of
                Is grade ->
                    LambdaStepResult (TyApp tf' ta) (LUApp p mult df' da) (subCtxAdd below (subCtxRefl (scaleCtx p grade)))
    TyAppR tf _ -> case lambdaTypeMatches g f df tf of {}
preserveLambdaStep _ _ _ _ _ (LUApp _ _ f _) SBetaR = case f of {}
preserveLambdaStep _ _ _ _ _ (LUApp _ _ f _) (SSubMultAppOne _) = case f of {}
preserveLambdaStep _ _ _ _ _ (LUApp _ _ f _) (SSubMultAppArr _) = case f of {}
preserveLambdaStep _ _ _ _ _ (LUApp _ _ f _) (SSubMultAppPi _) = case f of {}
preserveLambdaStep _ _ _ _ _ (LUApp _ _ f _) SPushRApp = case f of {}
preserveLambdaStep _ _ _ _ _ (LUApp _ _ f _) SPushRAppR = case f of {}
preserveLambdaStep _ _ _ _ _ (LUApp _ _ f _) (SPushRAppSM _ _) = case f of {}
preserveLambdaStep _ _ _ _ _ (LUApp _ _ f _) (SPushRAppCS _) = case f of {}
preserveLambdaStep _ _ _ _ _ (LUApp _ _ f _) (SCoerceSizeAppFun _) = case f of {}

-- | Preserve the ordinary lambda derivation and its usage bound through a Core trace.
preserveLambdaSteps ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfSig sig ->
    HasType sig g e a ->
    LambdaUsage allowMany g e a d ->
    StepsTo sig g e e' ->
    LambdaStepResult allowMany sig g e' a d
preserveLambdaSteps _ g e _ typed certificate StarRefl =
    case sameLenR (typedUsageLen (lambdaTypedUsage g e certificate)) of
        Is grade -> LambdaStepResult typed certificate (subCtxRefl grade)
preserveLambdaSteps sig g e wf typed certificate (StarStep step rest) =
    case preserveLambdaStep sig g e wf typed certificate step of
        LambdaStepResult typed' certificate' first -> case stepTarget sig g e step of
            Is mid -> case preserveLambdaSteps sig g mid wf typed' certificate' rest of
                LambdaStepResult typed'' certificate'' remaining ->
                    LambdaStepResult typed'' certificate'' (subCtxTrans remaining first)

-- | The usage and ordinary typing derivations agree on a batch's result type.
lambdaChainTypeMatches ::
    foreach (g :: List Entry) (e :: Expr) ->
    LambdaChain g e a d ->
    HasType sig g e b ->
    a :~: b
lambdaChainTypeMatches g e (LambdaEntry entry) typed = lambdaTypeMatches g e entry typed
lambdaChainTypeMatches g (ELet TMultMany a _ body) (LambdaLet _ db _) (TyLet _ _ _ tb _ _) =
    case lambdaChainTypeMatches (ETerm a : g) body db tb of Refl -> Refl

-- | The typed reduct of a batch, within the original typed usage budget.
type LambdaChainResult :: Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data LambdaChainResult sig g e a bound where
    LambdaChainResult ::
        HasType sig g e a ->
        LambdaChain g e a d ->
        SubCtx d bound ->
        LambdaChainResult sig g e a bound

-- | Preserve the actual let typing and usage derivations across a batch step.
preserveLambdaChainStep ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfSig sig ->
    HasType sig g e a ->
    LambdaChain g e a d ->
    Step sig g e e' ->
    LambdaChainResult sig g e' a d
preserveLambdaChainStep sig g e wf typed (LambdaEntry entry) step =
    case preserveLambdaStep sig g e wf typed entry step of
        LambdaStepResult typed' entry' below -> LambdaChainResult typed' (LambdaEntry entry') below
preserveLambdaChainStep sig g (ELet TMultMany a rhs body) wf typed (LambdaLet dr db use) SLet =
    case typed of
        TyLet _ _ tr tb fresh _ -> case lambdaTypeMatches g rhs dr tr of
            Refl -> case lambdaChainTypeMatches (ETerm a : g) body db tb of
                Refl -> case cutLambdaChain sig g a body rhs fresh tr db use dr of
                    LambdaChainCut _ reduct below ->
                        LambdaChainResult (preserveOpen sig g wf (ELet TMultMany a rhs body) typed SLet) reduct below

-- | Preserve the batch budget through the outer lets and the resulting lambda trace.
preserveLambdaChainSteps ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfSig sig ->
    HasType sig g e a ->
    LambdaChain g e a d ->
    StepsTo sig g e e' ->
    LambdaChainResult sig g e' a d
preserveLambdaChainSteps _ g e _ typed certificate StarRefl =
    case sameLenR (typedUsageLen (lambdaChainTyped g e certificate)) of
        Is grade -> LambdaChainResult typed certificate (subCtxRefl grade)
preserveLambdaChainSteps sig g e wf typed certificate (StarStep step rest) =
    case preserveLambdaChainStep sig g e wf typed certificate step of
        LambdaChainResult typed' certificate' first -> case stepTarget sig g e step of
            Is mid -> case preserveLambdaChainSteps sig g mid wf typed' certificate' rest of
                LambdaChainResult typed'' certificate'' remaining ->
                    LambdaChainResult typed'' certificate'' (subCtxTrans remaining first)
