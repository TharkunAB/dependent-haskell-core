{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Agreement between checked linear usage and pure lambda occurrence counts.
module DHCore.Dep.Linear.Tier (
    LambdaMultiplicity (..),
    LambdaUsage (..),
    checkLambdaUsage,
    OneLambda,
    checkOneLambda,
    LambdaProjection,
    oneLambdaUsage,
    oneLambdaInBCI,
    checkLambdaPort,
    checkLambdaPortOne,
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
    uScale (..),
 )
import DHCore.Dep.Linear.TypedUsage (MultOfTy (..), TypedUsageOk (..), typedUsageLen)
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
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Syntax (Expr (..), MatchFlag (..), Ty (..), lowerTy (..))
import DHCore.Dep.Typing (Entry (..), LookupEntry (..))
import Data.Kind (Type)
import Data.Logic.Hilbert.Dependent (PTerm, Tier (..))
import Data.Nat.Dependent (Nat (..), eqNat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A closed ordinary arrow multiplicity. The index controls whether Many is admitted.
type LambdaMultiplicity :: Bool -> Ty -> Mult -> Type
data LambdaMultiplicity allowMany mp p where
    LambdaOne :: LambdaMultiplicity allowMany TMultOne MOne
    LambdaMany :: LambdaMultiplicity True TMultMany MMany

-- | Typed usage for the ordinary variable, lambda and application fragment.
type LambdaUsage :: Bool -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data LambdaUsage allowMany g e t d where
    LUVar :: LookupEntry g x (ETerm a) -> LambdaUsage allowMany g (EVar x) a (singleCtx g x)
    LULam ::
        forall allowMany g e t d mode mp a body r use.
        foreach (p :: Mult) ->
        (e ~ ELam mode mp a body, t ~ TArr mode (TTm (EMatch Unmatchable)) mp a (lowerTy r)) =>
        LambdaMultiplicity allowMany mp p ->
        LambdaUsage allowMany (ETerm a : g) body r (use : d) ->
        SubUsage use (UMult p) ->
        LambdaUsage allowMany g e t d
    LUApp ::
        forall allowMany g e t d f mode mf mp a arg df da.
        foreach (p :: Mult) ->
        (e ~ EApp f arg, d ~ addCtx df (scaleCtx p da)) =>
        LambdaMultiplicity allowMany mp p ->
        LambdaUsage allowMany g f (TArr mode mf mp a t) df ->
        LambdaUsage allowMany g arg a da ->
        LambdaUsage allowMany g e t d

-- | The fragment in which every ordinary arrow has multiplicity One.
type OneLambda :: List Entry -> Expr -> Ty -> UsageCtx -> Type
type OneLambda = LambdaUsage False

-- | Admit the exact closed multiplicity constructor selected by typed usage.
selectLambdaMultiplicity ::
    foreach (allowMany :: Bool) ->
    MultOfTy depth mp p ->
    Maybe (LambdaMultiplicity allowMany mp p)
selectLambdaMultiplicity _ MOOne = Just LambdaOne
selectLambdaMultiplicity True MOMany = Just LambdaMany
selectLambdaMultiplicity _ _ = Nothing

-- | Select ordinary lambdas and applications from a checked usage derivation.
checkLambdaUsage ::
    foreach (allowMany :: Bool) ->
    TypedUsageOk sig g e a d ->
    Maybe (LambdaUsage allowMany g e a d)
checkLambdaUsage _ (TUOVar _ _ at) = Just (LUVar at)
checkLambdaUsage allowMany (TUOLam (Is p) mult body use) =
    case selectLambdaMultiplicity allowMany mult of
        Nothing -> Nothing
        Just allowed -> case checkLambdaUsage allowMany body of
            Just checked -> Just (LULam p allowed checked use)
            Nothing -> Nothing
checkLambdaUsage allowMany (TUOApp (Is p) mult f a) =
    case selectLambdaMultiplicity allowMany mult of
        Nothing -> Nothing
        Just allowed -> case checkLambdaUsage allowMany f of
            Nothing -> Nothing
            Just cf -> case checkLambdaUsage allowMany a of
                Nothing -> Nothing
                Just ca -> Just (LUApp p allowed cf ca)
checkLambdaUsage _ _ = Nothing

-- | Select the One specialization for exact occurrence counts.
checkOneLambda :: TypedUsageOk sig g e a d -> Maybe (OneLambda g e a d)
checkOneLambda = checkLambdaUsage False

-- | The erased term and the existing lambda encoding used for tier certification.
type LambdaProjection :: Sig -> Expr -> PTerm
type LambdaProjection sig e = ltermToPTerm (rtermToLam sig (eraseTerm e))

-- | Recover the length of the fragment's usage context.
lambdaUsageLen :: foreach (g :: List Entry) (e :: Expr) -> LambdaUsage allowMany g e t d -> SameLen g d
lambdaUsageLen g (EVar x) (LUVar _) = singleCtxLen g x
lambdaUsageLen g (ELam _ _ a b) (LULam _ _ body _) = case lambdaUsageLen (ETerm a : g) b body of
    SameLenCons _ _ l -> l
lambdaUsageLen g (EApp f a) (LUApp p _ cf ca) =
    addCtxLen (lambdaUsageLen g f cf) (scaleCtxLen p (lambdaUsageLen g a ca))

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

scaleAbsent :: foreach (m :: Mult) -> uScale m UZero :~: UZero
scaleAbsent MOne = Refl
scaleAbsent MMany = Refl
scaleAbsent (MVar _) = Refl
scaleAbsent (MMul _ _) = Refl

-- A non-One application can preserve counts only when the chosen port is absent from its operand.
checkAbsentOperandScale ::
    foreach (m :: Mult) (x :: Nat) ->
    SameLen g d ->
    Maybe (usageAt x (scaleCtx m d) :~: usageAt x d)
checkAbsentOperandScale _ _ SameLenNil = Just Refl
checkAbsentOperandScale m Zero (SameLenCons _ UZero _) = case scaleAbsent m of Refl -> Just Refl
checkAbsentOperandScale _ Zero (SameLenCons _ _ _) = Nothing
checkAbsentOperandScale m (Succ x) (SameLenCons _ _ l) = checkAbsentOperandScale m x l

checkOperandScale ::
    foreach (m :: Mult) (x :: Nat) ->
    SameLen g d ->
    Maybe (usageAt x (scaleCtx m d) :~: usageAt x d)
checkOperandScale MOne x l = Just (usageAtScaleOne x l)
checkOperandScale m x l = checkAbsentOperandScale m x l

appUsage ::
    foreach (sig :: Sig) (m :: Mult) (x :: Nat) (f :: Expr) (a :: Expr) ->
    SameLen g df ->
    SameLen g da ->
    usageAt x (scaleCtx m da) :~: usageAt x da ->
    usageAt x df :~: countUsage (countFreeP x (LambdaProjection sig f)) ->
    usageAt x da :~: countUsage (countFreeP x (LambdaProjection sig a)) ->
    usageAt x (addCtx df (scaleCtx m da)) :~: countUsage (countFreeP x (LambdaProjection sig (EApp f a)))
appUsage sig m x f a lf la Refl Refl Refl =
    case usageAtAdd x (sameLenTrans (sameLenSym lf) (scaleCtxLen m la)) of
        Refl -> case countUsageAdd
            (countFreeP x (ltermToPTerm (rtermToLam sig (eraseTerm f))))
            (countFreeP x (ltermToPTerm (rtermToLam sig (eraseTerm a)))) of
            Refl -> Refl

-- | Each slot's checked usage is the saturated count in the actual lambda projection.
oneLambdaUsage ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) (e :: Expr) ->
    OneLambda g e t d ->
    usageAt x d :~: countUsage (countFreeP x (LambdaProjection sig e))
oneLambdaUsage _ g x (EVar v) (LUVar at) = usageAtSingle g x v at
oneLambdaUsage sig g x (ELam _ _ a b) (LULam _ LambdaOne body _) = case lambdaUsageLen (ETerm a : g) b body of
    SameLenCons _ _ _ -> oneLambdaUsage sig (ETerm a : g) (Succ x) b body
oneLambdaUsage sig g x (EApp f a) (LUApp _ LambdaOne cf ca) =
    let lf = lambdaUsageLen g f cf
        la = lambdaUsageLen g a ca
     in appUsage
            sig
            MOne
            x
            f
            a
            lf
            la
            (usageAtScaleOne x la)
            (oneLambdaUsage sig g x f cf)
            (oneLambdaUsage sig g x a ca)

-- | In this fragment every One lambda binder occurs exactly once after erasure.
oneLambdaInBCI ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    OneLambda g e t d ->
    InTier TierBCI (LambdaProjection sig e)
oneLambdaInBCI _ _ (EVar _) (LUVar _) = ITVar
oneLambdaInBCI sig g (ELam _ _ a b) (LULam _ LambdaOne body use) = case oneLambdaUsage sig (ETerm a : g) Zero b body of
    Refl -> case countUsageOne (countFreeP Zero (ltermToPTerm (rtermToLam sig (eraseTerm b)))) use of
        Refl -> ITLam BO_BCI (oneLambdaInBCI sig (ETerm a : g) b body)
oneLambdaInBCI sig g (EApp f a) (LUApp _ LambdaOne cf ca) = ITApp (oneLambdaInBCI sig g f cf) (oneLambdaInBCI sig g a ca)

{- | Check count agreement for one port in the ordinary lambda fragment.
An argument scaled by a multiplicity other than One must leave this port unused.
-}
checkLambdaPort ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) (e :: Expr) ->
    TypedUsageOk sig g e t d ->
    Maybe (usageAt x d :~: countUsage (countFreeP x (LambdaProjection sig e)))
checkLambdaPort _ g x (EVar v) (TUOVar _ _ at) = Just (usageAtSingle g x v at)
checkLambdaPort sig g x (ELam _ _ a b) (TUOLam _ _ body _) = case typedUsageLen body of
    SameLenCons _ _ _ -> checkLambdaPort sig (ETerm a : g) (Succ x) b body
checkLambdaPort sig g x (EApp f a) (TUOApp (Is m) _ df da) =
    let lf = typedUsageLen df
        la = typedUsageLen da
     in case checkOperandScale m x la of
            Nothing -> Nothing
            Just scale -> case checkLambdaPort sig g x f df of
                Nothing -> Nothing
                Just pf -> case checkLambdaPort sig g x a da of
                    Nothing -> Nothing
                    Just pa -> Just (appUsage sig m x f a lf la scale pf pa)
checkLambdaPort _ _ _ _ _ = Nothing

-- | A checked One premise certifies exactly one occurrence of the chosen port.
checkLambdaPortOne ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) (e :: Expr) ->
    TypedUsageOk sig g e t d ->
    SubUsage (usageAt x d) (UMult MOne) ->
    Maybe (countFreeP x (LambdaProjection sig e) :~: Succ Zero)
checkLambdaPortOne sig g x e d bound = case checkLambdaPort sig g x e d of
    Nothing -> Nothing
    Just Refl -> Just (countUsageOne (countFreeP x (ltermToPTerm (rtermToLam sig (eraseTerm e)))) bound)
