{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime and derivation-forcing tests for Slice 9f graded linearity
("DHCore.Dep.Linear").
-}
module DepLinear (linearTests) where

import DHCore.Dep.Check (CheckRoles (NoRoles), Checked (..), Stepped (..), checkClosed, stepOf, stepOfIn)
import DHCore.Dep.EraseThm.CallByNeed (Answer (..), NeedCtx (..), NeedCtxReady (..), NeedSoundResult (..), NeedStep (..), fillNeedCtx, needSound, needStepTarget)
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (RValue (..), eraseTerm (..))
import DHCore.Dep.Fresh (FreshTy (..), LetIndexOk (..), TypeUnusedE (TUVar), freshShiftedTy, letIndexDec)
import DHCore.Dep.Linear
import DHCore.Dep.Linear.Bridge (
    CheckedClosedLinear (..),
    checkLinearClosed,
    multToTy,
    tyToMult,
    tyToMultMultToTy,
 )
import DHCore.Dep.Linear.LambdaBeta (LambdaBetaResult (..), LambdaChain (..), checkLambdaChain, lambdaTypedUsage, preserveLambdaBeta)
import DHCore.Dep.Linear.LambdaStep (LambdaChainResult (..), LambdaStepResult (..), preserveLambdaChainStep, preserveLambdaChainSteps, preserveLambdaStep, preserveLambdaSteps)
import DHCore.Dep.Linear.Tier (LambdaMultiplicity (..), LambdaUsage (..), OneLambda, checkLambdaUsage)
import DHCore.Dep.Linear.TypedNeed (LetBodySpine (..), LiveNeedStep (..), NeedAppSpine (..), NeedBodyStep (..), NeedBodyUse (..), SpentOneBody (..), SpentOneLet (..), letBodySpineErases, matchNeedBodyType, preserveManyNeedSpineDeref, preserveNeedAppHeadDeref, preserveNeedAppLeft, preserveNeedBeta, preserveNeedCaseField, preserveNeedCaseLitScrut, preserveNeedCaseMatchM, preserveNeedCaseMatchScrut, preserveNeedCaseMatchU, preserveNeedCaseNullary, preserveNeedCaseRFields, preserveNeedCaseRNullary, preserveNeedCaseRScrut, preserveNeedCaseScrut, preserveNeedCaseSoloScrut, preserveNeedHeadDeref, preserveNeedIntAddLeft, preserveNeedIntAddRight, preserveNeedIntAddValues, preserveNeedLift, preserveNeedLiftApp, preserveNeedLiftInnerMany, preserveNeedLiftInnerOne, preserveNeedRetainedAppLeft, preserveNeedSpentLetBody, preserveNeedSpineDeref, preserveNeedSpineForce, preserveSpentNeedBodyBeta, replaceNeedHead (..), spentOneBodyNotDemanded, stepNeedBeta, stepNeedDeref, stepNeedLetBody)
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), Signed (..), eqPrimLit)
import DHCore.Dep.Prim.IntAdd (IntWidth (..))
import DHCore.Dep.PrimCase (validKeys (..))
import DHCore.Dep.Sig (AlgDecl (AlgInd), Con (..), Decl (..), FieldsOf (FieldsOfCons, FieldsOfNil), Is (..), Lookup (..), LookupAlg (LookupAlg), MultProd (MPOneL), Sig, Slot (..))
import DHCore.Dep.Step (Star (..), Step (..))
import DHCore.Dep.StrictFields (FieldsReady (..), LazySlot (LazyTm))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RCo (..), RetVis (..), SlotTag (..), SubMultCo (..), TermMode (..), Ty (..), lowerTy (..), shiftE (..), shiftTy (..), unmatchableTy)
import DHCore.Dep.Typing (AltsOk (..), AltsROk (..), CoHas (CRefl, CStep, CTrans), Entry (..), FieldMultsOk (FieldMultsCons, FieldMultsNil), HasKind (..), HasType (..), KArgs (KArgsCons, KArgsNil), KFields (KFieldsCons, KFieldsNil), LitBranches (..), LookupEntry (..), RuntimeType (..), SlotMultsOk (SlotMultsField, SlotMultsNil), SlotsOk (SlotsField, SlotsNil), SoloArmMult (SoloOne), WfDecls (WfDeclsNil))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2)

isJust :: Maybe a -> Bool
isJust (Just _) = True
isJust Nothing = False

isNothing :: Maybe a -> Bool
isNothing Nothing = True
isNothing (Just _) = False

-- | Linear swap expression @\p -> case p of MkLPair x y -> MkLPair y x@.
swapExpr :: Expr
swapExpr = ELam ModeP TMultOne pairTy (ECase TMultOne (EVar Zero) pairTy [ELam ModeP TMultOne natTy (ELam ModeP TMultOne natTy (mkPairE (EVar Zero) (EVar (Succ Zero))))])

-- | Unrestricted payload duplication from linear @Ur@.
urDupExpr :: Expr
urDupExpr = ELam ModeP TMultOne urTy (ECase TMultOne (EVar Zero) pairTy [ELam ModeP TMultMany natTy (mkPairE (EVar Zero) (EVar Zero))])

-- | Unrestricted payload drop from linear @Ur@.
urDropExpr :: Expr
urDropExpr = ELam ModeP TMultOne urTy (ECase TMultOne (EVar Zero) unitTy [ELam ModeP TMultMany natTy mkUnitE])

-- | Linear @LVec@ cons expression.
lvecConsExpr :: Expr
lvecConsExpr = ELam ModeP TMultOne natTy (ELam ModeP TMultOne lvecTy (mkLVConsE (TPro dNat Zero [] []) (EVar (Succ Zero)) (EVar Zero)))

-- | Multiplicity-polymorphic application @\f x -> f x@.
polyAppExpr :: Expr
polyAppExpr = ELam ModeP TMultOne (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) natTy natTy) (ELam ModeP (TVar Zero) natTy (EApp (EVar (Succ Zero)) (EVar Zero)))

-- | Linear @Region@ consumer @\r -> case r of MkRegion n -> n@.
regionUseExpr :: Expr
regionUseExpr = ELam ModeP TMultOne regionTy (ECase TMultOne (EVar Zero) natTy [ELam ModeP TMultOne natTy (EVar Zero)])

-- | Force call-by-name usage preservation on @(\x -> x) Z --> Z@.
testCbnUsageStep :: Bool
testCbnUsageStep =
    let srcOk :: UsageOk LinTestSig [] linAppIdExpr (LCon dNat) []
        srcOk = UApp (Is MOne) linIdOk (UCon (LThere (LThere LHere)) LHere (FUsNil (Is [])))
     in case usageStep [] linAppIdExpr SBeta srcOk of
            UsageStepResult _ (UCon _ LHere (FUsNil (Is []))) SCNil -> True

-- | The closed type of the function captured by the beta argument.
oneBetaArrow :: Ty
oneBetaArrow = TArr ModeP (TTm (EMatch Unmatchable)) TMultOne TMatchability TMatchability

-- | Introduce one binder and pass it to the outer function.
oneBetaBody :: Expr
oneBetaBody = ELam ModeP TMultOne TMatchability (EApp (EVar (Succ Zero)) (EVar Zero))

-- | The argument captures the outer function. Substitution crosses another lambda.
testOpenOneBeta :: Bool
testOpenOneBeta =
    let typedArg :: HasType [] [ETerm oneBetaArrow] oneBetaBody oneBetaArrow
        typedArg =
            TyLam KMultOne KMatchability (TyApp (TyVar (EThere EHere)) (TyVar EHere))
                (FreshTyFlag Zero TMatchability Refl)
        bodyUsage :: OneLambda [ETerm oneBetaArrow, ETerm oneBetaArrow] oneBetaBody oneBetaArrow [UMult MOne, UZero]
        bodyUsage = LULam MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (SUMult SMRefl)
        argUsage :: OneLambda [ETerm oneBetaArrow] oneBetaBody oneBetaArrow [UMult MOne]
        argUsage = LULam MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (SUMult SMRefl)
     in case preserveLambdaBeta [] [ETerm oneBetaArrow] oneBetaArrow oneBetaBody oneBetaBody MOne
            (FreshTyFlag Zero oneBetaArrow Refl) typedArg bodyUsage (SUMult SMRefl) argUsage of
            LambdaBetaResult
                _
                (TUOLam _ MOOne (TUOApp _ MOOne (TUOLam _ MOOne (TUOApp _ MOOne (TUOVar _ _ (EThere (EThere EHere))) (TUOVar _ _ EHere)) _) (TUOVar _ _ EHere)) _)
                (SCCons (UMult MOne) (UMult MOne) _ SCNil) -> True
            LambdaBetaResult _ _ _ -> False

-- | A beta redex in function position, applied to another free variable.
oneTraceSource :: Expr
oneTraceSource =
    EApp
        (EApp (ELam ModeP TMultOne oneBetaArrow oneBetaBody) (EVar (Succ Zero)))
        (EVar Zero)

-- | Use an actual left application step and beta step in an open context.
testOpenOneTrace :: Bool
testOpenOneTrace =
    let sourceTyping :: HasType [] [ETerm TMatchability, ETerm oneBetaArrow] oneTraceSource TMatchability
        sourceTyping =
            TyApp
                ( TyApp
                    ( TyLam KMultOne
                        (KArr (KTm TyMatch Refl) KMultOne KMatchability KMatchability)
                        ( TyLam KMultOne KMatchability (TyApp (TyVar (EThere EHere)) (TyVar EHere))
                            (FreshTyFlag Zero TMatchability Refl)
                        )
                        (FreshTyFlag Zero oneBetaArrow Refl)
                    )
                    (TyVar (EThere EHere))
                )
                (TyVar EHere)
        sourceUsage :: OneLambda [ETerm TMatchability, ETerm oneBetaArrow] oneTraceSource TMatchability [UMult MOne, UMult MOne]
        sourceUsage =
            LUApp MOne LambdaOne
                ( LUApp MOne LambdaOne
                    (LULam MOne LambdaOne (LULam MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (SUMult SMRefl)) (SUMult SMRefl))
                    (LUVar (EThere EHere))
                )
                (LUVar EHere)
     in case preserveLambdaSteps [] [ETerm TMatchability, ETerm oneBetaArrow] oneTraceSource
            WfDeclsNil sourceTyping sourceUsage (StarStep (SAppL SBeta) (StarStep SBeta StarRefl)) of
            LambdaStepResult (TyApp (TyVar (EThere EHere)) (TyVar EHere))
                (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere))
                (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) -> True
            LambdaStepResult _ _ _ -> False

-- | Apply a Many lambda that uses the first capture and discards the second.
manyDropSource :: Expr
manyDropSource = EApp (ELam ModeP TMultMany TMatchability (EVar (Succ Zero))) (EVar (Succ Zero))

-- | The discarded argument has zero usage after beta and Many in the input bound.
testOpenManyDrop :: Bool
testOpenManyDrop =
    let sourceTyping :: HasType [] [ETerm TMatchability, ETerm TMatchability] manyDropSource TMatchability
        sourceTyping =
            TyApp
                (TyLam KMultMany KMatchability (TyVar (EThere EHere)) (FreshTyFlag Zero TMatchability Refl))
                (TyVar (EThere EHere))
        sourceUsage :: LambdaUsage True [ETerm TMatchability, ETerm TMatchability] manyDropSource TMatchability [UMult MOne, UMult MMany]
        sourceUsage =
            LUApp MMany LambdaMany
                (LULam MMany LambdaMany (LUVar (EThere EHere)) (SUZeroMany SMRefl))
                (LUVar (EThere EHere))
     in case preserveLambdaStep [] [ETerm TMatchability, ETerm TMatchability] manyDropSource WfDeclsNil sourceTyping sourceUsage SBeta of
            LambdaStepResult (TyVar EHere) (LUVar EHere)
                (SCCons (UMult MOne) (UMult MOne) _ (SCCons UZero (UMult MMany) (SUZeroMany _) SCNil)) -> True
            LambdaStepResult _ _ _ -> False

-- | Allocate an open One argument and preserve its exact grade.
testOpenOneNeedAllocation :: Bool
testOpenOneNeedAllocation =
    let sourceTyping :: HasType [] [ETerm TMatchability] (EApp (ELam ModeP TMultOne TMatchability (EVar Zero)) (EVar Zero)) TMatchability
        sourceTyping =
            TyApp (TyLam KMultOne KMatchability (TyVar EHere) (FreshTyFlag Zero TMatchability Refl)) (TyVar EHere)
        sourceUsage :: TypedUsageOk [] [ETerm TMatchability] (EApp (ELam ModeP TMultOne TMatchability (EVar Zero)) (EVar Zero)) TMatchability [UMult MOne]
        sourceUsage =
            TUOApp
                (Is MOne)
                MOOne
                (TUOLam (Is MOne) MOOne (TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere) (SUMult SMRefl))
                (TUOVar (Is [ETerm TMatchability]) (Is Zero) EHere)
     in case letIndexDec TMultOne (EVar Zero) of
            Just index -> case preserveNeedBeta sourceTyping sourceUsage index of
                (TyLet KMultOne _ (TyVar EHere) (TyVar EHere) _ _, TUOLet (Is MOne) MOOne _ _ _ _, step) ->
                    case needStepTarget (RApp (RLam (RVar Zero)) (RVar Zero)) step of
                        Is target -> target == RLet (RVar Zero) (RVar Zero)
                _ -> False
            Nothing -> False

{- | Allocate even when a Many lambda ignores its argument. Both free slots
keep their original grades, and the argument stays in the runtime heap.
-}
testOpenManyNeedAllocation :: Bool
testOpenManyNeedAllocation =
    let sourceTyping :: HasType [] [ETerm TMatchability, ETerm TMatchability] manyDropSource TMatchability
        sourceTyping =
            TyApp
                (TyLam KMultMany KMatchability (TyVar (EThere EHere)) (FreshTyFlag Zero TMatchability Refl))
                (TyVar (EThere EHere))
        sourceUsage :: LambdaUsage True [ETerm TMatchability, ETerm TMatchability] manyDropSource TMatchability [UMult MOne, UMult MMany]
        sourceUsage =
            LUApp
                MMany
                LambdaMany
                (LULam MMany LambdaMany (LUVar (EThere EHere)) (SUZeroMany SMRefl))
                (LUVar (EThere EHere))
     in case preserveNeedBeta sourceTyping (lambdaTypedUsage [ETerm TMatchability, ETerm TMatchability] manyDropSource sourceUsage) LetIndexMany of
            (TyLet KMultMany _ (TyVar (EThere EHere)) (TyVar (EThere EHere)) _ LetIndexMany, TUOLet (Is MMany) MOMany _ _ _ _, step) ->
                case needStepTarget (RApp (RLam (RVar (Succ Zero))) (RVar (Succ Zero))) step of
                    Is target -> target == RLet (RVar (Succ Zero)) (RVar (Succ Zero))
            _ -> False

-- | Allocate an ignored Many argument while returning the open function.
needAllocateOpenFunction ::
    foreach (arrow :: Ty) ->
    shiftTy Zero arrow :~: arrow ->
    lowerTy arrow :~: arrow ->
    LiveNeedStep
        []
        [ETerm arrow, ETerm TMatchability, ETerm TMatchability]
        (EApp (ELam ModeP TMultMany TMatchability (EVar (Succ Zero))) (EVar (Succ Zero)))
        (ELet TMultMany TMatchability (EVar (Succ Zero)) (EVar (Succ Zero)))
        arrow
        [UMult MOne, UMult MMany, UZero]
needAllocateOpenFunction arrow Refl Refl =
    case preserveNeedBeta
        (TyApp (TyLam KMultMany KMatchability (TyVar (EThere EHere)) (freshShiftedTy Zero arrow)) (TyVar (EThere EHere)))
        ( TUOApp
            (Is MMany)
            MOMany
            ( TUOLam
                (Is MMany)
                MOMany
                (TUOVar (Is [ETerm TMatchability, ETerm arrow, ETerm TMatchability, ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere))
                (SUZeroMany SMRefl)
            )
            (TUOVar (Is [ETerm arrow, ETerm TMatchability, ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere))
        )
        LetIndexMany of
        (typed, used, step) -> LiveNeedStep typed used (subCtxRefl [UMult MOne, UMult MMany, UZero]) step

-- | Both application rules keep the original argument and float it once.
testOpenNeedAppLeft :: Bool
testOpenNeedAppLeft =
    checkLift @TMatchability
        [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne TMatchability TMatchability), ETerm TMatchability, ETerm TMatchability]
        ( preserveNeedAppLeft
            MOne
            MOOne
            (TyVar (EThere (EThere EHere)))
            (TUOVar (Is [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne TMatchability TMatchability), ETerm TMatchability, ETerm TMatchability]) (Is (Succ (Succ Zero))) (EThere (EThere EHere)))
            (needAllocateOpenFunction (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne TMatchability TMatchability) Refl Refl)
        )
        && checkLift @(TCoArr (TVar (Succ (Succ Zero))) (TVar (Succ (Succ Zero))) TMatchability)
            [ETerm (TPi ModeP Required TMultOne TMatchability (TCoArr (TVar Zero) (TVar Zero) TMatchability)), ETerm TMatchability, ETerm TMatchability]
            ( preserveNeedRetainedAppLeft
                MOne
                MOOne
                (TyVar (EThere (EThere EHere)))
                (TUOVar (Is [ETerm (TPi ModeP Required TMultOne TMatchability (TCoArr (TVar Zero) (TVar Zero) TMatchability)), ETerm TMatchability, ETerm TMatchability]) (Is (Succ (Succ Zero))) (EThere (EThere EHere)))
                (needAllocateOpenFunction (TPi ModeP Required TMultOne TMatchability (TCoArr (TVar Zero) (TVar Zero) TMatchability)) Refl Refl)
            )
  where
    checkLift ::
        forall result.
        foreach (g :: List Entry) ->
        LiveNeedStep
            []
            g
            (EApp (EApp (ELam ModeP TMultMany TMatchability (EVar (Succ Zero))) (EVar (Succ Zero))) (EVar (Succ (Succ Zero))))
            (EApp (ELet TMultMany TMatchability (EVar (Succ Zero)) (EVar (Succ Zero))) (EVar (Succ (Succ Zero))))
            result
            [UMult MOne, UMult MMany, UMult MOne] ->
        Bool
    checkLift g original@(LiveNeedStep typing usage oldBudget _) =
        check original
            && case preserveNeedLiftApp
                []
                g
                TMultMany
                TMatchability
                (EVar (Succ Zero))
                (EVar (Succ Zero))
                (EVar (Succ (Succ Zero)))
                typing
                usage of
                Just (LiveNeedStep _ _ nextBudget step) ->
                    case subCtxTrans nextBudget oldBudget of
                        SCCons (UMult MOne) _ _ (SCCons (UMult MMany) _ _ (SCCons (UMult MOne) _ _ SCNil)) ->
                            case needStepTarget (RApp (RLet (RVar (Succ Zero)) (RVar (Succ Zero))) (RVar (Succ (Succ Zero)))) step of
                                Is target -> target == RLet (RVar (Succ Zero)) (RApp (RVar (Succ Zero)) (RVar (Succ (Succ (Succ Zero)))))
                        _ -> False
                Nothing -> False

    check ::
        forall result g.
        LiveNeedStep
            []
            g
            (EApp (EApp (ELam ModeP TMultMany TMatchability (EVar (Succ Zero))) (EVar (Succ Zero))) (EVar (Succ (Succ Zero))))
            (EApp (ELet TMultMany TMatchability (EVar (Succ Zero)) (EVar (Succ Zero))) (EVar (Succ (Succ Zero))))
            result
            [UMult MOne, UMult MMany, UMult MOne] ->
        Bool
    check (LiveNeedStep _ _ bound step) =
        case bound of
            SCCons (UMult MOne) _ _ (SCCons (UMult MMany) _ _ (SCCons (UMult MOne) _ _ SCNil)) ->
                case needStepTarget (RApp (RApp (RLam (RVar (Succ Zero))) (RVar (Succ Zero))) (RVar (Succ (Succ Zero)))) step of
                    Is target -> target == RApp (RLet (RVar (Succ Zero)) (RVar (Succ Zero))) (RVar (Succ (Succ Zero)))
            _ -> False

-- | A Many application preserves the One let's index constraint.
testNeedLiftManyApplication :: Bool
testNeedLiftManyApplication =
    case letIndexDec TMultOne (EVar Zero) of
        Nothing -> False
        Just index ->
            case preserveNeedLiftApp
                []
                [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability), ETerm TMatchability]
                TMultOne
                (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability)
                (EVar Zero)
                (EVar Zero)
                (EVar (Succ Zero))
                ( TyApp
                    ( TyLet
                        KMultOne
                        (KArr (KTm TyMatch Refl) KMultMany KMatchability KMatchability)
                        (TyVar EHere)
                        (TyVar EHere)
                        (FreshTyFlag Zero (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability) Refl)
                        index
                    )
                    (TyVar (EThere EHere))
                )
                ( TUOApp
                    (Is MMany)
                    MOMany
                    ( TUOLet
                        (Is MOne)
                        MOOne
                        (TUOVar (Is [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability), ETerm TMatchability]) (Is Zero) EHere)
                        (TUOVar (Is [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability), ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability), ETerm TMatchability]) (Is Zero) EHere)
                        (SUMult SMRefl)
                        (letIndexToTermVarOk MOOne index)
                    )
                    (TUOVar (Is [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability), ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere))
                ) of
                Just
                    ( LiveNeedStep
                            (TyLet KMultOne _ _ _ _ (LetIndexFresh _))
                            (TUOLet _ MOOne _ (TUOApp _ MOMany _ _) _ _)
                            (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil))
                            step
                        ) ->
                        case needStepTarget (RApp (RLet (RVar Zero) (RVar Zero)) (RVar (Succ Zero))) step of
                            Is target -> target == RLet (RVar Zero) (RApp (RVar Zero) (RVar (Succ (Succ Zero))))
                _ -> False

-- | Float a One let out of an application with a symbolic argument charge.
testNeedLiftSymbolicApplication :: Bool
testNeedLiftSymbolicApplication =
    case checkTypedUsage
        []
        [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) (TVar (Succ Zero)) TMatchability TMatchability), ETerm TMatchability, EType (KTy TMultiplicity)]
        (EApp (ELet TMultOne (TArr ModeP (TTm (EMatch Unmatchable)) (TVar (Succ (Succ Zero))) TMatchability TMatchability) (EVar Zero) (EVar Zero)) (EVar (Succ Zero)))
        typing of
        Just (CheckedTypedUsage _ usage) ->
            case preserveNeedLiftApp
                []
                [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) (TVar (Succ Zero)) TMatchability TMatchability), ETerm TMatchability, EType (KTy TMultiplicity)]
                TMultOne
                (TArr ModeP (TTm (EMatch Unmatchable)) (TVar (Succ (Succ Zero))) TMatchability TMatchability)
                (EVar Zero)
                (EVar Zero)
                (EVar (Succ Zero))
                typing
                usage of
                Just
                    ( LiveNeedStep
                            (TyLet KMultOne _ _ _ _ (LetIndexFresh _))
                            (TUOLet _ MOOne _ (TUOApp (Is (MVar Zero)) MOVar _ _) _ _)
                            (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult (MVar Zero)) (UMult (MVar Zero)) _ (SCCons UZero UZero _ SCNil)))
                            step
                        ) ->
                        case needStepTarget (RApp (RLet (RVar Zero) (RVar Zero)) (RVar (Succ Zero))) step of
                            Is (RLet (RVar Zero) (RApp (RVar Zero) (RVar (Succ (Succ Zero))))) -> True
                _ -> False
        Nothing -> False
  where
    typing ::
        HasType
            []
            [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) (TVar (Succ Zero)) TMatchability TMatchability), ETerm TMatchability, EType (KTy TMultiplicity)]
            (EApp (ELet TMultOne (TArr ModeP (TTm (EMatch Unmatchable)) (TVar (Succ (Succ Zero))) TMatchability TMatchability) (EVar Zero) (EVar Zero)) (EVar (Succ Zero)))
            TMatchability
    typing =
        TyApp
            ( TyLet
                KMultOne
                (KArr (KTm TyMatch Refl) (KVarT (EThere (EThere EHere))) KMatchability KMatchability)
                (TyVar EHere)
                (TyVar EHere)
                (freshShiftedTy Zero (TArr ModeP (TTm (EMatch Unmatchable)) (TVar (Succ (Succ Zero))) TMatchability TMatchability))
                (LetIndexFresh TUVar)
            )
            (TyVar (EThere EHere))

-- | Apply One identity to the closure that captures a free function.
type OpenOneNeedDerefSource = EApp (ELam ModeP TMultOne oneBetaArrow (EVar Zero)) oneBetaBody

{- | The value carries one free function. Dereference gives its entire
budget to the copy and leaves the original RHS as a spent heap cell.
-}
testOpenOneNeedDeref :: Bool
testOpenOneNeedDeref =
    let typedValue :: HasType [] [ETerm oneBetaArrow] oneBetaBody oneBetaArrow
        typedValue =
            TyLam
                KMultOne
                KMatchability
                (TyApp (TyVar (EThere EHere)) (TyVar EHere))
                (FreshTyFlag Zero TMatchability Refl)
        usedValue :: LambdaUsage True [ETerm oneBetaArrow] oneBetaBody oneBetaArrow [UMult MOne]
        usedValue = LULam MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (SUMult SMRefl)
        typed :: HasType [] [ETerm oneBetaArrow] OpenOneNeedDerefSource oneBetaArrow
        typed = TyApp (TyLam KMultOne (KArr (KTm TyMatch Refl) KMultOne KMatchability KMatchability) (TyVar EHere) (FreshTyFlag Zero oneBetaArrow Refl)) typedValue
        used :: TypedUsageOk [] [ETerm oneBetaArrow] OpenOneNeedDerefSource oneBetaArrow [UMult MOne]
        used =
            TUOApp
                (Is MOne)
                MOOne
                (TUOLam (Is MOne) MOOne (TUOVar (Is [ETerm oneBetaArrow, ETerm oneBetaArrow]) (Is Zero) EHere) (SUMult SMRefl))
                (lambdaTypedUsage [ETerm oneBetaArrow] oneBetaBody usedValue)
     in case letIndexDec TMultOne (EVar Zero) of
            Just index -> case preserveNeedBeta typed used index of
                (allocated, TUOLet _ MOOne rhsUsage _ _ _, NBeta) ->
                    case checkLambdaUsage True rhsUsage of
                        Just rhs -> case preserveNeedHeadDeref [] [ETerm oneBetaArrow] oneBetaArrow oneBetaBody allocated rhs RVLam of
                            (TUOLet _ MOOne _ _ _ _, SpentOneLet RVLam targetTyping@(TyLet KMultOne _ _ (TyLam KMultOne _ _ _) _ _) bodyUsage, step) ->
                                case lambdaTypedUsage [ETerm oneBetaArrow, ETerm oneBetaArrow] (shiftE Zero oneBetaBody) bodyUsage of
                                    TUOLam _ MOOne (TUOApp _ MOOne (TUOVar _ _ (EThere (EThere EHere))) (TUOVar _ _ EHere)) _ ->
                                        case needStepTarget (RLet (RLam (RApp (RVar (Succ Zero)) (RVar Zero))) (RVar Zero)) step of
                                            Is target ->
                                                target == RLet (RLam (RApp (RVar (Succ Zero)) (RVar Zero))) (RLam (RApp (RVar (Succ (Succ Zero))) (RVar Zero)))
                                                    && isNothing
                                                        (checkTypedUsage [] [ETerm oneBetaArrow] (ELet TMultOne oneBetaArrow oneBetaBody (shiftE Zero oneBetaBody)) targetTyping)
                                    _ -> False
                        Nothing -> False
                _ -> False
            Nothing -> False

-- | The operand in the let body refers to the other free variable.
openNeedOperand :: Expr
openNeedOperand = EVar (Succ (Succ Zero))

-- | Allocate a closure which uses a separate free function.
type OpenNeedAppSource = EApp (ELam ModeP TMultOne oneBetaArrow (EApp (EVar Zero) openNeedOperand)) oneBetaBody

-- | Both free slots keep One when the body dereferences its function.
testOpenOneNeedAppDeref :: Bool
testOpenOneNeedAppDeref =
    let typedValue :: HasType [] [ETerm oneBetaArrow, ETerm TMatchability] oneBetaBody oneBetaArrow
        typedValue = TyLam KMultOne KMatchability (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (FreshTyFlag Zero TMatchability Refl)
        usedValue :: LambdaUsage True [ETerm oneBetaArrow, ETerm TMatchability] oneBetaBody oneBetaArrow [UMult MOne, UZero]
        usedValue = LULam MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (SUMult SMRefl)
        usedBody :: LambdaUsage True [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm TMatchability] (EApp (EVar Zero) openNeedOperand) TMatchability [UMult MOne, UZero, UMult MOne]
        usedBody = LUApp MOne LambdaOne (LUVar EHere) (LUVar (EThere (EThere EHere)))
        typed :: HasType [] [ETerm oneBetaArrow, ETerm TMatchability] OpenNeedAppSource TMatchability
        typed =
            TyApp
                (TyLam KMultOne (KArr (KTm TyMatch Refl) KMultOne KMatchability KMatchability) (TyApp (TyVar EHere) (TyVar (EThere (EThere EHere)))) (FreshTyFlag Zero TMatchability Refl))
                typedValue
        used :: TypedUsageOk [] [ETerm oneBetaArrow, ETerm TMatchability] OpenNeedAppSource TMatchability [UMult MOne, UMult MOne]
        used =
            TUOApp
                (Is MOne)
                MOOne
                (TUOLam (Is MOne) MOOne (lambdaTypedUsage [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm TMatchability] (EApp (EVar Zero) openNeedOperand) usedBody) (SUMult SMRefl))
                (lambdaTypedUsage [ETerm oneBetaArrow, ETerm TMatchability] oneBetaBody usedValue)
     in case letIndexDec TMultOne (EApp (EVar Zero) openNeedOperand) of
            Just index -> case preserveNeedBeta typed used index of
                (allocated, TUOLet _ MOOne _ _ _ _, NBeta) ->
                    case preserveNeedAppHeadDeref [] [ETerm oneBetaArrow, ETerm TMatchability] oneBetaArrow oneBetaBody openNeedOperand allocated usedValue usedBody RVLam of
                        (TUOLet _ MOOne _ _ _ _, SpentOneLet RVLam targetTyping@(TyLet KMultOne _ _ (TyApp (TyLam KMultOne _ _ _) _) _ _) bodyUsage, step) ->
                            case lambdaTypedUsage [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm TMatchability] (EApp (shiftE Zero oneBetaBody) openNeedOperand) bodyUsage of
                                TUOApp _ MOOne (TUOLam _ MOOne (TUOApp _ MOOne (TUOVar _ _ (EThere (EThere EHere))) (TUOVar _ _ EHere)) _) (TUOVar _ _ (EThere (EThere EHere))) ->
                                    case needStepTarget (RLet (RLam (RApp (RVar (Succ Zero)) (RVar Zero))) (RApp (RVar Zero) (RVar (Succ (Succ Zero))))) step of
                                        Is target ->
                                            target == RLet (RLam (RApp (RVar (Succ Zero)) (RVar Zero))) (RApp (RLam (RApp (RVar (Succ (Succ Zero))) (RVar Zero))) (RVar (Succ (Succ Zero))))
                                                && isNothing
                                                    (checkTypedUsage [] [ETerm oneBetaArrow, ETerm TMatchability] (ELet TMultOne oneBetaArrow oneBetaBody (EApp (shiftE Zero oneBetaBody) openNeedOperand)) targetTyping)
                                _ -> False
                        _ -> False
            Nothing -> False

-- | The inner value returned after the captured function receives its argument.
needAnswerLambda :: Expr
needAnswerLambda =
    ELam
        ModeP
        TMultOne
        TMatchability
        (EApp (EApp (EVar (Succ (Succ Zero))) (EVar (Succ Zero))) (EVar Zero))

-- | The suspended value captures the free function k.
needAnswerValue :: Expr
needAnswerValue = ELam ModeP TMultOne TMatchability needAnswerLambda

-- | Allocate f and demand it as the function of f x.
needAnswerSource :: Expr
needAnswerSource = EApp (ELam ModeP TMultOne twoOneArrows (EApp (EVar Zero) openNeedOperand)) needAnswerValue

-- | The three actual lazy steps reach a nested answer with both free slots One.
testOpenNeedAnswer :: Bool
testOpenNeedAnswer =
    let valueUsage :: LambdaUsage True [ETerm twoOneArrows, ETerm TMatchability] needAnswerValue twoOneArrows [UMult MOne, UZero]
        valueUsage =
            LULam
                MOne
                LambdaOne
                ( LULam
                    MOne
                    LambdaOne
                    (LUApp MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere (EThere EHere))) (LUVar (EThere EHere))) (LUVar EHere))
                    (SUMult SMRefl)
                )
                (SUMult SMRefl)
        bodyUsage :: LambdaUsage True [ETerm twoOneArrows, ETerm twoOneArrows, ETerm TMatchability] (EApp (EVar Zero) openNeedOperand) oneBetaArrow [UMult MOne, UZero, UMult MOne]
        bodyUsage = LUApp MOne LambdaOne (LUVar EHere) (LUVar (EThere (EThere EHere)))
        valueTyping :: HasType [] [ETerm twoOneArrows, ETerm TMatchability] needAnswerValue twoOneArrows
        valueTyping =
            TyLam
                KMultOne
                KMatchability
                ( TyLam
                    KMultOne
                    KMatchability
                    (TyApp (TyApp (TyVar (EThere (EThere EHere))) (TyVar (EThere EHere))) (TyVar EHere))
                    (FreshTyFlag Zero TMatchability Refl)
                )
                (FreshTyFlag Zero oneBetaArrow Refl)
        sourceTyping :: HasType [] [ETerm twoOneArrows, ETerm TMatchability] needAnswerSource oneBetaArrow
        sourceTyping =
            TyApp
                ( TyLam
                    KMultOne
                    (KArr (KTm TyMatch Refl) KMultOne KMatchability (KArr (KTm TyMatch Refl) KMultOne KMatchability KMatchability))
                    (TyApp (TyVar EHere) (TyVar (EThere (EThere EHere))))
                    (FreshTyFlag Zero oneBetaArrow Refl)
                )
                valueTyping
        sourceUsage :: TypedUsageOk [] [ETerm twoOneArrows, ETerm TMatchability] needAnswerSource oneBetaArrow [UMult MOne, UMult MOne]
        sourceUsage =
            TUOApp
                (Is MOne)
                MOOne
                (TUOLam (Is MOne) MOOne (lambdaTypedUsage [ETerm twoOneArrows, ETerm twoOneArrows, ETerm TMatchability] (EApp (EVar Zero) openNeedOperand) bodyUsage) (SUMult SMRefl))
                (lambdaTypedUsage [ETerm twoOneArrows, ETerm TMatchability] needAnswerValue valueUsage)
     in case (letIndexDec TMultOne (EApp (EVar Zero) openNeedOperand), letIndexDec TMultOne (shiftE (Succ Zero) needAnswerLambda)) of
            (Just outerIndex, Just innerIndex) ->
                case preserveNeedBeta sourceTyping sourceUsage outerIndex of
                    (allocated, TUOLet _ MOOne _ _ _ _, step1) ->
                        case preserveNeedAppHeadDeref [] [ETerm twoOneArrows, ETerm TMatchability] twoOneArrows needAnswerValue openNeedOperand allocated valueUsage bodyUsage RVLam of
                            (_, spent, step2) ->
                                case preserveSpentNeedBodyBeta [] [ETerm twoOneArrows, ETerm TMatchability] twoOneArrows needAnswerValue ModeP TMultOne TMatchability (shiftE (Succ Zero) needAnswerLambda) openNeedOperand spent innerIndex of
                                    (SpentOneBody RVLam typedTarget (NeedBodyLive finalUse), step3) ->
                                        case ( typedUsageLen finalUse
                                             , needSound
                                                (eraseTerm needAnswerSource)
                                                (eraseTerm (ELet TMultOne twoOneArrows needAnswerValue (ELet TMultOne TMatchability openNeedOperand (shiftE (Succ Zero) needAnswerLambda))))
                                                (StarStep step1 (StarStep step2 (StarStep step3 StarRefl)))
                                                (AnsLet (AnsLet (AnsVal RVLam)))
                                             ) of
                                            (SameLenCons _ spentSlot (SameLenCons _ captured (SameLenCons _ argument SameLenNil)), NeedSoundResult _ RVLam _) ->
                                                spentSlot == UZero
                                                    && captured == UMult MOne
                                                    && argument == UMult MOne
                                                    && isNothing (checkTypedUsage [] [ETerm twoOneArrows, ETerm TMatchability] (ELet TMultOne twoOneArrows needAnswerValue (ELet TMultOne TMatchability openNeedOperand (shiftE (Succ Zero) needAnswerLambda))) typedTarget)
                                    _ -> False
            _ -> False

-- | The saved outer closure captures the first free function.
spentParentValue :: Expr
spentParentValue = ELam ModeP TMultOne TMatchability (EApp (EVar (Succ Zero)) (EVar Zero))

-- | The inner value contains the first capture and applies a second one.
spentChildValue :: Expr
spentChildValue =
    ELam
        ModeP
        TMultOne
        TMatchability
        (EApp (EVar (Succ (Succ Zero))) (EApp (EVar (Succ (Succ (Succ Zero)))) (EVar Zero)))

-- | A further dereference under a spent parent leaves both captures at One.
testNestedSpentNeedBody :: Bool
testNestedSpentNeedBody =
    case (letIndexDec TMultOne (EVar Zero), letIndexDec TMultOne (ELet TMultOne oneBetaArrow spentChildValue (shiftE Zero spentChildValue))) of
        (Just childIndex, Just targetIndex) ->
            case preserveNeedHeadDeref
                []
                [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm oneBetaArrow]
                oneBetaArrow
                spentChildValue
                (TyLet KMultOne arrowKind childTyping (TyVar EHere) (FreshTyFlag Zero oneBetaArrow Refl) childIndex)
                childUse
                RVLam of
                (_, SpentOneLet evaluated typedDeref usedDeref, childStep) ->
                    let childBody =
                            NeedBodyLive
                                ( lambdaTypedUsage
                                    [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm oneBetaArrow]
                                    (shiftE Zero spentChildValue)
                                    usedDeref
                                )
                        child ::
                            NeedBodyStep
                                []
                                [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm oneBetaArrow]
                                (ELet TMultOne oneBetaArrow spentChildValue (EVar Zero))
                                (ELet TMultOne oneBetaArrow spentChildValue (shiftE Zero spentChildValue))
                                oneBetaArrow
                                [UZero, UMult MOne, UMult MOne]
                        child =
                            NeedBodyStep
                                typedDeref
                                (NeedBodySpent (SpentOneBody evaluated typedDeref childBody))
                                (subCtxRefl [UZero, UMult MOne, UMult MOne])
                                childStep
                     in case preserveNeedSpentLetBody arrowKind parentTyping RVLam (FreshTyFlag Zero oneBetaArrow Refl) targetIndex child of
                            NeedBodyStep
                                typedTarget
                                used@(NeedBodySpent (SpentOneBody _ _ (NeedBodySpent (SpentOneBody _ _ (NeedBodyLive _)))))
                                (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                                step ->
                                    case needStepTarget (RLet (eraseTerm spentParentValue) (RLet (eraseTerm spentChildValue) (RVar Zero))) step of
                                        Is target ->
                                            target == RLet (eraseTerm spentParentValue) (RLet (eraseTerm spentChildValue) (eraseTerm (shiftE Zero spentChildValue)))
                                                && checkTarget
                                                    [ETerm oneBetaArrow, ETerm oneBetaArrow]
                                                    (ELet TMultOne oneBetaArrow spentParentValue (ELet TMultOne oneBetaArrow spentChildValue (shiftE Zero spentChildValue)))
                                                    typedTarget
                                                    used
                            _ -> False
        _ -> False
  where
    checkTarget ::
        foreach (g :: List Entry) (e :: Expr) ->
        HasType [] g e a ->
        NeedBodyUse [] g e a d ->
        Bool
    checkTarget g e typing used =
        isJust (matchNeedBodyType g e used typing)
            && isNothing (checkTypedUsage [] g e typing)
            && isNothing (matchNeedBodyType [] (EMatch Matchable) (NeedBodyLive (TUOMatch (Is []))) TyMatch)

    arrowKind :: HasKind sig g oneBetaArrow KType
    arrowKind = KArr (KTm TyMatch Refl) KMultOne KMatchability KMatchability
    parentTyping :: HasType [] [ETerm oneBetaArrow, ETerm oneBetaArrow] spentParentValue oneBetaArrow
    parentTyping = TyLam KMultOne KMatchability (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (FreshTyFlag Zero TMatchability Refl)
    childTyping :: HasType [] [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm oneBetaArrow] spentChildValue oneBetaArrow
    childTyping =
        TyLam
            KMultOne
            KMatchability
            (TyApp (TyVar (EThere (EThere EHere))) (TyApp (TyVar (EThere (EThere (EThere EHere)))) (TyVar EHere)))
            (FreshTyFlag Zero TMatchability Refl)
    childUse :: LambdaUsage True [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm oneBetaArrow] spentChildValue oneBetaArrow [UZero, UMult MOne, UMult MOne]
    childUse =
        LULam
            MOne
            LambdaOne
            ( LUApp
                MOne
                LambdaOne
                (LUVar (EThere (EThere EHere)))
                (LUApp MOne LambdaOne (LUVar (EThere (EThere (EThere EHere)))) (LUVar EHere))
            )
            (SUMult SMRefl)

-- | The RHS captures a free function and allocates its free argument x.
needForceRhs :: Expr
needForceRhs = EApp needAnswerValue (EVar (Succ Zero))

-- | The demand selects f, leaving the last free argument z in slot three.
needForceBody :: Expr
needForceBody = EApp (EVar Zero) (EVar (Succ (Succ (Succ Zero))))

type NeedForceEnv = [ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]

-- | The same force preserves a live One or Many let and leaves z at One.
testOpenNeedForce :: Bool
testOpenNeedForce = testOpenNeedForceTrace False

-- | Floating the forced RHS keeps f at zero and moves z past the new binder.
testOpenNeedLiftLet :: Bool
testOpenNeedLiftLet = testOpenNeedForceTrace True

-- | Run both grade profiles, with the lift check enabled for the two-step trace.
testOpenNeedForceTrace :: Bool -> Bool
testOpenNeedForceTrace checkLift =
    force TMultOne MOne KMultOne MOOne (SUMult SMRefl)
        && force TMultMany MMany KMultMany MOMany (SUMult SMMany)
  where
    rhsTyping :: HasType [] NeedForceEnv needForceRhs oneBetaArrow
    rhsTyping =
        TyApp
            ( TyLam
                KMultOne
                KMatchability
                ( TyLam
                    KMultOne
                    KMatchability
                    (TyApp (TyApp (TyVar (EThere (EThere EHere))) (TyVar (EThere EHere))) (TyVar EHere))
                    (FreshTyFlag Zero TMatchability Refl)
                )
                (FreshTyFlag Zero oneBetaArrow Refl)
            )
            (TyVar (EThere EHere))

    rhsUsage :: TypedUsageOk [] NeedForceEnv needForceRhs oneBetaArrow [UMult MOne, UMult MOne, UZero]
    rhsUsage =
        lambdaTypedUsage
            [ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]
            needForceRhs
            ( LUApp
                MOne
                LambdaOne
                ( LULam
                    MOne
                    LambdaOne
                    ( LULam
                        MOne
                        LambdaOne
                        (LUApp MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere (EThere EHere))) (LUVar (EThere EHere))) (LUVar EHere))
                        (SUMult SMRefl)
                    )
                    (SUMult SMRefl)
                )
                (LUVar (EThere EHere))
            )

    force ::
        foreach (mp :: Ty) (p :: Mult) ->
        HasKind [] NeedForceEnv mp (KTy TMultiplicity) ->
        MultOfTy (Succ (Succ (Succ Zero))) mp p ->
        SubUsage (UMult MOne) (UMult p) ->
        Bool
    force mp p kmp grade headUse =
        case (letIndexDec mp needForceBody, letIndexDec TMultOne needAnswerLambda) of
            (Just letIndex, Just rhsIndex) ->
                let bodyUse :: TypedUsageOk [] (ETerm oneBetaArrow : NeedForceEnv) needForceBody TMatchability [UMult MOne, UZero, UZero, UMult MOne]
                    bodyUse =
                        lambdaTypedUsage
                            (ETerm oneBetaArrow : [ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability])
                            needForceBody
                            (LUApp MOne LambdaOne (LUVar EHere) (LUVar (EThere (EThere (EThere EHere)))))
                    rhsStep ::
                        TypedUsageOk [] NeedForceEnv needForceRhs oneBetaArrow d ->
                        LiveNeedStep [] NeedForceEnv needForceRhs (ELet TMultOne TMatchability (EVar (Succ Zero)) needAnswerLambda) oneBetaArrow d
                    rhsStep sourceUse =
                        case preserveNeedBeta rhsTyping sourceUse rhsIndex of
                            (targetTyping, targetUse, step) -> case sameLenR (typedUsageLen targetUse) of
                                Is ds -> LiveNeedStep targetTyping targetUse (subCtxRefl ds) step
                 in case preserveNeedSpineForce
                        []
                        [ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]
                        mp
                        oneBetaArrow
                        needForceRhs
                        (ELet TMultOne TMatchability (EVar (Succ Zero)) needAnswerLambda)
                        needForceBody
                        (NCApp NCHole (RVar (Succ (Succ (Succ Zero)))))
                        (NeedSpineApp NeedSpineHole)
                        (NCRApp NCRHole)
                        ( TyLet
                            kmp
                            (KArr (KTm TyMatch Refl) KMultOne KMatchability KMatchability)
                            rhsTyping
                            (TyApp (TyVar EHere) (TyVar (EThere (EThere (EThere EHere)))))
                            (FreshTyFlag Zero TMatchability Refl)
                            letIndex
                        )
                        (TUOLet (Is p) grade rhsUsage bodyUse headUse (letIndexToTermVarOk grade letIndex))
                        rhsStep of
                        LiveNeedStep forcedTyping forcedUsage originalBudget@(SCCons k originalK _ (SCCons x originalX _ (SCCons z originalZ _ SCNil))) step ->
                            case needStepTarget (RLet (eraseTerm needForceRhs) (eraseTerm needForceBody)) step of
                                Is target ->
                                    k == UMult p
                                        && originalK == UMult p
                                        && x == UMult p
                                        && originalX == UMult p
                                        && z == UMult MOne
                                        && originalZ == UMult MOne
                                        && target == RLet (RLet (RVar (Succ Zero)) (eraseTerm needAnswerLambda)) (RApp (RVar Zero) (RVar (Succ (Succ (Succ Zero)))))
                                        && ( not checkLift
                                                || case preserveNeedLiftInnerOne
                                                    []
                                                    [ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]
                                                    mp
                                                    oneBetaArrow
                                                    TMatchability
                                                    (EVar (Succ Zero))
                                                    needAnswerLambda
                                                    needForceBody
                                                    forcedTyping
                                                    forcedUsage of
                                                    Nothing -> False
                                                    Just (LiveNeedStep _ _ liftedBudget stepLift) ->
                                                        case (subCtxTrans liftedBudget originalBudget, needStepTarget target stepLift) of
                                                            (SCCons newK oldK _ (SCCons newX oldX _ (SCCons newZ oldZ _ SCNil)), Is lifted) ->
                                                                newK == UMult p
                                                                    && oldK == UMult p
                                                                    && newX == UMult p
                                                                    && oldX == UMult p
                                                                    && newZ == UMult MOne
                                                                    && oldZ == UMult MOne
                                                                    && lifted == RLet (RVar (Succ Zero)) (RLet (eraseTerm needAnswerLambda) (RApp (RVar Zero) (RVar (Succ (Succ (Succ (Succ Zero)))))))
                                           )
            _ -> False

-- | The inner Many charge survives even when the outer let is One.
testOpenNeedLiftInnerMany :: Bool
testOpenNeedLiftInnerMany =
    lift TMultOne MOne KMultOne MOOne (SUMult SMRefl)
        && lift TMultMany MMany KMultMany MOMany (SUMult SMMany)
  where
    argUse :: TypedUsageOk [] NeedForceEnv (EVar (Succ Zero)) TMatchability [UZero, UMult MOne, UZero]
    argUse = TUOVar (Is [ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere)

    valueUse :: TypedUsageOk [] (ETerm TMatchability : NeedForceEnv) needAnswerLambda oneBetaArrow [UMult MOne, UMult MOne, UZero, UZero]
    valueUse =
        lambdaTypedUsage
            [ETerm TMatchability, ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]
            needAnswerLambda
            (LULam MOne LambdaOne (LUApp MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere (EThere EHere))) (LUVar (EThere EHere))) (LUVar EHere)) (SUMult SMRefl))

    bodyUse :: TypedUsageOk [] (ETerm oneBetaArrow : NeedForceEnv) needForceBody TMatchability [UMult MOne, UZero, UZero, UMult MOne]
    bodyUse =
        lambdaTypedUsage
            [ETerm oneBetaArrow, ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]
            needForceBody
            (LUApp MOne LambdaOne (LUVar EHere) (LUVar (EThere (EThere (EThere EHere)))))

    lift ::
        foreach (mp :: Ty) (p :: Mult) ->
        HasKind [] NeedForceEnv mp (KTy TMultiplicity) ->
        MultOfTy (Succ (Succ (Succ Zero))) mp p ->
        SubUsage (UMult MOne) (UMult p) ->
        Bool
    lift mp p kmp grade headBound =
        case letIndexDec mp needForceBody of
            Nothing -> False
            Just index ->
                case preserveNeedLiftInnerMany
                    []
                    [ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]
                    mp
                    oneBetaArrow
                    TMatchability
                    (EVar (Succ Zero))
                    needAnswerLambda
                    needForceBody
                    ( TyLet
                        kmp
                        (KArr (KTm TyMatch Refl) KMultOne KMatchability KMatchability)
                        ( TyLet
                            KMultMany
                            KMatchability
                            (TyVar (EThere EHere))
                            ( TyLam
                                KMultOne
                                KMatchability
                                (TyApp (TyApp (TyVar (EThere (EThere EHere))) (TyVar (EThere EHere))) (TyVar EHere))
                                (FreshTyFlag Zero TMatchability Refl)
                            )
                            (FreshTyFlag Zero oneBetaArrow Refl)
                            LetIndexMany
                        )
                        (TyApp (TyVar EHere) (TyVar (EThere (EThere (EThere EHere)))))
                        (FreshTyFlag Zero TMatchability Refl)
                        index
                    )
                    ( TUOLet
                        (Is p)
                        grade
                        (TUOLet (Is MMany) MOMany argUse valueUse (SUMult SMMany) (letIndexToTermVarOk MOMany LetIndexMany))
                        bodyUse
                        headBound
                        (letIndexToTermVarOk grade index)
                    ) of
                    Just (LiveNeedStep (TyLet KMultMany _ _ _ _ LetIndexMany) (TUOLet _ MOMany _ _ _ _) (SCCons k originalK _ (SCCons x originalX _ (SCCons z originalZ _ SCNil))) step) ->
                        case needStepTarget (RLet (RLet (RVar (Succ Zero)) (eraseTerm needAnswerLambda)) (eraseTerm needForceBody)) step of
                            Is target ->
                                k == UMult p
                                    && originalK == UMult p
                                    && x == UMult MMany
                                    && originalX == UMult MMany
                                    && z == UMult MOne
                                    && originalZ == UMult MOne
                                    && target == RLet (RVar (Succ Zero)) (RLet (eraseTerm needAnswerLambda) (RApp (RVar Zero) (RVar (Succ (Succ (Succ (Succ Zero)))))))
                    _ -> False

-- | Float two distinct grade variables with one charged use of the open argument.
testOpenNeedLiftSymbolic :: Bool
testOpenNeedLiftSymbolic =
    case checkTypedUsage
        []
        [ETerm TMatchability, EType (KTy TMultiplicity), EType (KTy TMultiplicity)]
        ( ELet
            (TVar (Succ (Succ Zero)))
            TMatchability
            (ELet (TVar (Succ Zero)) TMatchability (EVar Zero) (EVar Zero))
            (EVar Zero)
        )
        typing of
        Just (CheckedTypedUsage _ usage) ->
            case preserveNeedLift
                []
                [ETerm TMatchability, EType (KTy TMultiplicity), EType (KTy TMultiplicity)]
                (TVar (Succ (Succ Zero)))
                (TVar (Succ Zero))
                TMatchability
                TMatchability
                (EVar Zero)
                (EVar Zero)
                (EVar Zero)
                typing
                usage of
                Just
                    ( LiveNeedStep
                            ( TyLet
                                    (KMultMul (KVarT (EThere (EThere EHere))) (KVarT (EThere EHere)))
                                    _
                                    _
                                    (TyLet (KVarT (EThere (EThere (EThere EHere)))) _ _ _ _ _)
                                    _
                                    (LetIndexFresh _)
                                )
                            (TUOLet (Is (MMul (MVar Zero) (MVar (Succ Zero)))) (MOMul MOVar MOVar) _ (TUOLet (Is (MVar Zero)) MOVar _ _ _ _) _ _)
                            (SCCons (UMult (MMul (MVar Zero) (MVar (Succ Zero)))) (UMult (MMul (MVar Zero) (MVar (Succ Zero)))) _ (SCCons UZero UZero _ (SCCons UZero UZero _ SCNil)))
                            step
                        ) ->
                        case needStepTarget (RLet (RLet (RVar Zero) (RVar Zero)) (RVar Zero)) step of
                            Is (RLet (RVar Zero) (RLet (RVar Zero) (RVar Zero))) -> True
                _ -> False
        Nothing -> False
  where
    typing ::
        HasType
            []
            [ETerm TMatchability, EType (KTy TMultiplicity), EType (KTy TMultiplicity)]
            ( ELet
                (TVar (Succ (Succ Zero)))
                TMatchability
                (ELet (TVar (Succ Zero)) TMatchability (EVar Zero) (EVar Zero))
                (EVar Zero)
            )
            TMatchability
    typing =
        TyLet
            (KVarT (EThere (EThere EHere)))
            KMatchability
            (TyLet (KVarT (EThere EHere)) KMatchability (TyVar EHere) (TyVar EHere) (FreshTyFlag Zero TMatchability Refl) (LetIndexFresh TUVar))
            (TyVar EHere)
            (FreshTyFlag Zero TMatchability Refl)
            (LetIndexFresh TUVar)

-- | The extra result arrow keeps the open head k under the final lambda.
threeOneArrows :: Ty
threeOneArrows = TArr ModeP unmatchableTy TMultOne TMatchability twoOneArrows

-- | The final lambda calls k with all three distinct One arguments.
needFullResult :: Expr
needFullResult =
    ELam
        ModeP
        TMultOne
        TMatchability
        (EApp (EApp (EApp (EVar (Succ (Succ (Succ Zero)))) (EVar (Succ (Succ Zero)))) (EVar (Succ Zero))) (EVar Zero))

-- | The value becomes the RHS of f after lifting x.
needFullFunction :: Expr
needFullFunction = ELam ModeP TMultOne TMatchability needFullResult

-- | The forced application allocates the free x.
needFullRhs :: Expr
needFullRhs = EApp (ELam ModeP TMultOne TMatchability needFullFunction) (EVar (Succ Zero))

-- | The original z is one position deeper after x floats past f.
needFullArgument :: Expr
needFullArgument = EVar (Succ (Succ (Succ (Succ Zero))))

type NeedFullEnv = [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
type NeedFullBound = ETerm TMatchability : NeedFullEnv

-- | The copied f takes its original domain under the same live parent scope.
type NeedFullApplication = EApp (shiftE Zero needFullFunction) needFullArgument

type NeedFullBeforeDeref (mp :: Ty) = ELet mp twoOneArrows needFullFunction (EApp (EVar Zero) needFullArgument)

type NeedFullAfterBeta = ELet TMultOne TMatchability needFullArgument (shiftE (Succ Zero) needFullResult)

-- | Complete the forced and lifted example with an additional result lambda.
testOpenNeedFullAnswer :: Bool
testOpenNeedFullAnswer =
    run TMultOne MOne KMultOne MOOne (SUMult SMRefl) Refl
        && run TMultMany MMany KMultMany MOMany (SUMult SMMany) Refl
  where
    functionTyping :: HasType [] NeedFullBound needFullFunction twoOneArrows
    functionTyping =
        TyLam
            KMultOne
            KMatchability
            ( TyLam
                KMultOne
                KMatchability
                (TyApp (TyApp (TyApp (TyVar (EThere (EThere (EThere EHere)))) (TyVar (EThere (EThere EHere)))) (TyVar (EThere EHere))) (TyVar EHere))
                (FreshTyFlag Zero TMatchability Refl)
            )
            (FreshTyFlag Zero oneBetaArrow Refl)

    functionUsage :: LambdaUsage True NeedFullBound needFullFunction twoOneArrows [UMult MOne, UMult MOne, UZero, UZero]
    functionUsage =
        LULam
            MOne
            LambdaOne
            ( LULam
                MOne
                LambdaOne
                (LUApp MOne LambdaOne (LUApp MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere (EThere (EThere EHere)))) (LUVar (EThere (EThere EHere)))) (LUVar (EThere EHere))) (LUVar EHere))
                (SUMult SMRefl)
            )
            (SUMult SMRefl)

    argumentTyping :: HasType [] NeedFullEnv (EVar (Succ Zero)) TMatchability
    argumentTyping = TyVar (EThere EHere)

    argumentUse :: TypedUsageOk [] NeedFullEnv (EVar (Succ Zero)) TMatchability [UZero, UMult MOne, UZero]
    argumentUse = TUOVar (Is [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere)

    rhsTyping :: HasType [] NeedFullEnv needFullRhs twoOneArrows
    rhsTyping =
        TyApp (TyLam KMultOne KMatchability functionTyping (FreshTyFlag Zero twoOneArrows Refl)) argumentTyping

    rhsUse :: TypedUsageOk [] NeedFullEnv needFullRhs twoOneArrows [UMult MOne, UMult MOne, UZero]
    rhsUse =
        TUOApp
            (Is MOne)
            MOOne
            (TUOLam (Is MOne) MOOne (lambdaTypedUsage (ETerm TMatchability : [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]) needFullFunction functionUsage) (SUMult SMRefl))
            argumentUse

    run ::
        foreach (mp :: Ty) (p :: Mult) ->
        HasKind [] NeedFullEnv mp (KTy TMultiplicity) ->
        MultOfTy (Succ (Succ (Succ Zero))) mp p ->
        SubUsage (UMult MOne) (UMult p) ->
        shiftTy Zero mp :~: mp ->
        Bool
    run mp p kmp grade headBound Refl =
        case (letIndexDec mp needForceBody, letIndexDec TMultOne needFullFunction) of
            (Just initialIndex, Just rhsIndex) ->
                let bodyUse :: TypedUsageOk [] (ETerm twoOneArrows : NeedFullEnv) needForceBody oneBetaArrow [UMult MOne, UZero, UZero, UMult MOne]
                    bodyUse =
                        lambdaTypedUsage
                            [ETerm twoOneArrows, ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                            needForceBody
                            (LUApp MOne LambdaOne (LUVar EHere) (LUVar (EThere (EThere (EThere EHere)))))
                    rhsStep ::
                        TypedUsageOk [] NeedFullEnv needFullRhs twoOneArrows d ->
                        LiveNeedStep [] NeedFullEnv needFullRhs (ELet TMultOne TMatchability (EVar (Succ Zero)) needFullFunction) twoOneArrows d
                    rhsStep original =
                        case preserveNeedBeta rhsTyping original rhsIndex of
                            (target, used, edge) -> case sameLenR (typedUsageLen used) of
                                Is ds -> LiveNeedStep target used (subCtxRefl ds) edge
                 in case preserveNeedSpineForce
                        []
                        [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                        mp
                        twoOneArrows
                        needFullRhs
                        (ELet TMultOne TMatchability (EVar (Succ Zero)) needFullFunction)
                        needForceBody
                        (NCApp NCHole (RVar (Succ (Succ (Succ Zero)))))
                        (NeedSpineApp NeedSpineHole)
                        (NCRApp NCRHole)
                        ( TyLet
                            kmp
                            (KArr (KTm TyMatch Refl) KMultOne KMatchability (KArr (KTm TyMatch Refl) KMultOne KMatchability KMatchability))
                            rhsTyping
                            (TyApp (TyVar EHere) (TyVar (EThere (EThere (EThere EHere)))))
                            (FreshTyFlag Zero oneBetaArrow Refl)
                            initialIndex
                        )
                        (TUOLet (Is p) grade rhsUse bodyUse headBound (letIndexToTermVarOk grade initialIndex))
                        rhsStep of
                        LiveNeedStep forcedTyping forcedUse forceBound forceStep ->
                            case preserveNeedLiftInnerOne
                                []
                                [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                                mp
                                twoOneArrows
                                TMatchability
                                (EVar (Succ Zero))
                                needFullFunction
                                needForceBody
                                forcedTyping
                                forcedUse of
                                Nothing -> False
                                Just (LiveNeedStep liftedTyping liftedUse liftBound liftStep) ->
                                    case (subCtxTrans liftBound forceBound, letIndexDec mp (ELet mp twoOneArrows needFullFunction (EApp (shiftE Zero needFullFunction) needFullArgument)), letIndexDec mp (ELet mp twoOneArrows needFullFunction (ELet TMultOne TMatchability needFullArgument (shiftE (Succ Zero) needFullResult)))) of
                                        (prefix@(SCCons (UMult k) _ _ (SCCons (UMult x) _ _ (SCCons (UMult MOne) _ _ SCNil))), Just derefIndex, Just finalIndex) ->
                                            k == p && x == p && replay mp p forceStep liftStep prefix derefIndex finalIndex liftedTyping liftedUse
                                        _ -> False
            _ -> False

    replay ::
        forall forced dLift dStart.
        foreach (mp :: Ty) (p :: Mult) ->
        NeedStep (RLet (eraseTerm needFullRhs) (eraseTerm needForceBody)) forced ->
        NeedStep forced (RLet (RVar (Succ Zero)) (RLet (eraseTerm needFullFunction) (RApp (RVar Zero) (RVar (Succ (Succ (Succ (Succ Zero)))))))) ->
        SubCtx dLift dStart ->
        LetIndexOk mp (ELet mp twoOneArrows needFullFunction NeedFullApplication) ->
        LetIndexOk mp (ELet mp twoOneArrows needFullFunction NeedFullAfterBeta) ->
        HasType [] NeedFullEnv (ELet mp TMatchability (EVar (Succ Zero)) (NeedFullBeforeDeref mp)) oneBetaArrow ->
        TypedUsageOk [] NeedFullEnv (ELet mp TMatchability (EVar (Succ Zero)) (NeedFullBeforeDeref mp)) oneBetaArrow dLift ->
        Bool
    replay mp p forceStep liftStep prefixBudget derefIndex finalIndex liftedTyping liftedUse =
        case (letIndexDec TMultOne (shiftE (Succ Zero) needFullResult), letIndexDec mp (ELet TMultOne TMatchability needFullArgument (shiftE (Succ Zero) needFullResult))) of
            (Just betaIndex, Just childIndex) ->
                case stepNeedLetBody
                    [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                    TMatchability
                    (ELet mp twoOneArrows needFullFunction (EApp (EVar Zero) needFullArgument))
                    liftedTyping
                    (NeedBodyLive liftedUse)
                    derefIndex
                    ( stepNeedDeref
                        []
                        [ETerm TMatchability, ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                        twoOneArrows
                        needFullFunction
                        (EApp (EVar Zero) needFullArgument)
                        (NCApp NCHole (RVar (Succ (Succ (Succ (Succ Zero))))))
                        (NeedSpineApp NeedSpineHole)
                        (NCRApp NCRHole)
                        RVLam
                    ) of
                    Just (NeedBodyStep derefTyping derefUse derefBudget@(SCCons (UMult k) _ _ (SCCons (UMult x) _ _ (SCCons (UMult MOne) _ _ SCNil))) derefStep) ->
                        case stepNeedLetBody
                            [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                            TMatchability
                            (ELet mp twoOneArrows needFullFunction (EApp (shiftE Zero needFullFunction) needFullArgument))
                            derefTyping
                            derefUse
                            finalIndex
                            ( \typing used ->
                                stepNeedLetBody
                                    [ETerm TMatchability, ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                                    twoOneArrows
                                    (EApp (shiftE Zero needFullFunction) needFullArgument)
                                    typing
                                    used
                                    childIndex
                                    (\typedBeta usedBeta -> Just (stepNeedBeta typedBeta usedBeta betaIndex))
                            ) of
                            Just (NeedBodyStep _ finalUse finalBudget betaStep) ->
                                k == p
                                    && x == p
                                    && expectedFinal p finalUse
                                    && isNothing
                                        ( stepNeedLetBody
                                            [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                                            TMatchability
                                            (ELet mp twoOneArrows needFullFunction (EApp (EVar Zero) needFullArgument))
                                            liftedTyping
                                            (NeedBodyLive liftedUse)
                                            derefIndex
                                            (\_ _ -> Nothing)
                                        )
                                    && completeNeedAnswer p prefixBudget derefBudget finalBudget forceStep liftStep derefStep betaStep
                            _ -> False
                    _ -> False
            _ -> False

    expectedFinal ::
        Mult ->
        NeedBodyUse [] NeedFullEnv (ELet mp TMatchability (EVar (Succ Zero)) (ELet mp twoOneArrows needFullFunction NeedFullAfterBeta)) oneBetaArrow d ->
        Bool
    expectedFinal MOne (NeedBodyLet _ MOOne _ (NeedBodySpent _) _ _) = True
    expectedFinal MMany (NeedBodyLet _ MOMany _ (NeedBodyLet _ MOMany _ (NeedBodyLive (TUOLet _ MOOne _ _ _ _)) _ _) _ _) = True
    expectedFinal _ _ = False

-- | The four erased edges agree on their endpoints and reach a lambda answer.
completeNeedAnswer ::
    Mult ->
    SubCtx dLift dStart ->
    SubCtx dDeref dLift ->
    SubCtx dFinal dDeref ->
    NeedStep (RLet (eraseTerm needFullRhs) (eraseTerm needForceBody)) forced ->
    NeedStep forced lifted ->
    NeedStep lifted dereferenced ->
    NeedStep dereferenced (RLet x (RLet f (RLet y (RLam b)))) ->
    Bool
completeNeedAnswer p liftBudget derefBudget finalBudget forceStep liftStep derefStep betaStep =
    case subCtxTrans finalBudget (subCtxTrans derefBudget liftBudget) of
        SCCons k oldK _ (SCCons x oldX _ (SCCons z oldZ _ SCNil)) ->
            case needStepTarget (RLet (eraseTerm needFullRhs) (eraseTerm needForceBody)) forceStep of
                Is forced -> case needStepTarget forced liftStep of
                    Is lifted -> case needStepTarget lifted derefStep of
                        Is dereferenced -> case needStepTarget dereferenced betaStep of
                            Is final ->
                                case needSound
                                    (RLet (eraseTerm needFullRhs) (eraseTerm needForceBody))
                                    final
                                    (StarStep forceStep (StarStep liftStep (StarStep derefStep (StarStep betaStep StarRefl))))
                                    (AnsLet (AnsLet (AnsLet (AnsVal RVLam)))) of
                                    NeedSoundResult _ RVLam _ ->
                                        k == UMult p
                                            && oldK == UMult p
                                            && x == UMult p
                                            && oldX == UMult p
                                            && z == UMult MOne
                                            && oldZ == UMult MOne
        _ -> False

-- | Actually demanding the old slot under the inner let charges it once.
testNestedNeedScope :: Bool
testNestedNeedScope =
    case letBodySpineErases
        Zero
        (ELet TMultOne TMatchability (EVar (Succ Zero)) (EApp (EVar (Succ Zero)) (EVar Zero)))
        (NCLet (RVar (Succ Zero)) (NCApp NCHole (RVar Zero)))
        (LetSpineLet (LetSpineApp LetSpineVar)) of
        Refl -> case letIndexDec TMultOne (EApp (EVar (Succ Zero)) (EVar Zero)) of
            Nothing -> False
            Just index ->
                case checkTypedUsage
                    []
                    [ETerm oneBetaArrow, ETerm TMatchability]
                    (ELet TMultOne TMatchability (EVar (Succ Zero)) (EApp (EVar (Succ Zero)) (EVar Zero)))
                    ( TyLet
                        KMultOne
                        KMatchability
                        (TyVar (EThere EHere))
                        (TyApp (TyVar (EThere EHere)) (TyVar EHere))
                        (FreshTyFlag Zero TMatchability Refl)
                        index
                    ) of
                    Just (CheckedTypedUsage [UMult MOne, UMult MOne] _) -> True
                    _ -> False

-- | The demanded value crosses two RHS frames at the same lexical depth.
testNestedNeedRhsScope :: Bool
testNestedNeedRhsScope =
    case letBodySpineErases
        Zero
        (ELet TMultMany TMatchability (EVar Zero) (ELet TMultOne TMatchability (EVar Zero) (EVar Zero)))
        (NCLetRhs NCHole (NCLetRhs NCHole NCHole))
        (LetSpineRhs LetSpineVar (LetSpineRhs LetSpineVar LetSpineVar)) of
        Refl -> case letIndexDec TMultOne (EVar Zero) of
            Nothing -> False
            Just index ->
                case checkTypedUsage
                    []
                    [ETerm TMatchability]
                    (ELet TMultMany TMatchability (EVar Zero) (ELet TMultOne TMatchability (EVar Zero) (EVar Zero)))
                    ( TyLet
                        KMultMany
                        KMatchability
                        (TyVar EHere)
                        (TyLet KMultOne KMatchability (TyVar EHere) (TyVar EHere) (FreshTyFlag Zero TMatchability Refl) index)
                        (FreshTyFlag Zero TMatchability Refl)
                        LetIndexMany
                    ) of
                    Just (CheckedTypedUsage [UMult MMany] _) -> True
                    _ -> False

-- | A second reference in the operand violates the live One let's usage.
testNeedAppDerefOveruse :: Bool
testNeedAppDerefOveruse =
    let value = ELam ModeP TMultOne TMatchability (EVar Zero)
        body = EApp (EVar Zero) (EApp (EVar Zero) (EMatch Matchable))
        oneLet = ELet TMultOne oneBetaArrow value body
        manyLet = ELet TMultMany oneBetaArrow value body
     in case (checkClosed [] oneLet, checkClosed [] manyLet) of
            (Just (Checked _ _ typedOne), Just (Checked _ _ typedMany)) ->
                isNothing (checkTypedUsageClosed [] oneLet typedOne) && isJust (checkTypedUsageClosed [] manyLet typedMany)
            _ -> False

-- | The second argument has grade Many; the first and third have grade One.
needSpineTail :: Ty
needSpineTail = TArr ModeP unmatchableTy TMultMany TMatchability oneBetaArrow

-- | The type of the evaluated closure in the three-frame test.
needSpineArrow :: Ty
needSpineArrow = TArr ModeP unmatchableTy TMultOne TMatchability needSpineTail

-- | Each operand has its own slot after the two function slots.
needSpineBody :: Expr
needSpineBody = EApp (EApp (EApp (EVar Zero) (EVar (Succ (Succ Zero)))) (EVar (Succ (Succ (Succ Zero))))) (EVar (Succ (Succ (Succ (Succ Zero)))))

-- | The actual erased application spine in operand order.
needSpineCtx :: NeedCtx
needSpineCtx = NCApp (NCApp (NCApp NCHole (RVar (Succ (Succ Zero)))) (RVar (Succ (Succ (Succ Zero))))) (RVar (Succ (Succ (Succ (Succ Zero)))))

-- | Open context for the value and three distinct operands.
type NeedSpineEnv = [ETerm needSpineArrow, ETerm TMatchability, ETerm TMatchability, ETerm TMatchability]

-- | The thunk and three operands retain their separate One/Many/One charges.
testNeedSpineDeref :: Bool
testNeedSpineDeref =
    let valueTyping :: HasType [] NeedSpineEnv oneBetaBody needSpineArrow
        valueTyping = TyLam KMultOne KMatchability (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (FreshTyFlag Zero needSpineTail Refl)
        bodyTyping :: HasType [] (ETerm needSpineArrow : NeedSpineEnv) needSpineBody TMatchability
        bodyTyping =
            TyApp
                (TyApp (TyApp (TyVar EHere) (TyVar (EThere (EThere EHere)))) (TyVar (EThere (EThere (EThere EHere)))))
                (TyVar (EThere (EThere (EThere (EThere EHere)))))
        valueUsage :: LambdaUsage True NeedSpineEnv oneBetaBody needSpineArrow [UMult MOne, UZero, UZero, UZero]
        valueUsage = LULam MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (SUMult SMRefl)
        bodyUsage :: LambdaUsage True (ETerm needSpineArrow : NeedSpineEnv) needSpineBody TMatchability [UMult MOne, UZero, UMult MOne, UMult MMany, UMult MOne]
        bodyUsage =
            LUApp
                MOne
                LambdaOne
                (LUApp MMany LambdaMany (LUApp MOne LambdaOne (LUVar EHere) (LUVar (EThere (EThere EHere)))) (LUVar (EThere (EThere (EThere EHere)))))
                (LUVar (EThere (EThere (EThere (EThere EHere)))))
        kind = KArr (KTm TyMatch Refl) KMultOne KMatchability (KArr (KTm TyMatch Refl) KMultMany KMatchability (KArr (KTm TyMatch Refl) KMultOne KMatchability KMatchability))
     in case letIndexDec TMultOne needSpineBody of
            Nothing -> False
            Just index ->
                case preserveNeedSpineDeref
                    []
                    [ETerm needSpineArrow, ETerm TMatchability, ETerm TMatchability, ETerm TMatchability]
                    needSpineArrow
                    oneBetaBody
                    needSpineBody
                    (NCApp (NCApp (NCApp NCHole (RVar (Succ (Succ Zero)))) (RVar (Succ (Succ (Succ Zero))))) (RVar (Succ (Succ (Succ (Succ Zero))))))
                    (NeedSpineApp (NeedSpineApp (NeedSpineApp NeedSpineHole)))
                    (NCRApp (NCRApp (NCRApp NCRHole)))
                    (TyLet KMultOne kind valueTyping bodyTyping (FreshTyFlag Zero TMatchability Refl) index)
                    valueUsage
                    bodyUsage
                    RVLam of
                    (TUOLet _ MOOne _ _ _ _, SpentOneLet RVLam targetTyping _, step) ->
                        case needStepTarget (RLet (eraseTerm oneBetaBody) (eraseTerm needSpineBody)) step of
                            Is target ->
                                target == RLet (eraseTerm oneBetaBody) (fillNeedCtx needSpineCtx (eraseTerm (shiftE Zero oneBetaBody)))
                                    && isNothing
                                        ( checkTypedUsage
                                            []
                                            [ETerm needSpineArrow, ETerm TMatchability, ETerm TMatchability, ETerm TMatchability]
                                            (ELet TMultOne needSpineArrow oneBetaBody (replaceNeedHead needSpineBody (shiftE Zero oneBetaBody)))
                                            targetTyping
                                        )

-- | The second use remains in the lazy operand of the copied function.
manyNeedSpineBody :: Expr
manyNeedSpineBody = EApp (EVar Zero) (EApp (EVar Zero) openNeedOperand)

-- | A Many dereference keeps the RHS live and leaves its second use intact.
testManyNeedSpineDeref :: Bool
testManyNeedSpineDeref =
    let valueTyping :: HasType [] [ETerm oneBetaArrow, ETerm TMatchability] oneBetaBody oneBetaArrow
        valueTyping = TyLam KMultOne KMatchability (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (FreshTyFlag Zero TMatchability Refl)
        bodyTyping :: HasType [] [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm TMatchability] manyNeedSpineBody TMatchability
        bodyTyping = TyApp (TyVar EHere) (TyApp (TyVar EHere) (TyVar (EThere (EThere EHere))))
        valueUsage :: LambdaUsage True [ETerm oneBetaArrow, ETerm TMatchability] oneBetaBody oneBetaArrow [UMult MOne, UZero]
        valueUsage = LULam MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (SUMult SMRefl)
        bodyUsage :: LambdaUsage True [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm TMatchability] manyNeedSpineBody TMatchability [UMult MMany, UZero, UMult MOne]
        bodyUsage = LUApp MOne LambdaOne (LUVar EHere) (LUApp MOne LambdaOne (LUVar EHere) (LUVar (EThere (EThere EHere))))
        kind = KArr (KTm TyMatch Refl) KMultOne KMatchability KMatchability
     in case preserveManyNeedSpineDeref
            []
            [ETerm oneBetaArrow, ETerm TMatchability]
            oneBetaArrow
            oneBetaBody
            manyNeedSpineBody
            (NCApp NCHole (RApp (RVar Zero) (RVar (Succ (Succ Zero)))))
            (NeedSpineApp NeedSpineHole)
            (NCRApp NCRHole)
            (TyLet KMultMany kind valueTyping bodyTyping (FreshTyFlag Zero TMatchability Refl) LetIndexMany)
            valueUsage
            bodyUsage
            RVLam of
            (TUOLet _ MOMany _ _ _ _, (targetTyping, TUOLet _ MOMany _ rest _ _, SCCons captured sourceCaptured _ (SCCons argument sourceArgument _ SCNil)), step) ->
                case (typedUsageLen rest, needStepTarget (RLet (eraseTerm oneBetaBody) (eraseTerm manyNeedSpineBody)) step) of
                    (SameLenCons _ remaining _, Is target) ->
                        remaining == UMult MOne
                            && captured == UMult MMany
                            && sourceCaptured == UMult MMany
                            && argument == UMult MOne
                            && sourceArgument == UMult MOne
                            && target == RLet (eraseTerm oneBetaBody) (RApp (eraseTerm (shiftE Zero oneBetaBody)) (RApp (RVar Zero) (RVar (Succ (Succ Zero)))))
                            && isJust
                                ( checkTypedUsage
                                    []
                                    [ETerm oneBetaArrow, ETerm TMatchability]
                                    (ELet TMultMany oneBetaArrow oneBetaBody (replaceNeedHead manyNeedSpineBody (shiftE Zero oneBetaBody)))
                                    targetTyping
                                )

-- | Reusing the demanded closure in the third operand violates One usage.
testNeedSpineDerefOveruse :: Bool
testNeedSpineDerefOveruse =
    let extraUse = EApp (EApp (EApp (EVar Zero) (EMatch Matchable)) (EMatch Unmatchable)) (EMatch Matchable)
        body = EApp (EApp (EApp (EVar Zero) (EMatch Matchable)) (EMatch Unmatchable)) extraUse
        oneLet = ELam ModeP TMultMany needSpineArrow (ELet TMultOne needSpineArrow oneBetaBody body)
        manyLet = ELam ModeP TMultMany needSpineArrow (ELet TMultMany needSpineArrow oneBetaBody body)
     in case (checkClosed [] oneLet, checkClosed [] manyLet) of
            (Just (Checked _ _ typedOne), Just (Checked _ _ typedMany)) ->
                isNothing (checkTypedUsageClosed [] oneLet typedOne) && isJust (checkTypedUsageClosed [] manyLet typedMany)
            _ -> False

{- | The ordinary One application can use the binder in a type argument.
The allocation rule requires a let premise that this body fails.
-}
testNeedAllocationIndexRefusal :: Bool
testNeedAllocationIndexRefusal =
    let polyTy = TAll ModeP unmatchableTy (KTy TMatchability) oneBetaArrow
        body = EApp linLetTermVarBody (EVar Zero)
        arg = EMatch Matchable
        source = ELam ModeP TMultOne polyTy (EApp (ELam ModeP TMultOne TMatchability body) arg)
        target = ELam ModeP TMultOne polyTy (ELet TMultOne TMatchability arg body)
     in case checkClosed [] source of
            Just (Checked _ _ typed) ->
                isJust (checkTypedUsageClosed [] source typed)
                    && isNothing (letIndexDec TMultOne body)
                    && isNothing (checkClosed [] target)
            Nothing -> False

-- | The function capture uses each of its two arguments once.
twoOneArrows :: Ty
twoOneArrows = TArr ModeP (TTm (EMatch Unmatchable)) TMultOne TMatchability oneBetaArrow

-- | First substitute the One function through a Many binder, then apply that binder.
manyCopySource :: Expr
manyCopySource =
    EApp
        ( EApp
            ( ELam ModeP TMultOne twoOneArrows
                ( ELam ModeP TMultMany TMatchability
                    (EApp (EApp (EVar (Succ Zero)) (EVar Zero)) (EVar Zero))
                )
            )
            (EVar (Succ Zero))
        )
        (EVar Zero)

-- | A trace preserves the function capture and records the copied variable as Many.
testOpenManyCopy :: Bool
testOpenManyCopy =
    let sourceTyping :: HasType [] [ETerm TMatchability, ETerm twoOneArrows] manyCopySource TMatchability
        sourceTyping =
            TyApp
                ( TyApp
                    ( TyLam KMultOne
                        (KArr (KTm TyMatch Refl) KMultOne KMatchability (KArr (KTm TyMatch Refl) KMultOne KMatchability KMatchability))
                        ( TyLam KMultMany KMatchability
                            (TyApp (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (TyVar EHere))
                            (FreshTyFlag Zero TMatchability Refl)
                        )
                        ( FreshTyFlag Zero
                            (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability)
                            Refl
                        )
                    )
                    (TyVar (EThere EHere))
                )
                (TyVar EHere)
        sourceUsage :: LambdaUsage True [ETerm TMatchability, ETerm twoOneArrows] manyCopySource TMatchability [UMult MMany, UMult MOne]
        sourceUsage =
            LUApp MMany LambdaMany
                ( LUApp MOne LambdaOne
                    ( LULam MOne LambdaOne
                        ( LULam MMany LambdaMany
                            (LUApp MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (LUVar EHere))
                            (SUMult SMRefl)
                        )
                        (SUMult SMRefl)
                    )
                    (LUVar (EThere EHere))
                )
                (LUVar EHere)
     in case preserveLambdaSteps [] [ETerm TMatchability, ETerm twoOneArrows] manyCopySource
            WfDeclsNil sourceTyping sourceUsage (StarStep (SAppL SBeta) (StarStep SBeta StarRefl)) of
            LambdaStepResult
                (TyApp (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (TyVar EHere))
                (LUApp MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (LUVar EHere))
                (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) -> True
            LambdaStepResult _ _ _ -> False

-- | An unused worker must not spend any usage on its own capture.
testOpenManyLet :: Bool
testOpenManyLet =
    let sourceTyping :: HasType [] [ETerm TMatchability, ETerm TMatchability] manyLetSource TMatchability
        sourceTyping = TyLet KMultMany KMatchability (TyVar (EThere EHere)) (TyVar (EThere EHere))
            (FreshTyFlag Zero TMatchability Refl) LetIndexMany
        sourceUsage :: LambdaChain [ETerm TMatchability, ETerm TMatchability] manyLetSource TMatchability [UMult MOne, UMult MMany]
        sourceUsage = LambdaLet (LUVar (EThere EHere)) (LambdaEntry (LUVar (EThere EHere))) (SUZeroMany SMRefl)
     in case preserveLambdaChainStep [] [ETerm TMatchability, ETerm TMatchability] manyLetSource WfDeclsNil sourceTyping sourceUsage SLet of
            LambdaChainResult (TyVar EHere) (LambdaEntry (LUVar EHere))
                (SCCons (UMult MOne) (UMult MOne) _ (SCCons UZero (UMult MMany) (SUZeroMany _) SCNil)) -> True
            LambdaChainResult _ _ _ -> False

-- | The RHS and the entry use different variables from the outer context.
manyLetSource :: Expr
manyLetSource = ELet TMultMany TMatchability (EVar (Succ Zero)) (EVar (Succ Zero))

-- | The second worker captures the first. Its Many argument is unused.
manyLetChain :: Expr
manyLetChain =
    ELet TMultMany oneBetaArrow (ELam ModeP TMultOne TMatchability (EVar Zero))
        ( ELet TMultMany
            (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany oneBetaArrow oneBetaArrow)
            (ELam ModeP TMultMany oneBetaArrow (EVar (Succ Zero)))
            (EApp (EVar Zero) (EVar (Succ Zero)))
        )

-- | Verify both opaque lets, then the ordinary Many beta step in the entry.
testManyLetChain :: Bool
testManyLetChain = case checkClosed [] manyLetChain of
    Just (Checked wf _ typed) -> case checkTypedUsageClosed [] manyLetChain typed of
        Just usage -> case checkLambdaChain usage of
            Just batch -> case stepOf [] NoRoles manyLetChain of
                Just (Stepped first s1) -> case stepOf [] NoRoles first of
                    Just (Stepped second s2) -> case stepOf [] NoRoles second of
                        Just (Stepped _ s3) -> case (s1, s2, s3) of
                            (SLet, SLet, SBeta) ->
                                case preserveLambdaChainSteps [] [] manyLetChain wf typed batch (StarStep s1 (StarStep s2 (StarStep s3 StarRefl))) of
                                    LambdaChainResult (TyLam _ _ (TyVar EHere) _) (LambdaEntry (LULam MOne LambdaOne (LUVar EHere) _)) SCNil -> True
                                    LambdaChainResult _ _ _ -> False
                            _ -> False
                        Nothing -> False
                    Nothing -> False
                Nothing -> False
            Nothing -> False
        Nothing -> False
    Nothing -> False

-- | Force call-by-need single-use theorem: @NBeta@ then @NDeref@ lands in 'NULetSpent'.
testCallByNeedSingleUse :: Bool
testCallByNeedSingleUse = case singleUseLinearThunk of
    SingleUseTrace (NULetSpent _ (RVCon ReadyEnd) _ _ SUZero) _ -> True
    SingleUseTrace _ _ -> False

-- | Minimal single-datatype @Nat@ signature for retained 'foreach' selector tests.
natOnlySig :: LinSig
natOnlySig = (MkLinCon [] [] : MkLinCon (TagTm : []) (MkLinField MOne (LCon Zero) : []) : []) : []

-- | Closed existential @Nat@ package witness for 'testCloseFramesUsage' and 'testPlugErasureUsage'.
testPkgExpr :: Expr
testPkgExpr = EPack (TCon Zero) (TCon Zero) (ECon Zero Zero [] [] [] [] [])

-- | Force closing one suspended existential frame via 'closeFramesUsageOk'.
testCloseFramesUsage :: Bool
testCloseFramesUsage =
    let dp :: UsageOk natOnlySig [] testPkgExpr (LExists (LCon Zero)) []
        dp = UPack (UCon LHere LHere (FUsNil (Is [])))
        body :: NeedUsageOk (eraseLinSig natOnlySig) (eraseLEnv [LETerm (LCon Zero), LEIrrel]) (RVar Zero) (LCon (Succ Zero)) [UMult MOne, UZero]
        body = NUVar (Is (eraseLEnv [LETerm (LCon Zero), LEIrrel])) (Is Zero) LHere
        frames :: FramesUsageOk natOnlySig [LETerm (LCon Zero), LEIrrel] [] [testPkgExpr] [UMult MOne, UZero] []
        frames = FramesCons (Is MOne) dp (SUMult SMRefl) SUZero (FramesNil SameLenNil)
     in case closeFramesUsageOk natOnlySig (testPkgExpr : []) frames body (subCtxRefl (UMult MOne : UZero : [])) of
            NeedStepResult _ (NUCon _ LHere (RFUsNil (Is []))) SCNil -> True
            NeedStepResult _ _ _ -> False

-- | Force graded observer plugging erasure agreement via 'plugErasureUsageOk'.
testPlugErasureUsage :: Bool
testPlugErasureUsage =
    let dp :: UsageOk natOnlySig [] testPkgExpr (LExists (LCon Zero)) []
        dp = UPack (UCon LHere LHere (FUsNil (Is [])))
        de :: UsageOk natOnlySig [LETerm (LCon Zero), LEIrrel] (EVar Zero) (LCon Zero) [UMult MOne, UZero]
        de = UVar (Is [LETerm (LCon Zero), LEIrrel]) (Is Zero) LHere
        dframe :: UsageOk natOnlySig [LETerm (LCon Zero)] (ECon Zero (Succ Zero) [] [TagTm] [] [] [EVar Zero]) (LCon Zero) [UMult MOne]
        dframe = UCon LHere (LThere LHere) (FUsTm (Is MOne) (UVar (Is [LETerm (LCon Zero)]) (Is Zero) LHere) (FUsNil (Is [LETerm (LCon Zero)])))
     in case plugErasureUsageOk natOnlySig testPkgExpr (EVar Zero) (ECon Zero (Succ Zero) [] (TagTm : []) [] [] (EVar Zero : [])) MOne dp de (SUMult SMRefl) SUZero dframe of
            NeedStepResult _ (NUCon _ (LThere LHere) (RFUsTm (Is MOne) (NUCon _ LHere (RFUsNil (Is []))) (RFUsNil (Is [])))) SCNil -> True
            NeedStepResult _ _ _ -> False

-- | Force call-by-need reusable @MMany@ binding surviving 'NDeref' while staying 'NULetLive'.
testCallByNeedReusableMany :: Bool
testCallByNeedReusableMany =
    let natCon = LThere (LThere (LThere LHere))
        dIdVal :: NeedUsageOk (eraseLinSig LinTestSig) [] (RLam (RVar Zero)) (LArr MOne (LCon (Succ dNat)) (LCon (Succ dNat))) []
        dIdVal = NULam (NUVar (Is [LETerm (LCon (Succ dNat))]) (Is Zero) LHere) (SUMult SMRefl)
        dBody2 ::
            NeedUsageOk
                (eraseLinSig LinTestSig)
                [LETerm (LArr MOne (LCon (Succ dNat)) (LCon (Succ dNat)))]
                (RApp (RVar Zero) (RApp (RVar Zero) (RCon (Succ dNat) Zero [] [])))
                (LCon (Succ dNat))
                [UMult MMany]
        dBody2 =
            NUApp
                (Is MOne)
                (NUVar (Is [LETerm (LArr MOne (LCon (Succ dNat)) (LCon (Succ dNat)))]) (Is Zero) LHere)
                ( NUApp
                    (Is MOne)
                    (NUVar (Is [LETerm (LArr MOne (LCon (Succ dNat)) (LCon (Succ dNat)))]) (Is Zero) LHere)
                    (NUCon natCon LHere (RFUsNil (Is [LETerm (LArr MOne (LCon (Succ dNat)) (LCon (Succ dNat)))])))
                )
        dLet2 ::
            NeedUsageOk
                (eraseLinSig LinTestSig)
                []
                (RLet (RLam (RVar Zero)) (RApp (RVar Zero) (RApp (RVar Zero) (RCon (Succ dNat) Zero [] []))))
                (LCon (Succ dNat))
                []
        dLet2 = NULetLive (Is MMany) dIdVal dBody2 (SUMult SMRefl)
     in case needUsagePreserve
            (RLet (RLam (RVar Zero)) (RApp (RVar Zero) (RApp (RVar Zero) (RCon (Succ dNat) Zero [] []))))
            dLet2
            (NDeref (Is (NCApp NCHole (RApp (RVar Zero) (RCon (Succ dNat) Zero [] [])))) RVLam (NCRApp NCRHole)) of
            NeedStepResult _ (NULetLive (Is MMany) _ _ _) SCNil -> True
            NeedStepResult _ _ _ -> False

-- | One closed datatype with one nullary constructor.
type NeedCaseSig = [MkDecl [] [MkCon []]]

-- | The selected constructor of the test datatype.
type NeedCaseUnit = ECon Zero Zero [] [] [] [] []

-- | An ordinary case that selects the same constructor.
type NeedCaseRedex = ECase TMultOne NeedCaseUnit (TCon Zero) [NeedCaseUnit]

-- | The result of the constructor case has the original datatype.
needCaseUnitTyping :: HasType NeedCaseSig [] NeedCaseUnit (TCon Zero)
needCaseUnitTyping = TyCon (LookupAlg LHere AlgInd) LHere KArgsNil SlotsNil

-- | The source expression of the shared case step.
needCaseRedexTyping :: HasType NeedCaseSig [] NeedCaseRedex (TCon Zero)
needCaseRedexTyping =
    TyCase
        KMultOne
        needCaseUnitTyping
        (LookupAlg LHere AlgInd)
        KArgsNil
        (LiftedResult (KCon LHere))
        (AltsCons SlotMultsNil needCaseUnitTyping AltsNil)

-- | Reuse the same nullary constructor step under either outer case.
needCaseUnitStep :: LiveNeedStep NeedCaseSig [] NeedCaseRedex NeedCaseUnit (TCon Zero) []
needCaseUnitStep = LiveNeedStep needCaseUnitTyping (TUOCon (LookupAlg LHere AlgInd) LHere (TSUNil (Is []))) SCNil (NCase ReadyEnd LHere)

-- | Preserve the arms of an ordinary constructor case.
testNeedCaseScrut :: Bool
testNeedCaseScrut =
    case preserveNeedCaseScrut
        MOne
        KMultOne
        MOOne
        (LookupAlg LHere AlgInd)
        KArgsNil
        (LiftedResult (KCon LHere))
        (AltsCons SlotMultsNil needCaseUnitTyping AltsNil)
        (TAUOne SlotMultsNil (TUOCon (LookupAlg LHere AlgInd) LHere (TSUNil (Is []))))
        needCaseUnitStep of
        LiveNeedStep (TyCase _ (TyCon _ LHere _ _) _ _ _ (AltsCons _ (TyCon _ LHere _ _) AltsNil)) (TUOCase _ MOOne _ _ _) SCNil (NCaseScrut (NCase ReadyEnd LHere)) -> True

-- | The retained arm keeps the original index. Its scrutinee changes.
testNeedCaseRScrut :: Bool
testNeedCaseRScrut =
    let idx = KTm needCaseRedexTyping Refl
        oldLink = CRefl idx
        newLink = CStep (SCase ReadyEnd LHere) needCaseUnitTyping needCaseRedexTyping
        arm = TyCoLam idx (KPro (LookupAlg LHere AlgInd) KArgsNil LHere FieldsOfNil KFieldsNil) KMatchability TyMatch
        armUse = TUOCoLam (TUOMatch (Is [ECoer (TTm (ECase TMultOne (ECon Zero Zero [] [] [] [] []) (TCon Zero) [ECon Zero Zero [] [] [] [] []])) (TPro Zero Zero [] [])])) SUZero
     in case preserveNeedCaseRScrut
            MOne
            KMultOne
            MOOne
            (LookupAlg LHere AlgInd)
            KArgsNil
            idx
            oldLink
            newLink
            KMatchability
            (AltsRCons FieldsOfNil FieldMultsNil arm AltsRNil)
            (TARUOne FieldsOfNil FieldMultsNil armUse)
            needCaseUnitStep of
            LiveNeedStep
                (TyCaseR _ (TyCon _ LHere _ _) _ (CTrans (CRefl _) (CStep (SCase ReadyEnd LHere) _ _)) _ _ _ (AltsRCons _ _ (TyCoLam _ _ _ TyMatch) AltsRNil))
                (TUOCaseR _ MOOne _ _ _)
                SCNil
                (NCaseRScrut (NCase ReadyEnd LHere)) -> True

-- | Both the scrutinee and the unchanged branches charge an open slot.
testNeedCaseMatchScrut :: Bool
testNeedCaseMatchScrut =
    let scrut =
            LiveNeedStep
                (TyVar EHere)
                (TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere)
                (subCtxRefl [UMult MOne, UZero])
                (NCase ReadyEnd LHere) ::
                LiveNeedStep
                    []
                    [ETerm TMatchability, ETerm TMatchability]
                    (ECaseMatch (EMatch Matchable) TMatchability (EVar Zero) (EVar Zero))
                    (EVar Zero)
                    TMatchability
                    [UMult MOne, UZero]
        branch = TyVar (EThere EHere)
        branchUse = TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere)
     in case preserveNeedCaseMatchScrut MOne (LiftedResult KMatchability) branch branch branchUse branchUse scrut of
            LiveNeedStep
                (TyCaseMatch (TyVar EHere) _ (TyVar (EThere EHere)) (TyVar (EThere EHere)))
                (TUOCaseMatch _ _ _ _)
                (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                (NCaseScrut (NCase ReadyEnd LHere)) -> True
            _ -> False

-- | Keep the literal key and both arms while stepping a typed scrutinee.
testNeedCaseLitScrut :: Bool
testNeedCaseLitScrut =
    case checkTypedUsage
        []
        []
        (ECaseMatch (EMatch Matchable) (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative (B1 BZero)))))
        (TyCaseMatch TyMatch PrimitiveResult TyLit TyLit) of
        Just (CheckedTypedUsage [] _) ->
            let scrut =
                    LiveNeedStep TyLit (TUOLit (Is [])) SCNil (NCase ReadyEnd LHere) ::
                        LiveNeedStep
                            []
                            []
                            (ECaseMatch (EMatch Matchable) (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative (B1 BZero)))))
                            (ELit (LInt (Nonnegative BZero)))
                            (TPrim PInt)
                            []
                armUse = TUOVar (Is [ETerm (TPrim PInt)]) (Is Zero) EHere
             in case preserveNeedCaseLitScrut
                    MOne
                    PrimitiveResult
                    (Refl :: validKeys PInt [LInt (Nonnegative BZero)] :~: True)
                    (LBCons (TyVar EHere) LBNil)
                    (TyVar EHere)
                    (TLUCons armUse (SUMult SMRefl) (TLUNil armUse (SUMult SMRefl)))
                    scrut of
                    LiveNeedStep
                        (TyCaseLit TyLit _ Refl (LBCons (TyVar EHere) LBNil) (TyVar EHere))
                        (TUOCaseLit _ _ _)
                        SCNil
                        (NCaseLitScrut (NCase ReadyEnd LHere)) -> True
                    _ -> False
        _ -> False

-- | A strict Solo case steps the producer in the erased function position.
testNeedCaseSoloScrut :: Bool
testNeedCaseSoloScrut =
    let scrut =
            LiveNeedStep (TySolo KMatchability TyMatch) (TUOSolo (TUOMatch (Is []))) SCNil (NCase ReadyEnd LHere) ::
                LiveNeedStep
                    []
                    []
                    (ECaseMatch (EMatch Matchable) (TSolo TMatchability) (ESolo (EMatch Unmatchable)) (ESolo (EMatch Matchable)))
                    (ESolo (EMatch Unmatchable))
                    (TSolo TMatchability)
                    []
        armUse = TUOLam (Is MOne) MOOne (TUOVar (Is [ETerm TMatchability]) (Is Zero) EHere) (SUMult SMRefl)
     in case preserveNeedCaseSoloScrut
            MOne
            SoloOne
            MOOne
            (TyLam KMultOne KMatchability (TyVar EHere) (FreshTyFlag Zero TMatchability Refl))
            KMatchability
            armUse
            scrut of
            LiveNeedStep (TyCaseSolo SoloOne (TySolo _ TyMatch) (TyLam _ _ (TyVar EHere) _) _) (TUOCaseSolo _ MOOne _ _) SCNil (NAppL (NCase ReadyEnd LHere)) -> True
            _ -> False

-- | The demanded variable is outside the nested let.
type NeedNestedMatch =
    ELet
        TMultMany
        TMatchability
        (EMatch Matchable)
        (ECaseMatch (EVar (Succ Zero)) TMatchability (EMatch Matchable) (EMatch Unmatchable))

-- | Only the let changes the hole depth.
type NeedNestedMatchCtx =
    NCLet (RCon Zero Zero [] []) (NCCase NCHole [RCon Zero Zero [] [], RCon Zero (Succ Zero) [] []])

-- | The matchability case keeps the let body's tracked slot.
needNestedMatchSpine :: LetBodySpine Zero NeedNestedMatch NeedNestedMatchCtx
needNestedMatchSpine = LetSpineLet (LetSpineCaseMatch LetSpineVar)

-- | A spent cell cannot supply this nested typed demand.
refuteSpentNestedMatch :: SpentOneBody [] [] TMatchability (EMatch Matchable) NeedNestedMatch TMatchability delta -> Void
refuteSpentNestedMatch = spentOneBodyNotDemanded needNestedMatchSpine (NCRLet (NCRCase NCRHole))

-- | The selected variable keeps its One charge under a let and a case.
testNeedNestedMatchSpine :: Bool
testNeedNestedMatchSpine =
    case letBodySpineErases
        Zero
        (ELet TMultMany TMatchability (EMatch Matchable) (ECaseMatch (EVar (Succ Zero)) TMatchability (EMatch Matchable) (EMatch Unmatchable)))
        (NCLet (RCon Zero Zero [] []) (NCCase NCHole [RCon Zero Zero [] [], RCon Zero (Succ Zero) [] []]))
        needNestedMatchSpine of
        Refl -> case checkTypedUsage
            []
            [ETerm TMatchability]
            (ELet TMultMany TMatchability (EMatch Matchable) (ECaseMatch (EVar (Succ Zero)) TMatchability (EMatch Matchable) (EMatch Unmatchable)))
            ( TyLet
                KMultMany
                KMatchability
                TyMatch
                (TyCaseMatch (TyVar (EThere EHere)) (LiftedResult KMatchability) TyMatch TyMatch)
                (FreshTyFlag Zero TMatchability Refl)
                LetIndexMany
            ) of
            Just
                ( CheckedTypedUsage
                        [UMult MOne]
                        (TUOLet _ MOMany _ (TUOCaseMatch (Is MOne) (TUOVar _ (Is (Succ Zero)) (EThere EHere)) _ _) _ _)
                    ) -> True
            _ -> False

-- | The translated saturated worker call charges both raw Int# slots at Many.
testIntAddUsage :: Bool
testIntAddUsage =
    case checkTypedUsage
        []
        [ETerm (TPrim PInt), ETerm (TPrim PInt)]
        (EIntAdd Int64Bits (EVar (Succ Zero)) (EVar Zero))
        (TyIntAdd (TyVar (EThere EHere)) (TyVar EHere)) of
        Just (CheckedTypedUsage [UMult MMany, UMult MMany] (TUOIntAdd (TUOVar _ _ (EThere EHere)) (TUOVar _ _ EHere))) -> True
        _ -> False

-- | A linear input cannot feed either Many operand of the primitive.
testIntAddRejectOne :: Bool
testIntAddRejectOne =
    isNothing
        ( checkTypedUsage
            []
            []
            ( ELam
                ModeP
                TMultOne
                TMatchability
                ( EIntAdd
                    Int64Bits
                    (ECaseMatch (EVar Zero) (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative BZero))))
                    (ELit (LInt (Nonnegative BZero)))
                )
            )
            (TyLam KMultOne KMatchability (TyIntAdd (TyCaseMatch (TyVar EHere) PrimitiveResult TyLit TyLit) TyLit) (FreshTyFlag Zero (TPrim PInt) Refl))
        )
        && isNothing
            ( checkTypedUsage
                []
                []
                ( ELam
                    ModeP
                    TMultOne
                    TMatchability
                    ( EIntAdd
                        Int64Bits
                        (ELit (LInt (Nonnegative BZero)))
                        (ECaseMatch (EVar Zero) (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative BZero))))
                    )
                )
                (TyLam KMultOne KMatchability (TyIntAdd TyLit (TyCaseMatch (TyVar EHere) PrimitiveResult TyLit TyLit)) (FreshTyFlag Zero (TPrim PInt) Refl))
            )

-- | The same live operand step keeps its charge in either valid position.
testIntAddOperandSteps :: Bool
testIntAddOperandSteps =
    let scrut =
            LiveNeedStep
                (TyVar (EThere EHere))
                (TUOVar (Is [ETerm (TPrim PInt), ETerm (TPrim PInt)]) (Is (Succ Zero)) (EThere EHere))
                (subCtxRefl [UZero, UMult MOne])
                (NCase ReadyEnd LHere) ::
                LiveNeedStep
                    []
                    [ETerm (TPrim PInt), ETerm (TPrim PInt)]
                    (ECaseMatch (EMatch Matchable) (TPrim PInt) (EVar (Succ Zero)) (EVar (Succ Zero)))
                    (EVar (Succ Zero))
                    (TPrim PInt)
                    [UZero, UMult MOne]
     in case ( preserveNeedIntAddLeft
                (TyVar EHere)
                (TUOVar (Is [ETerm (TPrim PInt), ETerm (TPrim PInt)]) (Is Zero) EHere)
                scrut
             , preserveNeedIntAddRight [ETerm (TPrim PInt), ETerm (TPrim PInt)] scrut
             ) of
            ( LiveNeedStep
                    (TyIntAdd (TyVar (EThere EHere)) (TyVar EHere))
                    (TUOIntAdd _ _)
                    (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil))
                    (NIntAddLeft (NCase ReadyEnd LHere))
                , LiveNeedStep
                    (TyIntAdd TyLit (TyVar (EThere EHere)))
                    (TUOIntAdd _ _)
                    (SCCons UZero UZero _ (SCCons (UMult MMany) (UMult MMany) _ SCNil))
                    (NIntAddRight (NCase ReadyEnd LHere))
                ) -> True
            _ -> False

-- | The same inputs wrap at 32 bits and stay positive at 64 bits.
testIntAddValueWrap :: Bool
testIntAddValueWrap =
    let ones5 n = B1 (B1 (B1 (B1 (B1 n))))
        ones15 n = ones5 (ones5 (ones5 n))
        n30 = ones15 (ones15 BZero)
        n31 = B1 n30
     in check Int32Bits (Nonnegative n31) (Negative n31)
            && check Int64Bits (Nonnegative n31) (Nonnegative (B2 n30))
  where
    check :: foreach (w :: IntWidth) (a :: Signed) (expected :: Signed) -> Bool
    check w a expected =
        case preserveNeedIntAddValues [ETerm TMatchability] w a (Nonnegative (B1 BZero)) of
            LiveNeedStep TyLit (TUOLit _) (SCCons UZero UZero _ SCNil) edge ->
                case needStepTarget (RIntAdd w (RLit (LInt a)) (RLit (LInt (Nonnegative (B1 BZero))))) edge of
                    Is (RLit actual) -> isJust (eqPrimLit actual (LInt expected))

-- | A lifted variable demands one branch that returns an Int#.
type DemandIntOperand =
    ECaseMatch (EVar Zero) (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative (B1 BZero))))

-- | The erased Int# observation keeps the tracked slot at depth zero.
type DemandIntOperandCtx =
    NCCase NCHole [RLit (LInt (Nonnegative BZero)), RLit (LInt (Nonnegative (B1 BZero)))]

-- | Forcing the left operand requires a live cell at this slot.
refuteSpentIntAddLeft ::
    SpentOneBody [] [] TMatchability (EMatch Matchable) (EIntAdd Int64Bits DemandIntOperand (ELit (LInt (Nonnegative BZero)))) (TPrim PInt) delta -> Void
refuteSpentIntAddLeft =
    spentOneBodyNotDemanded
        (LetSpineIntAddLeft (LetSpineCaseMatch LetSpineVar))
        (NCRIntAddLeft (NCRCase NCRHole) :: NeedCtxReady (NCIntAddLeft Int64Bits DemandIntOperandCtx (RLit (LInt (Nonnegative BZero)))))

-- | A literal left operand exposes the right operand's typed demand.
refuteSpentIntAddRight ::
    SpentOneBody [] [] TMatchability (EMatch Matchable) (EIntAdd Int64Bits (ELit (LInt (Nonnegative BZero))) DemandIntOperand) (TPrim PInt) delta -> Void
refuteSpentIntAddRight =
    spentOneBodyNotDemanded
        (LetSpineIntAddRight (LetSpineCaseMatch LetSpineVar))
        (NCRIntAddRight (NCRCase NCRHole) :: NeedCtxReady (NCIntAddRight Int64Bits (Nonnegative BZero) DemandIntOperandCtx))

-- | Each operand path charges the original lifted variable at Many.
testIntAddDemandSpines :: Bool
testIntAddDemandSpines =
    let operandTyping = TyCaseMatch (TyVar EHere) PrimitiveResult TyLit TyLit
     in case ( checkTypedUsage
                []
                [ETerm TMatchability]
                ( EIntAdd
                    Int64Bits
                    (ECaseMatch (EVar Zero) (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative (B1 BZero)))))
                    (ELit (LInt (Nonnegative BZero)))
                )
                (TyIntAdd operandTyping TyLit)
             , checkTypedUsage
                []
                [ETerm TMatchability]
                ( EIntAdd
                    Int64Bits
                    (ELit (LInt (Nonnegative BZero)))
                    (ECaseMatch (EVar Zero) (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative (B1 BZero)))))
                )
                (TyIntAdd TyLit operandTyping)
             ) of
            ( Just (CheckedTypedUsage [UMult MMany] (TUOIntAdd (TUOCaseMatch _ (TUOVar _ (Is Zero) EHere) _ _) (TUOLit _)))
                , Just (CheckedTypedUsage [UMult MMany] (TUOIntAdd (TUOLit _) (TUOCaseMatch _ (TUOVar _ (Is Zero) EHere) _ _)))
                ) -> True
            _ -> False

-- | The two flags select different variables under the same joined budget.
testNeedCaseMatchSelection :: Bool
testNeedCaseMatchSelection =
    let yes = TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere
        no = TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere)
     in case ( preserveNeedCaseMatchM [ETerm TMatchability, ETerm TMatchability] MOne (TyVar EHere) yes no
             , preserveNeedCaseMatchU [ETerm TMatchability, ETerm TMatchability] MOne (TyVar (EThere EHere)) yes no
             ) of
            ( LiveNeedStep
                    (TyVar EHere)
                    (TUOVar _ (Is Zero) EHere)
                    (SCCons (UMult MOne) (UMult MMany) _ (SCCons UZero (UMult MMany) _ SCNil))
                    (NCase ReadyEnd LHere)
                , LiveNeedStep
                    (TyVar (EThere EHere))
                    (TUOVar _ (Is (Succ Zero)) (EThere EHere))
                    (SCCons UZero (UMult MMany) _ (SCCons (UMult MOne) (UMult MMany) _ SCNil))
                    (NCase ReadyEnd (LThere LHere))
                ) -> True
            _ -> False

-- | Select constructor one after skipping a field-bearing constructor.
testNeedCaseNullary :: Bool
testNeedCaseNullary =
    let declaration = LookupAlg LHere AlgInd :: LookupAlg [MkDecl [] [MkCon [SField TMultOne TMatchability], MkCon []]] Zero [] [MkCon [SField TMultOne TMatchability], MkCon []]
        fields = SlotMultsField MPOneL SlotMultsNil
        fieldArm = TyLam KMultOne KMatchability (TyVar EHere) (FreshTyFlag Zero TMatchability Refl)
        fieldUse = TUOLam (Is MOne) MOOne (TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere) (SUMult SMRefl)
        nullaryArm = TyVar EHere
        nullaryUse = TUOVar (Is [ETerm TMatchability]) (Is Zero) EHere
        armTypes = AltsCons fields fieldArm (AltsCons SlotMultsNil nullaryArm AltsNil)
        armUses = TAUCons fields fieldUse (TAUOne SlotMultsNil nullaryUse)
     in case preserveNeedCaseNullary
            [ETerm TMatchability]
            MOne
            [ELam ModeP TMultOne TMatchability (EVar Zero), EVar Zero]
            MOOne
            declaration
            KArgsNil
            (LThere LHere)
            (LThere LHere)
            armTypes
            armUses of
            LiveNeedStep
                (TyVar EHere)
                (TUOVar _ (Is Zero) EHere)
                (SCCons (UMult MOne) (UMult MMany) _ SCNil)
                (NCase ReadyEnd (LThere LHere)) -> True
            _ -> False

-- | The second retained arm receives the original proof at its exact tag.
testNeedCaseRNullary :: Bool
testNeedCaseRNullary =
    let declaration = LookupAlg LHere AlgInd :: LookupAlg [MkDecl [] [MkCon [], MkCon []]] Zero [] [MkCon [], MkCon []]
        other = KPro declaration KArgsNil LHere FieldsOfNil KFieldsNil
        selected = KPro declaration KArgsNil (LThere LHere) FieldsOfNil KFieldsNil
        sourceLink = CRefl selected
        otherType = TyCoLam selected other KMatchability TyMatch
        selectedType = TyCoLam selected selected KMatchability (TyVar (EThere EHere))
        otherUse =
            TUOCoLam
                (TUOMatch (Is [ECoer (TPro Zero (Succ Zero) [] []) (TPro Zero Zero [] []), ETerm TMatchability]))
                SUZero
        selectedUse =
            TUOCoLam
                (TUOVar (Is [ECoer (TPro Zero (Succ Zero) [] []) (TPro Zero (Succ Zero) [] []), ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere))
                SUZero
        armTypes = AltsRCons FieldsOfNil FieldMultsNil otherType (AltsRCons FieldsOfNil FieldMultsNil selectedType AltsRNil)
        armUses = TARUCons FieldsOfNil FieldMultsNil otherUse (TARUOne FieldsOfNil FieldMultsNil selectedUse)
     in case preserveNeedCaseRNullary
            [ETerm TMatchability]
            MOne
            (Succ Zero)
            (CoRefl (TPro Zero (Succ Zero) [] []))
            TMatchability
            [ ECoLam (TPro Zero (Succ Zero) [] []) (TPro Zero Zero [] []) (EMatch Unmatchable)
            , ECoLam (TPro Zero (Succ Zero) [] []) (TPro Zero (Succ Zero) [] []) (EVar (Succ Zero))
            ]
            MOOne
            declaration
            KArgsNil
            (LThere LHere)
            (LThere LHere)
            sourceLink
            armTypes
            armUses of
            LiveNeedStep
                (TyCoApp (TyCoLam _ _ _ (TyVar (EThere EHere))) (CRefl _))
                (TUOCoApp (TUOCoLam (TUOVar _ (Is (Succ Zero)) (EThere EHere)) SUZero))
                (SCCons (UMult MOne) (UMult MMany) _ SCNil)
                (NCaseR ReadyEnd (LThere LHere)) -> True
            _ -> False

-- | Select two distinct lifted fields and preserve their refinement and charges.
testNeedCaseRFields :: Bool
testNeedCaseRFields =
    let declaration = LookupAlg LHere AlgInd :: LookupAlg [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability, SField TMultMany TMatchability]]] Zero [] [MkCon [], MkCon [SField TMultOne TMatchability, SField TMultMany TMatchability]]
        fields = FieldsOfCons (FieldsOfCons FieldsOfNil)
        grades = FieldMultsCons MPOneL (FieldMultsCons MPOneL FieldMultsNil)
        conFields = SlotsField (TyVar EHere) (SlotsField (TyVar (EThere EHere)) SlotsNil)
        uses =
            TSUField
                (Is MOne)
                MOOne
                (TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere)
                (TSUField (Is MMany) MOMany (TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere)) (TSUNil (Is [ETerm TMatchability, ETerm TMatchability])))
        sourceKind = KPro declaration KArgsNil (LThere LHere) fields (KFieldsCons (KVarO EHere) (KFieldsCons (KVarO (EThere EHere)) KFieldsNil))
        sourceLink = CRefl sourceKind
        otherKind = KPro declaration KArgsNil LHere FieldsOfNil KFieldsNil
        skipped = TyCoLam sourceKind otherKind KMatchability TyMatch
        armIndex =
            KPro
                declaration
                KArgsNil
                (LThere LHere)
                fields
                (KFieldsCons (KVarO (EThere (EThere EHere))) (KFieldsCons (KVarO (EThere (EThere (EThere EHere)))) KFieldsNil))
        matchIndex =
            KPro
                declaration
                KArgsNil
                (LThere LHere)
                fields
                (KFieldsCons (KVarR (EThere EHere)) (KFieldsCons (KVarR EHere) KFieldsNil))
        retFirst = TyVarR (EThere (EThere EHere))
        retSecond = TyVarR (EThere EHere)
        armKind = KCoArr armIndex matchIndex KMatchability
        chosen =
            TyLamR
                KMultOne
                KMatchability
                (KPi Refl KMultMany KMatchability armKind)
                ( TyLamR
                    KMultMany
                    KMatchability
                    armKind
                    (TyCoLam armIndex matchIndex KMatchability (TyCaseMatch retSecond (LiftedResult KMatchability) retFirst retFirst))
                )
        firstUse =
            TUOCoLam
                (TUOMatch (Is [ECoer (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)]) (TPro Zero Zero [] []), ETerm TMatchability, ETerm TMatchability]))
                SUZero
        bodyG =
            Is
                [ ECoer (TPro Zero (Succ Zero) [] [TVar (Succ (Succ Zero)), TVar (Succ (Succ (Succ Zero)))]) (TPro Zero (Succ Zero) [] [TVar (Succ Zero), TVar Zero])
                , ERet TMatchability
                , ERet TMatchability
                , ETerm TMatchability
                , ETerm TMatchability
                ]
        useFirst = TUOVarR bodyG (Is (Succ (Succ Zero))) (EThere (EThere EHere))
        useSecond = TUOVarR bodyG (Is (Succ Zero)) (EThere EHere)
        secondUse =
            TUOLamR
                (Is MOne)
                MOOne
                ( TUOLamR
                    (Is MMany)
                    MOMany
                    (TUOCoLam (TUOCaseMatch (Is MOne) useSecond useFirst useFirst) SUZero)
                    (SUMult SMOne)
                )
                (SUMult SMRefl)
        armUses = TARUCons FieldsOfNil FieldMultsNil firstUse (TARUOne fields grades secondUse)
        types = AltsRCons FieldsOfNil FieldMultsNil skipped (AltsRCons fields grades chosen AltsRNil)
        typing =
            TyCaseR
                KMultOne
                (TyCon declaration (LThere LHere) KArgsNil conFields)
                sourceKind
                sourceLink
                declaration
                KArgsNil
                KMatchability
                types
     in case ( checkTypedUsage
                [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability, SField TMultMany TMatchability]]]
                [ETerm TMatchability, ETerm TMatchability]
                ( ECaseR
                    TMultOne
                    (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)])
                    (ECon Zero (Succ Zero) [] [TagTm, TagTm] [] [] [EVar Zero, EVar (Succ Zero)])
                    (CoRefl (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)]))
                    TMatchability
                    [ ECoLam (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)]) (TPro Zero Zero [] []) (EMatch Unmatchable)
                    , ELamR
                        ModeP
                        Required
                        TMultOne
                        TMatchability
                        ( ELamR
                            ModeP
                            Required
                            TMultMany
                            TMatchability
                            ( ECoLam
                                (TPro Zero (Succ Zero) [] [TVar (Succ (Succ Zero)), TVar (Succ (Succ (Succ Zero)))])
                                (TPro Zero (Succ Zero) [] [TVar (Succ Zero), TVar Zero])
                                (ECaseMatch (EVar (Succ Zero)) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))
                            )
                        )
                    ]
                )
                typing
             , stepOfIn
                [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability, SField TMultMany TMatchability]]]
                NoRoles
                [ETerm TMatchability, ETerm TMatchability]
                ( ECaseR
                    TMultOne
                    (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)])
                    (ECon Zero (Succ Zero) [] [TagTm, TagTm] [] [] [EVar Zero, EVar (Succ Zero)])
                    (CoRefl (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)]))
                    TMatchability
                    [ ECoLam (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)]) (TPro Zero Zero [] []) (EMatch Unmatchable)
                    , ELamR
                        ModeP
                        Required
                        TMultOne
                        TMatchability
                        ( ELamR
                            ModeP
                            Required
                            TMultMany
                            TMatchability
                            ( ECoLam
                                (TPro Zero (Succ Zero) [] [TVar (Succ (Succ Zero)), TVar (Succ (Succ (Succ Zero)))])
                                (TPro Zero (Succ Zero) [] [TVar (Succ Zero), TVar Zero])
                                (ECaseMatch (EVar (Succ Zero)) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))
                            )
                        )
                    ]
                )
             ) of
            (Just (CheckedTypedUsage [UMult MOne, UMult MMany] (TUOCaseR (Is MOne) MOOne _ _ _)), Just (Stepped _ (SCaseR (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd)) (LThere LHere)))) ->
                case preserveNeedCaseRFields
                    [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability, SField TMultMany TMatchability]]]
                    MOne
                    TMultOne
                    Zero
                    (Succ Zero)
                    []
                    [SField TMultOne TMatchability, SField TMultMany TMatchability]
                    [EVar Zero, EVar (Succ Zero)]
                    (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)])
                    (CoRefl (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)]))
                    TMatchability
                    [ ECoLam (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)]) (TPro Zero Zero [] []) (EMatch Unmatchable)
                    , ELamR
                        ModeP
                        Required
                        TMultOne
                        TMatchability
                        ( ELamR
                            ModeP
                            Required
                            TMultMany
                            TMatchability
                            ( ECoLam
                                (TPro Zero (Succ Zero) [] [TVar (Succ (Succ Zero)), TVar (Succ (Succ (Succ Zero)))])
                                (TPro Zero (Succ Zero) [] [TVar (Succ Zero), TVar Zero])
                                (ECaseMatch (EVar (Succ Zero)) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))
                            )
                        )
                    ]
                    MOOne
                    declaration
                    KArgsNil
                    (LThere LHere)
                    (LThere LHere)
                    conFields
                    uses
                    sourceLink
                    types
                    armUses of
                    LiveNeedStep
                        (TyCoApp (TyAppR (TyAppR _ (TyVar EHere)) (TyVar (EThere EHere))) (CRefl _))
                        (TUOCoApp (TUOAppR _ MOMany (TUOAppR _ MOOne _ (TUOVar _ (Is Zero) EHere)) (TUOVar _ (Is (Succ Zero)) (EThere EHere))))
                        (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil))
                        (NCaseR (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd)) (LThere LHere)) -> True
                    _ -> False
            _ -> False

-- | One field supplies the argument. A distinct free slot supplies the arm.
testNeedCaseFieldOne :: Bool
testNeedCaseFieldOne =
    let declaration = LookupAlg LHere AlgInd :: LookupAlg [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability]]] Zero [] [MkCon [], MkCon [SField TMultOne TMatchability]]
        slots = SlotMultsField MPOneL SlotMultsNil
        fieldUse = TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere
        capture = TUOVar (Is [ETerm TMatchability, ETerm TMatchability, ETerm TMatchability]) (Is (Succ (Succ Zero))) (EThere (EThere EHere))
        captured = TyVar (EThere (EThere EHere))
        second = ELam ModeP TMultOne TMatchability (ECaseMatch (EVar Zero) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))
        secondType = TyLam KMultOne KMatchability (TyCaseMatch (TyVar EHere) (LiftedResult KMatchability) captured captured) (FreshTyFlag Zero TMatchability Refl)
        secondUse =
            TUOLam
                (Is MOne)
                MOOne
                ( TUOCaseMatch
                    (Is MOne)
                    (TUOVar (Is [ETerm TMatchability, ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere)
                    capture
                    capture
                )
                (SUMult SMRefl)
        armTypes = AltsCons SlotMultsNil TyMatch (AltsCons slots secondType AltsNil)
        armUses = TAUCons SlotMultsNil (TUOMatch (Is [ETerm TMatchability, ETerm TMatchability])) (TAUOne slots secondUse)
     in case stepOfIn
            [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability]]]
            NoRoles
            [ETerm TMatchability, ETerm TMatchability]
            (ECase TMultOne (ECon Zero (Succ Zero) [] [TagTm] [] [] [EVar Zero]) TMatchability [EMatch Unmatchable, second]) of
            Just (Stepped (EApp (ELam ModeP TMultOne TMatchability (ECaseMatch (EVar Zero) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))) (EVar Zero)) (SCase (ReadyLazy LazyTm ReadyEnd) (LThere LHere))) ->
                case preserveNeedCaseField
                    MOne
                    TMatchability
                    [EMatch Unmatchable, ELam ModeP TMultOne TMatchability (ECaseMatch (EVar Zero) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))]
                    MOOne
                    declaration
                    KArgsNil
                    (LThere LHere)
                    (LThere LHere)
                    (SlotsField (TyVar EHere) SlotsNil)
                    (TSUField (Is MOne) MOOne fieldUse (TSUNil (Is [ETerm TMatchability, ETerm TMatchability])))
                    armTypes
                    armUses of
                    LiveNeedStep
                        (TyApp (TyLam _ _ _ _) (TyVar EHere))
                        (TUOApp _ MOOne (TUOLam _ MOOne _ _) (TUOVar _ (Is Zero) EHere))
                        (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MMany) _ SCNil))
                        (NCase (ReadyLazy LazyTm ReadyEnd) (LThere LHere)) -> True
                    _ -> False
            _ -> False

-- | A Many field keeps its type parameter and its charge under a One case.
testNeedCaseFieldMany :: Bool
testNeedCaseFieldMany =
    let declaration = LookupAlg LHere AlgInd :: LookupAlg [MkDecl [KType] [MkCon [], MkCon [SField TMultMany (TVar Zero)]]] Zero [KType] [MkCon [], MkCon [SField TMultMany (TVar Zero)]]
        slots = SlotMultsField MPOneL SlotMultsNil
        args = KArgsCons KMatchability KArgsNil
        conSlots = SlotsField (TyVar EHere) SlotsNil
        fieldUse = TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere
        capture = TUOVar (Is [ETerm TMatchability, ETerm TMatchability, ETerm TMatchability]) (Is (Succ (Succ Zero))) (EThere (EThere EHere))
        secondUse =
            TUOLam
                (Is MMany)
                MOMany
                (TUOCaseMatch (Is MOne) (TUOVar (Is [ETerm TMatchability, ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere) capture capture)
                (SUMult SMOne)
        armUse = TAUCons SlotMultsNil (TUOMatch (Is [ETerm TMatchability, ETerm TMatchability])) (TAUOne slots secondUse)
        captured = TyVar (EThere (EThere EHere))
        secondType = TyLam KMultMany KMatchability (TyCaseMatch (TyVar EHere) (LiftedResult KMatchability) captured captured) (FreshTyFlag Zero TMatchability Refl)
        armTypes = AltsCons SlotMultsNil TyMatch (AltsCons slots secondType AltsNil)
     in case checkTypedUsage
            [MkDecl [KType] [MkCon [], MkCon [SField TMultMany (TVar Zero)]]]
            [ETerm TMatchability, ETerm TMatchability]
            ( ECase
                TMultOne
                (ECon Zero (Succ Zero) [TMatchability] [TagTm] [] [] [EVar Zero])
                TMatchability
                [EMatch Unmatchable, ELam ModeP TMultMany TMatchability (ECaseMatch (EVar Zero) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))]
            )
            (TyCase KMultOne (TyCon declaration (LThere LHere) args conSlots) declaration args (LiftedResult KMatchability) armTypes) of
            Just (CheckedTypedUsage [UMult MMany, UMult MMany] (TUOCase (Is MOne) MOOne _ (TUOCon _ (LThere LHere) (TSUField (Is MMany) MOMany _ (TSUNil _))) _)) ->
                case preserveNeedCaseField
                    MOne
                    TMatchability
                    [EMatch Unmatchable, ELam ModeP TMultMany TMatchability (ECaseMatch (EVar Zero) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))]
                    MOOne
                    declaration
                    args
                    (LThere LHere)
                    (LThere LHere)
                    conSlots
                    (TSUField (Is MMany) MOMany fieldUse (TSUNil (Is [ETerm TMatchability, ETerm TMatchability])))
                    armTypes
                    armUse of
                    LiveNeedStep
                        (TyApp (TyLam _ _ _ _) (TyVar EHere))
                        (TUOApp _ MOMany (TUOLam _ MOMany _ _) (TUOVar _ (Is Zero) EHere))
                        (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MMany) _ SCNil))
                        (NCase (ReadyLazy LazyTm ReadyEnd) (LThere LHere)) -> True
                    _ -> False
            _ -> False

-- | Phase 1 kernel signature with Bool (0), Nat (1), LPair (2), Ur (3), Tag (4), LTrans (5).
phase1Sig :: Sig
phase1Sig =
    [ MkDecl [] [MkCon [], MkCon []]
    , MkDecl [] [MkCon [], MkCon [SField TMultOne (TCon (Succ Zero))]]
    , MkDecl [] [MkCon [SField TMultOne (TCon (Succ Zero)), SField TMultOne (TCon (Succ Zero))]]
    , MkDecl [] [MkCon [SField TMultMany (TCon (Succ Zero))]]
    , MkDecl [KTy (TCon (Succ Zero))] [MkCon []]
    , MkNewDecl [] (TArr ModeP unmatchableTy TMultOne (TCon (Succ Zero)) (TCon (Succ Zero)))
    ]

-- | Phase 1 bridge, ESubMult, CoSelMult/CoSelMultR, and LetIndexOk checks.
testPhase1KernelAndBridge :: Bool
testPhase1KernelAndBridge =
    let natT = TCon (Succ Zero)
        pairT = TCon (Succ (Succ Zero))
        urT = TCon (Succ (Succ (Succ Zero)))
        tagT i = TApp (TCon (Succ (Succ (Succ (Succ Zero))))) i
        ltransT = TCon (Succ (Succ (Succ (Succ (Succ Zero)))))
        zE = ECon (Succ Zero) Zero [] [] [] [] []
        mkPair a b = ECon (Succ (Succ Zero)) Zero [] [TagTm, TagTm] [] [] [a, b]
        -- 1. tyToMult . multToTy == Just
        rtOk = case tyToMultMultToTy (MMul MOne (MVar Zero)) of
            Refl -> tyToMult (multToTy MMany) == Just MMany
        -- 2. checkLinearClosed accepts linear swap, Ur dup, linear ESubMult weakening, and LTrans newtype
        swapE = ELam ModeP TMultOne pairT (ECase TMultOne (EVar Zero) pairT [ELam ModeP TMultOne natT (ELam ModeP TMultOne natT (mkPair (EVar Zero) (EVar (Succ Zero))))])
        urDupE = ELam ModeP TMultOne urT (ECase TMultOne (EVar Zero) pairT [ELam ModeP TMultMany natT (mkPair (EVar Zero) (EVar Zero))])
        badDupE = ELam ModeP TMultOne natT (mkPair (EVar Zero) (EVar Zero))
        badDropE = ELam ModeP TMultOne natT zE
        linIdE = ELam ModeP TMultOne natT (EVar Zero)
        weakenE = ESubMult linIdE (SMCoOne ModeP unmatchableTy TMultMany natT natT)
        ltransWrapE = ECastR linIdE (RCoSym (RCoNew (Succ (Succ (Succ (Succ (Succ Zero))))) []))
        hasJust :: Maybe a -> Bool
        hasJust (Just _) = True
        hasJust Nothing = False
        hasNothing :: Maybe a -> Bool
        hasNothing Nothing = True
        hasNothing (Just _) = False
        swapT = TArr ModeP unmatchableTy TMultOne pairT pairT
        urDupT = TArr ModeP unmatchableTy TMultOne urT pairT
        weakenT = TArr ModeP unmatchableTy TMultMany natT natT
        badDupT = TArr ModeP unmatchableTy TMultOne natT pairT
        badDropT = TArr ModeP unmatchableTy TMultOne natT natT
        fuel = Succ (Succ (Succ (Succ Zero)))
        bridgePosOk =
            hasJust (checkClosed phase1Sig swapE)
                && hasJust (checkLinearClosed fuel phase1Sig swapE swapT)
                && hasJust (checkClosed phase1Sig urDupE)
                && hasJust (checkLinearClosed fuel phase1Sig urDupE urDupT)
                && hasJust (checkClosed phase1Sig weakenE)
                && eraseTerm weakenE == eraseTerm linIdE
                && hasJust (checkLinearClosed fuel phase1Sig weakenE weakenT)
                && hasJust (checkClosed phase1Sig ltransWrapE)
                && hasJust (checkLinearClosed fuel phase1Sig ltransWrapE ltransT)
        bridgeNegOk =
            hasJust (checkClosed phase1Sig badDupE)
                && hasNothing (checkLinearClosed fuel phase1Sig badDupE badDupT)
                && hasJust (checkClosed phase1Sig badDropE)
                && hasNothing (checkLinearClosed fuel phase1Sig badDropE badDropT)
        -- 3. CORE.md 3.1/3.2 LetIndexOk in TyLet: MOne let-bound TermVarTy rejected; MMany accepted; unused MOne accepted
        letIdxTagE = EApp (ELam ModeP TMultMany (tagT (TVar Zero)) zE) (ECon (Succ (Succ (Succ (Succ Zero)))) Zero [TVar Zero] [] [] [] [])
        letIdxBad = ELet TMultOne natT zE letIdxTagE
        letIdxMany = ELet TMultMany natT zE letIdxTagE
        letIdxUnused = ELet TMultOne natT zE (EVar Zero)
        letIdxOk =
            hasNothing (checkClosed phase1Sig letIdxBad)
                && hasJust (checkClosed phase1Sig letIdxMany)
                && hasJust (checkClosed phase1Sig letIdxUnused)
        -- 4. CoSelMult and CoSelMultR accept valid arrow equalities and reject non-arrow equalities
        arr1 = TArr ModeP unmatchableTy TMultOne natT natT
        selNomOk =
            hasJust
                ( checkClosed
                    phase1Sig
                    ( ECoLam
                        arr1
                        arr1
                        (ELam ModeP TMultMany (TCoArr TMultOne TMultOne natT) (ECast (EVar Zero) (CoCoArr (CoSelMult (CoVar (Succ Zero))) (CoRefl TMultOne) (CoRefl natT))))
                    )
                )
        selRepOk =
            hasJust
                ( checkClosed
                    phase1Sig
                    ( ECoLamR
                        arr1
                        arr1
                        (ELam ModeP TMultMany (TCoArr TMultOne TMultOne natT) (ECast (EVar Zero) (CoCoArr (CoSelMultR (RCoVar (Succ Zero))) (CoRefl TMultOne) (CoRefl natT))))
                    )
                )
        selBadRejected =
            hasNothing
                ( checkClosed
                    phase1Sig
                    ( ECoLam
                        natT
                        natT
                        (ELam ModeP TMultMany (TCoArr TMultOne TMultOne natT) (ECast (EVar Zero) (CoCoArr (CoSelMult (CoVar (Succ Zero))) (CoRefl TMultOne) (CoRefl natT))))
                    )
                )
     in rtOk && bridgePosOk && bridgeNegOk && letIdxOk && selNomOk && selRepOk && selBadRejected

-- | Phase 2b polymorphic TypedUsageOk checks over HasType (polymorphic LPair, ESubMult, and rejecting dup/drop).
testTypedUsage :: Bool
testTypedUsage =
    let natT = TCon (Succ Zero)
        urT = TCon (Succ (Succ (Succ Zero)))
        dPoly = Succ (Succ (Succ (Succ (Succ (Succ Zero)))))
        -- Append polymorphic PolyPair :: Type -> Type -> Type with two %1 fields (slot 2 shifts past slot 1)
        polyPairDecl = MkDecl [KType, KType] [MkCon [SField TMultOne (TVar (Succ Zero)), SField TMultOne (TVar (Succ Zero))]]
        sig = phase1Sig ++ [polyPairDecl]
        polyPairUrT = TApp (TApp (TCon dPoly) urT) urT
        mkUrE x = ECon (Succ (Succ (Succ Zero))) Zero [] [TagTm] [] [] [x]
        mkPolyPairUr a b = ECon dPoly Zero [urT, urT] [TagTm, TagTm] [] [] [a, b]
        dupPolyUrE =
            ELam
                ModeP
                TMultOne
                urT
                ( ECase
                    TMultOne
                    (EVar Zero)
                    polyPairUrT
                    [ELam ModeP TMultMany natT (mkPolyPairUr (mkUrE (EVar Zero)) (mkUrE (EVar Zero)))]
                )
        badDupPolyE = ELam ModeP TMultOne urT (mkPolyPairUr (EVar Zero) (EVar Zero))
        zE = ECon (Succ Zero) Zero [] [] [] [] []
        badDropE = ELam ModeP TMultOne natT zE
        weakenE = ESubMult (ELam ModeP TMultOne natT (EVar Zero)) (SMCoOne ModeP unmatchableTy TMultMany natT natT)
        acceptsLinear :: foreach (e :: Expr) -> Bool
        acceptsLinear e = case checkClosed sig e of
            Just (Checked _ _ d) -> case checkTypedUsageClosed sig e d of
                Just u -> u `seq` True
                Nothing -> False
            Nothing -> False
        rejectsLinearPreservingType :: foreach (e :: Expr) -> Bool
        rejectsLinearPreservingType e = case checkClosed sig e of
            Just (Checked _ _ d) -> case checkTypedUsageClosed sig e d of
                Just _ -> False
                Nothing -> True
            Nothing -> False
     in acceptsLinear dupPolyUrE
            && acceptsLinear weakenE
            && rejectsLinearPreservingType badDupPolyE
            && rejectsLinearPreservingType badDropE
  where
    (++) :: List a -> List a -> List a
    [] ++ ys = ys
    (x : xs) ++ ys = x : (xs ++ ys)

-- | All Slice 9f Phase 1, Phase 2a, and Phase 2b runtime and proof-forcing tests.
linearTests :: List (Tuple2 String Bool)
linearTests =
    [ ("linear semiring: 1 <= 1, 1 <= Many, Many <= Many", isJust (checkSubMult MOne MOne) && isJust (checkSubMult MOne MMany) && isJust (checkSubMult MMany MMany))
    , ("linear semiring: reject Many <= 1 (no symmetry)", isNothing (checkSubMult MMany MOne))
    , ("linear semiring: polymorphic m <= m and m <= m * n", isJust (checkSubMult (MVar Zero) (MVar Zero)) && isJust (checkSubMult (MVar Zero) (MMul (MVar Zero) (MVar (Succ Zero)))))
    , ("linear semiring: reject Many <= m and m <= 1", isNothing (checkSubMult MMany (MVar Zero)) && isNothing (checkSubMult (MVar Zero) MOne))
    , ("linear usage: UBot + UZero == UBot and UBot + UMany == UMany", uAdd UBot UZero == UBot && uAdd UBot uMany == uMany && uAdd uMany UBot == uMany)
    , ("linear usage: uScale Many UBot == UZero (lazy call-by-name safety)", uScale MMany UBot == UZero && uScale MOne UBot == UBot)
    , ("linear usage: reject UZero <= uOne and uOne <= UZero", isNothing (checkSubUsage UZero uOne) && isNothing (checkSubUsage uOne UZero))
    , ("linear usage: accept UZero <= uMany and UBot <= uOne", isJust (checkSubUsage UZero uMany) && isJust (checkSubUsage UBot uOne))
    , ("linear checker: accept linear id", isJust (checkUsageClosed linTestSig (ELam ModeP TMultOne natTy (EVar Zero)) (LArr MOne (LCon dNat) (LCon dNat))))
    , ("linear checker: accept linear pair swap", isJust (checkUsageClosed linTestSig swapExpr (LArr MOne (LCon dPair) (LCon dPair))))
    , ("linear checker: accept Ur dup and drop under linear Ur", isJust (checkUsageClosed linTestSig urDupExpr (LArr MOne (LCon dUr) (LCon dPair))) && isJust (checkUsageClosed linTestSig urDropExpr (LArr MOne (LCon dUr) (LCon dUnit))))
    , ("linear checker: accept linear LVec cons", isJust (checkUsageClosed linTestSig lvecConsExpr (LArr MOne (LCon dNat) (LArr MOne (LCon dLVec) (LCon dLVec)))))
    , ("linear checker: accept multiplicity-polymorphic app", isJust (checkUsageClosed linTestSig polyAppExpr (LArr MOne (LArr (MVar Zero) (LCon dNat) (LCon dNat)) (LArr (MVar Zero) (LCon dNat) (LCon dNat)))))
    , ("linear checker: accept dependent foreach (n %1 :: Nat) -> Tag n %1 -> LPair", isJust (checkUsageClosed linTestSig forEachLinearExpr (LArr MOne (LCon dNat) (LArr MOne (LCon dTag) (LCon dPair)))))
    , ("linear checker: accept Region linear handle consumer", isJust (checkUsageClosed linTestSig regionUseExpr (LArr MOne (LCon dRegion) (LCon dNat))))
    , ("linear checker: reject dup at MOne, accept at MMany", isNothing (checkUsageClosed linTestSig dupExpr (LArr MOne (LCon dNat) (LCon dPair))) && isJust (checkUsageClosed linTestSig dupExpr (LArr MMany (LCon dNat) (LCon dPair))))
    , ("linear checker: reject drop at MOne, accept at MMany", isNothing (checkUsageClosed linTestSig dropExpr (LArr MOne (LCon dNat) (LCon dUnit))) && isJust (checkUsageClosed linTestSig dropExpr (LArr MMany (LCon dNat) (LCon dUnit))))
    , ("linear checker: reject branch-asymmetric drop at MOne", isNothing (checkUsageClosed linTestSig branchDropExpr (LArr MOne (LCon dBool) (LArr MOne (LCon dNat) (LCon dNat)))))
    , ("linear checker: reject lazy Many EAbsurd drop at MOne", isNothing (checkUsageClosed linTestSig lazyManyAbsurdDropExpr (LArr MOne (LCon dNat) (LCon dUnit))))
    , ("linear CORE.md 3.2: reject MOne let-bound TermVarTy, accept MMany and unused", isNothing (checkLetTermVarOk MOne linLetTermVarBody) && isJust (checkLetTermVarOk MMany linLetTermVarBody) && isJust (checkLetTermVarOk MOne (EVar Zero)))
    , ("linear Phase 1: kernel Bridge, ESubMult, CoSelMult/CoSelMultR, and LetIndexOk controls", testPhase1KernelAndBridge)
    , ("linear Phase 2b: TypedUsageOk polymorphic LPair, ESubMult, and rejecting dup/drop", testTypedUsage)
    , ("linear preservation: CBN usageStep on linear beta", testCbnUsageStep)
    , ("linear preservation: typed One beta preserves a capture under two binders", testOpenOneBeta)
    , ("linear preservation: open One trace preserves both captures", testOpenOneTrace)
    , ("linear preservation: Many beta discards only its designated capture", testOpenManyDrop)
    , ("linear preservation: One beta under Many and Many beta copying an open argument", testOpenManyCopy)
    , ("linear preservation: Many let discards only its designated capture", testOpenManyLet)
    , ("linear preservation: two opaque Many lets and the resulting beta trace", testManyLetChain)
    , ("linear preservation: open One need-beta allocates the same graded argument", testOpenOneNeedAllocation)
    , ("linear preservation: open Many need-beta keeps an unused argument unevaluated", testOpenManyNeedAllocation)
    , ("linear preservation: need-beta refuses a One let whose body captures its index", testNeedAllocationIndexRefusal)
    , ("linear preservation: ordinary and retained application float the let and shift the open operand once", testOpenNeedAppLeft)
    , ("linear preservation: a floated One let keeps a fresh index under a Many application", testNeedLiftManyApplication)
    , ("linear preservation: application lift preserves the symbolic operand charge", testNeedLiftSymbolicApplication)
    , ("linear preservation: open One dereference spends the RHS without charging its capture twice", testOpenOneNeedDeref)
    , ("linear preservation: One function head dereference keeps both free usage slots", testOpenOneNeedAppDeref)
    , ("linear preservation: open lazy trace reaches a nested answer with a spent outer cell", testOpenNeedAnswer)
    , ("linear preservation: One function head dereference refuses reuse in the operand", testNeedAppDerefOveruse)
    , ("linear preservation: One dereference keeps three graded operands in order", testNeedSpineDeref)
    , ("linear preservation: Many dereference leaves a live operand use under the original free budget", testManyNeedSpineDeref)
    , ("linear preservation: live One and Many force the same typed RHS without moving the demand", testOpenNeedForce)
    , ("linear preservation: a forced One RHS floats with the original budget and shifted argument", testOpenNeedLiftLet)
    , ("linear preservation: force, lift, dereference and beta reach a lambda with live and spent cells", testOpenNeedFullAnswer)
    , ("linear preservation: stepping under a spent One parent keeps both captures at One", testNestedSpentNeedBody)
    , ("linear preservation: a nested ready spine charges the previous binder at depth one", testNestedNeedScope)
    , ("linear preservation: nested demanded RHSs keep the free slot and its scaled charge", testNestedNeedRhsScope)
    , ("linear preservation: an inner Many let floats at Many under either literal grade", testOpenNeedLiftInnerMany)
    , ("linear preservation: symbolic lets retain the ordered grade product and charge", testOpenNeedLiftSymbolic)
    , ("linear preservation: the ordinary case steps only its scrutinee", testNeedCaseScrut)
    , ("linear preservation: the retained case composes the checked scrutinee link", testNeedCaseRScrut)
    , ("linear preservation: matchability case scrutinee and arms keep distinct open charges", testNeedCaseMatchScrut)
    , ("linear preservation: literal case preserves its keys and arms after a scrutinee step", testNeedCaseLitScrut)
    , ("linear preservation: the Solo producer steps in function position", testNeedCaseSoloScrut)
    , ("linear preservation: the nested case keeps the demanded outer slot", testNeedNestedMatchSpine)
    , ("linear preservation: native IntAdd operands charge Many independently", testIntAddUsage)
    , ("linear preservation: either IntAdd operand rejects a One input", testIntAddRejectOne)
    , ("linear preservation: IntAdd operand steps keep their scaled charges", testIntAddOperandSteps)
    , ("linear preservation: IntAdd values keep zero use and wrap at the target width", testIntAddValueWrap)
    , ("linear preservation: IntAdd demand paths keep the lifted slot", testIntAddDemandSpines)
    , ("linear preservation: both matchability flags select their branch and charge", testNeedCaseMatchSelection)
    , ("linear preservation: the second nullary constructor selects its arm within the join", testNeedCaseNullary)
    , ("linear preservation: the second retained arm keeps the original coercion application", testNeedCaseRNullary)
    , ("linear preservation: a two-field retained arm keeps both identities and its coercion", testNeedCaseRFields)
    , ("linear preservation: the selected One field and arm capture keep separate charges", testNeedCaseFieldOne)
    , ("linear preservation: a selected Many field keeps its instantiated type and charge", testNeedCaseFieldMany)
    , ("linear preservation: a later spine operand cannot reuse the One function", testNeedSpineDerefOveruse)
    , ("linear preservation: call-by-need NBeta + NDeref transitions to NULetSpent", testCallByNeedSingleUse)
    , ("linear preservation: call-by-need MMany NDeref stays NULetLive", testCallByNeedReusableMany)
    , ("linear scoped selector: closeFramesUsageOk preserves graded usage", testCloseFramesUsage)
    , ("linear scoped selector: plugErasureUsageOk agrees with plugErasure", testPlugErasureUsage)
    ]
