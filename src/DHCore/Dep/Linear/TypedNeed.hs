{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Typed usage preservation for call-by-need allocation and head dereference.
module DHCore.Dep.Linear.TypedNeed (
    SpentOneLet (..),
    preserveNeedAppHeadDeref,
    preserveNeedBeta,
    preserveNeedHeadDeref,
    spentOneLetNotAppHeadDemanded,
    spentOneLetNotHeadDemanded,
) where

import DHCore.Dep.Context (Insert (InsZ), lookupEntryUnique)
import DHCore.Dep.EraseThm.CallByNeed (NeedCtx (NCApp, NCHole), NeedCtxReady (NCRApp, NCRHole), NeedStep (NBeta, NDeref))
import DHCore.Dep.EraseThm.Runtime (RTerm (RApp, RVar))
import DHCore.Dep.EraseThm.Step (RValue, eraseShift, eraseTerm (..))
import DHCore.Dep.Fresh (LetIndexOk (LetIndexFresh), TypeUnusedE (TUApp), freshShiftedE, freshToTypeUnusedE)
import DHCore.Dep.Linear.LambdaBeta (lambdaTypedUsage, weakenLambda)
import DHCore.Dep.Linear.Mult (
    BotFree (..),
    Mult (MOne),
    SubMult (SMRefl),
    SubUsage (SUMult),
    Usage (UMult, UZero),
    uAdd (..),
    uScale (..),
 )
import DHCore.Dep.Linear.Preserve (sameLenR, scaleUOneCtx, uScaleZeroEq)
import DHCore.Dep.Linear.Tier (LambdaMultiplicity (..), LambdaUsage (..))
import DHCore.Dep.Linear.TypedUsage (MultOfTy (..), TypedUsageOk (..), letIndexToTermVarOk, typedUsageBF, typedUsageLen)
import DHCore.Dep.Linear.Usage (
    BotFreeCtx (BFCCons),
    SameLen (SameLenCons),
    UsageCtx,
    addCtx (..),
    addCtxComm,
    addCtxZeroL,
    sameLenSym,
    sameLenTrans,
    scaleCtx (..),
    scaleCtxLen,
    scaleUCtxMultEq,
    zeroCtx (..),
 )
import DHCore.Dep.Sig (Is (Is), Sig)
import DHCore.Dep.Syntax (Expr (..), Ty (..), lowerTy (..), shiftE (..))
import DHCore.Dep.Typing (Entry (..), HasType (..), LookupEntry (EHere))
import DHCore.Dep.Weaken (tyWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple3)

-- | The same annotation and binder depth determine the same grade.
multOfTyUnique :: MultOfTy depth mp p -> MultOfTy depth mp q -> p :~: q
multOfTyUnique MOOne MOOne = Refl
multOfTyUnique MOMany MOMany = Refl
multOfTyUnique MOVar MOVar = Refl
multOfTyUnique (MOMul p q) (MOMul p' q') = case multOfTyUnique p p' of
    Refl -> case multOfTyUnique q q' of
        Refl -> Refl

{- | Allocate an ordinary beta argument as an unevaluated let binding.
The new let needs its own index premise. The type and usage vector agree
with the application, including any uses charged to its argument.
-}
preserveNeedBeta ::
    HasType sig g (EApp (ELam mode mp dom body) arg) a ->
    TypedUsageOk sig g (EApp (ELam mode mp dom body) arg) a delta ->
    LetIndexOk mp body ->
    Tuple3
        (HasType sig g (ELet mp dom arg body) a)
        (TypedUsageOk sig g (ELet mp dom arg body) a delta)
        (NeedStep (eraseTerm (EApp (ELam mode mp dom body) arg)) (eraseTerm (ELet mp dom arg body)))
preserveNeedBeta (TyApp (TyLam kmp ka body fresh) arg) (TUOApp pm grade (TUOLam _ binderGrade usage use) argUsage) index =
    case multOfTyUnique grade binderGrade of
        Refl -> (TyLet kmp ka arg body fresh index, TUOLet pm grade argUsage usage use (letIndexToTermVarOk grade index), NBeta)
preserveNeedBeta (TyAppR f _) _ _ = case f of {}
preserveNeedBeta _ (TUOAppR _ _ f _) _ = case f of {}

{- | A spent One let in the ordinary lambda fragment. The retained RHS has
value and typing evidence. Only the body contributes usage.
-}
type SpentOneLet :: Sig -> List Entry -> Ty -> Expr -> Expr -> Ty -> UsageCtx -> Type
data SpentOneLet sig g dom value body a delta where
    SpentOneLet ::
        RValue (eraseTerm value) ->
        HasType sig g (ELet TMultOne dom value body) (lowerTy r) ->
        LambdaUsage True (ETerm dom : g) body r (UZero : delta) ->
        SpentOneLet sig g dom value body (lowerTy r) delta

-- | The usage of a One let RHS is charged once.
scaleOneBudget :: SameLen g d -> scaleCtx MOne d :~: d
scaleOneBudget len = case sameLenR len of
    Is d -> case scaleUCtxMultEq MOne d of
        Refl -> scaleUOneCtx d

-- | The live identity body has zero free usage of its own.
identityLetBudget :: SameLen g d -> addCtx (zeroCtx g) (scaleCtx MOne d) :~: d
identityLetBudget len = case scaleOneBudget len of
    Refl -> addCtxZeroL len

{- | Dereference the identity body of an open One let in the ordinary
lambda fragment. The live usage and the spent usage have the same budget.
-}
preserveNeedHeadDeref ::
    forall a delta.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (value :: Expr) ->
    HasType sig g (ELet TMultOne dom value (EVar Zero)) a ->
    LambdaUsage True g value dom delta ->
    RValue (eraseTerm value) ->
    Tuple3
        (TypedUsageOk sig g (ELet TMultOne dom value (EVar Zero)) a delta)
        (SpentOneLet sig g dom value (shiftE Zero value) a delta)
        (NeedStep (eraseTerm (ELet TMultOne dom value (EVar Zero))) (eraseTerm (ELet TMultOne dom value (shiftE Zero value))))
preserveNeedHeadDeref sig g dom value (TyLet kmp kdom typed (TyVar EHere) fresh sourceIndex) fragment ready =
    let used :: TypedUsageOk sig g value dom delta
        used = lambdaTypedUsage g value fragment
     in case identityLetBudget (typedUsageLen used) of
            Refl -> case eraseShift Zero value of
                Refl ->
                    let live = TUOLet (Is MOne) MOOne used (TUOVar (Is (ETerm dom : g)) (Is Zero) EHere) (SUMult SMRefl) (letIndexToTermVarOk MOOne sourceIndex)
                        body = tyWk sig Zero g value InsZ typed
                        index = LetIndexFresh (freshToTypeUnusedE (freshShiftedE Zero value))
                        target = TyLet kmp kdom typed body fresh index
                        usage = weakenLambda Zero g (ETerm dom : g) value InsZ fragment
                     in (live, SpentOneLet ready target usage, NDeref (Is NCHole) ready NCRHole)
preserveNeedHeadDeref _ _ _ _ (TyLet _ _ _ (TyVarR at) _ _) _ _ = case at of {}
preserveNeedHeadDeref _ _ _ _ (TyLet _ _ _ (TyVarTR at) _ _) _ _ = case at of {}

{- | The body of a spent let cannot demand its binder at the head hole.
An occurrence at index zero requires One in that slot.
-}
spentOneLetNotHeadDemanded ::
    foreach (body :: Expr) ->
    SpentOneLet sig g dom value body a delta ->
    eraseTerm body :~: RVar Zero ->
    Void
spentOneLetNotHeadDemanded body (SpentOneLet _ _ used) same = case used of
    LUVar _ -> case body of
        EVar Zero -> case used of {}
        EVar (Succ _) -> case same of {}
    LULam _ _ _ _ -> case same of {}
    LUApp _ _ _ _ -> case same of {}

-- | A linear head call leaves no uses of the same slot in its operand.
appOperandUnused ::
    LambdaMultiplicity True mp p ->
    BotFree u ->
    uAdd (UMult MOne) (uScale p u) :~: UMult MOne ->
    u :~: UZero
appOperandUnused _ BFZero _ = Refl
appOperandUnused LambdaOne (BFMult _) same = case same of {}
appOperandUnused LambdaMany (BFMult _) same = case same of {}

{- | Dereference the function of one ordinary application in a One let.
The original application consumes the slot once. The result keeps the operand
and accounts for the copied function in the body of the spent let.
-}
preserveNeedAppHeadDeref ::
    forall a r dv db.
    foreach (sig :: Sig) (g :: List Entry) (arrow :: Ty) (value :: Expr) (operand :: Expr) ->
    HasType sig g (ELet TMultOne arrow value (EApp (EVar Zero) operand)) a ->
    LambdaUsage True g value arrow dv ->
    LambdaUsage True (ETerm arrow : g) (EApp (EVar Zero) operand) r (UMult MOne : db) ->
    RValue (eraseTerm value) ->
    Tuple3
        (TypedUsageOk sig g (ELet TMultOne arrow value (EApp (EVar Zero) operand)) a (addCtx db dv))
        (SpentOneLet sig g arrow value (EApp (shiftE Zero value) operand) a (addCtx db dv))
        ( NeedStep
            (eraseTerm (ELet TMultOne arrow value (EApp (EVar Zero) operand)))
            (eraseTerm (ELet TMultOne arrow value (EApp (shiftE Zero value) operand)))
        )
preserveNeedAppHeadDeref
    sig
    g
    arrow
    value
    operand
    (TyLet kmp kdom typed (TyApp (TyVar EHere) typedOperand) fresh (sourceIndex@(LetIndexFresh (TUApp _ operandIndex))))
    valueUses
    bodyUses@(LUApp p grade (LUVar EHere) operandUses)
    ready =
        let usedValue :: TypedUsageOk sig g value arrow dv
            usedValue = lambdaTypedUsage g value valueUses
            usedBody :: TypedUsageOk sig (ETerm arrow : g) (EApp (EVar Zero) operand) r (UMult MOne : db)
            usedBody = lambdaTypedUsage (ETerm arrow : g) (EApp (EVar Zero) operand) bodyUses
            usedOperand = lambdaTypedUsage (ETerm arrow : g) operand operandUses
            lenV = typedUsageLen usedValue
         in case (typedUsageLen usedOperand, typedUsageBF usedOperand) of
                (SameLenCons _ _ lenA, BFCCons _ headA _) -> case appOperandUnused grade headA Refl of
                    Refl -> case uScaleZeroEq p of
                        Refl ->
                            let scaledA = scaleCtxLen p lenA
                             in case (scaleOneBudget lenV, addCtxZeroL scaledA) of
                                    (Refl, Refl) -> case addCtxComm (sameLenTrans (sameLenSym scaledA) lenV) of
                                        Refl -> case eraseShift Zero value of
                                            Refl ->
                                                let live = TUOLet (Is MOne) MOOne usedValue usedBody (SUMult SMRefl) (letIndexToTermVarOk MOOne sourceIndex)
                                                    function = tyWk sig Zero g value InsZ typed
                                                    index = LetIndexFresh (TUApp (freshToTypeUnusedE (freshShiftedE Zero value)) operandIndex)
                                                    target = TyLet kmp kdom typed (TyApp function typedOperand) fresh index
                                                    usage = LUApp p grade (weakenLambda Zero g (ETerm arrow : g) value InsZ valueUses) operandUses
                                                 in (live, SpentOneLet ready target usage, NDeref (Is (NCApp NCHole (eraseTerm operand))) ready (NCRApp NCRHole))
preserveNeedAppHeadDeref _ _ _ _ _ (TyLet _ _ _ (TyApp (TyVarR at) _) _ _) _ _ _ = case at of {}
preserveNeedAppHeadDeref _ _ _ _ _ (TyLet _ _ _ (TyApp (TyVarTR at) _) _ _) _ _ _ = case at of {}
preserveNeedAppHeadDeref _ _ _ _ _ (TyLet _ _ _ (TyAppR (TyVarR at) _) _ _) _ _ _ = case at of {}
preserveNeedAppHeadDeref _ _ _ _ _ (TyLet _ _ _ (TyAppR (TyVarTR at) _) _ _) _ _ _ = case at of {}
preserveNeedAppHeadDeref _ _ _ _ _ (TyLet _ _ _ (TyAppR (TyVar at) _) _ _) _ (LUApp _ _ (LUVar other) _) _ =
    case lookupEntryUnique at other of {}

-- | An ordinary head occurrence contributes usage at either arrow grade.
appHeadNotZero ::
    LambdaMultiplicity True mp p ->
    BotFree u ->
    uAdd (UMult MOne) (uScale p u) :~: UZero ->
    Void
appHeadNotZero LambdaOne BFZero same = case same of {}
appHeadNotZero LambdaOne (BFMult _) same = case same of {}
appHeadNotZero LambdaMany BFZero same = case same of {}
appHeadNotZero LambdaMany (BFMult _) same = case same of {}

-- | A spent body cannot demand its binder through one application frame.
spentOneLetNotAppHeadDemanded ::
    foreach (g :: List Entry) (arrow :: Ty) (body :: Expr) ->
    SpentOneLet sig g arrow value body a delta ->
    eraseTerm body :~: RApp (RVar Zero) arg ->
    Void
spentOneLetNotAppHeadDemanded g arrow body (SpentOneLet _ _ used) same = case used of
    LUVar _ -> case same of {}
    LULam _ _ _ _ -> case same of {}
    LUApp _ grade function operandUses -> case body of
        EApp f operand -> case function of
            LUVar _ -> case f of
                EVar Zero ->
                    let operandUsage = lambdaTypedUsage (ETerm arrow : g) operand operandUses
                     in case (typedUsageLen operandUsage, typedUsageBF operandUsage) of
                            (SameLenCons _ _ _, BFCCons _ headA _) -> appHeadNotZero grade headA Refl
                EVar (Succ _) -> case same of {}
            LULam _ _ _ _ -> case same of {}
            LUApp _ _ _ _ -> case same of {}
