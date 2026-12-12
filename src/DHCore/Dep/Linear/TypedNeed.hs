{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Typed usage preservation for call-by-need allocation and head dereference.
module DHCore.Dep.Linear.TypedNeed (
    NeedAppSpine (..),
    SpentOneLet (..),
    preserveNeedAppHeadDeref,
    preserveNeedBeta,
    preserveNeedHeadDeref,
    preserveNeedSpineDeref,
    replaceNeedHead (..),
    spentOneLetNotAppHeadDemanded,
    spentOneLetNotHeadDemanded,
    spentOneLetNotSpineDemanded,
) where

import DHCore.Dep.Context (Insert (InsZ), lookupEntryUnique)
import DHCore.Dep.EraseThm.CallByNeed (NeedCtx (NCApp, NCHole), NeedCtxReady (NCRApp, NCRHole), NeedStep (NBeta, NDeref), ctxDepth (..), fillNeedCtx (..))
import DHCore.Dep.EraseThm.Runtime (RTerm (RApp, RVar))
import DHCore.Dep.EraseThm.Step (RValue, eraseShift, eraseTerm (..))
import DHCore.Dep.Fresh (LetIndexOk (LetIndexFresh), TypeUnusedE (TUApp), freshShiftedE, freshToTypeUnusedE)
import DHCore.Dep.Linear.LambdaBeta (lambdaTypedUsage, weakenLambda)
import DHCore.Dep.Linear.LambdaStep (lambdaTypeMatches)
import DHCore.Dep.Linear.Mult (
    BotFree (..),
    Mult (MMany, MOne),
    SubMult (SMRefl),
    SubUsage (SUMult),
    Usage (UMult, UZero),
    botFreeScale,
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
    addCtxAssoc,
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
import DHCore.Dep.Syntax (Expr (..), Ty (..), lowerTy (..), shiftE (..), shiftTy (..))
import DHCore.Dep.Typing (Entry (..), HasType (..), LookupEntry (EHere))
import DHCore.Dep.Weaken (tyWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2, Tuple3)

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

-- | A spent body cannot demand its binder through one application frame.
spentOneLetNotAppHeadDemanded ::
    SpentOneLet sig g arrow value body a delta ->
    eraseTerm body :~: RApp (RVar Zero) arg ->
    Void
spentOneLetNotAppHeadDemanded (SpentOneLet _ _ used) same = case used of
    LUVar _ -> case same of {}
    LULam _ _ _ _ -> case same of {}
    LUApp _ _ function _ -> case function of
        LUVar _ -> case same of {}
        LULam _ _ _ _ -> case same of {}
        LUApp _ _ _ _ -> case same of {}

-- | Align ordinary typed application frames with the existing demand context.
type NeedAppSpine :: Expr -> NeedCtx -> Type
data NeedAppSpine body q where
    NeedSpineHole :: NeedAppSpine (EVar Zero) NCHole
    NeedSpineApp :: NeedAppSpine f q -> NeedAppSpine (EApp f operand) (NCApp q (eraseTerm operand))

-- | Replace a head under ordinary applications. Each operand stays in place.
replaceNeedHead :: Expr -> Expr -> Expr
replaceNeedHead (EApp f a) value = EApp (replaceNeedHead f value) a
replaceNeedHead _ value = value

-- | A spine has no binders and its two plugs erase at the same context.
needSpineErases ::
    foreach (body :: Expr) (value :: Expr) ->
    NeedAppSpine body q ->
    Tuple3
        (ctxDepth q :~: Zero)
        (eraseTerm body :~: fillNeedCtx q (RVar Zero))
        (eraseTerm (replaceNeedHead body value) :~: fillNeedCtx q (eraseTerm value))
needSpineErases (EVar Zero) _ NeedSpineHole = (Refl, Refl, Refl)
needSpineErases (EApp f _) value (NeedSpineApp inner) = case needSpineErases f value inner of
    (Refl, Refl, Refl) -> (Refl, Refl, Refl)

-- | A sum of bottom-free grades can be zero only if its left summand is zero.
zeroAppHead :: BotFree f -> BotFree a -> uAdd f a :~: UZero -> f :~: UZero
zeroAppHead BFZero _ _ = Refl
zeroAppHead (BFMult _) BFZero same = case same of {}
zeroAppHead (BFMult _) (BFMult _) same = case same of {}

-- | A demanded variable at the head of an ordinary spine has nonzero usage.
needSpineUsesHead ::
    foreach (g :: List Entry) (arrow :: Ty) (body :: Expr) ->
    NeedAppSpine source q ->
    LambdaUsage True (ETerm arrow : g) body r (u : db) ->
    eraseTerm body :~: fillNeedCtx q (RVar Zero) ->
    u :~: UZero ->
    Void
needSpineUsesHead _ _ (EVar _) NeedSpineHole (LUVar _) same zero = case same of
    Refl -> case zero of {}
needSpineUsesHead _ _ (ELam _ _ _ _) NeedSpineHole _ same _ = case same of {}
needSpineUsesHead _ _ (EApp _ _) NeedSpineHole _ same _ = case same of {}
needSpineUsesHead _ _ (EVar _) (NeedSpineApp _) _ same _ = case same of {}
needSpineUsesHead _ _ (ELam _ _ _ _) (NeedSpineApp _) _ same _ = case same of {}
needSpineUsesHead g arrow (EApp f operand) (NeedSpineApp inner) (LUApp p _ fn arg) same zero =
    let usedF = lambdaTypedUsage (ETerm arrow : g) f fn
        usedA = lambdaTypedUsage (ETerm arrow : g) operand arg
     in case same of
            Refl -> case (typedUsageLen usedF, typedUsageBF usedF, typedUsageLen usedA, typedUsageBF usedA) of
                (SameLenCons _ _ _, BFCCons _ bfF _, SameLenCons _ _ _, BFCCons _ bfA _) ->
                    needSpineUsesHead g arrow f inner fn Refl (zeroAppHead bfF (botFreeScale p bfA) zero)

-- | A demanded head uses the binder once and the operand leaves it unused.
oneAppSpinePorts ::
    forall f mp a p.
    LambdaMultiplicity True mp p ->
    BotFree a ->
    uAdd (UMult f) (uScale p a) :~: UMult MOne ->
    Tuple2 (f :~: MOne) (a :~: UZero)
oneAppSpinePorts LambdaOne BFZero same = case same of Refl -> (Refl, Refl)
oneAppSpinePorts LambdaMany BFZero same = case same of Refl -> (Refl, Refl)
oneAppSpinePorts LambdaOne (BFMult _) same = case same of {}
oneAppSpinePorts LambdaMany (BFMult _) same = case same of {}

-- | Move the RHS charge from the copied function to the end of the spine budget.
moveSpineCharge ::
    SameLen f d ->
    SameLen d a ->
    addCtx (addCtx f d) a :~: addCtx (addCtx f a) d
moveSpineCharge fd da = case addCtxAssoc fd da of
    Refl -> case addCtxAssoc (sameLenTrans fd da) (sameLenSym da) of
        Refl -> case addCtxComm da of Refl -> Refl

-- | Rebuild typing, usage and index freshness after replacing a demanded head.
replaceTypedSpineHead ::
    forall r db dv q.
    foreach (sig :: Sig) (g :: List Entry) (arrow :: Ty) (body :: Expr) (value :: Expr) ->
    NeedAppSpine body q ->
    HasType sig (ETerm arrow : g) body r ->
    LambdaUsage True (ETerm arrow : g) body r (UMult MOne : db) ->
    TypeUnusedE Zero body ->
    HasType sig (ETerm arrow : g) value (shiftTy Zero arrow) ->
    LambdaUsage True (ETerm arrow : g) value (shiftTy Zero arrow) (UZero : dv) ->
    TypeUnusedE Zero value ->
    SameLen g dv ->
    Tuple3
        (HasType sig (ETerm arrow : g) (replaceNeedHead body value) r)
        (LambdaUsage True (ETerm arrow : g) (replaceNeedHead body value) r (UZero : addCtx db dv))
        (TypeUnusedE Zero (replaceNeedHead body value))
replaceTypedSpineHead _ _ _ (EVar Zero) _ NeedSpineHole _ (LUVar EHere) _ valueType valueUses valueIndex lenV =
    case addCtxZeroL lenV of Refl -> (valueType, valueUses, valueIndex)
replaceTypedSpineHead sig g arrow (EApp f operand) value (NeedSpineApp inner) (TyApp typedF typedA) (LUApp p grade usesF usesA) (TUApp indexF indexA) valueType valueUses valueIndex lenV =
    case lambdaTypeMatches (ETerm arrow : g) f usesF typedF of
        Refl ->
            let usedF = lambdaTypedUsage (ETerm arrow : g) f usesF
                usedA = lambdaTypedUsage (ETerm arrow : g) operand usesA
             in case (typedUsageLen usedF, typedUsageBF usedF, typedUsageLen usedA, typedUsageBF usedA) of
                    (SameLenCons _ _ lenF, BFCCons _ bfF _, SameLenCons _ _ lenA, BFCCons _ bfA _) -> case bfF of
                        BFZero -> case needSpineErases f value inner of
                            (_, Refl, _) -> case needSpineUsesHead g arrow f inner usesF Refl Refl of {}
                        BFMult headF -> case oneAppSpinePorts @headF grade bfA Refl of
                            (Refl, Refl) -> case (uScaleZeroEq p, moveSpineCharge (sameLenTrans (sameLenSym lenF) lenV) (sameLenTrans (sameLenSym lenV) (scaleCtxLen p lenA))) of
                                (Refl, Refl) -> case replaceTypedSpineHead sig g arrow f value inner typedF usesF indexF valueType valueUses valueIndex lenV of
                                    (typedF', usesF', indexF') -> (TyApp typedF' typedA, LUApp p grade usesF' usesA, TUApp indexF' indexA)
replaceTypedSpineHead _ g arrow (EApp f _) _ (NeedSpineApp _) (TyAppR typedF _) (LUApp _ _ usesF _) _ _ _ _ _ =
    case lambdaTypeMatches (ETerm arrow : g) f usesF typedF of {}

-- | Dereference the function through an ordinary application spine.
preserveNeedSpineDeref ::
    forall a r dv db.
    foreach (sig :: Sig) (g :: List Entry) (arrow :: Ty) (value :: Expr) (body :: Expr) (q :: NeedCtx) ->
    NeedAppSpine body q ->
    NeedCtxReady q ->
    HasType sig g (ELet TMultOne arrow value body) a ->
    LambdaUsage True g value arrow dv ->
    LambdaUsage True (ETerm arrow : g) body r (UMult MOne : db) ->
    RValue (eraseTerm value) ->
    Tuple3
        (TypedUsageOk sig g (ELet TMultOne arrow value body) a (addCtx db dv))
        (SpentOneLet sig g arrow value (replaceNeedHead body (shiftE Zero value)) a (addCtx db dv))
        (NeedStep (eraseTerm (ELet TMultOne arrow value body)) (eraseTerm (ELet TMultOne arrow value (replaceNeedHead body (shiftE Zero value)))))
preserveNeedSpineDeref sig g arrow value body q spine ready (TyLet kmp kdom typedValue typedBody fresh (sourceIndex@(LetIndexFresh bodyIndex))) valueUses bodyUses evaluated =
    case lambdaTypeMatches (ETerm arrow : g) body bodyUses typedBody of
        Refl ->
            let usedValue :: TypedUsageOk sig g value arrow dv
                usedValue = lambdaTypedUsage g value valueUses
                lenV = typedUsageLen usedValue
                typedCopy :: HasType sig (ETerm arrow : g) (shiftE Zero value) (shiftTy Zero arrow)
                typedCopy = tyWk sig Zero g value InsZ typedValue
                usedCopy = weakenLambda Zero g (ETerm arrow : g) value InsZ valueUses
                copyIndex = freshToTypeUnusedE (freshShiftedE Zero value)
             in case (scaleOneBudget lenV, needSpineErases body (shiftE Zero value) spine, eraseShift Zero value) of
                    (Refl, (Refl, Refl, Refl), Refl) ->
                        case replaceTypedSpineHead sig g arrow body (shiftE Zero value) spine typedBody bodyUses bodyIndex typedCopy usedCopy copyIndex lenV of
                            (typedBody', usesBody', bodyIndex') ->
                                let live = TUOLet (Is MOne) MOOne usedValue (lambdaTypedUsage (ETerm arrow : g) body bodyUses) (SUMult SMRefl) (letIndexToTermVarOk MOOne sourceIndex)
                                    target = TyLet kmp kdom typedValue typedBody' fresh (LetIndexFresh bodyIndex')
                                 in (live, SpentOneLet evaluated target usesBody', NDeref (Is q) evaluated ready)

-- | At a ready application spine the zero-use spent binder cannot be demanded.
spentOneLetNotSpineDemanded ::
    foreach (g :: List Entry) (arrow :: Ty) (body :: Expr) ->
    NeedAppSpine source q ->
    NeedCtxReady q ->
    SpentOneLet sig g arrow value body a delta ->
    eraseTerm body :~: fillNeedCtx q (RVar Zero) ->
    Void
spentOneLetNotSpineDemanded g arrow body spine _ (SpentOneLet _ _ used) same =
    needSpineUsesHead g arrow body spine used same Refl
