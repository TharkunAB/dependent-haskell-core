{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Typed usage preservation for call-by-need allocation and head dereference.
module DHCore.Dep.Linear.TypedNeed (
    LetBodySpine (..),
    stepNeedLetBody,
    stepNeedDeref,
    stepNeedBeta,
    LiveNeedStep (..),
    NeedAppSpine (..),
    NeedBodyUse (..),
    letBodySpineErases,
    matchNeedBodyType,
    needBodySpineNotUnused,
    NeedBodyStep (..),
    preserveManyNeedSpineDeref,
    SpentOneBody (..),
    SpentOneLet (..),
    preserveNeedAppHeadDeref,
    preserveNeedAppLeft,
    preserveNeedRetainedAppLeft,
    preserveNeedBeta,
    preserveNeedIntAddLeft,
    preserveNeedIntAddRight,
    preserveNeedIntAddValues,
    preserveNeedCaseScrut,
    preserveNeedCaseNullary,
    preserveNeedCaseField,
    preserveNeedCaseRNullary,
    preserveNeedCaseRFields,
    preserveNeedCaseRScrut,
    preserveNeedCaseMatchScrut,
    preserveNeedCaseMatchM,
    preserveNeedCaseMatchU,
    preserveNeedCaseLitScrut,
    preserveNeedCaseSoloScrut,
    preserveNeedHeadDeref,
    preserveNeedLetBody,
    preserveNeedLiftApp,
    preserveNeedLift,
    preserveNeedLiftInnerMany,
    preserveNeedLiftInnerOne,
    preserveNeedSpineDeref,
    preserveNeedSpineForce,
    preserveSpentNeedBodyBeta,
    preserveNeedSpentLetBody,
    replaceNeedHead (..),
    spentOneBodyNotDemanded,
    spentOneLetNotAppHeadDemanded,
    spentOneLetNotHeadDemanded,
    spentOneLetNotSpineDemanded,
) where

import DHCore.Dep.Context (Insert (InsS, InsZ), fieldMultsPis, fieldsMultsVal, typeOfD)
import DHCore.Dep.EraseThm.CallByNeed (NeedCtx (NCApp, NCCase, NCCaseLit, NCCaseR, NCHole, NCIntAddLeft, NCIntAddRight, NCLet, NCLetRhs), NeedCtxReady (NCRApp, NCRHole), NeedStep (NAppL, NBeta, NCase, NCaseLitScrut, NCaseR, NCaseRScrut, NCaseScrut, NDeref, NForce, NIntAddLeft, NIntAddRight, NIntAddValues, NLetBody, NLiftApp, NLiftLet), ctxDepth (..), fillNeedCtx (..), plusSuccR, plusZeroR)
import DHCore.Dep.EraseThm.Runtime (RTerm (RApp, RLit, RVar))
import DHCore.Dep.EraseThm.Step (RValue, eraseLookup, eraseShift, eraseTerm (..), eraseTerms (..), rApplyOrd (..))
import DHCore.Dep.Fresh (FreshDecision (..), FreshTy, LetIndexOk (LetIndexFresh, LetIndexMany), TypeUnusedE (TUApp, TULam, TULet), freshDecisionTy, freshShiftTy, freshShiftedE, freshShiftedTy, freshToTypeUnusedE, letIndexShift)
import DHCore.Dep.Lemmas (substShiftTy, substShiftTys)
import DHCore.Dep.Linear.LambdaBeta (lambdaTypedUsage, weakenLambda)
import DHCore.Dep.Linear.LambdaStep (lambdaTypeMatches)
import DHCore.Dep.Linear.Mult (
    BotFree (..),
    Mult (MMany, MMul, MOne, MVar),
    SubMult (SMRefl),
    SubUsage (SUBot, SUMult, SUZero),
    Usage (UBot, UMult, UZero),
    botFreeScale,
    mMul (..),
    subMultMulL,
    subMultMulR,
    subMultToMMul,
    subUsageMany,
    subUsageScaleBF,
    subUsageTrans,
    uAdd (..),
    uAddAssoc,
    uAddComm,
    uAddZeroL,
    uAddZeroR,
    uScale (..),
 )
import DHCore.Dep.Linear.Preserve (addCtxRearrange3, sameLenR, scaleUOneCtx, scaleZeroCtx, subCtxScaleAddDistRev, uScaleZeroEq, usageAtAddCtx, usageAtScaleCtx)
import DHCore.Dep.Linear.Tier (LambdaUsage (..), checkLambdaUsage)
import DHCore.Dep.Linear.TypedUsage (MultOfTy (..), TypedAltsRUsageOk (..), TypedAltsUsageOk (..), TypedLitAltsUsageOk, TypedSlotsUsageOk (..), TypedUsageOk (..), letIndexToTermVarOk, typedAltsRUsageLen, typedAltsUsageLen, typedLitAltsUsageLen, typedSlotsUsageBF, typedSlotsUsageLen, typedUsageBF, typedUsageLen)
import DHCore.Dep.Linear.Usage (
    BotFreeCtx (BFCCons),
    LetTermVarOk,
    SameLen (SameLenCons),
    SubCtx (SCCons),
    UsageCtx,
    addCtx (..),
    addCtxAssoc,
    addCtxBF,
    addCtxComm,
    addCtxLen,
    addCtxZeroL,
    addCtxZeroR,
    sameLenSym,
    sameLenTrans,
    scaleCtx (..),
    scaleCtxBF,
    scaleCtxLen,
    scaleUCtxMultEq,
    singleCtx (..),
    subCtxAdd,
    subCtxAddManyAbsorb,
    subCtxRefl,
    subCtxScaleBF,
    subCtxScaleUMulAssocBF,
    subCtxSupL,
    subCtxSupR,
    subCtxTrans,
    supCtx (..),
    supCtxLen,
    usageAt (..),
    usageAtBF,
    zeroCtx (..),
    zeroCtxLen,
 )
import DHCore.Dep.Logical.WkInst (shiftTyInstTm, shiftTyLower)
import DHCore.Dep.Meta (substAltTy, typedCanon)
import DHCore.Dep.Params (substShiftArgs)
import DHCore.Dep.Prim (PrimLit (LInt), PrimTy (PInt), Signed)
import DHCore.Dep.Prim.IntAdd (IntWidth, addMachineInt (..))
import DHCore.Dep.PrimCase (validKeys (..))
import DHCore.Dep.Retained (lowerFresh)
import DHCore.Dep.Sig (Con (MkCon), FieldsOf (..), Is (Is), Is2 (Is2), Lookup (LHere, LThere), LookupAlg, MultProd (..), Sig, Slot (SField), fieldsOfMultsUnique, fieldsOfUnique, galtTy (..), lookupVal, slotOrder (..), substFieldPis (..))
import DHCore.Dep.Step (applyOrd (..))
import DHCore.Dep.StepLemmas (substFieldMultsOk)
import DHCore.Dep.StrictFields (FieldsReady (ReadyEnd, ReadyLazy), LazySlot (LazyTm))
import DHCore.Dep.Syntax (Arg (ArgTy), Co (CoRefl, CoTrans), Expr (..), Kind (KTy, KType), MatchFlag (Matchable, Unmatchable), RArg (RANom), SlotTag (TagTm), TermMode (ModeP), Ty (..), altTy (..), coerRepl (..), instTm (..), lowerTy (..), reflect (..), reflects (..), revAppendTys (..), revTys (..), shiftArgs (..), shiftE (..), shiftTy (..), shiftTys (..), tConApp (..), termRepl (..), tyArgs (..), unitBody (..))
import DHCore.Dep.Typing (AltsOk (..), AltsROk (..), CoHas (CTrans), Entry (..), FieldMultsOk (..), HasKind (KMultMany, KMultMul, KMultOne), HasType (..), KArgs, LitBranches, LookupEntry (EHere, EThere), RuntimeType, SlotMultsOk (SlotMultsField, SlotMultsNil), SlotsOk (SlotsField, SlotsNil), SoloArmMult, lenCtx (..))
import DHCore.Dep.Weaken (kindWk, tyWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2, Tuple3, Tuple5)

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

-- | A typed spent One let whose body may contain other spent cells.
type SpentOneBody :: Sig -> List Entry -> Ty -> Expr -> Expr -> Ty -> UsageCtx -> Type
data SpentOneBody sig g dom value body a delta where
    SpentOneBody ::
        RValue (eraseTerm value) ->
        HasType sig g (ELet TMultOne dom value body) (lowerTy r) ->
        NeedBodyUse sig (ETerm dom : g) body r (UZero : delta) ->
        SpentOneBody sig g dom value body (lowerTy r) delta

{- | Allocate an ordinary beta argument inside a spent One let.
The inner let needs its own index premise. The outer RHS stays spent.
-}
preserveSpentNeedBodyBeta ::
    forall a delta.
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (dom :: Ty)
        (value :: Expr)
        (mode :: TermMode)
        (mp :: Ty)
        (argTy :: Ty)
        (body :: Expr)
        (arg :: Expr) ->
    SpentOneLet sig g dom value (EApp (ELam mode mp argTy body) arg) a delta ->
    LetIndexOk mp body ->
    Tuple2
        (SpentOneBody sig g dom value (ELet mp argTy arg body) a delta)
        ( NeedStep
            (eraseTerm (ELet TMultOne dom value (EApp (ELam mode mp argTy body) arg)))
            (eraseTerm (ELet TMultOne dom value (ELet mp argTy arg body)))
        )
preserveSpentNeedBodyBeta
    _
    g
    dom
    _
    mode
    mp
    argTy
    body
    arg
    (SpentOneLet evaluated (TyLet KMultOne kdom typedValue typedBody fresh (LetIndexFresh (TUApp (TULam mpFresh argTyFresh bodyFresh) argFresh))) bodyUses)
    index =
        case lambdaTypeMatches (ETerm dom : g) (EApp (ELam mode mp argTy body) arg) bodyUses typedBody of
            Refl ->
                case preserveNeedBeta typedBody (lambdaTypedUsage (ETerm dom : g) (EApp (ELam mode mp argTy body) arg) bodyUses) index of
                    (typed, used, step) ->
                        ( SpentOneBody
                            evaluated
                            (TyLet KMultOne kdom typedValue typed fresh (LetIndexFresh (TULet mpFresh argTyFresh argFresh bodyFresh)))
                            (NeedBodyLive used)
                        , NLetBody step
                        )

-- | The usage of a One let RHS is charged once.
scaleOneBudget :: SameLen g d -> scaleCtx MOne d :~: d
scaleOneBudget len = case sameLenR len of
    Is d -> case scaleUCtxMultEq MOne d of
        Refl -> scaleUOneCtx d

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
preserveNeedHeadDeref sig g dom value typed usage evaluated =
    case addCtxZeroL (typedUsageLen (lambdaTypedUsage g value usage)) of
        Refl -> preserveNeedSpineDeref sig g dom value (EVar Zero) NCHole NeedSpineHole NCRHole typed usage (LUVar EHere) evaluated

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
preserveNeedAppHeadDeref sig g arrow value operand typed valueUses bodyUses evaluated =
    preserveNeedSpineDeref
        sig
        g
        arrow
        value
        (EApp (EVar Zero) operand)
        (NCApp NCHole (eraseTerm operand))
        (NeedSpineApp NeedSpineHole)
        (NCRApp NCRHole)
        typed
        valueUses
        bodyUses
        evaluated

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

-- | Ordinary application frames leave the focus at depth zero.
needSpineDepth :: NeedAppSpine body q -> ctxDepth q :~: Zero
needSpineDepth NeedSpineHole = Refl
needSpineDepth (NeedSpineApp inner) = needSpineDepth inner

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

-- | A runtime step with a live typed target within the source usage budget.
type LiveNeedStep :: Sig -> List Entry -> Expr -> Expr -> Ty -> UsageCtx -> Type
data LiveNeedStep sig g e e' a bound where
    LiveNeedStep ::
        HasType sig g e' a ->
        TypedUsageOk sig g e' a delta ->
        SubCtx delta bound ->
        NeedStep (eraseTerm e) (eraseTerm e') ->
        LiveNeedStep sig g e e' a bound

-- | Apply a checked function step without changing the ordinary argument.
preserveNeedAppLeft ::
    foreach (p :: Mult) ->
    MultOfTy (lenCtx g) mp p ->
    HasType sig g arg a ->
    TypedUsageOk sig g arg a da ->
    LiveNeedStep sig g f f' (TArr mode flag mp a b) df ->
    LiveNeedStep sig g (EApp f arg) (EApp f' arg) b (addCtx df (scaleCtx p da))
preserveNeedAppLeft p grade typedArg argUse (LiveNeedStep typedFn fnUse bound step) =
    case sameLenR (typedUsageLen argUse) of
        Is da ->
            LiveNeedStep
                (TyApp typedFn typedArg)
                (TUOApp (Is p) grade fnUse argUse)
                (subCtxAdd bound (subCtxRefl (scaleCtx p da)))
                (NAppL step)

-- | The retained result uses the same syntactic argument after the step.
preserveNeedRetainedAppLeft ::
    foreach (p :: Mult) ->
    MultOfTy (lenCtx g) mp p ->
    HasType sig g arg a ->
    TypedUsageOk sig g arg a da ->
    LiveNeedStep sig g f f' (TPi mode vis mp a b) df ->
    LiveNeedStep sig g (EApp f arg) (EApp f' arg) (instTm b arg) (addCtx df (scaleCtx p da))
preserveNeedRetainedAppLeft p grade typedArg argUse (LiveNeedStep typedFn fnUse bound step) =
    case sameLenR (typedUsageLen argUse) of
        Is da ->
            LiveNeedStep
                (TyAppR typedFn typedArg)
                (TUOAppR (Is p) grade fnUse argUse)
                (subCtxAdd bound (subCtxRefl (scaleCtx p da)))
                (NAppL step)

-- | Step the left operand and keep the original right operand charge.
preserveNeedIntAddLeft ::
    HasType sig g b (TPrim PInt) ->
    TypedUsageOk sig g b (TPrim PInt) db ->
    LiveNeedStep sig g a a' (TPrim PInt) da ->
    LiveNeedStep sig g (EIntAdd w a b) (EIntAdd w a' b) (TPrim PInt) (addCtx (scaleCtx MMany da) (scaleCtx MMany db))
preserveNeedIntAddLeft other otherUse (LiveNeedStep typing use bound edge) =
    case sameLenR (scaleCtxLen MMany (typedUsageLen otherUse)) of
        Is right ->
            LiveNeedStep
                (TyIntAdd typing other)
                (TUOIntAdd use otherUse)
                (subCtxAdd (subCtxScaleBF MMany MMany (typedUsageBF use) SMRefl bound) (subCtxRefl right))
                (NIntAddLeft edge)

-- | A literal left operand permits a step on the right operand.
preserveNeedIntAddRight ::
    foreach (g :: List Entry) ->
    LiveNeedStep sig g b b' (TPrim PInt) db ->
    LiveNeedStep
        sig
        g
        (EIntAdd w (ELit (LInt a)) b)
        (EIntAdd w (ELit (LInt a)) b')
        (TPrim PInt)
        (addCtx (scaleCtx MMany (zeroCtx g)) (scaleCtx MMany db))
preserveNeedIntAddRight g (LiveNeedStep typing use bound edge) =
    LiveNeedStep
        (TyIntAdd TyLit typing)
        (TUOIntAdd (TUOLit (Is g)) use)
        (subCtxAdd (subCtxRefl (scaleCtx MMany (zeroCtx g))) (subCtxScaleBF MMany MMany (typedUsageBF use) SMRefl bound))
        (NIntAddRight edge)

-- | Add two Int# literals at the encoded width with zero usage.
preserveNeedIntAddValues ::
    foreach (g :: List Entry) (w :: IntWidth) (a :: Signed) (b :: Signed) ->
    LiveNeedStep
        sig
        g
        (EIntAdd w (ELit (LInt a)) (ELit (LInt b)))
        (ELit (LInt (addMachineInt w a b)))
        (TPrim PInt)
        (addCtx (scaleCtx MMany (zeroCtx g)) (scaleCtx MMany (zeroCtx g)))
preserveNeedIntAddValues g _ _ _ =
    case scaleZeroCtx MMany g of
        Refl -> case addCtxZeroL (zeroCtxLen g) of
            Refl -> LiveNeedStep TyLit (TUOLit (Is g)) (subCtxRefl (zeroCtx g)) NIntAddValues

-- | Step the scrutinee of an ordinary constructor case.
preserveNeedCaseScrut ::
    foreach (m :: Mult) ->
    HasKind sig g q (KTy TMultiplicity) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    RuntimeType sig g r ->
    AltsOk sig g q alts cs ts r ->
    TypedAltsUsageOk sig g q alts cs ts r da ->
    LiveNeedStep sig g scrut scrut' (tConApp d ts) ds ->
    LiveNeedStep sig g (ECase q scrut r alts) (ECase q scrut' r alts) r (addCtx (scaleCtx m ds) da)
preserveNeedCaseScrut m kq grade l ka kr arms armUse (LiveNeedStep typing use bound edge) =
    case sameLenR (typedAltsUsageLen armUse) of
        Is da ->
            LiveNeedStep
                (TyCase kq typing l ka kr arms)
                (TUOCase (Is m) grade l use armUse)
                (subCtxAdd (subCtxScaleBF m m (typedUsageBF use) SMRefl bound) (subCtxRefl da))
                (NCaseScrut edge)

-- | A selected ordinary arm with both slot derivations and its join bound.
data TypedOrdinaryArm sig g q ts slots arm r bound where
    TypedOrdinaryArm ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        HasType sig g arm (galtTy slots pis (tyArgs (revTys ts)) r) ->
        SlotMultsOk q slots (tyArgs (revTys ts)) qs ->
        TypedUsageOk sig g arm (galtTy slots qs (tyArgs (revTys ts)) r) d ->
        SubCtx d bound ->
        TypedOrdinaryArm sig g q ts slots arm r bound

-- | Follow the shared constructor and arm position through the derivations.
lookupTypedOrdinaryArm ::
    Lookup cs i (MkCon slots) ->
    Lookup alts i arm ->
    AltsOk sig g q alts cs ts r ->
    TypedAltsUsageOk sig g q alts cs ts r bound ->
    TypedOrdinaryArm sig g q ts slots arm r bound
lookupTypedOrdinaryArm con _ _ (TAUEmpty _ _) = case con of {}
lookupTypedOrdinaryArm (LThere con) _ _ (TAUOne _ _) = case con of {}
lookupTypedOrdinaryArm LHere LHere (AltsCons typeSlots typing AltsNil) (TAUOne useSlots use) =
    case sameLenR (typedUsageLen use) of
        Is usage -> TypedOrdinaryArm typeSlots typing useSlots use (subCtxRefl usage)
lookupTypedOrdinaryArm LHere LHere (AltsCons typeSlots typing _) (TAUCons useSlots use rest) =
    TypedOrdinaryArm typeSlots typing useSlots use (subCtxSupL (sameLenTrans (sameLenSym (typedUsageLen use)) (typedAltsUsageLen rest)))
lookupTypedOrdinaryArm (LThere con) (LThere arm) (AltsCons _ _ tailTypes) (TAUCons _ headUse tailUse) =
    case lookupTypedOrdinaryArm con arm tailTypes tailUse of
        TypedOrdinaryArm typeSlots typing useSlots use bound ->
            TypedOrdinaryArm typeSlots typing useSlots use (subCtxTrans bound (subCtxSupR (sameLenTrans (sameLenSym (typedUsageLen headUse)) (typedAltsUsageLen tailUse))))

-- | Select a nullary constructor's arm without a field application.
preserveNeedCaseNullary ::
    foreach (g :: List Entry) (m :: Mult) (alts :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    Lookup cs i (MkCon []) ->
    Lookup alts i arm ->
    AltsOk sig g q alts cs ts r ->
    TypedAltsUsageOk sig g q alts cs ts r bound ->
    LiveNeedStep sig g (ECase q (ECon d i ts [] [] [] []) r alts) arm r (addCtx (scaleCtx m (zeroCtx g)) bound)
preserveNeedCaseNullary g m alts _ _ _ con arm armTypes armUse =
    case scaleZeroCtx m g of
        Refl -> case addCtxZeroL (typedAltsUsageLen armUse) of
            Refl -> case lookupTypedOrdinaryArm con arm armTypes armUse of
                TypedOrdinaryArm SlotMultsNil typing SlotMultsNil use bound -> LiveNeedStep typing use bound (NCase ReadyEnd (eraseLookup alts arm))

-- | The actual slot product is bounded by the ordered usage product.
type FieldGrade :: Nat -> Ty -> Mult -> Type
data FieldGrade depth annotation m where
    FieldGrade :: foreach (p :: Mult) -> MultOfTy depth annotation p -> SubMult p m -> FieldGrade depth annotation m

-- | Reflect the original arm annotation and its usage bound.
fieldGrade ::
    foreach (m :: Mult) (p :: Mult) ->
    MultOfTy depth q m ->
    MultOfTy depth fieldPi p ->
    MultProd q fieldPi annotation ->
    FieldGrade depth annotation (mMul m p)
fieldGrade m p _ field MPOneL = FieldGrade p field (subMultMulR m p)
fieldGrade m p grade _ MPOneR = FieldGrade m grade (subMultMulL m p)
fieldGrade m p grade _ MPManyL = FieldGrade m grade (subMultMulL m p)
fieldGrade m p _ field MPManyR = FieldGrade p field (subMultMulR m p)
fieldGrade m p grade field MPMul = FieldGrade (MMul m p) (MOMul grade field) (subMultToMMul m p)

-- | Select one lifted field and apply the arm under the original case bound.
preserveNeedCaseField ::
    foreach (m :: Mult) (r :: Ty) (alts :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    Lookup cs i (MkCon [SField fpi f]) ->
    Lookup alts i arm ->
    SlotsOk sig g [SField fpi f] [] [] [field] (tyArgs (revTys ts)) ->
    TypedSlotsUsageOk sig g [SField fpi f] [] [] [field] (tyArgs (revTys ts)) ds ->
    AltsOk sig g q alts cs ts r ->
    TypedAltsUsageOk sig g q alts cs ts r da ->
    LiveNeedStep sig g (ECase q (ECon d i ts [TagTm] [] [] [field]) r alts) (EApp arm field) r (addCtx (scaleCtx m ds) da)
preserveNeedCaseField m r alts grade _ _ con arm (SlotsField fieldTyping SlotsNil) (TSUField (Is p) fieldMult fieldUse (TSUNil _)) armTypes armUse =
    case freshDecisionTy Zero (shiftTy Zero r) of
        Mentioned refute -> case refute (freshShiftedTy Zero r) of {}
        ProvenFresh _ -> case liftAppLowerShift r of
            Refl -> case lookupTypedOrdinaryArm con arm armTypes armUse of
                TypedOrdinaryArm (SlotMultsField _ SlotMultsNil) typing (SlotMultsField productGrade SlotMultsNil) use armBound ->
                    case fieldGrade m p grade fieldMult productGrade of
                        FieldGrade mp armMult subGrade ->
                            let lenF = typedUsageLen fieldUse
                                lenScaled = scaleCtxLen p lenF
                                lenA = typedAltsUsageLen armUse
                                payloadBF = typedUsageBF fieldUse
                             in case (addCtxZeroR lenScaled, sameLenR lenF) of
                                    (Refl, Is df) ->
                                        case addCtxComm (sameLenTrans (sameLenSym (scaleCtxLen m lenScaled)) lenA) of
                                            Refl ->
                                                LiveNeedStep
                                                    (TyApp typing fieldTyping)
                                                    (TUOApp (Is mp) armMult use fieldUse)
                                                    ( subCtxAdd
                                                        armBound
                                                        ( subCtxTrans
                                                            (subCtxScaleBF mp (mMul m p) payloadBF subGrade (subCtxRefl df))
                                                            (subCtxScaleUMulAssocBF m p payloadBF)
                                                        )
                                                    )
                                                    (NCase (ReadyLazy LazyTm ReadyEnd) (eraseLookup alts arm))

-- | The selected retained arm and its actual charge under the branch join.
type TypedRetainedArm :: Sig -> List Entry -> Ty -> List Ty -> List Slot -> Expr -> Ty -> Nat -> Nat -> Ty -> UsageCtx -> Type
data TypedRetainedArm sig g q ts slots arm idx d tag r bound where
    TypedRetainedArm ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) typePis ->
        HasType sig g arm (altTy typePis fs (tyArgs (revTys ts)) idx d tag ts r []) ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) usePis ->
        TypedUsageOk sig g arm (altTy usePis fs (tyArgs (revTys ts)) idx d tag ts r []) da ->
        SubCtx da bound ->
        TypedRetainedArm sig g q ts slots arm idx d tag r bound

-- | Find both derivations for the same retained arm and its absolute tag.
lookupTypedRetainedArm ::
    foreach (start :: Nat) (i :: Nat) ->
    Lookup cs i (MkCon slots) ->
    Lookup alts i arm ->
    AltsROk sig g q alts cs ts idx d start r ->
    TypedAltsRUsageOk sig g q alts cs ts idx d start r bound ->
    TypedRetainedArm sig g q ts slots arm idx d (plus i start) r bound
lookupTypedRetainedArm _ _ con _ _ (TARUEmpty _ _) = case con of {}
lookupTypedRetainedArm _ _ (LThere con) _ _ (TARUOne _ _ _) = case con of {}
lookupTypedRetainedArm _ Zero LHere LHere (AltsRCons fields fm typing AltsRNil) (TARUOne useFields useFm use) =
    case (fieldsOfMultsUnique fields useFields, fieldsOfUnique fields useFields) of
        (Refl, Refl) -> case sameLenR (typedUsageLen use) of
            Is usage -> TypedRetainedArm fields fm typing useFm use (subCtxRefl usage)
lookupTypedRetainedArm _ Zero LHere LHere (AltsRCons fields fm typing _) (TARUCons useFields useFm use rest) =
    case (fieldsOfMultsUnique fields useFields, fieldsOfUnique fields useFields) of
        (Refl, Refl) -> TypedRetainedArm fields fm typing useFm use (subCtxSupL (sameLenTrans (sameLenSym (typedUsageLen use)) (typedAltsRUsageLen rest)))
lookupTypedRetainedArm start (Succ i) (LThere con) (LThere arm) (AltsRCons _ _ _ tailTypes) (TARUCons _ _ headUse tailUse) =
    case plusSuccR i start of
        Refl -> case lookupTypedRetainedArm (Succ start) i con arm tailTypes tailUse of
            TypedRetainedArm fields fm typing useFm use bound ->
                TypedRetainedArm fields fm typing useFm use (subCtxTrans bound (subCtxSupR (sameLenTrans (sameLenSym (typedUsageLen headUse)) (typedAltsRUsageLen tailUse))))

-- | The result of applying a lifted field telescope to its selected arm.
type TypedAppliedArm :: Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data TypedAppliedArm sig g applied a bound where
    TypedAppliedArm ::
        HasType sig g applied a ->
        TypedUsageOk sig g applied a ds ->
        SubCtx ds bound ->
        TypedAppliedArm sig g applied a bound

{- | Apply the lifted fields in order. The remaining fields keep their
constructor charges. The arm prefix uses its original application grades.
-}
applyTypedRetainedFields ::
    foreach (sig :: Sig) (m :: Mult) (q :: Ty) (slots :: List Slot) (mpis :: List Ty) (fs :: List Ty) (typePis :: List Ty) (usePis :: List Ty) ->
    FieldsOf slots mpis fs ->
    foreach (arm :: Expr) (env :: List Arg) (idx :: Ty) (d :: Nat) (j :: Nat) (ts :: List Ty) (r :: Ty) (acc :: List Ty) (es :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    SlotsOk sig g slots [] [] es env ->
    TypedSlotsUsageOk sig g slots [] [] es env ds ->
    FieldMultsOk q mpis env typePis ->
    HasType sig g arm (altTy typePis fs env idx d j ts r acc) ->
    FieldMultsOk q mpis env usePis ->
    TypedUsageOk sig g arm (altTy usePis fs env idx d j ts r acc) da ->
    TypedAppliedArm sig g (applyOrd (slotOrder slots) arm [] [] es) (TCoArr idx (TPro d j ts (revAppendTys acc (reflects es))) (shiftTy Zero r)) (addCtx (scaleCtx m ds) da)
applyTypedRetainedFields _ m _ [] [] [] [] [] FieldsOfNil _ _ _ _ _ _ _ _ [] _ SlotsNil (TSUNil (Is g)) FieldMultsNil typing FieldMultsNil use =
    case scaleZeroCtx m g of
        Refl -> case addCtxZeroL (typedUsageLen use) of
            Refl -> case sameLenR (typedUsageLen use) of
                Is budget -> TypedAppliedArm typing use (subCtxRefl budget)
applyTypedRetainedFields sig m q (SField _ _ : slots) (_ : mpis) (_ : fs) (_ : typePis) (_ : usePis) (FieldsOfCons fields) arm env idx d j ts r acc (e : es) grade (SlotsField typing restTypes) (TSUField (Is p) fieldMult use restUses) (FieldMultsCons _ typeRest) armType (FieldMultsCons productGrade useRest) armUse =
    case typedCanon sig e typing of
        canon -> case ( substAltTy @d @j Zero (RANom (CoRefl unitBody)) e canon typePis fs (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero idx) (shiftTys Zero ts) (shiftTy Zero r) (TVar Zero : shiftTys Zero acc)
                      , substAltTy @d @j Zero (RANom (CoRefl unitBody)) e canon usePis fs (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero idx) (shiftTys Zero ts) (shiftTy Zero r) (TVar Zero : shiftTys Zero acc)
                      , substShiftArgs Zero (termRepl e) env
                      , substShiftTy Zero (termRepl e) q
                      , substShiftTy Zero (termRepl e) idx
                      , substShiftTys Zero (termRepl e) ts
                      , substShiftTy Zero (termRepl e) r
                      , substShiftTys Zero (termRepl e) acc
                      ) of
            (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                case fieldGrade m p grade fieldMult productGrade of
                    FieldGrade mp armMult subGrade ->
                        case applyTypedRetainedFields
                            sig
                            m
                            q
                            slots
                            mpis
                            fs
                            (substFieldPis Zero (termRepl e) typePis)
                            (substFieldPis Zero (termRepl e) usePis)
                            fields
                            (EApp arm e)
                            (ArgTy (reflect e) : env)
                            idx
                            d
                            j
                            ts
                            r
                            (reflect e : acc)
                            es
                            grade
                            restTypes
                            restUses
                            (substFieldMultsOk Zero (RANom (CoRefl unitBody)) e canon (shiftTy Zero q) mpis (ArgTy (TVar Zero) : shiftArgs Zero env) typeRest)
                            (TyAppR armType typing)
                            (substFieldMultsOk Zero (RANom (CoRefl unitBody)) e canon (shiftTy Zero q) mpis (ArgTy (TVar Zero) : shiftArgs Zero env) useRest)
                            (TUOAppR (Is mp) armMult armUse use) of
                            TypedAppliedArm targetType targetUse subRest ->
                                TypedAppliedArm targetType targetUse (subCtxTrans subRest (retainedFieldBound m p mp subGrade use restUses armUse))
applyTypedRetainedFields _ _ _ [] [] [] [] [] FieldsOfNil _ _ _ _ _ _ _ _ (_ : _) _ ok _ _ _ _ _ = case ok of {}
applyTypedRetainedFields _ _ _ (SField _ _ : _) (_ : _) (_ : _) [] _ (FieldsOfCons _) _ _ _ _ _ _ _ _ _ _ _ _ fm _ _ _ = case fm of {}
applyTypedRetainedFields _ _ _ (SField _ _ : _) (_ : _) (_ : _) (_ : _) [] (FieldsOfCons _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ fm _ = case fm of {}
applyTypedRetainedFields _ _ _ (SField _ _ : _) (_ : _) (_ : _) (_ : _) (_ : _) (FieldsOfCons _) _ _ _ _ _ _ _ _ [] _ ok _ _ _ _ _ = case ok of {}

-- | Restore the surrounding case charge after applying the head field.
retainedFieldBound ::
    foreach (m :: Mult) (p :: Mult) (mp :: Mult) ->
    SubMult mp (mMul m p) ->
    TypedUsageOk sig g e a de ->
    TypedSlotsUsageOk sig g slots [] [] es env ds ->
    TypedUsageOk sig g arm f da ->
    SubCtx (addCtx (scaleCtx m ds) (addCtx da (scaleCtx mp de))) (addCtx (scaleCtx m (addCtx (scaleCtx p de) ds)) da)
retainedFieldBound m p mp prod field rest arm =
    let lenF = typedUsageLen field
        lenR = typedSlotsUsageLen rest
        lenA = typedUsageLen arm
        lenP = scaleCtxLen p lenF
        lenMR = scaleCtxLen m lenR
        lenMF = scaleCtxLen m lenP
        bfF = typedUsageBF field
        bfR = typedSlotsUsageBF rest
     in case (sameLenR lenF, sameLenR lenR, sameLenR lenA) of
            (Is df, Is dr, Is da) ->
                let headBound =
                        subCtxTrans
                            (subCtxScaleBF mp (mMul m p) bfF prod (subCtxRefl df))
                            (subCtxScaleUMulAssocBF m p bfF)
                    moveHead = subCtxAdd (subCtxRefl (scaleCtx m dr)) (subCtxAdd (subCtxRefl da) headBound)
                 in case addCtxRearrange3 (sameLenTrans (sameLenSym lenMR) lenA) (sameLenTrans (sameLenSym lenA) lenMF) of
                        Refl ->
                            subCtxTrans
                                moveHead
                                (subCtxAdd (subCtxScaleAddDistRev m (sameLenTrans (sameLenSym lenP) lenR) (scaleCtxBF p bfF) bfR) (subCtxRefl da))

-- | The lifted fields are lazy and their applications erase in order.
eraseLiftedArm ::
    foreach (slots :: List Slot) (arm :: Expr) (es :: List Expr) ->
    FieldsOf slots mpis fs ->
    SlotsOk sig g slots [] [] es env ->
    Tuple2
        (eraseTerm (applyOrd (slotOrder slots) arm [] [] es) :~: rApplyOrd (slotOrder slots) (eraseTerm arm) (eraseTerms es))
        (FieldsReady RLit (slotOrder slots) (eraseTerms es))
eraseLiftedArm [] _ [] FieldsOfNil SlotsNil = (Refl, ReadyEnd)
eraseLiftedArm (SField _ _ : slots) arm (e : es) (FieldsOfCons fields) (SlotsField _ rest) =
    case eraseLiftedArm slots (EApp arm e) es fields rest of
        (Refl, ready) -> (Refl, ReadyLazy LazyTm ready)
eraseLiftedArm [] _ (_ : _) FieldsOfNil ok = case ok of {}
eraseLiftedArm (SField _ _ : _) _ [] (FieldsOfCons _) ok = case ok of {}

-- | Select the retained arm, apply the lifted fields, then apply its refinement.
preserveNeedCaseRFields ::
    foreach (sig :: Sig) (m :: Mult) (q :: Ty) (d :: Nat) (i :: Nat) (ts :: List Ty) (slots :: List Slot) (es :: List Expr) (idx :: Ty) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    Lookup cs i (MkCon slots) ->
    Lookup alts i arm ->
    SlotsOk sig g slots [] [] es (tyArgs (revTys ts)) ->
    TypedSlotsUsageOk sig g slots [] [] es (tyArgs (revTys ts)) ds ->
    CoHas sig g co idx (TPro d i ts (reflects es)) ->
    AltsROk sig g q alts cs ts idx d Zero r ->
    TypedAltsRUsageOk sig g q alts cs ts idx d Zero r da ->
    LiveNeedStep sig g (ECaseR q idx (ECon d i ts (slotOrder slots) [] [] es) co r alts) (ECoApp (applyOrd (slotOrder slots) arm [] [] es) co) r (addCtx (scaleCtx m ds) da)
preserveNeedCaseRFields sig m q d i ts slots es idx co r alts grade _ _ con arm fieldTypes fieldUses link armTypes armUses =
    case plusZeroR i of
        Refl -> case substShiftTy Zero (coerRepl co) r of
            Refl -> case lookupTypedRetainedArm Zero i con arm armTypes armUses of
                TypedRetainedArm fields typeMults typing useMults use armBound ->
                    case (lookupVal alts arm, fieldsMultsVal slots fields) of
                        (Is selected, Is2 mpis fs) ->
                            let env = tyArgs (revTys ts)
                             in case (fieldMultsPis q mpis env typeMults, fieldMultsPis q mpis env useMults, sameLenR (typedSlotsUsageLen fieldUses)) of
                                    (Is typePis, Is usePis, Is fieldBudget) ->
                                        case applyTypedRetainedFields sig m q slots mpis fs typePis usePis fields selected env idx d i ts r [] es grade fieldTypes fieldUses typeMults typing useMults use of
                                            TypedAppliedArm targetType targetUse targetBound ->
                                                case eraseLiftedArm slots selected es fields fieldTypes of
                                                    (Refl, ready) ->
                                                        LiveNeedStep
                                                            (TyCoApp targetType link)
                                                            (TUOCoApp targetUse)
                                                            (subCtxTrans targetBound (subCtxAdd (subCtxRefl (scaleCtx m fieldBudget)) armBound))
                                                            (NCaseR ready (eraseLookup alts arm))

-- | Select a nullary retained arm and apply the original index proof.
preserveNeedCaseRNullary ::
    foreach (g :: List Entry) (m :: Mult) (i :: Nat) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    Lookup cs i (MkCon []) ->
    Lookup alts i arm ->
    CoHas sig g co idx (TPro d i ts []) ->
    AltsROk sig g q alts cs ts idx d Zero r ->
    TypedAltsRUsageOk sig g q alts cs ts idx d Zero r bound ->
    LiveNeedStep sig g (ECaseR q idx (ECon d i ts [] [] [] []) co r alts) (ECoApp arm co) r (addCtx (scaleCtx m (zeroCtx g)) bound)
preserveNeedCaseRNullary g m i co r alts _ _ _ con arm link armTypes armUse =
    case scaleZeroCtx m g of
        Refl -> case addCtxZeroL (typedAltsRUsageLen armUse) of
            Refl -> case plusZeroR i of
                Refl -> case substShiftTy Zero (coerRepl co) r of
                    Refl -> case lookupTypedRetainedArm Zero i con arm armTypes armUse of
                        TypedRetainedArm FieldsOfNil FieldMultsNil typing FieldMultsNil use bound -> LiveNeedStep (TyCoApp typing link) (TUOCoApp use) bound (NCaseR ReadyEnd (eraseLookup alts arm))

-- | Keep the retained index and use a checked link to the new scrutinee.
preserveNeedCaseRScrut ::
    foreach (m :: Mult) ->
    HasKind sig g q (KTy TMultiplicity) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    HasKind sig g idx (KTy (tConApp d ts)) ->
    CoHas sig g co idx (reflect scrut) ->
    CoHas sig g link (reflect scrut) (reflect scrut') ->
    HasKind sig g r KType ->
    AltsROk sig g q alts cs ts idx d Zero r ->
    TypedAltsRUsageOk sig g q alts cs ts idx d Zero r da ->
    LiveNeedStep sig g scrut scrut' (tConApp d ts) ds ->
    LiveNeedStep sig g (ECaseR q idx scrut co r alts) (ECaseR q idx scrut' (CoTrans co link) r alts) r (addCtx (scaleCtx m ds) da)
preserveNeedCaseRScrut m kq grade l ka ki old link kr arms armUse (LiveNeedStep typing use bound edge) =
    case sameLenR (typedAltsRUsageLen armUse) of
        Is da ->
            LiveNeedStep
                (TyCaseR kq typing ki (CTrans old link) l ka kr arms)
                (TUOCaseR (Is m) grade l use armUse)
                (subCtxAdd (subCtxScaleBF m m (typedUsageBF use) SMRefl bound) (subCtxRefl da))
                (NCaseRScrut edge)

-- | Step the matchability test without changing either branch.
preserveNeedCaseMatchScrut ::
    foreach (m :: Mult) ->
    RuntimeType sig g r ->
    HasType sig g yes r ->
    HasType sig g no r ->
    TypedUsageOk sig g yes r dy ->
    TypedUsageOk sig g no r dn ->
    LiveNeedStep sig g scrut scrut' TMatchability ds ->
    LiveNeedStep sig g (ECaseMatch scrut r yes no) (ECaseMatch scrut' r yes no) r (addCtx (scaleCtx m ds) (supCtx dy dn))
preserveNeedCaseMatchScrut m kr yes no yesUse noUse (LiveNeedStep typing use bound edge) =
    case sameLenR (supCtxLen (typedUsageLen yesUse) (typedUsageLen noUse)) of
        Is da ->
            LiveNeedStep
                (TyCaseMatch typing kr yes no)
                (TUOCaseMatch (Is m) use yesUse noUse)
                (subCtxAdd (subCtxScaleBF m m (typedUsageBF use) SMRefl bound) (subCtxRefl da))
                (NCaseScrut edge)

-- | A Matchable scrutinee selects the first arm within the joined budget.
preserveNeedCaseMatchM ::
    foreach (g :: List Entry) (m :: Mult) ->
    HasType sig g yes r ->
    TypedUsageOk sig g yes r dy ->
    TypedUsageOk sig g no r dn ->
    LiveNeedStep sig g (ECaseMatch (EMatch Matchable) r yes no) yes r (addCtx (scaleCtx m (zeroCtx g)) (supCtx dy dn))
preserveNeedCaseMatchM g m typing yes no =
    let lenY = typedUsageLen yes
        lenN = typedUsageLen no
     in case scaleZeroCtx m g of
            Refl -> case addCtxZeroL (supCtxLen lenY lenN) of
                Refl -> LiveNeedStep typing yes (subCtxSupL (sameLenTrans (sameLenSym lenY) lenN)) (NCase ReadyEnd LHere)

-- | An Unmatchable scrutinee selects the second arm within the joined budget.
preserveNeedCaseMatchU ::
    foreach (g :: List Entry) (m :: Mult) ->
    HasType sig g no r ->
    TypedUsageOk sig g yes r dy ->
    TypedUsageOk sig g no r dn ->
    LiveNeedStep sig g (ECaseMatch (EMatch Unmatchable) r yes no) no r (addCtx (scaleCtx m (zeroCtx g)) (supCtx dy dn))
preserveNeedCaseMatchU g m typing yes no =
    let lenY = typedUsageLen yes
        lenN = typedUsageLen no
     in case scaleZeroCtx m g of
            Refl -> case addCtxZeroL (supCtxLen lenY lenN) of
                Refl -> LiveNeedStep typing no (subCtxSupR (sameLenTrans (sameLenSym lenY) lenN)) (NCase ReadyEnd (LThere LHere))

-- | Step a literal scrutinee without changing the keys, arms, or default.
preserveNeedCaseLitScrut ::
    foreach (m :: Mult) ->
    RuntimeType sig g r ->
    validKeys p ks :~: True ->
    LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
    TypedLitAltsUsageOk sig g p m ks arms def r da ->
    LiveNeedStep sig g scrut scrut' (TPrim p) ds ->
    LiveNeedStep sig g (ECaseLit scrut r ks arms def) (ECaseLit scrut' r ks arms def) r (addCtx (scaleCtx m ds) da)
preserveNeedCaseLitScrut m kr valid arms def armUse (LiveNeedStep typing use bound edge) =
    case sameLenR (typedLitAltsUsageLen armUse) of
        Is da ->
            LiveNeedStep
                (TyCaseLit typing kr valid arms def)
                (TUOCaseLit (Is m) use armUse)
                (subCtxAdd (subCtxScaleBF m m (typedUsageBF use) SMRefl bound) (subCtxRefl da))
                (NCaseLitScrut edge)

-- | The erased Solo producer is the function tested by application.
preserveNeedCaseSoloScrut ::
    foreach (m :: Mult) ->
    SoloArmMult q ->
    MultOfTy (lenCtx g) q m ->
    HasType sig g arm (TArr ModeP (TTm (EMatch Unmatchable)) q field r) ->
    HasKind sig g r KType ->
    TypedUsageOk sig g arm (TArr ModeP (TTm (EMatch Unmatchable)) q field r) da ->
    LiveNeedStep sig g scrut scrut' (TSolo field) ds ->
    LiveNeedStep sig g (ECaseSolo scrut arm) (ECaseSolo scrut' arm) r (addCtx da (scaleCtx m ds))
preserveNeedCaseSoloScrut m solo grade arm kr armUse (LiveNeedStep typing use bound edge) =
    case sameLenR (typedUsageLen armUse) of
        Is da ->
            LiveNeedStep
                (TyCaseSolo solo typing arm kr)
                (TUOCaseSolo (Is m) grade use armUse)
                (subCtxAdd (subCtxRefl da) (subCtxScaleBF m m (typedUsageBF use) SMRefl bound))
                (NAppL edge)

-- | A shifted argument preserves the binding's index premise.
liftAppIndex :: foreach (arg :: Expr) -> LetIndexOk mp f -> LetIndexOk mp (EApp f (shiftE Zero arg))
liftAppIndex _ LetIndexMany = LetIndexMany
liftAppIndex arg (LetIndexFresh fn) = LetIndexFresh (TUApp fn (freshToTypeUnusedE (freshShiftedE Zero arg)))

-- | Moving the application only exchanges its free charge with the RHS charge.
liftAppBudget ::
    foreach (q :: Mult) (p :: Mult) ->
    SameLen g df ->
    SameLen g dr ->
    SameLen g da ->
    SubCtx
        (addCtx (addCtx df (scaleCtx p da)) (scaleCtx q dr))
        (addCtx (addCtx df (scaleCtx q dr)) (scaleCtx p da))
liftAppBudget q p lenF lenR lenA =
    let fa = sameLenTrans (sameLenSym lenF) (scaleCtxLen p lenA)
        fr = sameLenTrans (sameLenSym lenF) (scaleCtxLen q lenR)
        ar = sameLenTrans (sameLenSym fa) fr
     in case addCtxAssoc fa ar of
            Refl -> case addCtxAssoc fr (sameLenSym ar) of
                Refl -> case addCtxComm ar of
                    Refl -> case sameLenR (addCtxLen lenF (addCtxLen (scaleCtxLen p lenA) (scaleCtxLen q lenR))) of
                        Is usage -> subCtxRefl usage

-- | A freshly shifted result can leave the added let binder.
liftAppLowerShift :: foreach (result :: Ty) -> lowerTy (shiftTy Zero result) :~: result
liftAppLowerShift result =
    substShiftTy Zero (coerRepl (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) result

{- | Float a live let out of an application. The function body and argument
must have ordinary lambda usage evidence. Only the original argument moves
under the binder. A retained result still instantiates its codomain at
that argument.
-}
preserveNeedLiftApp ::
    forall r d.
    foreach (sig :: Sig) (g :: List Entry) (mp :: Ty) (dom :: Ty) (rhs :: Expr) (f :: Expr) (arg :: Expr) ->
    HasType sig g (EApp (ELet mp dom rhs f) arg) r ->
    TypedUsageOk sig g (EApp (ELet mp dom rhs f) arg) r d ->
    Maybe (LiveNeedStep sig g (EApp (ELet mp dom rhs f) arg) (ELet mp dom rhs (EApp f (shiftE Zero arg))) r d)
preserveNeedLiftApp
    sig
    g
    mp
    dom
    rhs
    f
    arg
    (TyApp typedLet@(TyLet kmp kdom typedRhs typedFn arrowFresh index) typedArg)
    (TUOApp (Is p) grade (TUOLet (Is q) letGrade rhsUse fnUse binderUse _) argUse) =
        case (checkLambdaUsage True fnUse, checkLambdaUsage True argUse) of
            (Just ordinaryFn, Just ordinaryArg) ->
                case (typeOfD sig (ETerm dom : g) f typedFn, typeOfD sig g (ELet mp dom rhs f) typedLet) of
                    (Is innerArrow, Is (TArr _ _ _ _ result)) ->
                        case lambdaTypeMatches (ETerm dom : g) f ordinaryFn typedFn of
                            Refl -> case lowerFresh innerArrow arrowFresh of
                                Refl ->
                                    case ( eraseShift Zero arg
                                         , liftAppLowerShift result
                                         , typedUsageLen fnUse
                                         , uScaleZeroEq p
                                         ) of
                                        (Refl, Refl, SameLenCons _ headF lenF, Refl) -> case uAddZeroR headF of
                                            Refl ->
                                                let shiftedArg = tyWk @(ETerm dom) sig Zero g arg InsZ typedArg
                                                    shiftedUse = weakenLambda Zero g (ETerm dom : g) arg InsZ ordinaryArg
                                                    targetIndex = liftAppIndex arg index
                                                 in Just
                                                        ( LiveNeedStep
                                                            (TyLet kmp kdom typedRhs (TyApp typedFn shiftedArg) (freshShiftedTy Zero result) targetIndex)
                                                            ( TUOLet
                                                                (Is q)
                                                                letGrade
                                                                rhsUse
                                                                (TUOApp (Is p) (weakenGrade grade) fnUse (lambdaTypedUsage (ETerm dom : g) (shiftE Zero arg) shiftedUse))
                                                                binderUse
                                                                (letIndexToTermVarOk letGrade targetIndex)
                                                            )
                                                            (liftAppBudget q p lenF (typedUsageLen rhsUse) (typedUsageLen argUse))
                                                            NLiftApp
                                                        )
            _ -> Nothing
preserveNeedLiftApp
    sig
    g
    mp
    dom
    rhs
    f
    arg
    (TyAppR typedLet@(TyLet kmp kdom typedRhs typedFn arrowFresh index) typedArg)
    (TUOAppR (Is p) grade (TUOLet (Is q) letGrade rhsUse fnUse binderUse _) argUse) =
        case (checkLambdaUsage True fnUse, checkLambdaUsage True argUse) of
            (Just ordinaryFn, Just ordinaryArg) ->
                case (typeOfD sig (ETerm dom : g) f typedFn, typeOfD sig g (ELet mp dom rhs f) typedLet) of
                    (Is innerArrow, Is (TPi _ _ _ _ body)) ->
                        case lambdaTypeMatches (ETerm dom : g) f ordinaryFn typedFn of
                            Refl -> case lowerFresh innerArrow arrowFresh of
                                Refl ->
                                    case ( eraseShift Zero arg
                                         , liftAppLowerShift (instTm body arg)
                                         , typedUsageLen fnUse
                                         , uScaleZeroEq p
                                         , shiftTyInstTm Zero body arg
                                         ) of
                                        (Refl, Refl, SameLenCons _ headF lenF, Refl, Refl) -> case uAddZeroR headF of
                                            Refl ->
                                                let shiftedArg = tyWk @(ETerm dom) sig Zero g arg InsZ typedArg
                                                    shiftedUse = weakenLambda Zero g (ETerm dom : g) arg InsZ ordinaryArg
                                                    targetIndex = liftAppIndex arg index
                                                 in Just
                                                        ( LiveNeedStep
                                                            (TyLet kmp kdom typedRhs (TyAppR typedFn shiftedArg) (freshShiftedTy Zero (instTm body arg)) targetIndex)
                                                            ( TUOLet
                                                                (Is q)
                                                                letGrade
                                                                rhsUse
                                                                (TUOAppR (Is p) (weakenGrade grade) fnUse (lambdaTypedUsage (ETerm dom : g) (shiftE Zero arg) shiftedUse))
                                                                binderUse
                                                                (letIndexToTermVarOk letGrade targetIndex)
                                                            )
                                                            (liftAppBudget q p lenF (typedUsageLen rhsUse) (typedUsageLen argUse))
                                                            NLiftApp
                                                        )
            _ -> Nothing
preserveNeedLiftApp _ _ _ _ _ _ _ _ _ = Nothing

{- | A body may use ordinary typing, a spent One cell, or a live let
whose body already contains spent cells.
-}
type NeedBodyUse :: Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data NeedBodyUse sig g e a d where
    NeedBodyLive :: TypedUsageOk sig g e a d -> NeedBodyUse sig g e a d
    NeedBodySpent ::
        SpentOneBody sig g dom rhs body a d ->
        NeedBodyUse sig g (ELet TMultOne dom rhs body) a d
    NeedBodyLet ::
        Is p ->
        MultOfTy (lenCtx g) mp p ->
        TypedUsageOk sig g rhs dom dr ->
        NeedBodyUse sig (ETerm dom : g) body r (u : db) ->
        SubUsage u (UMult p) ->
        LetTermVarOk p body ->
        NeedBodyUse sig g (ELet mp dom rhs body) (lowerTy r) (addCtx db (scaleCtx p dr))

-- | Lower both results after the inner typing and usage types agree.
lowerNeedBodyType :: Maybe (a :~: b) -> Maybe (lowerTy a :~: lowerTy b)
lowerNeedBodyType (Just Refl) = Just Refl
lowerNeedBodyType Nothing = Nothing

{- | Align the result type in mixed usage with the actual typing derivation.
The admitted terms are ordinary lambda terms under live or spent lets.
At a let, compare the body before lowering its type.
-}
matchNeedBodyType ::
    foreach (g :: List Entry) (e :: Expr) ->
    NeedBodyUse sig g e a d ->
    HasType sig g e b ->
    Maybe (a :~: b)
matchNeedBodyType g (ELet _ dom _ body) (NeedBodyLive (TUOLet _ _ _ bodyUse _ _)) (TyLet _ _ _ typedBody _ _) =
    lowerNeedBodyType (matchNeedBodyType (ETerm dom : g) body (NeedBodyLive bodyUse) typedBody)
matchNeedBodyType g (ELet _ dom _ body) (NeedBodySpent (SpentOneBody _ _ bodyUse)) (TyLet _ _ _ typedBody _ _) =
    lowerNeedBodyType (matchNeedBodyType (ETerm dom : g) body bodyUse typedBody)
matchNeedBodyType g (ELet _ dom _ body) (NeedBodyLet _ _ _ bodyUse _ _) (TyLet _ _ _ typedBody _ _) =
    lowerNeedBodyType (matchNeedBodyType (ETerm dom : g) body bodyUse typedBody)
matchNeedBodyType g e (NeedBodyLive u) typing = case checkLambdaUsage True u of
    Just ordinary -> Just (lambdaTypeMatches g e ordinary typing)
    Nothing -> Nothing

{- | A selected variable under applications, primitive operands, case scrutinees, and lets.
A case keeps the tracked slot. A let body increases the tracked slot. A let RHS keeps the tracked slot
and requires a separate demand on the local cell in the let body.
-}
type LetBodySpine :: Nat -> Expr -> NeedCtx -> Type
data LetBodySpine x e q where
    LetSpineVar :: LetBodySpine x (EVar x) NCHole
    LetSpineApp :: LetBodySpine x f q -> LetBodySpine x (EApp f arg) (NCApp q (eraseTerm arg))
    LetSpineIntAddLeft :: LetBodySpine x a q -> LetBodySpine x (EIntAdd w a b) (NCIntAddLeft w q (eraseTerm b))
    LetSpineIntAddRight :: LetBodySpine x b q -> LetBodySpine x (EIntAdd w (ELit (LInt n)) b) (NCIntAddRight w n q)
    LetSpineCase :: LetBodySpine x scrut q -> LetBodySpine x (ECase m scrut r alts) (NCCase q (eraseTerms alts))
    LetSpineCaseR :: LetBodySpine x scrut q -> LetBodySpine x (ECaseR m i scrut co r alts) (NCCaseR q (eraseTerms alts))
    LetSpineCaseMatch :: LetBodySpine x scrut q -> LetBodySpine x (ECaseMatch scrut r yes no) (NCCase q [eraseTerm yes, eraseTerm no])
    LetSpineCaseLit :: LetBodySpine x scrut q -> LetBodySpine x (ECaseLit scrut r ks arms def) (NCCaseLit q ks (eraseTerms arms) (eraseTerm def))
    LetSpineCaseSolo :: LetBodySpine x scrut q -> LetBodySpine x (ECaseSolo scrut arm) (NCApp q (eraseTerm arm))
    LetSpineLet :: LetBodySpine (Succ x) body q -> LetBodySpine x (ELet mp dom rhs body) (NCLet (eraseTerm rhs) q)
    LetSpineRhs ::
        LetBodySpine x rhs qr ->
        LetBodySpine Zero body qb ->
        LetBodySpine x (ELet mp dom rhs body) (NCLetRhs qr qb)

-- | The erased hole selects the original slot, shifted by the context depth.
letBodySpineErases ::
    foreach (x :: Nat) (e :: Expr) (q :: NeedCtx) ->
    LetBodySpine x e q ->
    eraseTerm e :~: fillNeedCtx q (RVar (plus x (ctxDepth q)))
letBodySpineErases x (EVar _) NCHole LetSpineVar = case plusZeroR x of Refl -> Refl
letBodySpineErases x (EApp f _) (NCApp q _) (LetSpineApp inner) = case letBodySpineErases x f q inner of Refl -> Refl
letBodySpineErases x (EIntAdd _ left _) (NCIntAddLeft _ q _) (LetSpineIntAddLeft inner) = case letBodySpineErases x left q inner of Refl -> Refl
letBodySpineErases x (EIntAdd _ _ right) (NCIntAddRight _ _ q) (LetSpineIntAddRight inner) = case letBodySpineErases x right q inner of Refl -> Refl
letBodySpineErases x (ECase _ scrut _ _) (NCCase q _) (LetSpineCase inner) = case letBodySpineErases x scrut q inner of Refl -> Refl
letBodySpineErases x (ECaseR _ _ scrut _ _ _) (NCCaseR q _) (LetSpineCaseR inner) = case letBodySpineErases x scrut q inner of Refl -> Refl
letBodySpineErases x (ECaseMatch scrut _ _ _) (NCCase q _) (LetSpineCaseMatch inner) = case letBodySpineErases x scrut q inner of Refl -> Refl
letBodySpineErases x (ECaseLit scrut _ _ _ _) (NCCaseLit q _ _ _) (LetSpineCaseLit inner) = case letBodySpineErases x scrut q inner of Refl -> Refl
letBodySpineErases x (ECaseSolo scrut _) (NCApp q _) (LetSpineCaseSolo inner) = case letBodySpineErases x scrut q inner of Refl -> Refl
letBodySpineErases x (ELet _ _ _ body) (NCLet _ q) (LetSpineLet inner) =
    case plusSuccR x (ctxDepth q) of
        Refl -> case letBodySpineErases (Succ x) body q inner of Refl -> Refl
letBodySpineErases x (ELet _ _ rhs body) (NCLetRhs qr qb) (LetSpineRhs rhsSpine bodySpine) =
    case letBodySpineErases x rhs qr rhsSpine of
        Refl -> case letBodySpineErases Zero body qb bodySpine of Refl -> Refl

-- | A checked variable charges its own lexical slot once.
lookupUsageOne ::
    foreach (g :: List Entry) (x :: Nat) ->
    LookupEntry g x entry ->
    usageAt x (singleCtx g x) :~: UMult MOne
lookupUsageOne (_ : _) Zero EHere = Refl
lookupUsageOne (_ : g) (Succ x) (EThere at) = lookupUsageOne g x at

-- | Zero in a combined row implies zero in its unscaled left part.
addUsageLeftZero :: foreach (u :: Usage) (v :: Usage) -> uAdd u v :~: UZero -> u :~: UZero
addUsageLeftZero UZero _ _ = Refl
addUsageLeftZero UBot UBot same = case same of {}
addUsageLeftZero UBot UZero same = case same of {}
addUsageLeftZero UBot (UMult _) same = case same of {}
addUsageLeftZero (UMult _) UBot same = case same of {}
addUsageLeftZero (UMult _) UZero same = case same of {}
addUsageLeftZero (UMult _) (UMult _) same = case same of {}

-- | An arbitrary scaled sibling cannot cancel a use from the selected path.
spineUnscaledUsage ::
    foreach (x :: Nat) (p :: Mult) ->
    SameLen g df ->
    SameLen g da ->
    usageAt x (addCtx df (scaleCtx p da)) :~: UZero ->
    usageAt x df :~: UZero
spineUnscaledUsage x p fn arg zero =
    case (sameLenR fn, sameLenR (scaleCtxLen p arg)) of
        (Is lhs, Is rhs) ->
            case usageAtAddCtx x (sameLenTrans (sameLenSym fn) (scaleCtxLen p arg)) of
                Refl -> addUsageLeftZero (usageAt x lhs) (usageAt x rhs) zero

-- | Scaling preserves nonzero use in a bot-free row.
scaleUsageZero :: foreach (p :: Mult) -> BotFree u -> uScale p u :~: UZero -> u :~: UZero
scaleUsageZero _ BFZero _ = Refl
scaleUsageZero MOne (BFMult _) zero = case zero of {}
scaleUsageZero MMany (BFMult _) zero = case zero of {}
scaleUsageZero (MVar _) (BFMult _) zero = case zero of {}
scaleUsageZero (MMul _ _) (BFMult _) zero = case zero of {}

-- | Recover an unused slot from a scaled row on the left of a sum.
spineScaledLeftUsage ::
    foreach (x :: Nat) (p :: Mult) ->
    TypedUsageOk sig g e a de ->
    SameLen g db ->
    usageAt x (addCtx (scaleCtx p de) db) :~: UZero ->
    usageAt x de :~: UZero
spineScaledLeftUsage x p use lenB zero =
    let lenE = typedUsageLen use
     in case (sameLenR lenE, sameLenR lenB) of
            (Is de, Is db) ->
                case usageAtAddCtx x (sameLenTrans (sameLenSym (scaleCtxLen p lenE)) lenB) of
                    Refl -> case usageAtScaleCtx x p de of
                        Refl ->
                            scaleUsageZero
                                p
                                (usageAtBF x (typedUsageBF use))
                                (addUsageLeftZero (uScale p (usageAt x de)) (usageAt x db) zero)

-- | Recover an unused slot from a scaled row on the right of a sum.
spineScaledRightUsage ::
    foreach (x :: Nat) (p :: Mult) ->
    SameLen g db ->
    TypedUsageOk sig g e a de ->
    usageAt x (addCtx db (scaleCtx p de)) :~: UZero ->
    usageAt x de :~: UZero
spineScaledRightUsage x p lenB use zero =
    case addCtxComm (sameLenTrans (sameLenSym lenB) (scaleCtxLen p (typedUsageLen use))) of
        Refl -> spineScaledLeftUsage x p use lenB zero

-- | Invert usage along the selected variable's typed demand path.
typedLetSpineNotUnused ::
    foreach (x :: Nat) ->
    LetBodySpine x e q ->
    TypedUsageOk sig g e a d ->
    usageAt x d :~: UZero ->
    Void
typedLetSpineNotUnused x LetSpineVar (TUOVar (Is g) _ at) zero =
    case lookupUsageOne g x at of Refl -> case zero of {}
typedLetSpineNotUnused x LetSpineVar (TUOVarR (Is g) _ at) zero =
    case lookupUsageOne g x at of Refl -> case zero of {}
typedLetSpineNotUnused x LetSpineVar (TUOVarTR (Is g) _ at) zero =
    case lookupUsageOne g x at of Refl -> case zero of {}
typedLetSpineNotUnused x (LetSpineApp spine) (TUOApp (Is p) _ fn arg) zero =
    typedLetSpineNotUnused x spine fn (spineUnscaledUsage x p (typedUsageLen fn) (typedUsageLen arg) zero)
typedLetSpineNotUnused x (LetSpineApp spine) (TUOAppR (Is p) _ fn arg) zero =
    typedLetSpineNotUnused x spine fn (spineUnscaledUsage x p (typedUsageLen fn) (typedUsageLen arg) zero)
typedLetSpineNotUnused x (LetSpineIntAddLeft spine) (TUOIntAdd left right) zero =
    typedLetSpineNotUnused x spine left (spineScaledLeftUsage x MMany left (scaleCtxLen MMany (typedUsageLen right)) zero)
typedLetSpineNotUnused x (LetSpineIntAddRight spine) (TUOIntAdd left right) zero =
    typedLetSpineNotUnused x spine right (spineScaledRightUsage x MMany (scaleCtxLen MMany (typedUsageLen left)) right zero)
typedLetSpineNotUnused x (LetSpineCase spine) (TUOCase (Is p) _ _ scrut alts) zero =
    typedLetSpineNotUnused x spine scrut (spineScaledLeftUsage x p scrut (typedAltsUsageLen alts) zero)
typedLetSpineNotUnused x (LetSpineCaseR spine) (TUOCaseR (Is p) _ _ scrut alts) zero =
    typedLetSpineNotUnused x spine scrut (spineScaledLeftUsage x p scrut (typedAltsRUsageLen alts) zero)
typedLetSpineNotUnused x (LetSpineCaseMatch spine) (TUOCaseMatch (Is p) scrut yes no) zero =
    typedLetSpineNotUnused x spine scrut (spineScaledLeftUsage x p scrut (supCtxLen (typedUsageLen yes) (typedUsageLen no)) zero)
typedLetSpineNotUnused x (LetSpineCaseLit spine) (TUOCaseLit (Is p) scrut alts) zero =
    typedLetSpineNotUnused x spine scrut (spineScaledLeftUsage x p scrut (typedLitAltsUsageLen alts) zero)
typedLetSpineNotUnused x (LetSpineCaseSolo spine) (TUOCaseSolo (Is p) _ scrut arm) zero =
    typedLetSpineNotUnused x spine scrut (spineScaledRightUsage x p (typedUsageLen arm) scrut zero)
typedLetSpineNotUnused x (LetSpineLet spine) (TUOLet (Is p) _ rhs body _ _) zero =
    case typedUsageLen body of
        SameLenCons _ _ tailUsage ->
            typedLetSpineNotUnused (Succ x) spine body (spineUnscaledUsage x p tailUsage (typedUsageLen rhs) zero)
typedLetSpineNotUnused x (LetSpineRhs spine _) (TUOLet (Is p) _ rhs body _ _) zero =
    case typedUsageLen body of
        SameLenCons _ _ tailUsage ->
            typedLetSpineNotUnused x spine rhs (spineScaledRightUsage x p tailUsage rhs zero)

-- | Runtime body evidence keeps usage rows aligned with the lexical scope.
needBodyUseLen :: NeedBodyUse sig g e a d -> SameLen g d
needBodyUseLen (NeedBodyLive u) = typedUsageLen u
needBodyUseLen (NeedBodySpent (SpentOneBody _ _ body)) = case needBodyUseLen body of SameLenCons _ _ l -> l
needBodyUseLen (NeedBodyLet (Is p) _ rhs body _ _) =
    case needBodyUseLen body of SameLenCons _ _ l -> addCtxLen l (scaleCtxLen p (typedUsageLen rhs))

-- | Every row in mixed live and spent usage is bot-free.
needBodyUseBF :: NeedBodyUse sig g e a d -> BotFreeCtx d
needBodyUseBF (NeedBodyLive u) = typedUsageBF u
needBodyUseBF (NeedBodySpent (SpentOneBody _ _ body)) = case needBodyUseBF body of BFCCons _ _ bf -> bf
needBodyUseBF (NeedBodyLet (Is p) _ rhs body _ _) =
    case (needBodyUseLen body, needBodyUseBF body) of
        (SameLenCons _ _ lenB, BFCCons _ _ bfB) ->
            addCtxBF
                (sameLenTrans (sameLenSym lenB) (scaleCtxLen p (typedUsageLen rhs)))
                bfB
                (scaleCtxBF p (typedUsageBF rhs))

-- | The same restriction applies to nested runtime usage with live or spent lets.
needBodySpineNotUnused ::
    foreach (x :: Nat) ->
    LetBodySpine x e q ->
    NeedBodyUse sig g e a d ->
    usageAt x d :~: UZero ->
    Void
needBodySpineNotUnused x spine (NeedBodyLive u) zero = typedLetSpineNotUnused x spine u zero
needBodySpineNotUnused x (LetSpineLet spine) (NeedBodySpent (SpentOneBody _ _ u)) zero =
    needBodySpineNotUnused (Succ x) spine u zero
needBodySpineNotUnused x (LetSpineLet spine) (NeedBodyLet (Is p) _ rhs body _ _) zero =
    case needBodyUseLen body of
        SameLenCons _ _ tailUsage ->
            needBodySpineNotUnused (Succ x) spine body (spineUnscaledUsage x p tailUsage (typedUsageLen rhs) zero)
needBodySpineNotUnused _ (LetSpineRhs _ bodySpine) (NeedBodySpent (SpentOneBody _ _ u)) _ =
    -- The spent RHS has no charge. The body must demand its zero slot.
    needBodySpineNotUnused Zero bodySpine u Refl
needBodySpineNotUnused x (LetSpineRhs spine _) (NeedBodyLet (Is p) _ rhs body _ _) zero =
    case needBodyUseLen body of
        SameLenCons _ _ tailUsage ->
            typedLetSpineNotUnused x spine rhs (spineScaledRightUsage x p tailUsage rhs zero)

{- | The body of a spent One cell cannot demand it again through this ready
spine, even after beta allocates an inner let. A demanded RHS in this
witness needs a live cell. Other erased contexts need their own typed witness.
-}
spentOneBodyNotDemanded ::
    LetBodySpine Zero body q ->
    NeedCtxReady q ->
    SpentOneBody sig g dom rhs body a d ->
    Void
spentOneBodyNotDemanded spine _ (SpentOneBody _ _ u) = needBodySpineNotUnused Zero spine u Refl

-- | A step under a let body can preserve a mixture of live and spent cells.
type NeedBodyStep :: Sig -> List Entry -> Expr -> Expr -> Ty -> UsageCtx -> Type
data NeedBodyStep sig g e e' a bound where
    NeedBodyStep ::
        HasType sig g e' a ->
        NeedBodyUse sig g e' a d ->
        SubCtx d bound ->
        NeedStep (eraseTerm e) (eraseTerm e') ->
        NeedBodyStep sig g e e' a bound

{- | Lift a typed body step under a live let. Its original typing and usage
premises supply an unchanged RHS and a bound for the head of the old body
budget. The target body must satisfy the let's index constraint.
-}
preserveNeedLetBody ::
    forall sig g mp dom rhs body body' r u db dr.
    foreach (pm :: Mult) ->
    HasKind sig g mp (KTy TMultiplicity) ->
    HasKind sig g dom KType ->
    HasType sig g rhs dom ->
    FreshTy Zero r ->
    MultOfTy (lenCtx g) mp pm ->
    TypedUsageOk sig g rhs dom dr ->
    SubUsage u (UMult pm) ->
    LetIndexOk mp body' ->
    NeedBodyStep sig (ETerm dom : g) body body' r (u : db) ->
    NeedBodyStep sig g (ELet mp dom rhs body) (ELet mp dom rhs body') (lowerTy r) (addCtx db (scaleCtx pm dr))
preserveNeedLetBody
    pm
    kmp
    kdom
    typedRhs
    fresh
    grade
    rhsUse
    oldBound
    index
    (NeedBodyStep typedBody bodyUse (SCCons _ old headBound tailBound) step) =
        case sameLenR (typedUsageLen rhsUse) of
            Is dr ->
                NeedBodyStep
                    (TyLet kmp kdom typedRhs typedBody fresh index)
                    (NeedBodyLet (Is pm) grade rhsUse bodyUse (subUsageTrans old headBound oldBound) (letIndexToTermVarOk grade index))
                    (subCtxAdd tailBound (subCtxRefl (scaleCtx pm dr)))
                    (NLetBody step)

{- | Lift a checked body step under a spent One cell. Its saved RHS
stays uncharged. A bot-free use bounded by zero must itself be zero.
-}
preserveNeedSpentLetBody ::
    HasKind sig g dom KType ->
    HasType sig g rhs dom ->
    RValue (eraseTerm rhs) ->
    FreshTy Zero r ->
    LetIndexOk TMultOne body' ->
    NeedBodyStep sig (ETerm dom : g) body body' r (UZero : db) ->
    NeedBodyStep sig g (ELet TMultOne dom rhs body) (ELet TMultOne dom rhs body') (lowerTy r) db
preserveNeedSpentLetBody kdom typedRhs value fresh index (NeedBodyStep typedBody bodyUse (SCCons _ _ bound tailBound) step) =
    case bound of
        SUZero ->
            let target = TyLet KMultOne kdom typedRhs typedBody fresh index
             in NeedBodyStep target (NeedBodySpent (SpentOneBody value target bodyUse)) tailBound (NLetBody step)
        SUBot -> case needBodyUseBF bodyUse of
            BFCCons _ impossible _ -> case impossible of {}

{- | Open a checked let, run a child step at its actual body type and usage,
and rebuild the original live or spent frame around that step.
-}
stepNeedLetBody ::
    forall sig mp rhs body' a d.
    foreach (g :: List Entry) (dom :: Ty) (body :: Expr) ->
    HasType sig g (ELet mp dom rhs body) a ->
    NeedBodyUse sig g (ELet mp dom rhs body) a d ->
    LetIndexOk mp body' ->
    (forall r db. HasType sig (ETerm dom : g) body r -> NeedBodyUse sig (ETerm dom : g) body r db -> Maybe (NeedBodyStep sig (ETerm dom : g) body body' r db)) ->
    Maybe (NeedBodyStep sig g (ELet mp dom rhs body) (ELet mp dom rhs body') a d)
stepNeedLetBody g dom body (TyLet kmp kdom typedRhs typedBody fresh _) used index child = case used of
    NeedBodyLive (TUOLet (Is p) grade rhsUse bodyUse bound _) ->
        case matchNeedBodyType (ETerm dom : g) body (NeedBodyLive bodyUse) typedBody of
            Just Refl -> case child typedBody (NeedBodyLive bodyUse) of
                Just step -> Just (preserveNeedLetBody p kmp kdom typedRhs fresh grade rhsUse bound index step)
                Nothing -> Nothing
            Nothing -> Nothing
    NeedBodyLet (Is p) grade rhsUse bodyUse bound _ ->
        case matchNeedBodyType (ETerm dom : g) body bodyUse typedBody of
            Just Refl -> case child typedBody bodyUse of
                Just step -> Just (preserveNeedLetBody p kmp kdom typedRhs fresh grade rhsUse bound index step)
                Nothing -> Nothing
            Nothing -> Nothing
    NeedBodySpent (SpentOneBody value _ bodyUse) ->
        case matchNeedBodyType (ETerm dom : g) body bodyUse typedBody of
            Just Refl -> case child typedBody bodyUse of
                Just step -> Just (preserveNeedSpentLetBody kdom typedRhs value fresh index step)
                Nothing -> Nothing
            Nothing -> Nothing

-- | Allocate an ordinary beta argument from the current typed body state.
stepNeedBeta ::
    HasType sig g (EApp (ELam mode mp dom b) arg) a ->
    NeedBodyUse sig g (EApp (ELam mode mp dom b) arg) a d ->
    LetIndexOk mp b ->
    NeedBodyStep sig g (EApp (ELam mode mp dom b) arg) (ELet mp dom arg b) a d
stepNeedBeta typing (NeedBodyLive used) index = case preserveNeedBeta typing used index of
    (typing', usage', edge) -> case sameLenR (typedUsageLen usage') of
        Is usage -> NeedBodyStep typing' (NeedBodyLive usage') (subCtxRefl usage) edge

-- | Dereference a live let with literal One or Many grade.
stepNeedDeref ::
    forall a d mp.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (value :: Expr) (body :: Expr) (q :: NeedCtx) ->
    NeedAppSpine body q ->
    NeedCtxReady q ->
    RValue (eraseTerm value) ->
    HasType sig g (ELet mp dom value body) a ->
    NeedBodyUse sig g (ELet mp dom value body) a d ->
    Maybe (NeedBodyStep sig g (ELet mp dom value body) (ELet mp dom value (replaceNeedHead body (shiftE Zero value))) a d)
stepNeedDeref sig g dom value body q spine ready evaluated typing (NeedBodyLive (TUOLet _ MOOne valueUse bodyUse _ _)) =
    case (checkLambdaUsage True valueUse, checkLambdaUsage True bodyUse, typedUsageLen bodyUse, scaleOneBudget (typedUsageLen valueUse)) of
        (Just ordinaryValue, Just ordinaryBody, SameLenCons _ (UMult MOne) _, Refl) ->
            case preserveNeedSpineDeref sig g dom value body q spine ready typing ordinaryValue ordinaryBody evaluated of
                (original, SpentOneLet saved target used, edge) ->
                    case sameLenR (typedUsageLen original) of
                        Is usage ->
                            Just
                                ( NeedBodyStep
                                    target
                                    (NeedBodySpent (SpentOneBody saved target (NeedBodyLive (lambdaTypedUsage (ETerm dom : g) (replaceNeedHead body (shiftE Zero value)) used))))
                                    (subCtxRefl usage)
                                    edge
                                )
        _ -> Nothing
stepNeedDeref sig g dom value body q spine ready evaluated typing (NeedBodyLive (TUOLet _ MOMany valueUse bodyUse _ _)) =
    case (checkLambdaUsage True valueUse, checkLambdaUsage True bodyUse) of
        (Just ordinaryValue, Just ordinaryBody) ->
            case preserveManyNeedSpineDeref sig g dom value body q spine ready typing ordinaryValue ordinaryBody evaluated of
                (_, (target, used, bound), edge) -> Just (NeedBodyStep target (NeedBodyLive used) bound edge)
        _ -> Nothing
stepNeedDeref _ _ _ _ _ _ _ _ _ _ _ = Nothing

{- | Force the actual RHS of a live let at a ready ordinary demand spine.
The supplied RHS step checks its target against the budget of the existing
RHS usage derivation. The body and its demand remain unchanged.
-}
preserveNeedSpineForce ::
    forall a delta.
    foreach (sig :: Sig) (g :: List Entry) (mp :: Ty) (dom :: Ty) (rhs :: Expr) (rhs' :: Expr) (body :: Expr) (q :: NeedCtx) ->
    NeedAppSpine body q ->
    NeedCtxReady q ->
    HasType sig g (ELet mp dom rhs body) a ->
    TypedUsageOk sig g (ELet mp dom rhs body) a delta ->
    (forall d. TypedUsageOk sig g rhs dom d -> LiveNeedStep sig g rhs rhs' dom d) ->
    LiveNeedStep sig g (ELet mp dom rhs body) (ELet mp dom rhs' body) a delta
preserveNeedSpineForce
    _
    _
    _
    _
    _
    _
    body
    q
    spine
    ready
    (TyLet kmp kdom _ typedBody fresh index)
    (TUOLet (Is p) grade rhsUse bodyUse binderUse checkedIndex)
    rhsStep =
        case (needSpineErases body (EVar Zero) spine, typedUsageLen bodyUse, rhsStep rhsUse) of
            ((Refl, Refl, _), SameLenCons _ _ lenB, LiveNeedStep targetTyping targetUse sub step) ->
                case sameLenR lenB of
                    Is db ->
                        LiveNeedStep
                            (TyLet kmp kdom targetTyping typedBody fresh index)
                            (TUOLet (Is p) grade targetUse bodyUse binderUse checkedIndex)
                            (subCtxAdd (subCtxRefl db) (subCtxScaleBF p p (typedUsageBF targetUse) SMRefl sub))
                            (NForce (Is q) ready step)

{- Note [Grades of floated lets]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The floated binder uses the product of the original grades. MultOfTy
represents a multiplication node with MMul. Simplify a literal One or
Many before building the product witness, as mMul does. Both right
literal tests come first so the two literal-inner entry points keep
their result types when the outer grade is abstract.

Inserting a binder at zero shifts each free grade variable and increases
the context length by one. Its level and the usage budget stay fixed.
The old inner index proof supplies freshness for the floated body. A
syntactically Many result uses LetIndexMany.
-}

-- | Compute the syntax that corresponds to the ordered usage product.
floatedLetGrade :: Ty -> Ty -> Ty
floatedLetGrade p TMultOne = p
floatedLetGrade _ TMultMany = TMultMany
floatedLetGrade TMultOne q = q
floatedLetGrade TMultMany _ = TMultMany
floatedLetGrade p q = TMultMul p q

-- | Weaken a grade past a fresh entry at zero and preserve every level.
weakenGrade :: MultOfTy n mp p -> MultOfTy (Succ n) (shiftTy Zero mp) p
weakenGrade MOOne = MOOne
weakenGrade MOMany = MOMany
weakenGrade MOVar = MOVar
weakenGrade (MOMul p q) = MOMul (weakenGrade p) (weakenGrade q)

-- | Derive the kinding and reflection witnesses for the simplified product.
liftLetProduct ::
    HasKind sig g mp (KTy TMultiplicity) ->
    HasKind sig g mq (KTy TMultiplicity) ->
    MultOfTy (lenCtx g) mp p ->
    MultOfTy (lenCtx g) mq q ->
    Tuple3
        (HasKind sig g (floatedLetGrade mp mq) (KTy TMultiplicity))
        (MultOfTy (lenCtx g) (floatedLetGrade mp mq) (mMul p q))
        (uScale p (UMult q) :~: UMult (mMul p q))
liftLetProduct _ _ MOOne MOOne = (KMultOne, MOOne, Refl)
liftLetProduct _ _ MOOne MOMany = (KMultMany, MOMany, Refl)
liftLetProduct _ kq MOOne q@MOVar = (kq, q, Refl)
liftLetProduct _ kq MOOne q@MOMul{} = (kq, q, Refl)
liftLetProduct _ _ MOMany MOOne = (KMultMany, MOMany, Refl)
liftLetProduct _ _ MOMany MOMany = (KMultMany, MOMany, Refl)
liftLetProduct _ _ MOMany MOVar = (KMultMany, MOMany, Refl)
liftLetProduct _ _ MOMany MOMul{} = (KMultMany, MOMany, Refl)
liftLetProduct kp _ p@MOVar MOOne = (kp, p, Refl)
liftLetProduct _ _ MOVar MOMany = (KMultMany, MOMany, Refl)
liftLetProduct kp kq p@MOVar q@MOVar = (KMultMul kp kq, MOMul p q, Refl)
liftLetProduct kp kq p@MOVar q@MOMul{} = (KMultMul kp kq, MOMul p q, Refl)
liftLetProduct kp _ p@MOMul{} MOOne = (kp, p, Refl)
liftLetProduct _ _ MOMul{} MOMany = (KMultMany, MOMany, Refl)
liftLetProduct kp kq p@MOMul{} q@MOVar = (KMultMul kp kq, MOMul p q, Refl)
liftLetProduct kp kq p@MOMul{} q@MOMul{} = (KMultMul kp kq, MOMul p q, Refl)

-- | Transport the inner index witness to the floated binder.
liftLetIndex ::
    forall mq rhs n m.
    foreach (mp :: Ty) (dom :: Ty) (body :: Expr) ->
    LetIndexOk mq rhs ->
    MultOfTy n (floatedLetGrade mp mq) m ->
    LetIndexOk (floatedLetGrade mp mq) (ELet (shiftTy Zero mp) (shiftTy Zero dom) rhs (shiftE (Succ Zero) body))
liftLetIndex _ _ _ LetIndexMany _ = LetIndexMany
liftLetIndex _ _ _ _ MOMany = LetIndexMany
liftLetIndex mp dom body (LetIndexFresh rhsIndex) _ =
    LetIndexFresh
        (TULet (freshShiftedTy Zero mp) (freshShiftedTy Zero dom) rhsIndex (freshToTypeUnusedE (freshShiftedE (Succ Zero) body)))

-- | Establish the new grades and the index premise at the floated binder.
liftLetGrades ::
    forall sig g mq p q rhs.
    foreach (mp :: Ty) (dom :: Ty) (body :: Expr) ->
    HasKind sig g mp (KTy TMultiplicity) ->
    HasKind sig g mq (KTy TMultiplicity) ->
    MultOfTy (lenCtx g) mp p ->
    MultOfTy (lenCtx g) mq q ->
    LetIndexOk mq rhs ->
    Tuple5
        (HasKind sig g (floatedLetGrade mp mq) (KTy TMultiplicity))
        (MultOfTy (lenCtx g) (floatedLetGrade mp mq) (mMul p q))
        (MultOfTy (Succ (lenCtx g)) (shiftTy Zero mp) p)
        (LetIndexOk (floatedLetGrade mp mq) (ELet (shiftTy Zero mp) (shiftTy Zero dom) rhs (shiftE (Succ Zero) body)))
        (uScale p (UMult q) :~: UMult (mMul p q))
liftLetGrades mp dom body kmp kmq p q index =
    case liftLetProduct kmp kmq p q of
        (kind, grade, productUsage) ->
            (kind, grade, weakenGrade p, liftLetIndex mp dom body index grade, productUsage)

-- | Moving the inner RHS redistributes its original scaled charge.
liftLetBudget ::
    foreach (p :: Mult) (q :: Mult) ->
    SameLen g db ->
    SameLen g dv ->
    SameLen g dx ->
    BotFreeCtx dv ->
    BotFreeCtx dx ->
    SubCtx
        (addCtx (addCtx db (scaleCtx p dv)) (scaleCtx (mMul p q) dx))
        (addCtx db (scaleCtx p (addCtx dv (scaleCtx q dx))))
liftLetBudget p q lenB lenV lenX bfV bfX =
    case (sameLenR lenB, sameLenR lenV) of
        (Is db, Is dv) ->
            let scaledV = scaleCtxLen p lenV
                scaledX = scaleCtxLen (mMul p q) lenX
                dist = subCtxScaleAddDistRev p (sameLenTrans (sameLenSym lenV) (scaleCtxLen q lenX)) bfV (scaleCtxBF q bfX)
             in case addCtxAssoc (sameLenTrans (sameLenSym lenB) scaledV) (sameLenTrans (sameLenSym scaledV) scaledX) of
                    Refl ->
                        subCtxAdd
                            (subCtxRefl db)
                            (subCtxTrans (subCtxAdd (subCtxRefl (scaleCtx p dv)) (subCtxScaleUMulAssocBF p q bfX)) dist)

-- | Float an inner One let. Its binder inherits the outer grade.
preserveNeedLiftInnerOne ::
    forall a delta.
    foreach (sig :: Sig) (g :: List Entry) (mp :: Ty) (dom :: Ty) (argTy :: Ty) (arg :: Expr) (value :: Expr) (body :: Expr) ->
    HasType sig g (ELet mp dom (ELet TMultOne argTy arg value) body) a ->
    TypedUsageOk sig g (ELet mp dom (ELet TMultOne argTy arg value) body) a delta ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (ELet mp dom (ELet TMultOne argTy arg value) body)
            (ELet mp argTy arg (ELet (shiftTy Zero mp) (shiftTy Zero dom) value (shiftE (Succ Zero) body)))
            a
            delta
        )
preserveNeedLiftInnerOne sig g mp dom argTy arg value body =
    preserveNeedLift sig g mp TMultOne dom argTy arg value body

-- | Float an inner Many let. Its binder stays Many.
preserveNeedLiftInnerMany ::
    forall a delta.
    foreach (sig :: Sig) (g :: List Entry) (mp :: Ty) (dom :: Ty) (argTy :: Ty) (arg :: Expr) (value :: Expr) (body :: Expr) ->
    HasType sig g (ELet mp dom (ELet TMultMany argTy arg value) body) a ->
    TypedUsageOk sig g (ELet mp dom (ELet TMultMany argTy arg value) body) a delta ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (ELet mp dom (ELet TMultMany argTy arg value) body)
            (ELet TMultMany argTy arg (ELet (shiftTy Zero mp) (shiftTy Zero dom) value (shiftE (Succ Zero) body)))
            a
            delta
        )
preserveNeedLiftInnerMany sig g mp dom argTy arg value body =
    preserveNeedLift sig g mp TMultMany dom argTy arg value body

{- | Float a live nested let with reflected grades and ordinary usage for
both bodies. Weakening inserts a zero usage at depth one.
-}
preserveNeedLift ::
    forall a delta.
    foreach (sig :: Sig) (g :: List Entry) (mp :: Ty) (mq :: Ty) (dom :: Ty) (argTy :: Ty) (arg :: Expr) (value :: Expr) (body :: Expr) ->
    HasType sig g (ELet mp dom (ELet mq argTy arg value) body) a ->
    TypedUsageOk sig g (ELet mp dom (ELet mq argTy arg value) body) a delta ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (ELet mp dom (ELet mq argTy arg value) body)
            (ELet (floatedLetGrade mp mq) argTy arg (ELet (shiftTy Zero mp) (shiftTy Zero dom) value (shiftE (Succ Zero) body)))
            a
            delta
        )
preserveNeedLift
    sig
    g
    mp
    _
    dom
    argTy
    _
    value
    body
    (TyLet kmp kdom (TyLet kmq karg typedArg typedValue innerFresh innerIndex) typedBody outerFresh outerIndex)
    (TUOLet (Is p) grade (TUOLet (Is q) innerGrade argUse valueUse innerBound _) bodyUse outerBound _) =
        case (liftLetGrades @sig @g mp dom body kmp kmq grade innerGrade innerIndex, checkLambdaUsage True bodyUse, checkLambdaUsage True valueUse) of
            ((floatedKind, floatedGrade, shiftedGrade, floatedIndex, productGrade), Just ordinaryBody, Just ordinaryValue) ->
                case (typeOfD sig (ETerm argTy : g) value typedValue, typeOfD sig (ETerm dom : g) body typedBody) of
                    (Is innerType, Is resultType) ->
                        case ( lambdaTypeMatches (ETerm dom : g) body ordinaryBody typedBody
                             , lambdaTypeMatches (ETerm argTy : g) value ordinaryValue typedValue
                             , lowerFresh innerType innerFresh
                             , shiftTyLower Zero resultType
                             , substShiftTy Zero (coerRepl (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (lowerTy resultType)
                             , eraseShift (Succ Zero) body
                             , productGrade
                             ) of
                            (Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                                let shifted = tyWk @(ETerm argTy) sig (Succ Zero) (ETerm dom : g) body (InsS InsZ) typedBody
                                    shiftedUse = weakenLambda (Succ Zero) (ETerm dom : g) (ETerm (shiftTy Zero dom) : ETerm argTy : g) body (InsS InsZ) ordinaryBody
                                    shiftedIndex = letIndexShift Zero mp body outerIndex
                                 in case (typedUsageLen bodyUse, typedUsageLen valueUse, typedUsageBF valueUse) of
                                        (SameLenCons _ _ lenB, SameLenCons _ headV lenV, BFCCons _ bfHead bfV) ->
                                            case uAddZeroL (uScale p headV) of
                                                Refl ->
                                                    Just
                                                        ( LiveNeedStep
                                                            ( TyLet
                                                                floatedKind
                                                                karg
                                                                typedArg
                                                                ( TyLet
                                                                    (kindWk @(ETerm argTy) sig Zero g mp InsZ kmp)
                                                                    (kindWk @(ETerm argTy) sig Zero g dom InsZ kdom)
                                                                    typedValue
                                                                    shifted
                                                                    (freshShiftTy (Succ Zero) outerFresh)
                                                                    shiftedIndex
                                                                )
                                                                (freshShiftedTy Zero (lowerTy resultType))
                                                                floatedIndex
                                                            )
                                                            ( TUOLet
                                                                (Is (mMul p q))
                                                                floatedGrade
                                                                argUse
                                                                (TUOLet (Is p) shiftedGrade valueUse (lambdaTypedUsage (ETerm (shiftTy Zero dom) : ETerm argTy : g) (shiftE (Succ Zero) body) shiftedUse) outerBound (letIndexToTermVarOk shiftedGrade shiftedIndex))
                                                                (subUsageScaleBF p p headV (UMult q) bfHead SMRefl innerBound)
                                                                (letIndexToTermVarOk floatedGrade floatedIndex)
                                                            )
                                                            (liftLetBudget p q lenB lenV (typedUsageLen argUse) bfV (typedUsageBF argUse))
                                                            NLiftLet
                                                        )
            _ -> Nothing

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

-- | Move the RHS charge from the copied function to the end of the spine budget.
moveSpineCharge ::
    SameLen f d ->
    SameLen d a ->
    addCtx (addCtx f d) a :~: addCtx (addCtx f a) d
moveSpineCharge fd da = case addCtxAssoc fd da of
    Refl -> case addCtxAssoc (sameLenTrans fd da) (sameLenSym da) of
        Refl -> case addCtxComm da of Refl -> Refl

-- | Replacing a demanded head removes one binder use and charges its value once.
type SpineReplacement :: Sig -> List Entry -> Expr -> Ty -> Usage -> UsageCtx -> Type
data SpineReplacement sig g body r old d where
    SpineReplacement ::
        foreach (new :: Usage) ->
        HasType sig g body r ->
        LambdaUsage True g body r (new : d) ->
        old :~: uAdd (UMult MOne) new ->
        SpineReplacement sig g body r old d

-- | Rebuild the application without changing any operand or its usage.
replaceTypedSpineHead ::
    forall r u db dv q.
    foreach (sig :: Sig) (g :: List Entry) (arrow :: Ty) (body :: Expr) (value :: Expr) ->
    NeedAppSpine body q ->
    HasType sig (ETerm arrow : g) body r ->
    LambdaUsage True (ETerm arrow : g) body r (u : db) ->
    HasType sig (ETerm arrow : g) value (shiftTy Zero arrow) ->
    LambdaUsage True (ETerm arrow : g) value (shiftTy Zero arrow) (UZero : dv) ->
    SameLen g dv ->
    SpineReplacement sig (ETerm arrow : g) (replaceNeedHead body value) r u (addCtx db dv)
replaceTypedSpineHead _ _ _ (EVar Zero) _ NeedSpineHole _ (LUVar EHere) valueType valueUses lenV =
    case addCtxZeroL lenV of Refl -> SpineReplacement UZero valueType valueUses Refl
replaceTypedSpineHead sig g arrow (EApp f operand) value (NeedSpineApp inner) (TyApp typedF typedA) (LUApp p grade usesF usesA) valueType valueUses lenV =
    case lambdaTypeMatches (ETerm arrow : g) f usesF typedF of
        Refl ->
            let usedF = lambdaTypedUsage (ETerm arrow : g) f usesF
                usedA = lambdaTypedUsage (ETerm arrow : g) operand usesA
             in case (typedUsageLen usedF, typedUsageLen usedA) of
                    (SameLenCons _ _ lenF, SameLenCons _ headA lenA) ->
                        case replaceTypedSpineHead sig g arrow f value inner typedF usesF valueType valueUses lenV of
                            SpineReplacement new newType newUses Refl ->
                                case (uAddAssoc (UMult MOne) new (uScale p headA), moveSpineCharge (sameLenTrans (sameLenSym lenF) lenV) (sameLenTrans (sameLenSym lenV) (scaleCtxLen p lenA))) of
                                    (Refl, Refl) -> SpineReplacement (uAdd new (uScale p headA)) (TyApp newType typedA) (LUApp p grade newUses usesA) Refl
replaceTypedSpineHead _ g arrow (EApp f _) _ (NeedSpineApp _) (TyAppR typedF _) (LUApp _ _ usesF _) _ _ _ =
    case lambdaTypeMatches (ETerm arrow : g) f usesF typedF of {}

-- | An index-fresh spine stays index-fresh after copying a shifted value.
replaceSpineHeadIndex ::
    foreach (body :: Expr) (value :: Expr) ->
    NeedAppSpine body q ->
    TypeUnusedE Zero body ->
    TypeUnusedE Zero value ->
    TypeUnusedE Zero (replaceNeedHead body value)
replaceSpineHeadIndex (EVar Zero) _ NeedSpineHole _ valueIndex = valueIndex
replaceSpineHeadIndex (EApp f _) value (NeedSpineApp inner) (TUApp indexF indexA) valueIndex =
    TUApp (replaceSpineHeadIndex f value inner indexF valueIndex) indexA

-- | The One budget leaves zero after paying for the replaced occurrence.
oneSpineLeavesZero :: BotFree u -> UMult MOne :~: uAdd (UMult MOne) u -> u :~: UZero
oneSpineLeavesZero BFZero _ = Refl
oneSpineLeavesZero (BFMult _) same = case same of {}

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
                        case replaceTypedSpineHead sig g arrow body (shiftE Zero value) spine typedBody bodyUses typedCopy usedCopy lenV of
                            SpineReplacement _ typedBody' usesBody' binderUse ->
                                case typedUsageBF (lambdaTypedUsage (ETerm arrow : g) (replaceNeedHead body (shiftE Zero value)) usesBody') of
                                    BFCCons _ remaining _ -> case oneSpineLeavesZero remaining binderUse of
                                        Refl ->
                                            let live = TUOLet (Is MOne) MOOne usedValue (lambdaTypedUsage (ETerm arrow : g) body bodyUses) (SUMult SMRefl) (letIndexToTermVarOk MOOne sourceIndex)
                                                bodyIndex' = replaceSpineHeadIndex body (shiftE Zero value) spine bodyIndex copyIndex
                                                target = TyLet kmp kdom typedValue typedBody' fresh (LetIndexFresh bodyIndex')
                                             in (live, SpentOneLet evaluated target usesBody', NDeref (Is q) evaluated ready)

-- | The extra copy fits under the Many charge already allotted to the value.
manySpineBudget ::
    SameLen g db ->
    SameLen g dv ->
    SubCtx (addCtx (addCtx db dv) (scaleCtx MMany dv)) (addCtx db (scaleCtx MMany dv))
manySpineBudget lenB lenV =
    case (sameLenR lenB, sameLenR lenV) of
        (Is db, Is dv) ->
            let bv = sameLenTrans (sameLenSym lenB) lenV
                vs = sameLenTrans (sameLenSym lenV) (scaleCtxLen MMany lenV)
             in case moveSpineCharge bv vs of
                    Refl -> case addCtxAssoc (sameLenTrans bv vs) (sameLenSym vs) of
                        Refl -> subCtxAdd (subCtxRefl db) (subCtxAddManyAbsorb MMany dv SMRefl)

{- | Copy the evaluated head of a Many let. Keep the let live and bound the
target's free usage by the source budget.
-}
preserveManyNeedSpineDeref ::
    forall a r u dv db.
    foreach (sig :: Sig) (g :: List Entry) (arrow :: Ty) (value :: Expr) (body :: Expr) (q :: NeedCtx) ->
    NeedAppSpine body q ->
    NeedCtxReady q ->
    HasType sig g (ELet TMultMany arrow value body) a ->
    LambdaUsage True g value arrow dv ->
    LambdaUsage True (ETerm arrow : g) body r (u : db) ->
    RValue (eraseTerm value) ->
    Tuple3
        (TypedUsageOk sig g (ELet TMultMany arrow value body) a (addCtx db (scaleCtx MMany dv)))
        ( Tuple3
            (HasType sig g (ELet TMultMany arrow value (replaceNeedHead body (shiftE Zero value))) a)
            (TypedUsageOk sig g (ELet TMultMany arrow value (replaceNeedHead body (shiftE Zero value))) a (addCtx (addCtx db dv) (scaleCtx MMany dv)))
            (SubCtx (addCtx (addCtx db dv) (scaleCtx MMany dv)) (addCtx db (scaleCtx MMany dv)))
        )
        (NeedStep (eraseTerm (ELet TMultMany arrow value body)) (eraseTerm (ELet TMultMany arrow value (replaceNeedHead body (shiftE Zero value)))))
preserveManyNeedSpineDeref sig g arrow value body q spine ready (TyLet KMultMany kdom typedValue typedBody fresh sourceIndex) valueUses bodyUses evaluated =
    case lambdaTypeMatches (ETerm arrow : g) body bodyUses typedBody of
        Refl ->
            let usedValue :: TypedUsageOk sig g value arrow dv
                usedValue = lambdaTypedUsage g value valueUses
                lenV = typedUsageLen usedValue
                usedBody :: TypedUsageOk sig (ETerm arrow : g) body r (u : db)
                usedBody = lambdaTypedUsage (ETerm arrow : g) body bodyUses
                typedCopy :: HasType sig (ETerm arrow : g) (shiftE Zero value) (shiftTy Zero arrow)
                typedCopy = tyWk sig Zero g value InsZ typedValue
                usedCopy = weakenLambda Zero g (ETerm arrow : g) value InsZ valueUses
             in case (typedUsageLen usedBody, needSpineErases body (shiftE Zero value) spine, eraseShift Zero value) of
                    (SameLenCons _ old lenB, (Refl, Refl, Refl), Refl) ->
                        case replaceTypedSpineHead sig g arrow body (shiftE Zero value) spine typedBody bodyUses typedCopy usedCopy lenV of
                            SpineReplacement new typedBody' usesBody' _ ->
                                ( TUOLet (Is MMany) MOMany usedValue usedBody (subUsageMany old) (letIndexToTermVarOk MOMany sourceIndex)
                                ,
                                    ( TyLet KMultMany kdom typedValue typedBody' fresh LetIndexMany
                                    , TUOLet (Is MMany) MOMany usedValue (lambdaTypedUsage (ETerm arrow : g) (replaceNeedHead body (shiftE Zero value)) usesBody') (subUsageMany new) (letIndexToTermVarOk MOMany LetIndexMany)
                                    , manySpineBudget lenB lenV
                                    )
                                , NDeref (Is q) evaluated ready
                                )

-- | At a ready application spine the zero-use spent binder cannot be demanded.
spentOneLetNotSpineDemanded ::
    foreach (g :: List Entry) (arrow :: Ty) (body :: Expr) ->
    NeedAppSpine source q ->
    NeedCtxReady q ->
    SpentOneLet sig g arrow value body a delta ->
    eraseTerm body :~: fillNeedCtx q (RVar (ctxDepth q)) ->
    Void
spentOneLetNotSpineDemanded g arrow body spine _ (SpentOneLet _ _ used) same =
    case needSpineDepth spine of Refl -> needSpineUsesHead g arrow body spine used same Refl
