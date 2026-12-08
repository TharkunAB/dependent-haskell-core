{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Reflection infrastructure for linear single-pass flat DAG LF reflection
into Dependent Core ("DHCore.Dep.Typing").

Provides:

  * Parallel closing substitution ('substListObj', 'substListFam') with
    'substListFamNil' and 'substFamAppend', allowing every 'LFPi' domain in
    'coreSig' to reduce definitionally via 'Refl' without shift lemmas.
  * Arity-grouped 'ReflectedVal' (10 outer constructors 'RVPi', 'RV0'..'RV9'),
    'ReflectedTape' storing each node's reflected Core value/derivation ONCE
    (linear single-pass sharing), and 'CheckCursor' / 'stepCursor' /
    'finishCursor'.
  * Typed non-CPS 'pop*' extractors for all 28 syntax sorts, 19 Core judgments,
    and 60 relational meta-operations, plus 'lookupCoreSig' decomposing
    @sigObjDecls (coreSig sig)@ into syntax, meta, judgment, or declaration
    axiom rules.
-}
module DHCore.Dep.Hilbert.LFReflectBase (
    lookupLFEnv (..),
    lookupLFEnvCons (..),
    substListVar (..),
    substListVarSucc (..),
    substListObj (..),
    substListFam (..),
    ClosedObj (..),
    AllClosed (..),
    FOObj (..),
    FOFam (..),
    liftObjFO,
    liftFamFO,
    shiftClosedObj,
    substListFamNil,
    substFamAppend,
    RVSort (..),
    RVApp1 (..),
    RVApp2 (..),
    RVApp3 (..),
    RVApp4 (..),
    RVApp5 (..),
    RVApp6 (..),
    RVApp8 (..),
    RVApp9 (..),
    ReflectedVal (..),
    ReflectedTape (..),
    reflectedTapeAcyclic,
    FoundReflected (..),
    lookupReflectedTape,
    ReflectedEntryRes (..),
    CheckCursor (..),
    NonPiFam (..),
    StepCursorRes (..),
    stepCursor,
    finishCursor,
    PopPremRes (..),
    FoundCoreRule (..),
    coreSig,
    lookupCoreSig,
    addBasePlus,
    PopNatRes (..),
    popNat,
    PopMayNatRes (..),
    popMayNat,
    PopBoolRes (..),
    popBool,
    PopMatchFlagRes (..),
    popMatchFlag,
    PopRetVisRes (..),
    popRetVis,
    PopSlotTagRes (..),
    popSlotTag,
    PopSlotTagsRes (..),
    popSlotTags,
    PopKindRes (..),
    popKind,
    PopKindsRes (..),
    popKinds,
    PopTyRes (..),
    popTy,
    PopTysRes (..),
    popTys,
    PopCoRes (..),
    popCo,
    PopCosRes (..),
    popCos,
    PopRCoRes (..),
    popRCo,
    PopRArgRes (..),
    popRArg,
    PopRArgsRes (..),
    popRArgs,
    PopExprRes (..),
    popExpr,
    PopExprsRes (..),
    popExprs,
    PopReplRes (..),
    popRepl,
    PopArgRes (..),
    popArg,
    PopArgsRes (..),
    popArgs,
    PopEntryRes (..),
    popEntry,
    PopCtxRes (..),
    popCtx,
    PopSlotRes (..),
    popSlot,
    PopSlotsRes (..),
    popSlots,
    PopConRes (..),
    popCon,
    PopConsRes (..),
    popCons,
    PopDeclRes (..),
    popDecl,
    popHasType,
    popHasKind,
    popCoHas,
    popRCoHas,
    popWfKind,
    popLookupEntry,
    popSigLookup,
    popLookupCon,
    popLookupTy,
    popTypeRetKind,
    popFieldsOf,
    popKArgs,
    popKFields,
    popCoArgs,
    popSlotsOk,
    popAltsOk,
    popAltsROk,
    popNeq,
    popApart,
    popShiftVar,
    popThick,
    popShiftKind,
    popShiftTy,
    popShiftTys,
    popShiftCo,
    popShiftCos,
    popShiftRCo,
    popShiftRArg,
    popShiftRArgs,
    popShiftE,
    popShiftEs,
    popShiftRepl,
    popShiftArg,
    popShiftArgs,
    popShiftEntry,
    popSubstVar,
    popSubstKind,
    popSubstTy,
    popSubstTys,
    popSubstEVar,
    popSubstE,
    popSubstEs,
    popSubstCoVar,
    popSubstCo,
    popSubstCos,
    popSubstRCoVar,
    popSubstRCo,
    popSubstRArg,
    popSubstRArgs,
    popArgAt,
    popArgTy,
    popSubstParamsKindD,
    popSubstParamsD,
    popSubstParamsListD,
    popSubstParamsED,
    popSubstParamsEsD,
    popFreshIndex,
    popFreshBoth,
    popFreshFlagK,
    popFreshFlagTy,
    popFreshFlagTys,
    popFreshFlagE,
    popFreshFlagEs,
    popAllTagTmLen,
    popReflect,
    popReflects,
    popTagsTmTys,
    popUnreflect,
    popUnreflects,
    popApplyTyArgs,
    popRevAppendTys,
    popTyArgs,
    popSlotOrder,
    popDeclKind,
    popRelEntry,
    popRelCtx,
    popMkRetFun,
    popGaltTy,
    popAltTy,
    slotManyMults (..),
    slotFieldMults (..),
    manyMults (..),
) where

import DHCore.Arith (LTNat)
import DHCore.Dep.EraseThm.CallByNeed (plusZeroR)
import DHCore.Dep.Fresh (
    freshBoth (..),
    freshFlagE (..),
    freshFlagEs (..),
    freshFlagK (..),
    freshFlagTy (..),
    freshFlagTys (..),
    freshIndex (..),
 )
import DHCore.Dep.Hilbert.LFDag (
    DRefsBelow (..),
    FamRefsBelow (..),
    LEInc (..),
    TapeAcyclic (..),
    eqDagFamSound,
    lookupDagLT,
    ltNotEq,
    substDRBFam,
    substDRefAboveFamInc,
    unfoldFamApp,
    unfoldFamCon,
    unfoldFamPi,
    unfoldObjApp,
    unfoldObjCon,
    unfoldObjVar,
 )
import DHCore.Dep.Hilbert.LFDagSyntax (
    DagFam (..),
    DagObj (..),
    DagSlot (..),
    LFDagEntry (..),
    checkDagArgs (..),
    checkDagArgsCheck (..),
    dagAppSpineAcc (..),
    entryToDagObj (..),
    eqDagFam (..),
    eqDagFuel (..),
    liftFam (..),
    liftObj (..),
    lookupDag (..),
    substDagFam (..),
    substDagObj (..),
    unfoldFam (..),
    unfoldObj (..),
 )
import DHCore.Dep.Hilbert.LFReflectInj (
    AllSynIndices (..),
    FoundSynAt (..),
    SupArg,
    SupArgs,
    SupCo,
    SupCon,
    SupCons,
    SupCos,
    SupCtx,
    SupDecl,
    SupEntry,
    SupExpr,
    SupExprs,
    SupKind,
    SupKinds,
    SupRArg,
    SupRArgs,
    SupRCo,
    SupRepl,
    SupSlot,
    SupSlots,
    SupTy,
    SupTys,
    addBase (..),
    allSynIndicesA,
    allSynIndicesB,
    allSynIndicesC,
    allSynIndicesD,
    encodeArgInj,
    encodeArgsInj,
    encodeBoolInj,
    encodeCoInj,
    encodeConInj,
    encodeConsInj,
    encodeCosInj,
    encodeCtxInj,
    encodeDeclInj,
    encodeEntryInj,
    encodeExprInj,
    encodeExprsInj,
    encodeKindInj,
    encodeKindsInj,
    encodeMatchFlagInj,
    encodeMayNatInj,
    encodeNatInj,
    encodeRArgInj,
    encodeRArgsInj,
    encodeRCoInj,
    encodeReplInj,
    encodeRetVisInj,
    encodeSlotInj,
    encodeSlotTagInj,
    encodeSlotTagsInj,
    encodeSlotsInj,
    encodeTyInj,
    encodeTysInj,
    famNatInj,
    lenSynList (..),
    synRulesA,
    synRulesB,
    synRulesC,
    synRulesD,
 )
import DHCore.Dep.Hilbert.LFReflectSig (
    JudgeRule (..),
    MetaRule (..),
    appendFams (..),
    judgeRuleFam (..),
    judgeRulesAt,
    mapJudgeFams (..),
    mapMetaFams (..),
    mapSynFams (..),
    metaRuleFam (..),
    metaRulesAt,
    sigDeclAxioms (..),
 )
import DHCore.Dep.Hilbert.LFReflectSyntax
import DHCore.Dep.Hilbert.LFSyntax (
    LFFam (..),
    LFObj (..),
    LFSig (..),
    lookupFam (..),
    shiftObj (..),
    sigObjDecls (..),
    substFam (..),
    substObj (..),
 )
import DHCore.Dep.Hilbert.Syntax (orBool (..))
import DHCore.Dep.Retained (mkRetFun (..))
import DHCore.Dep.Sig (
    Con (..),
    Decl (..),
    FieldsOf (..),
    Lookup (..),
    Sig,
    Slot (..),
    TypeRetKind (..),
    declKind (..),
    galtTy (..),
    slotOrder (..),
 )
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    Repl (..),
    RetVis (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    allTagTmLen (..),
    altTy (..),
    applyTyArgs (..),
    argAt (..),
    argTy (..),
    reflect (..),
    reflects (..),
    revAppendTys (..),
    shiftArg (..),
    shiftArgs (..),
    shiftCo (..),
    shiftCos (..),
    shiftE (..),
    shiftEs (..),
    shiftKind (..),
    shiftRArg (..),
    shiftRArgs (..),
    shiftRCo (..),
    shiftRepl (..),
    shiftTy (..),
    shiftTys (..),
    substCo (..),
    substCoVar (..),
    substCos (..),
    substE (..),
    substEVar (..),
    substEs (..),
    substKind (..),
    substParamsD (..),
    substParamsED (..),
    substParamsEsD (..),
    substParamsKindD (..),
    substParamsListD (..),
    substRArg (..),
    substRArgs (..),
    substRCo (..),
    substRCoVar (..),
    substTy (..),
    substTys (..),
    substVar (..),
    tagsTmTys (..),
    tyArgs (..),
    unreflect (..),
    unreflects (..),
 )
import DHCore.Dep.Typing (
    AltsOk (..),
    AltsROk (..),
    Apart (..),
    CoArgs (..),
    CoHas (..),
    Entry (..),
    HasKind (..),
    HasType (..),
    KArgs (..),
    KFields (..),
    LookupEntry (..),
    RCoHas (..),
    SlotsOk (..),
    WfKind (..),
    relCtx (..),
    relEntry (..),
    shiftEntry (..),
 )
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), eqNat (..), plus (..))
import Data.Nat.Order.Dependent (Neq (..))
import Data.Type.Equality (sym, (:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)

reveal :: forall {a :: Type}. foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

plusSuccR :: foreach (a :: Nat) (b :: Nat) -> plus a (Succ b) :~: Succ (plus a b)
plusSuccR Zero _ = Refl
plusSuccR (Succ a) b = case plusSuccR a b of Refl -> Refl

addBasePlus :: foreach (b :: Nat) (c :: Nat) -> addBase b c :~: plus b c
addBasePlus b Zero = sym (plusZeroR b)
addBasePlus b (Succ c) = case addBasePlus (Succ b) c of
    Refl -> sym (plusSuccR b c)

--------------------------------------------------------------------------------
-- Parallel closing substitution on first-order LFObj / LFFam
--------------------------------------------------------------------------------

-- | Look up a de Bruijn index in an environment (newest at index 0); identity on [].
lookupLFEnv :: Nat -> List LFObj -> LFObj
lookupLFEnv x [] = LOVar x
lookupLFEnv x (u : us) = lookupLFEnvCons x u us

lookupLFEnvCons :: Nat -> LFObj -> List LFObj -> LFObj
lookupLFEnvCons Zero u _ = u
lookupLFEnvCons (Succ k) _ us = lookupLFEnv k us

-- | Substitute variable @x@ under @d@ inner binders using @env@.
substListVar :: Nat -> List LFObj -> Nat -> LFObj
substListVar Zero env x = lookupLFEnv x env
substListVar (Succ d) env x = substListVarSucc d env x

substListVarSucc :: Nat -> List LFObj -> Nat -> LFObj
substListVarSucc _ _ Zero = LOVar Zero
substListVarSucc d env (Succ x) = shiftObj Zero (substListVar d env x)

-- | Parallel substitution on first-order 'LFObj'.
substListObj :: Nat -> List LFObj -> LFObj -> LFObj
substListObj d env (LOVar x) = substListVar d env x
substListObj _ _ (LOCon c) = LOCon c
substListObj d env (LOApp f a) = LOApp (substListObj d env f) (substListObj d env a)
substListObj _ _ (LOLam a b) = LOLam a b
substListObj _ _ (LOCast m eq) = LOCast m eq

-- | Parallel substitution on first-order 'LFFam'.
substListFam :: Nat -> List LFObj -> LFFam -> LFFam
substListFam _ _ (LFCon c) = LFCon c
substListFam d env (LFPi a b) = LFPi (substListFam d env a) (substListFam (Succ d) env b)
substListFam d env (LFApp a m) = LFApp (substListFam d env a) (substListObj d env m)

-- | Witness that an 'LFObj' is closed (only 'LOCon' and 'LOApp').
type ClosedObj :: LFObj -> Type
data ClosedObj m where
    COCon :: ClosedObj (LOCon c)
    COApp :: ClosedObj f -> ClosedObj a -> ClosedObj (LOApp f a)

-- | Witness that every object in an environment list is closed.
type AllClosed :: List LFObj -> Type
data AllClosed env where
    ACNil :: AllClosed []
    ACCons :: ClosedObj u -> AllClosed env -> AllClosed (u : env)

-- | Witness that an 'LFObj' is first-order (only 'LOVar', 'LOCon', 'LOApp').
type FOObj :: LFObj -> Type
data FOObj m where
    FOVar :: FOObj (LOVar x)
    FOCon :: FOObj (LOCon c)
    FOApp :: FOObj f -> FOObj a -> FOObj (LOApp f a)

-- | Witness that an 'LFFam' is first-order (contains only first-order 'LFObj's).
type FOFam :: LFFam -> Type
data FOFam fam where
    FOFCon :: FOFam (LFCon c)
    FOFPi :: FOFam a -> FOFam b -> FOFam (LFPi a b)
    FOFApp :: FOFam a -> FOObj m -> FOFam (LFApp a m)

liftObjFO :: foreach (m :: LFObj) (dm :: DagObj) -> liftObj m :~: Just dm -> FOObj m
liftObjFO (LOVar _) _ _ = FOVar
liftObjFO (LOCon _) _ _ = FOCon
liftObjFO (LOApp f a) _ eq = case reveal (liftObj f) of
    Reveal Nothing eqF -> case eqF of Refl -> case eq of {}
    Reveal (Just df) eqF -> case eqF of
        Refl -> case reveal (liftObj a) of
            Reveal Nothing eqA -> case eqA of Refl -> case eq of {}
            Reveal (Just da) eqA -> FOApp (liftObjFO f df eqF) (liftObjFO a da eqA)
liftObjFO (LOLam _ _) _ eq = case eq of {}
liftObjFO (LOCast _ _) _ eq = case eq of {}

liftFamFO :: foreach (fam :: LFFam) (dfam :: DagFam) -> liftFam fam :~: Just dfam -> FOFam fam
liftFamFO (LFCon _) _ _ = FOFCon
liftFamFO (LFPi a b) _ eq = case reveal (liftFam a) of
    Reveal Nothing eqA -> case eqA of Refl -> case eq of {}
    Reveal (Just da) eqA -> case eqA of
        Refl -> case reveal (liftFam b) of
            Reveal Nothing eqB -> case eqB of Refl -> case eq of {}
            Reveal (Just db) eqB -> FOFPi (liftFamFO a da eqA) (liftFamFO b db eqB)
liftFamFO (LFApp a m) _ eq = case reveal (liftFam a) of
    Reveal Nothing eqA -> case eqA of Refl -> case eq of {}
    Reveal (Just da) eqA -> case eqA of
        Refl -> case reveal (liftObj m) of
            Reveal Nothing eqM -> case eqM of Refl -> case eq of {}
            Reveal (Just dm) eqM -> FOFApp (liftFamFO a da eqA) (liftObjFO m dm eqM)

-- | Shifting a closed 'LFObj' is the identity.
shiftClosedObj :: foreach (c :: Nat) (m :: LFObj) -> ClosedObj m -> shiftObj c m :~: m
shiftClosedObj _ (LOCon _) COCon = Refl
shiftClosedObj c (LOApp f a) (COApp cf ca) =
    case shiftClosedObj c f cf of
        Refl -> case shiftClosedObj c a ca of Refl -> Refl

-- | Erased-argument shifting identity on closed 'LFObj' (zero runtime term args).
shiftClosedObjErased :: forall (c :: Nat) (m :: LFObj). ClosedObj m -> shiftObj c m :~: m
shiftClosedObjErased COCon = Refl
shiftClosedObjErased (COApp cf ca) =
    case shiftClosedObjErased @c cf of
        Refl -> case shiftClosedObjErased @c ca of Refl -> Refl

-- | Erased-argument substitution identity on closed 'LFObj' (zero runtime term args).
substClosedObjErased :: forall (c :: Nat) (u :: LFObj) (m :: LFObj). ClosedObj m -> substObj c u m :~: m
substClosedObjErased COCon = Refl
substClosedObjErased (COApp cf ca) =
    case substClosedObjErased @c @u cf of
        Refl -> case substClosedObjErased @c @u ca of Refl -> Refl

-- | Erased-argument occurrence check on closed 'LFObj' (zero runtime term args).
varOccursClosedErased :: forall (c :: Nat) (m :: LFObj). ClosedObj m -> varOccursObj c m :~: False
varOccursClosedErased COCon = Refl
varOccursClosedErased (COApp cf ca) =
    case varOccursClosedErased @c cf of
        Refl -> case varOccursClosedErased @c ca of Refl -> Refl

-- | Boolean occurrence check for de Bruijn variable @c@ in a first-order 'LFObj'.
varOccursObj :: Nat -> LFObj -> Bool
varOccursObj c (LOVar x) = eqNat c x
varOccursObj _ (LOCon _) = False
varOccursObj c (LOApp f a) = orBool (varOccursObj c f) (varOccursObj c a)
varOccursObj _ (LOLam _ _) = True
varOccursObj _ (LOCast _ _) = True

-- | Boolean occurrence check for de Bruijn variable @c@ in an 'LFFam'.
varOccursFam :: Nat -> LFFam -> Bool
varOccursFam _ (LFCon _) = False
varOccursFam c (LFPi a b) = orBool (varOccursFam c a) (varOccursFam (Succ c) b)
varOccursFam c (LFApp a m) = orBool (varOccursFam c a) (varOccursObj c m)

-- | Boolean occurrence check for de Bruijn variable @c@ in a 'DagObj'.
varOccursDagObj :: Nat -> DagObj -> Bool
varOccursDagObj c (DVar x) = eqNat c x
varOccursDagObj _ (DRef _) = False
varOccursDagObj _ (DCon _) = False
varOccursDagObj c (DApp f a) = orBool (varOccursDagObj c f) (varOccursDagObj c a)

-- | Boolean occurrence check for de Bruijn variable @c@ in a 'DagFam'.
varOccursDagFam :: Nat -> DagFam -> Bool
varOccursDagFam _ (DFCon _) = False
varOccursDagFam c (DFPi a b) = orBool (varOccursDagFam c a) (varOccursDagFam (Succ c) b)
varOccursDagFam c (DFApp a m) = orBool (varOccursDagFam c a) (varOccursDagObj c m)

data Both a b = Both a b

orBoolFalse :: foreach (a :: Bool) (b :: Bool) -> orBool a b :~: False -> Both (a :~: False) (b :~: False)
orBoolFalse False False _ = Both Refl Refl
orBoolFalse True _ eq = case eq of {}
orBoolFalse False True eq = case eq of {}

thickNeqJust :: forall a. foreach (c :: Nat) (x :: Nat) -> eqNat c x :~: False -> thick c x :~: Nothing -> a
thickNeqJust Zero Zero eq _ = case eq of {}
thickNeqJust Zero (Succ _) _ eqT = case eqT of {}
thickNeqJust (Succ _) Zero _ eqT = case eqT of {}
thickNeqJust (Succ c) (Succ x) eq eqT = case reveal (thick c x) of
    Reveal Nothing eq1 -> case eq1 of Refl -> thickNeqJust c x eq eq1
    Reveal (Just _) eq1 -> case eq1 of Refl -> case eqT of {}

type ClosedOrVar :: LFObj -> Type
data ClosedOrVar m where
    COVVar :: foreach (y :: Nat) -> ClosedOrVar (LOVar y)
    COVClosed :: ClosedObj m -> (shiftObj Zero m :~: m) -> ClosedOrVar m

lookupLFEnvCOV :: forall (env :: List LFObj). foreach (x :: Nat) -> AllClosed env -> ClosedOrVar (lookupLFEnv x env)
lookupLFEnvCOV x ACNil = COVVar x
lookupLFEnvCOV Zero (ACCons cu _) = COVClosed cu (shiftClosedObjErased @Zero cu)
lookupLFEnvCOV (Succ k) (ACCons _ acRest) = lookupLFEnvCOV k acRest

substListVarNil :: foreach (d :: Nat) (x :: Nat) -> substListVar d [] x :~: LOVar x
substListVarNil Zero _ = Refl
substListVarNil (Succ _) Zero = Refl
substListVarNil (Succ d) (Succ x) = case substListVarNil d x of Refl -> Refl

substListObjNil :: foreach (d :: Nat) (m :: LFObj) -> FOObj m -> substListObj d [] m :~: m
substListObjNil d (LOVar x) FOVar = substListVarNil d x
substListObjNil _ (LOCon _) FOCon = Refl
substListObjNil d (LOApp f a) (FOApp ff fa) =
    case substListObjNil d f ff of
        Refl -> case substListObjNil d a fa of Refl -> Refl

-- | Empty parallel substitution is the identity on first-order 'LFFam'.
substListFamNil :: foreach (d :: Nat) (fam :: LFFam) -> FOFam fam -> substListFam d [] fam :~: fam
substListFamNil _ (LFCon _) FOFCon = Refl
substListFamNil d (LFPi a b) (FOFPi fa fb) =
    case substListFamNil d a fa of
        Refl -> case substListFamNil (Succ d) b fb of Refl -> Refl
substListFamNil d (LFApp a m) (FOFApp fa fm) =
    case substListFamNil d a fa of
        Refl -> case substListObjNil d m fm of Refl -> Refl

type VarAppRes :: LFObj -> List LFObj -> Nat -> Nat -> Type
data VarAppRes u env d x where
    MkVarAppRes ::
        ClosedOrVar (substListVar (Succ d) env x) ->
        (substObj d u (substListVar (Succ d) env x) :~: substListVar d (u : env) x) ->
        VarAppRes u env d x

substVarAppendGo ::
    forall (u :: LFObj) (env :: List LFObj).
    foreach (d :: Nat) (x :: Nat) ->
    (shiftObj Zero u :~: u) ->
    AllClosed env ->
    VarAppRes u env d x
substVarAppendGo Zero Zero _ _ = MkVarAppRes (COVVar Zero) Refl
substVarAppendGo Zero (Succ x) _ ac = case lookupLFEnvCOV @env x ac of
    COVVar y -> MkVarAppRes (COVVar (Succ y)) Refl
    COVClosed cm eqSh -> case eqSh of
        Refl -> MkVarAppRes (COVClosed cm eqSh) (substClosedObjErased @Zero @u cm)
substVarAppendGo (Succ _) Zero _ _ = MkVarAppRes (COVVar Zero) Refl
substVarAppendGo (Succ d) (Succ x) eqShU ac = case substVarAppendGo @u @env d x eqShU ac of
    MkVarAppRes (COVVar y) eqRec -> case eqShU of
        Refl -> case reveal (thick d y) of
            Reveal Nothing eqT -> case eqT of
                Refl -> case eqRec of
                    Refl -> MkVarAppRes (COVVar (Succ y)) Refl
            Reveal (Just _) eqT -> case eqT of
                Refl -> case eqRec of
                    Refl -> MkVarAppRes (COVVar (Succ y)) Refl
    MkVarAppRes (COVClosed cm eqSh) eqRec -> case eqSh of
        Refl -> case substClosedObjErased @(Succ d) @u cm of
            Refl -> case substClosedObjErased @d @u cm of
                Refl -> case eqRec of
                    Refl -> MkVarAppRes (COVClosed cm eqSh) Refl

substVarAppend ::
    forall (u :: LFObj) (env :: List LFObj).
    foreach (d :: Nat) (x :: Nat) ->
    (shiftObj Zero u :~: u) ->
    AllClosed env ->
    substObj d u (substListVar (Succ d) env x) :~: substListVar d (u : env) x
substVarAppend d x eqShU ac = case substVarAppendGo @u @env d x eqShU ac of
    MkVarAppRes _ eq -> eq

substObjAppend ::
    forall (u :: LFObj) (env :: List LFObj).
    foreach (d :: Nat) (m :: LFObj) ->
    (shiftObj Zero u :~: u) ->
    AllClosed env ->
    FOObj m ->
    substObj d u (substListObj (Succ d) env m) :~: substListObj d (u : env) m
substObjAppend d (LOVar x) eqShU ac FOVar = substVarAppend @u @env d x eqShU ac
substObjAppend _ (LOCon _) _ _ FOCon = Refl
substObjAppend d (LOApp f a) eqShU ac (FOApp ff fa) =
    case substObjAppend @u @env d f eqShU ac ff of
        Refl -> case substObjAppend @u @env d a eqShU ac fa of Refl -> Refl

-- | Consing a closed argument onto a parallel environment matches single 'substFam' (zero runtime 'unfoldObj').
substFamAppend ::
    forall (u :: LFObj) (env :: List LFObj).
    foreach (d :: Nat) (fam :: LFFam) ->
    (shiftObj Zero u :~: u) ->
    AllClosed env ->
    FOFam fam ->
    substFam d u (substListFam (Succ d) env fam) :~: substListFam d (u : env) fam
substFamAppend _ (LFCon _) _ _ FOFCon = Refl
substFamAppend d (LFPi a b) eqShU ac (FOFPi fa fb) =
    case substFamAppend @u @env d a eqShU ac fa of
        Refl -> case eqShU of
            Refl -> case substFamAppend @u @env (Succ d) b eqShU ac fb of Refl -> Refl
substFamAppend d (LFApp a m) eqShU ac (FOFApp fa fm) =
    case substFamAppend @u @env d a eqShU ac fa of
        Refl -> case substObjAppend @u @env d m eqShU ac fm of Refl -> Refl

type VarSkipRes :: LFObj -> LFObj -> List LFObj -> Nat -> Nat -> Type
data VarSkipRes v u env d x where
    MkVarSkipRes ::
        ClosedOrVar (substListVar (Succ d) env x) ->
        (varOccursObj d (substListVar (Succ d) env x) :~: False) ->
        (substObj d v (substListVar (Succ d) env x) :~: substListVar d (u : env) x) ->
        VarSkipRes v u env d x

substVarAppendSkipGo ::
    forall (v :: LFObj) (u :: LFObj) (env :: List LFObj).
    foreach (d :: Nat) (x :: Nat) ->
    AllClosed env ->
    eqNat d x :~: False ->
    VarSkipRes v u env d x
substVarAppendSkipGo Zero Zero _ eq = case eq of {}
substVarAppendSkipGo Zero (Succ x) ac _ = case lookupLFEnvCOV @env x ac of
    COVVar y -> MkVarSkipRes (COVVar (Succ y)) Refl Refl
    COVClosed cm eqSh -> case eqSh of
        Refl -> MkVarSkipRes (COVClosed cm eqSh) (varOccursClosedErased @Zero cm) (substClosedObjErased @Zero @v cm)
substVarAppendSkipGo (Succ _) Zero _ _ = MkVarSkipRes (COVVar Zero) Refl Refl
substVarAppendSkipGo (Succ d) (Succ x) ac eq = case substVarAppendSkipGo @u @u @env d x ac eq of
    MkVarSkipRes (COVVar y) eqOcc eqRec -> case reveal (thick d y) of
        Reveal Nothing eqT -> thickNeqJust d y eqOcc eqT
        Reveal (Just _) eqT -> case eqT of
            Refl -> case eqRec of
                Refl -> MkVarSkipRes (COVVar (Succ y)) eqOcc Refl
    MkVarSkipRes (COVClosed cm eqSh) _ eqRec -> case eqSh of
        Refl -> case substClosedObjErased @(Succ d) @v cm of
            Refl -> case substClosedObjErased @d @u cm of
                Refl -> case eqRec of
                    Refl -> MkVarSkipRes (COVClosed cm eqSh) (varOccursClosedErased @(Succ d) cm) Refl

substVarAppendSkip ::
    forall (v :: LFObj) (u :: LFObj) (env :: List LFObj).
    foreach (d :: Nat) (x :: Nat) ->
    AllClosed env ->
    eqNat d x :~: False ->
    substObj d v (substListVar (Succ d) env x) :~: substListVar d (u : env) x
substVarAppendSkip d x ac eq = case substVarAppendSkipGo @v @u @env d x ac eq of
    MkVarSkipRes _ _ eqRes -> eqRes

substObjAppendSkip ::
    forall (v :: LFObj) (u :: LFObj) (env :: List LFObj).
    foreach (d :: Nat) (m :: LFObj) ->
    AllClosed env ->
    FOObj m ->
    varOccursObj d m :~: False ->
    substObj d v (substListObj (Succ d) env m) :~: substListObj d (u : env) m
substObjAppendSkip d (LOVar x) ac FOVar eq = substVarAppendSkip @v @u @env d x ac eq
substObjAppendSkip _ (LOCon _) _ FOCon _ = Refl
substObjAppendSkip d (LOApp f a) ac (FOApp ff fa) eq =
    case orBoolFalse (varOccursObj d f) (varOccursObj d a) eq of
        Both eqF eqA ->
            case substObjAppendSkip @v @u @env d f ac ff eqF of
                Refl -> case substObjAppendSkip @v @u @env d a ac fa eqA of Refl -> Refl

{- | Non-dependent fast path for 'substFamAppend': when variable @d@ does not
occur in @fam@ (every proof premise @lpi@), neither @u@ nor @ClosedObj u@ is
ever inspected or traversed.
-}
substFamAppendSkip ::
    forall (v :: LFObj) (u :: LFObj) (env :: List LFObj).
    foreach (d :: Nat) (fam :: LFFam) ->
    AllClosed env ->
    FOFam fam ->
    varOccursFam d fam :~: False ->
    substFam d v (substListFam (Succ d) env fam) :~: substListFam d (u : env) fam
substFamAppendSkip _ (LFCon _) _ FOFCon _ = Refl
substFamAppendSkip d (LFPi a b) ac (FOFPi fa fb) eq =
    case orBoolFalse (varOccursFam d a) (varOccursFam (Succ d) b) eq of
        Both eqA eqB ->
            case substFamAppendSkip @v @u @env d a ac fa eqA of
                Refl -> case substFamAppendSkip @(shiftObj Zero v) @u @env (Succ d) b ac fb eqB of Refl -> Refl
substFamAppendSkip d (LFApp a m) ac (FOFApp fa fm) eq =
    case orBoolFalse (varOccursFam d a) (varOccursObj d m) eq of
        Both eqA eqM ->
            case substFamAppendSkip @v @u @env d a ac fa eqA of
                Refl -> case substObjAppendSkip @v @u @env d m ac fm eqM of Refl -> Refl

--------------------------------------------------------------------------------
-- Arity-grouped ReflectedVal (10 outer constructors)
--------------------------------------------------------------------------------

type RVSort :: LFObj -> CoreFam -> Type
data RVSort obj f where
    RVNat :: foreach (x :: Nat) -> obj :~: encodeNat x -> RVSort obj FNat
    RVMayNat :: foreach (x :: Maybe Nat) -> obj :~: encodeMayNat x -> RVSort obj FMayNat
    RVBool :: foreach (x :: Bool) -> obj :~: encodeBool x -> RVSort obj FBool
    RVMatchFlag :: foreach (x :: MatchFlag) -> obj :~: encodeMatchFlag x -> RVSort obj FMatchFlag
    RVRetVis :: foreach (x :: RetVis) -> obj :~: encodeRetVis x -> RVSort obj FRetVis
    RVSlotTag :: foreach (x :: SlotTag) -> obj :~: encodeSlotTag x -> RVSort obj FSlotTag
    RVSlotTags :: foreach (x :: List SlotTag) -> obj :~: encodeSlotTags x -> RVSort obj FSlotTags
    RVKind :: foreach (x :: Kind) -> SupKind x -> obj :~: encodeKind x -> RVSort obj FKind
    RVKinds :: foreach (x :: List Kind) -> SupKinds x -> obj :~: encodeKinds x -> RVSort obj FKinds
    RVTy :: foreach (x :: Ty) -> SupTy x -> obj :~: encodeTy x -> RVSort obj FTy
    RVTys :: foreach (x :: List Ty) -> SupTys x -> obj :~: encodeTys x -> RVSort obj FTys
    RVCo :: foreach (x :: Co) -> SupCo x -> obj :~: encodeCo x -> RVSort obj FCo
    RVCos :: foreach (x :: List Co) -> SupCos x -> obj :~: encodeCos x -> RVSort obj FCos
    RVRCo :: foreach (x :: RCo) -> SupRCo x -> obj :~: encodeRCo x -> RVSort obj FRCo
    RVRArg :: foreach (x :: RArg) -> SupRArg x -> obj :~: encodeRArg x -> RVSort obj FRArg
    RVRArgs :: foreach (x :: List RArg) -> SupRArgs x -> obj :~: encodeRArgs x -> RVSort obj FRArgs
    RVExpr :: foreach (x :: Expr) -> SupExpr x -> obj :~: encodeExpr x -> RVSort obj FExpr
    RVExprs :: foreach (x :: List Expr) -> SupExprs x -> obj :~: encodeExprs x -> RVSort obj FExprs
    RVRepl :: foreach (x :: Repl) -> SupRepl x -> obj :~: encodeRepl x -> RVSort obj FRepl
    RVArg :: foreach (x :: Arg) -> SupArg x -> obj :~: encodeArg x -> RVSort obj FArg
    RVArgs :: foreach (x :: List Arg) -> SupArgs x -> obj :~: encodeArgs x -> RVSort obj FArgs
    RVEntry :: foreach (x :: Entry) -> SupEntry x -> obj :~: encodeEntry x -> RVSort obj FEntry
    RVCtx :: foreach (x :: List Entry) -> SupCtx x -> obj :~: encodeCtx x -> RVSort obj FCtx
    RVSlot :: foreach (x :: Slot) -> SupSlot x -> obj :~: encodeSlot x -> RVSort obj FSlot
    RVSlots :: foreach (x :: List Slot) -> SupSlots x -> obj :~: encodeSlots x -> RVSort obj FSlots
    RVCon :: foreach (x :: Con) -> SupCon x -> obj :~: encodeCon x -> RVSort obj FCon
    RVCons :: foreach (x :: List Con) -> SupCons x -> obj :~: encodeCons x -> RVSort obj FCons
    RVDecl :: foreach (x :: Decl) -> SupDecl x -> obj :~: encodeDecl x -> RVSort obj FDecl

type RVApp1 :: CoreFam -> LFObj -> Type
data RVApp1 f x1 where
    RVTypeRetKind :: foreach (k :: Kind) -> TypeRetKind k -> RVApp1 FTypeRetKind (encodeKind k)

type RVApp2 :: Sig -> CoreFam -> LFObj -> LFObj -> Type
data RVApp2 sig f x1 x2 where
    RVWfKind :: foreach (g :: List Entry) (k :: Kind) -> WfKind sig g k -> RVApp2 sig FWfKind (encodeCtx g) (encodeKind k)
    RVSigLookup :: foreach (d :: Nat) (decl :: Decl) -> Lookup sig d decl -> RVApp2 sig FSigLookup (encodeNat d) (encodeDecl decl)
    RVFieldsOf :: foreach (slots :: List Slot) (fs :: List Ty) -> FieldsOf slots (slotFieldMults slots) fs -> RVApp2 sig FFieldsOf (encodeSlots slots) (encodeTys fs)
    RVNeq :: foreach (x :: Nat) (y :: Nat) -> Neq x y -> RVApp2 sig FNeq (encodeNat x) (encodeNat y)
    RVApart :: foreach (t1 :: Ty) (t2 :: Ty) -> Apart t1 t2 -> RVApp2 sig FApart (encodeTy t1) (encodeTy t2)
    RVArgTy :: foreach (a :: Arg) (r :: Ty) -> argTy a :~: r -> RVApp2 sig FArgTy (encodeArg a) (encodeTy r)
    RVReflect :: foreach (e :: Expr) (r :: Ty) -> reflect e :~: r -> RVApp2 sig FReflect (encodeExpr e) (encodeTy r)
    RVReflects :: foreach (es :: List Expr) (r :: List Ty) -> reflects es :~: r -> RVApp2 sig FReflects (encodeExprs es) (encodeTys r)
    RVTagsTmTys :: foreach (fs :: List Ty) (r :: List SlotTag) -> tagsTmTys fs :~: r -> RVApp2 sig FTagsTmTys (encodeTys fs) (encodeSlotTags r)
    RVUnreflect :: foreach (t :: Ty) (r :: Expr) -> unreflect t :~: r -> RVApp2 sig FUnreflect (encodeTy t) (encodeExpr r)
    RVUnreflects :: foreach (ts :: List Ty) (r :: List Expr) -> unreflects ts :~: r -> RVApp2 sig FUnreflects (encodeTys ts) (encodeExprs r)
    RVTyArgs :: foreach (ts :: List Ty) (r :: List Arg) -> tyArgs ts :~: r -> RVApp2 sig FTyArgs (encodeTys ts) (encodeArgs r)
    RVSlotOrder :: foreach (ss :: List Slot) (r :: List SlotTag) -> slotOrder ss :~: r -> RVApp2 sig FSlotOrder (encodeSlots ss) (encodeSlotTags r)
    RVDeclKind :: foreach (ks :: List Kind) (r :: Kind) -> declKind ks :~: r -> RVApp2 sig FDeclKind (encodeKinds ks) (encodeKind r)
    RVRelEntry :: foreach (en :: Entry) (r :: Entry) -> relEntry en :~: r -> RVApp2 sig FRelEntry (encodeEntry en) (encodeEntry r)
    RVRelCtx :: foreach (g :: List Entry) (r :: List Entry) -> relCtx g :~: r -> RVApp2 sig FRelCtx (encodeCtx g) (encodeCtx r)

type RVApp3 :: Sig -> CoreFam -> LFObj -> LFObj -> LFObj -> Type
data RVApp3 sig f x1 x2 x3 where
    RVHasType :: foreach (g :: List Entry) (e :: Expr) (a :: Ty) -> SupCtx g -> SupExpr e -> SupTy a -> HasType sig g e a -> RVApp3 sig FHasType (encodeCtx g) (encodeExpr e) (encodeTy a)
    RVHasKind :: foreach (g :: List Entry) (t :: Ty) (k :: Kind) -> SupCtx g -> SupTy t -> SupKind k -> HasKind sig g t k -> RVApp3 sig FHasKind (encodeCtx g) (encodeTy t) (encodeKind k)
    RVLookupEntry :: foreach (g :: List Entry) (x :: Nat) (en :: Entry) -> LookupEntry g x en -> RVApp3 sig FLookupEntry (encodeCtx g) (encodeNat x) (encodeEntry en)
    RVLookupCon :: foreach (cs :: List Con) (i :: Nat) (c :: Con) -> Lookup cs i c -> RVApp3 sig FLookupCon (encodeCons cs) (encodeNat i) (encodeCon c)
    RVLookupTy :: foreach (ts :: List Ty) (k :: Nat) (t :: Ty) -> Lookup ts k t -> RVApp3 sig FLookupTy (encodeTys ts) (encodeNat k) (encodeTy t)
    RVShiftVar :: foreach (c :: Nat) (x :: Nat) (r :: Nat) -> shiftVar c x :~: r -> RVApp3 sig FShiftVar (encodeNat c) (encodeNat x) (encodeNat r)
    RVThick :: foreach (c :: Nat) (x :: Nat) (r :: Maybe Nat) -> thick c x :~: r -> RVApp3 sig FThick (encodeNat c) (encodeNat x) (encodeMayNat r)
    RVShiftKind :: foreach (c :: Nat) (k :: Kind) (r :: Kind) -> shiftKind c k :~: r -> RVApp3 sig FShiftKind (encodeNat c) (encodeKind k) (encodeKind r)
    RVShiftTy :: foreach (c :: Nat) (t :: Ty) (r :: Ty) -> shiftTy c t :~: r -> RVApp3 sig FShiftTy (encodeNat c) (encodeTy t) (encodeTy r)
    RVShiftTys :: foreach (c :: Nat) (ts :: List Ty) (r :: List Ty) -> shiftTys c ts :~: r -> RVApp3 sig FShiftTys (encodeNat c) (encodeTys ts) (encodeTys r)
    RVShiftCo :: foreach (c :: Nat) (co :: Co) (r :: Co) -> shiftCo c co :~: r -> RVApp3 sig FShiftCo (encodeNat c) (encodeCo co) (encodeCo r)
    RVShiftCos :: foreach (c :: Nat) (cos :: List Co) (r :: List Co) -> shiftCos c cos :~: r -> RVApp3 sig FShiftCos (encodeNat c) (encodeCos cos) (encodeCos r)
    RVShiftRCo :: foreach (c :: Nat) (rco :: RCo) (r :: RCo) -> shiftRCo c rco :~: r -> RVApp3 sig FShiftRCo (encodeNat c) (encodeRCo rco) (encodeRCo r)
    RVShiftRArg :: foreach (c :: Nat) (a :: RArg) (r :: RArg) -> shiftRArg c a :~: r -> RVApp3 sig FShiftRArg (encodeNat c) (encodeRArg a) (encodeRArg r)
    RVShiftRArgs :: foreach (c :: Nat) (as :: List RArg) (r :: List RArg) -> shiftRArgs c as :~: r -> RVApp3 sig FShiftRArgs (encodeNat c) (encodeRArgs as) (encodeRArgs r)
    RVShiftE :: foreach (c :: Nat) (e :: Expr) (r :: Expr) -> shiftE c e :~: r -> RVApp3 sig FShiftE (encodeNat c) (encodeExpr e) (encodeExpr r)
    RVShiftEs :: foreach (c :: Nat) (es :: List Expr) (r :: List Expr) -> shiftEs c es :~: r -> RVApp3 sig FShiftEs (encodeNat c) (encodeExprs es) (encodeExprs r)
    RVShiftRepl :: foreach (c :: Nat) (s :: Repl) (r :: Repl) -> shiftRepl c s :~: r -> RVApp3 sig FShiftRepl (encodeNat c) (encodeRepl s) (encodeRepl r)
    RVShiftArg :: foreach (c :: Nat) (a :: Arg) (r :: Arg) -> shiftArg c a :~: r -> RVApp3 sig FShiftArg (encodeNat c) (encodeArg a) (encodeArg r)
    RVShiftArgs :: foreach (c :: Nat) (as :: List Arg) (r :: List Arg) -> shiftArgs c as :~: r -> RVApp3 sig FShiftArgs (encodeNat c) (encodeArgs as) (encodeArgs r)
    RVShiftEntry :: foreach (c :: Nat) (en :: Entry) (r :: Entry) -> shiftEntry c en :~: r -> RVApp3 sig FShiftEntry (encodeNat c) (encodeEntry en) (encodeEntry r)
    RVSubstVar :: foreach (s :: Repl) (m :: Maybe Nat) (r :: Ty) -> substVar s m :~: r -> RVApp3 sig FSubstVar (encodeRepl s) (encodeMayNat m) (encodeTy r)
    RVSubstEVar :: foreach (s :: Repl) (m :: Maybe Nat) (r :: Expr) -> substEVar s m :~: r -> RVApp3 sig FSubstEVar (encodeRepl s) (encodeMayNat m) (encodeExpr r)
    RVSubstCoVar :: foreach (s :: Repl) (m :: Maybe Nat) (r :: Co) -> substCoVar s m :~: r -> RVApp3 sig FSubstCoVar (encodeRepl s) (encodeMayNat m) (encodeCo r)
    RVSubstRCoVar :: foreach (s :: Repl) (m :: Maybe Nat) (r :: RCo) -> substRCoVar s m :~: r -> RVApp3 sig FSubstRCoVar (encodeRepl s) (encodeMayNat m) (encodeRCo r)
    RVArgAt :: foreach (env :: List Arg) (k :: Nat) (r :: Arg) -> argAt env k :~: r -> RVApp3 sig FArgAt (encodeArgs env) (encodeNat k) (encodeArg r)
    RVFreshIndex :: foreach (x :: Nat) (y :: Nat) (r :: Bool) -> freshIndex x y :~: r -> RVApp3 sig FFreshIndex (encodeNat x) (encodeNat y) (encodeBool r)
    RVFreshBoth :: foreach (a :: Bool) (b :: Bool) (r :: Bool) -> freshBoth a b :~: r -> RVApp3 sig FFreshBoth (encodeBool a) (encodeBool b) (encodeBool r)
    RVFreshFlagK :: foreach (x :: Nat) (k :: Kind) (r :: Bool) -> freshFlagK x k :~: r -> RVApp3 sig FFreshFlagK (encodeNat x) (encodeKind k) (encodeBool r)
    RVFreshFlagTy :: foreach (x :: Nat) (t :: Ty) (r :: Bool) -> freshFlagTy x t :~: r -> RVApp3 sig FFreshFlagTy (encodeNat x) (encodeTy t) (encodeBool r)
    RVFreshFlagTys :: foreach (x :: Nat) (ts :: List Ty) (r :: Bool) -> freshFlagTys x ts :~: r -> RVApp3 sig FFreshFlagTys (encodeNat x) (encodeTys ts) (encodeBool r)
    RVFreshFlagE :: foreach (x :: Nat) (e :: Expr) (r :: Bool) -> freshFlagE x e :~: r -> RVApp3 sig FFreshFlagE (encodeNat x) (encodeExpr e) (encodeBool r)
    RVFreshFlagEs :: foreach (x :: Nat) (es :: List Expr) (r :: Bool) -> freshFlagEs x es :~: r -> RVApp3 sig FFreshFlagEs (encodeNat x) (encodeExprs es) (encodeBool r)
    RVAllTagTmLen :: foreach (ord :: List SlotTag) (es :: List Expr) (r :: Bool) -> allTagTmLen ord es :~: r -> RVApp3 sig FAllTagTmLen (encodeSlotTags ord) (encodeExprs es) (encodeBool r)
    RVApplyTyArgs :: foreach (f :: Ty) (ts :: List Ty) (r :: Ty) -> applyTyArgs f ts :~: r -> RVApp3 sig FApplyTyArgs (encodeTy f) (encodeTys ts) (encodeTy r)
    RVRevAppendTys :: foreach (ts :: List Ty) (acc :: List Ty) (r :: List Ty) -> revAppendTys ts acc :~: r -> RVApp3 sig FRevAppendTys (encodeTys ts) (encodeTys acc) (encodeTys r)

type RVApp4 :: Sig -> CoreFam -> LFObj -> LFObj -> LFObj -> LFObj -> Type
data RVApp4 sig f x1 x2 x3 x4 where
    RVCoHas :: foreach (g :: List Entry) (co :: Co) (t1 :: Ty) (t2 :: Ty) -> SupCtx g -> SupCo co -> SupTy t1 -> SupTy t2 -> CoHas sig g co t1 t2 -> RVApp4 sig FCoHas (encodeCtx g) (encodeCo co) (encodeTy t1) (encodeTy t2)
    RVRCoHas :: foreach (g :: List Entry) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) -> SupCtx g -> SupRCo rco -> SupTy t1 -> SupTy t2 -> RCoHas sig g rco t1 t2 -> RVApp4 sig FRCoHas (encodeCtx g) (encodeRCo rco) (encodeTy t1) (encodeTy t2)
    RVKArgs :: foreach (g :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) -> KArgs sig g ts ks env -> RVApp4 sig FKArgs (encodeCtx g) (encodeTys ts) (encodeKinds ks) (encodeTys env)
    RVKFields :: foreach (g :: List Entry) (fs :: List Ty) (fts :: List Ty) (env :: List Arg) -> KFields sig g fs fts env -> RVApp4 sig FKFields (encodeCtx g) (encodeTys fs) (encodeTys fts) (encodeArgs env)
    RVCoArgs :: foreach (g :: List Entry) (kos :: List Co) (ts1 :: List Ty) (ts2 :: List Ty) -> CoArgs sig g kos ts1 ts2 -> RVApp4 sig FCoArgs (encodeCtx g) (encodeCos kos) (encodeTys ts1) (encodeTys ts2)
    RVSubstKind :: foreach (c :: Nat) (s :: Repl) (k :: Kind) (r :: Kind) -> substKind c s k :~: r -> RVApp4 sig FSubstKind (encodeNat c) (encodeRepl s) (encodeKind k) (encodeKind r)
    RVSubstTy :: foreach (c :: Nat) (s :: Repl) (t :: Ty) (r :: Ty) -> substTy c s t :~: r -> RVApp4 sig FSubstTy (encodeNat c) (encodeRepl s) (encodeTy t) (encodeTy r)
    RVSubstTys :: foreach (c :: Nat) (s :: Repl) (ts :: List Ty) (r :: List Ty) -> substTys c s ts :~: r -> RVApp4 sig FSubstTys (encodeNat c) (encodeRepl s) (encodeTys ts) (encodeTys r)
    RVSubstE :: foreach (c :: Nat) (s :: Repl) (e :: Expr) (r :: Expr) -> substE c s e :~: r -> RVApp4 sig FSubstE (encodeNat c) (encodeRepl s) (encodeExpr e) (encodeExpr r)
    RVSubstEs :: foreach (c :: Nat) (s :: Repl) (es :: List Expr) (r :: List Expr) -> substEs c s es :~: r -> RVApp4 sig FSubstEs (encodeNat c) (encodeRepl s) (encodeExprs es) (encodeExprs r)
    RVSubstCo :: foreach (c :: Nat) (s :: Repl) (co :: Co) (r :: Co) -> substCo c s co :~: r -> RVApp4 sig FSubstCo (encodeNat c) (encodeRepl s) (encodeCo co) (encodeCo r)
    RVSubstCos :: foreach (c :: Nat) (s :: Repl) (cos :: List Co) (r :: List Co) -> substCos c s cos :~: r -> RVApp4 sig FSubstCos (encodeNat c) (encodeRepl s) (encodeCos cos) (encodeCos r)
    RVSubstRCo :: foreach (c :: Nat) (s :: Repl) (rco :: RCo) (r :: RCo) -> substRCo c s rco :~: r -> RVApp4 sig FSubstRCo (encodeNat c) (encodeRepl s) (encodeRCo rco) (encodeRCo r)
    RVSubstRArg :: foreach (c :: Nat) (s :: Repl) (a :: RArg) (r :: RArg) -> substRArg c s a :~: r -> RVApp4 sig FSubstRArg (encodeNat c) (encodeRepl s) (encodeRArg a) (encodeRArg r)
    RVSubstRArgs :: foreach (c :: Nat) (s :: Repl) (as :: List RArg) (r :: List RArg) -> substRArgs c s as :~: r -> RVApp4 sig FSubstRArgs (encodeNat c) (encodeRepl s) (encodeRArgs as) (encodeRArgs r)
    RVSubstParamsKindD :: foreach (d :: Nat) (env :: List Arg) (k :: Kind) (r :: Kind) -> substParamsKindD d env k :~: r -> RVApp4 sig FSubstParamsKindD (encodeNat d) (encodeArgs env) (encodeKind k) (encodeKind r)
    RVSubstParamsD :: foreach (d :: Nat) (env :: List Arg) (t :: Ty) (r :: Ty) -> substParamsD d env t :~: r -> RVApp4 sig FSubstParamsD (encodeNat d) (encodeArgs env) (encodeTy t) (encodeTy r)
    RVSubstParamsListD :: foreach (d :: Nat) (env :: List Arg) (ts :: List Ty) (r :: List Ty) -> substParamsListD d env ts :~: r -> RVApp4 sig FSubstParamsListD (encodeNat d) (encodeArgs env) (encodeTys ts) (encodeTys r)
    RVSubstParamsED :: foreach (d :: Nat) (env :: List Arg) (e :: Expr) (r :: Expr) -> substParamsED d env e :~: r -> RVApp4 sig FSubstParamsED (encodeNat d) (encodeArgs env) (encodeExpr e) (encodeExpr r)
    RVSubstParamsEsD :: foreach (d :: Nat) (env :: List Arg) (es :: List Expr) (r :: List Expr) -> substParamsEsD d env es :~: r -> RVApp4 sig FSubstParamsEsD (encodeNat d) (encodeArgs env) (encodeExprs es) (encodeExprs r)
    RVMkRetFun :: foreach (vis :: RetVis) (a :: Ty) (b :: Ty) (r :: Ty) -> mkRetFun ModeP vis TMultMany a b :~: r -> RVApp4 sig FMkRetFun (encodeRetVis vis) (encodeTy a) (encodeTy b) (encodeTy r)
    RVGaltTy :: foreach (ss :: List Slot) (env :: List Arg) (r :: Ty) (out :: Ty) -> galtTy ss (slotManyMults ss) env r :~: out -> RVApp4 sig FGaltTy (encodeSlots ss) (encodeArgs env) (encodeTy r) (encodeTy out)

type RVApp5 :: Sig -> CoreFam -> LFObj -> LFObj -> LFObj -> LFObj -> LFObj -> Type
data RVApp5 sig f x1 x2 x3 x4 x5 where
    RVAltsOk :: foreach (g :: List Entry) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) -> AltsOk sig g TMultMany alts cs ts r -> RVApp5 sig FAltsOk (encodeCtx g) (encodeExprs alts) (encodeCons cs) (encodeTys ts) (encodeTy r)

type RVApp6 :: Sig -> CoreFam -> LFObj -> LFObj -> LFObj -> LFObj -> LFObj -> LFObj -> Type
data RVApp6 sig f x1 x2 x3 x4 x5 x6 where
    RVSlotsOk :: foreach (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) -> SlotsOk sig g slots xs kos es env -> RVApp6 sig FSlotsOk (encodeCtx g) (encodeSlots slots) (encodeTys xs) (encodeRArgs kos) (encodeExprs es) (encodeArgs env)

type RVApp8 :: Sig -> CoreFam -> LFObj -> LFObj -> LFObj -> LFObj -> LFObj -> LFObj -> LFObj -> LFObj -> Type
data RVApp8 sig f x1 x2 x3 x4 x5 x6 x7 x8 where
    RVAltsROk :: foreach (g :: List Entry) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) -> AltsROk sig g TMultMany alts cs ts i d j r -> RVApp8 sig FAltsROk (encodeCtx g) (encodeExprs alts) (encodeCons cs) (encodeTys ts) (encodeTy i) (encodeNat d) (encodeNat j) (encodeTy r)

type RVApp9 :: CoreFam -> LFObj -> LFObj -> LFObj -> LFObj -> LFObj -> LFObj -> LFObj -> LFObj -> LFObj -> Type
data RVApp9 f x1 x2 x3 x4 x5 x6 x7 x8 x9 where
    RVAltTy :: foreach (fs :: List Ty) (env :: List Arg) (i :: Ty) (d :: Nat) (j :: Nat) (ts :: List Ty) (r :: Ty) (acc :: List Ty) (out :: Ty) -> altTy (manyMults fs) fs env i d j ts r acc :~: out -> RVApp9 FAltTy (encodeTys fs) (encodeArgs env) (encodeTy i) (encodeNat d) (encodeNat j) (encodeTys ts) (encodeTy r) (encodeTys acc) (encodeTy out)

-- | One 'TMultMany' for each field slot in a constructor telescope.
slotManyMults :: List Slot -> List Ty
slotManyMults [] = []
slotManyMults (SEx _ : ss) = slotManyMults ss
slotManyMults (SEq _ : ss) = slotManyMults ss
slotManyMults (SEqR _ : ss) = slotManyMults ss
slotManyMults (SSizeOrd _ _ _ _ : ss) = slotManyMults ss
slotManyMults (SPrimField _ : ss) = slotManyMults ss
slotManyMults (SField _ _ : ss) = TMultMany : slotManyMults ss

-- | Declared field multiplicities extracted from a constructor telescope.
slotFieldMults :: List Slot -> List Ty
slotFieldMults [] = []
slotFieldMults (SEx _ : ss) = slotFieldMults ss
slotFieldMults (SEq _ : ss) = slotFieldMults ss
slotFieldMults (SEqR _ : ss) = slotFieldMults ss
slotFieldMults (SSizeOrd _ _ _ _ : ss) = slotFieldMults ss
slotFieldMults (SPrimField _ : ss) = slotFieldMults ss
slotFieldMults (SField mp _ : ss) = mp : slotFieldMults ss

-- | One 'TMultMany' for each field type in a list.
manyMults :: List Ty -> List Ty
manyMults [] = []
manyMults (_ : ts) = TMultMany : manyMults ts

-- | Reflected Core meaning of one verified LF object of family @fam@.
type ReflectedVal :: Sig -> LFObj -> LFFam -> Type
data ReflectedVal sig obj fam where
    RVPi :: ReflectedVal sig obj (LFPi a b)
    RV0 :: forall sig obj. foreach (f :: CoreFam) -> RVSort obj f -> ReflectedVal sig obj (LFCon (famNat f))
    RV1 :: forall sig obj x1. foreach (f :: CoreFam) -> RVApp1 f x1 -> ReflectedVal sig obj (LFApp (LFCon (famNat f)) x1)
    RV2 :: forall sig obj x1 x2. foreach (f :: CoreFam) -> RVApp2 sig f x1 x2 -> ReflectedVal sig obj (LFApp (LFApp (LFCon (famNat f)) x1) x2)
    RV3 :: forall sig obj x1 x2 x3. foreach (f :: CoreFam) -> RVApp3 sig f x1 x2 x3 -> ReflectedVal sig obj (LFApp (LFApp (LFApp (LFCon (famNat f)) x1) x2) x3)
    RV4 :: forall sig obj x1 x2 x3 x4. foreach (f :: CoreFam) -> RVApp4 sig f x1 x2 x3 x4 -> ReflectedVal sig obj (LFApp (LFApp (LFApp (LFApp (LFCon (famNat f)) x1) x2) x3) x4)
    RV5 :: forall sig obj x1 x2 x3 x4 x5. foreach (f :: CoreFam) -> RVApp5 sig f x1 x2 x3 x4 x5 -> ReflectedVal sig obj (LFApp (LFApp (LFApp (LFApp (LFApp (LFCon (famNat f)) x1) x2) x3) x4) x5)
    RV6 :: forall sig obj x1 x2 x3 x4 x5 x6. foreach (f :: CoreFam) -> RVApp6 sig f x1 x2 x3 x4 x5 x6 -> ReflectedVal sig obj (LFApp (LFApp (LFApp (LFApp (LFApp (LFApp (LFCon (famNat f)) x1) x2) x3) x4) x5) x6)
    RV8 :: forall sig obj x1 x2 x3 x4 x5 x6 x7 x8. foreach (f :: CoreFam) -> RVApp8 sig f x1 x2 x3 x4 x5 x6 x7 x8 -> ReflectedVal sig obj (LFApp (LFApp (LFApp (LFApp (LFApp (LFApp (LFApp (LFApp (LFCon (famNat f)) x1) x2) x3) x4) x5) x6) x7) x8)
    RV9 :: forall sig obj x1 x2 x3 x4 x5 x6 x7 x8 x9. foreach (f :: CoreFam) -> RVApp9 f x1 x2 x3 x4 x5 x6 x7 x8 x9 -> ReflectedVal sig obj (LFApp (LFApp (LFApp (LFApp (LFApp (LFApp (LFApp (LFApp (LFApp (LFCon (famNat f)) x1) x2) x3) x4) x5) x6) x7) x8) x9)

--------------------------------------------------------------------------------
-- Single-pass linear ReflectedTape and CheckCursor
--------------------------------------------------------------------------------

-- | Verified prefix tape storing each DAG node's reflected Core value ONCE.
type ReflectedTape :: Sig -> Nat -> List DagSlot -> Type
data ReflectedTape sig n tape where
    RTNil :: ReflectedTape sig Zero []
    RTCons ::
        DRefsBelow n (entryToDagObj entry) ->
        FamRefsBelow n fam ->
        ClosedObj (unfoldObj n rest (entryToDagObj entry)) ->
        ReflectedVal sig (unfoldObj n rest (entryToDagObj entry)) (unfoldFam n rest fam) ->
        ReflectedTape sig n rest ->
        ReflectedTape sig (Succ n) (MkDagSlot entry fam : rest)

-- | Extract 'TapeAcyclic' from 'ReflectedTape'.
reflectedTapeAcyclic :: ReflectedTape sig n tape -> TapeAcyclic n tape
reflectedTapeAcyclic RTNil = TANil
reflectedTapeAcyclic (RTCons drb _ _ _ rest) = TACons drb (reflectedTapeAcyclic rest)

-- | Result of looking up node @i@ in a 'ReflectedTape'.
type FoundReflected :: Sig -> Nat -> List DagSlot -> Nat -> DagFam -> Type
data FoundReflected sig n tape i fam where
    MkFoundReflected ::
        foreach (k :: Nat) ->
        LEInc k n ->
        FamRefsBelow k fam ->
        ClosedObj (unfoldObj n tape (DRef i)) ->
        ReflectedVal sig (unfoldObj n tape (DRef i)) (unfoldFam n tape fam) ->
        FoundReflected sig n tape i fam

-- | Look up node @i@ in a verified 'ReflectedTape', reusing its reflected value in O(1) sharing.
lookupReflectedTape ::
    foreach (sig :: Sig) (n :: Nat) (i :: Nat) (tape :: List DagSlot) (entry :: LFDagEntry) (fam :: DagFam) ->
    ReflectedTape sig n tape ->
    lookupDag n i tape :~: Just (MkDagSlot entry fam) ->
    FoundReflected sig n tape i fam
lookupReflectedTape _ _ _ [] _ _ RTNil eq = case eq of {}
lookupReflectedTape sig (Succ n) i (MkDagSlot e0 f0 : rest) entry fam (RTCons drb0 frb0 co0 rv0 rtRest) eq =
    case reveal (eqNat i n) of
        Reveal True eqB -> case eqB of
            Refl -> case eq of
                Refl -> case substDRefAboveFamInc n n (entryToDagObj entry) fam LEIncRefl frb0 of
                    Refl -> MkFoundReflected n (LEIncStep LEIncRefl) frb0 co0 rv0
        Reveal False eqB -> case eqB of
            Refl -> case lookupReflectedTape sig n i rest entry fam rtRest eq of
                MkFoundReflected k leK frbK coI rvI ->
                    case substDRefAboveFamInc k n (entryToDagObj e0) fam leK frbK of
                        Refl -> MkFoundReflected k (LEIncStep leK) frbK coI rvI

-- | Look up the 'ClosedObj' witness of node @i < n@ directly from 'ReflectedTape'.
lookupClosedRT ::
    foreach (sig :: Sig) (n :: Nat) (i :: Nat) (tape :: List DagSlot) ->
    ReflectedTape sig n tape ->
    LTNat i n ->
    ClosedObj (unfoldObj n tape (DRef i))
lookupClosedRT _ Zero _ [] RTNil lt = case lt of {}
lookupClosedRT sig (Succ n) i (MkDagSlot _ _ : rest) (RTCons _ _ co0 _ rtRest) lt =
    case reveal (eqNat i n) of
        Reveal True eqB -> case eqB of Refl -> co0
        Reveal False eqB -> case eqB of Refl -> lookupClosedRT sig n i rest rtRest (ltNotEq i n lt eqB)

-- | Structural unfolding commutation for substituting a DAG reference into a 'DagObj' (zero tape unrolling).
unfoldSubstDagObjRef ::
    foreach (sig :: Sig) (n :: Nat) (tape :: List DagSlot) (c :: Nat) (i :: Nat) (obj :: DagObj) ->
    ReflectedTape sig n tape ->
    DRefsBelow n obj ->
    unfoldObj n tape (substDagObj c (DRef i) obj) :~: substObj c (unfoldObj n tape (DRef i)) (unfoldObj n tape obj)
unfoldSubstDagObjRef _ n tape c _ (DVar x) _ DRBVar = case reveal (thick c x) of
    Reveal Nothing eqT -> case eqT of
        Refl -> case unfoldObjVar n tape x of Refl -> Refl
    Reveal (Just y) eqT -> case eqT of
        Refl -> case unfoldObjVar n tape x of
            Refl -> case unfoldObjVar n tape y of Refl -> Refl
unfoldSubstDagObjRef sig n tape c i (DRef j) rt (DRBRef ltJ) =
    case substClosedObjErased @c @(unfoldObj n tape (DRef i)) (lookupClosedRT sig n j tape rt ltJ) of
        Refl -> Refl
unfoldSubstDagObjRef _ n tape _ _ (DCon k) _ DRBCon =
    case unfoldObjCon n tape k of Refl -> Refl
unfoldSubstDagObjRef sig n tape c i (DApp f a) rt (DRBApp df da) =
    case unfoldObjApp n tape (substDagObj c (DRef i) f) (substDagObj c (DRef i) a) of
        Refl -> case unfoldObjApp n tape f a of
            Refl -> case unfoldSubstDagObjRef sig n tape c i f rt df of
                Refl -> case unfoldSubstDagObjRef sig n tape c i a rt da of Refl -> Refl

unfoldSubstDagObjSkip ::
    forall (v :: LFObj).
    foreach (sig :: Sig) (n :: Nat) (tape :: List DagSlot) (c :: Nat) (i :: Nat) (obj :: DagObj) ->
    ReflectedTape sig n tape ->
    DRefsBelow n obj ->
    varOccursDagObj c obj :~: False ->
    unfoldObj n tape (substDagObj c (DRef i) obj) :~: substObj c v (unfoldObj n tape obj)
unfoldSubstDagObjSkip _ n tape c _ (DVar x) _ DRBVar eq = case reveal (thick c x) of
    Reveal Nothing eqT -> thickNeqJust c x eq eqT
    Reveal (Just y) eqT -> case eqT of
        Refl -> case unfoldObjVar n tape x of
            Refl -> case unfoldObjVar n tape y of Refl -> Refl
unfoldSubstDagObjSkip sig n tape c _ (DRef j) rt (DRBRef ltJ) _ =
    case substClosedObjErased @c @v (lookupClosedRT sig n j tape rt ltJ) of Refl -> Refl
unfoldSubstDagObjSkip _ n tape _ _ (DCon k) _ DRBCon _ =
    case unfoldObjCon n tape k of Refl -> Refl
unfoldSubstDagObjSkip sig n tape c i (DApp f a) rt (DRBApp df da) eq =
    case orBoolFalse (varOccursDagObj c f) (varOccursDagObj c a) eq of
        Both eqF eqA ->
            case unfoldObjApp n tape (substDagObj c (DRef i) f) (substDagObj c (DRef i) a) of
                Refl -> case unfoldObjApp n tape f a of
                    Refl -> case unfoldSubstDagObjSkip @v sig n tape c i f rt df eqF of
                        Refl -> case unfoldSubstDagObjSkip @v sig n tape c i a rt da eqA of Refl -> Refl

{- | Non-dependent fast path for 'unfoldSubstDagFamRef': when variable @c@ does
not occur in @fam@ (every proof premise @lpi@), @ClosedObj@ of the proof node
@i@ is never inspected or traversed.
-}
unfoldSubstDagFamSkip ::
    forall (v :: LFObj).
    foreach (sig :: Sig) (n :: Nat) (tape :: List DagSlot) (c :: Nat) (i :: Nat) (fam :: DagFam) ->
    ReflectedTape sig n tape ->
    FamRefsBelow n fam ->
    varOccursDagFam c fam :~: False ->
    unfoldFam n tape (substDagFam c (DRef i) fam) :~: substFam c v (unfoldFam n tape fam)
unfoldSubstDagFamSkip _ n tape _ _ (DFCon k) _ FRBCon _ =
    case unfoldFamCon n tape k of Refl -> Refl
unfoldSubstDagFamSkip sig n tape c i (DFPi a b) rt (FRBPi da db) eq =
    case orBoolFalse (varOccursDagFam c a) (varOccursDagFam (Succ c) b) eq of
        Both eqA eqB ->
            case unfoldFamPi n tape (substDagFam c (DRef i) a) (substDagFam (Succ c) (DRef i) b) of
                Refl -> case unfoldFamPi n tape a b of
                    Refl -> case unfoldSubstDagFamSkip @v sig n tape c i a rt da eqA of
                        Refl -> case unfoldSubstDagFamSkip @(shiftObj Zero v) sig n tape (Succ c) i b rt db eqB of Refl -> Refl
unfoldSubstDagFamSkip sig n tape c i (DFApp a m) rt (FRBApp da dm) eq =
    case orBoolFalse (varOccursDagFam c a) (varOccursDagObj c m) eq of
        Both eqA eqM ->
            case unfoldFamApp n tape (substDagFam c (DRef i) a) (substDagObj c (DRef i) m) of
                Refl -> case unfoldFamApp n tape a m of
                    Refl -> case unfoldSubstDagFamSkip @v sig n tape c i a rt da eqA of
                        Refl -> case unfoldSubstDagObjSkip @v sig n tape c i m rt dm eqM of Refl -> Refl

-- | Structural unfolding commutation for substituting a DAG reference into a 'DagFam' (zero tape unrolling).
unfoldSubstDagFamRef ::
    foreach (sig :: Sig) (n :: Nat) (tape :: List DagSlot) (c :: Nat) (i :: Nat) (fam :: DagFam) ->
    ReflectedTape sig n tape ->
    (shiftObj Zero (unfoldObj n tape (DRef i)) :~: unfoldObj n tape (DRef i)) ->
    FamRefsBelow n fam ->
    unfoldFam n tape (substDagFam c (DRef i) fam) :~: substFam c (unfoldObj n tape (DRef i)) (unfoldFam n tape fam)
unfoldSubstDagFamRef _ n tape _ _ (DFCon k) _ _ FRBCon =
    case unfoldFamCon n tape k of Refl -> Refl
unfoldSubstDagFamRef sig n tape c i (DFPi a b) rt eqShI (FRBPi da db) =
    case unfoldFamPi n tape (substDagFam c (DRef i) a) (substDagFam (Succ c) (DRef i) b) of
        Refl -> case unfoldFamPi n tape a b of
            Refl -> case unfoldSubstDagFamRef sig n tape c i a rt eqShI da of
                Refl -> case eqShI of
                    Refl -> case unfoldSubstDagFamRef sig n tape (Succ c) i b rt eqShI db of Refl -> Refl
unfoldSubstDagFamRef sig n tape c i (DFApp a m) rt eqShI (FRBApp da dm) =
    case unfoldFamApp n tape (substDagFam c (DRef i) a) (substDagObj c (DRef i) m) of
        Refl -> case unfoldFamApp n tape a m of
            Refl -> case unfoldSubstDagFamRef sig n tape c i a rt eqShI da of
                Refl -> case unfoldSubstDagObjRef sig n tape c i m rt dm of Refl -> Refl

-- | Final reflected result of checking one 'LFDagEntry' (for 'RTCons').
type ReflectedEntryRes :: Sig -> Nat -> List DagSlot -> DagObj -> DagFam -> Type
data ReflectedEntryRes sig n tape finalSpine outFam where
    MkReflectedEntryRes ::
        DRefsBelow n finalSpine ->
        FamRefsBelow n outFam ->
        ClosedObj (unfoldObj n tape finalSpine) ->
        ReflectedVal sig (unfoldObj n tape finalSpine) (unfoldFam n tape outFam) ->
        ReflectedEntryRes sig n tape finalSpine outFam

-- | Cursor walking the remaining arguments of one 'DagApp' against its 'coreSig' rule type.
type CheckCursor :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data CheckCursor sig n tape rawFam env spine finalSpine outFam where
    MkCursor ::
        foreach (sig :: Sig) (n :: Nat) (tape :: List DagSlot) (rawFam :: LFFam) (env :: List LFObj) (spine :: DagObj) (finalSpine :: DagObj) (outFam :: DagFam) (curFam :: DagFam) (remArgs :: List Nat) ->
        ReflectedTape sig n tape ->
        DRefsBelow n spine ->
        FamRefsBelow n curFam ->
        ClosedObj (unfoldObj n tape spine) ->
        AllClosed env ->
        FOFam rawFam ->
        dagAppSpineAcc spine remArgs :~: finalSpine ->
        unfoldFam n tape curFam :~: substListFam Zero env rawFam ->
        checkDagArgs n tape curFam remArgs :~: Just outFam ->
        CheckCursor sig n tape rawFam env spine finalSpine outFam

-- | Witness that an 'LFFam' is not an 'LFPi'.
type NonPiFam :: LFFam -> Type
data NonPiFam fam where
    NPCon :: NonPiFam (LFCon c)
    NPApp :: NonPiFam (LFApp a m)

-- | Result of consuming one Pi binder from a 'CheckCursor'.
type StepCursorRes :: Sig -> Nat -> List DagSlot -> LFFam -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data StepCursorRes sig n tape dom cod env spine finalSpine outFam where
    StepDonePi ::
        ReflectedEntryRes sig n tape finalSpine outFam ->
        StepCursorRes sig n tape dom cod env spine finalSpine outFam
    StepArg ::
        foreach (u :: LFObj) (spine1 :: DagObj) ->
        ReflectedVal sig u (substListFam Zero env dom) ->
        ClosedObj u ->
        unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) u ->
        CheckCursor sig n tape cod (u : env) spine1 finalSpine outFam ->
        StepCursorRes sig n tape dom cod env spine finalSpine outFam

stepCursorEq ::
    foreach (sig :: Sig) (n :: Nat) (tape :: List DagSlot) (dom :: LFFam) (cod :: LFFam) (env :: List LFObj) (spine :: DagObj) (finalSpine :: DagObj) (outFam :: DagFam) (dDom :: DagFam) (dCod :: DagFam) (i :: Nat) (rest :: List Nat) (eI :: LFDagEntry) (tyI :: DagFam) (ok :: Bool) ->
    ReflectedTape sig n tape ->
    DRefsBelow n spine ->
    FamRefsBelow n dCod ->
    ClosedObj (unfoldObj n tape spine) ->
    AllClosed env ->
    FOFam cod ->
    dagAppSpineAcc spine (i : rest) :~: finalSpine ->
    unfoldFam n tape (DFPi dDom dCod) :~: substListFam Zero env (LFPi dom cod) ->
    lookupDag n i tape :~: Just (MkDagSlot eI tyI) ->
    eqDagFam (eqDagFuel n tyI dDom) n tape tyI dDom :~: ok ->
    checkDagArgsCheck n tape dCod i rest ok :~: Just outFam ->
    StepCursorRes sig n tape dom cod env spine finalSpine outFam
stepCursorEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ False _ _ _ _ _ _ _ _ _ _ eq = case eq of {}
stepCursorEq sig n tape dom cod env spine finalSpine outFam dDom dCod i rest eI tyI True rt drb frbCod coSp acEnv foCod eqFin eqPi eqL eqEq eqRest =
    let ta = reflectedTapeAcyclic rt
        fuel = eqDagFuel n tyI dDom
     in case lookupReflectedTape sig n i tape eI tyI rt eqL of
            MkFoundReflected _ _ _ coU rvU ->
                case eqDagFamSound fuel n tape tyI dDom ta eqEq of
                    Refl -> case unfoldFamPi n tape dDom dCod of
                        Refl -> case eqPi of
                            Refl ->
                                let ltI = lookupDagLT n i tape (MkDagSlot eI tyI) eqL
                                    drbRef = DRBRef ltI
                                    eqSp1 = unfoldObjApp n tape spine (DRef i)
                                    coSp1 :: ClosedObj (unfoldObj n tape (DApp spine (DRef i)))
                                    coSp1 = case eqSp1 of Refl -> COApp coSp coU
                                    eqShU = shiftClosedObjErased @Zero coU
                                    eqUnfSub ::
                                        unfoldFam n tape (substDagFam Zero (DRef i) dCod)
                                            :~: substFam Zero (unfoldObj n tape (DRef i)) (unfoldFam n tape dCod)
                                    eqUnfSub = case reveal (varOccursDagFam Zero dCod) of
                                        Reveal False eqSk ->
                                            unfoldSubstDagFamSkip @(unfoldObj n tape (DRef i)) sig n tape Zero i dCod rt frbCod eqSk
                                        Reveal True _ ->
                                            unfoldSubstDagFamRef sig n tape Zero i dCod rt eqShU frbCod
                                    eqAppSub ::
                                        substFam Zero (unfoldObj n tape (DRef i)) (substListFam (Succ Zero) env cod)
                                            :~: substListFam Zero (unfoldObj n tape (DRef i) : env) cod
                                    eqAppSub = case reveal (varOccursFam Zero cod) of
                                        Reveal False eqSk ->
                                            substFamAppendSkip @(unfoldObj n tape (DRef i)) @(unfoldObj n tape (DRef i)) @env Zero cod acEnv foCod eqSk
                                        Reveal True _ ->
                                            substFamAppend @(unfoldObj n tape (DRef i)) @env Zero cod eqShU acEnv foCod
                                    eqNextFam ::
                                        unfoldFam n tape (substDagFam Zero (DRef i) dCod)
                                            :~: substListFam Zero (unfoldObj n tape (DRef i) : env) cod
                                    eqNextFam = case eqUnfSub of Refl -> eqAppSub
                                 in StepArg
                                        (unfoldObj n tape (DRef i))
                                        (DApp spine (DRef i))
                                        rvU
                                        coU
                                        eqSp1
                                        ( MkCursor
                                            sig
                                            n
                                            tape
                                            cod
                                            (unfoldObj n tape (DRef i) : env)
                                            (DApp spine (DRef i))
                                            finalSpine
                                            outFam
                                            (substDagFam Zero (DRef i) dCod)
                                            rest
                                            rt
                                            (DRBApp drb drbRef)
                                            (substDRBFam Zero (DRef i) dCod drbRef frbCod)
                                            coSp1
                                            (ACCons coU acEnv)
                                            foCod
                                            eqFin
                                            eqNextFam
                                            eqRest
                                        )

-- | Consume one 'LFPi' argument from a 'CheckCursor' (or finish immediately with 'RVPi' if under-applied).
stepCursor ::
    CheckCursor sig n tape (LFPi dom cod) env spine finalSpine outFam ->
    StepCursorRes sig n tape dom cod env spine finalSpine outFam
stepCursor (MkCursor _ _ _ _ _ _ _ _ curFam [] _ drb frb coSp _ _ Refl eqCur Refl) =
    case eqCur of
        Refl -> StepDonePi (MkReflectedEntryRes drb frb coSp RVPi)
stepCursor (MkCursor _ _ _ _ _ _ _ _ (DFCon _) (_ : _) _ _ _ _ _ _ _ _ eq) = case eq of {}
stepCursor (MkCursor _ _ _ _ _ _ _ _ (DFApp _ _) (_ : _) _ _ _ _ _ _ _ _ eq) = case eq of {}
stepCursor (MkCursor sig n tape (LFPi dom cod) env spine finalSpine outFam (DFPi dDom dCod) (i : rest) rt drb (FRBPi _ frbCod) coSp acEnv (FOFPi _ foCod) eqFin eqPi eq) =
    case reveal (lookupDag n i tape) of
        Reveal Nothing eqL -> case eqL of Refl -> case eq of {}
        Reveal (Just (MkDagSlot eI tyI)) eqL -> case eqL of
            Refl ->
                stepCursorEq
                    sig
                    n
                    tape
                    dom
                    cod
                    env
                    spine
                    finalSpine
                    outFam
                    dDom
                    dCod
                    i
                    rest
                    eI
                    tyI
                    (eqDagFam (eqDagFuel n tyI dDom) n tape tyI dDom)
                    rt
                    drb
                    frbCod
                    coSp
                    acEnv
                    foCod
                    eqFin
                    eqPi
                    eqL
                    Refl
                    eq

-- | Close a 'CheckCursor' at an atomic conclusion family (proves @remArgs == []@).
finishCursor ::
    NonPiFam rawFam ->
    substListFam Zero env rawFam :~: targetFam ->
    CheckCursor sig n tape rawFam env spine finalSpine outFam ->
    ReflectedVal sig (unfoldObj n tape spine) targetFam ->
    ReflectedEntryRes sig n tape finalSpine outFam
finishCursor _ eqT (MkCursor _ _ _ _ _ _ _ _ _ [] _ drb frb coSp _ _ Refl eqCur Refl) rv =
    case eqT of
        Refl -> case eqCur of
            Refl -> MkReflectedEntryRes drb frb coSp rv
finishCursor _ _ (MkCursor _ _ _ _ _ _ _ _ (DFCon _) (_ : _) _ _ _ _ _ _ _ _ eq) _ = case eq of {}
finishCursor _ _ (MkCursor _ _ _ _ _ _ _ _ (DFApp _ _) (_ : _) _ _ _ _ _ _ _ _ eq) _ = case eq of {}
finishCursor np _ (MkCursor _ n tape _ _ _ _ _ (DFPi a b) (_ : _) _ _ _ _ _ _ _ eqCur _) _ =
    case unfoldFamPi n tape a b of
        Refl -> case np of
            NPCon -> case eqCur of {}
            NPApp -> case eqCur of {}

--------------------------------------------------------------------------------
-- Typed non-CPS pop helpers for all 28 syntax sorts
--------------------------------------------------------------------------------

type PopNatRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopNatRes sig n tape cod env spine finalSpine outFam where
    PopNatPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopNatRes sig n tape cod env spine finalSpine outFam
    PopNatOk :: foreach (x :: Nat) (spine1 :: DagObj) -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeNat x) -> CheckCursor sig n tape cod (encodeNat x : env) spine1 finalSpine outFam -> PopNatRes sig n tape cod env spine finalSpine outFam
popNat :: CheckCursor sig n tape (LFPi (famCon FNat) cod) env spine finalSpine outFam -> PopNatRes sig n tape cod env spine finalSpine outFam
popNat cur = case stepCursor cur of
    StepDonePi res -> PopNatPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FNat Refl of
            Refl -> case v of
                RVNat x Refl -> PopNatOk x sp1 eqSp cur1

type PopMayNatRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopMayNatRes sig n tape cod env spine finalSpine outFam where
    PopMayNatPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopMayNatRes sig n tape cod env spine finalSpine outFam
    PopMayNatOk :: foreach (x :: Maybe Nat) (spine1 :: DagObj) -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeMayNat x) -> CheckCursor sig n tape cod (encodeMayNat x : env) spine1 finalSpine outFam -> PopMayNatRes sig n tape cod env spine finalSpine outFam
popMayNat :: CheckCursor sig n tape (LFPi (famCon FMayNat) cod) env spine finalSpine outFam -> PopMayNatRes sig n tape cod env spine finalSpine outFam
popMayNat cur = case stepCursor cur of
    StepDonePi res -> PopMayNatPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FMayNat Refl of
            Refl -> case v of
                RVMayNat x Refl -> PopMayNatOk x sp1 eqSp cur1

type PopBoolRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopBoolRes sig n tape cod env spine finalSpine outFam where
    PopBoolPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopBoolRes sig n tape cod env spine finalSpine outFam
    PopBoolOk :: foreach (x :: Bool) (spine1 :: DagObj) -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeBool x) -> CheckCursor sig n tape cod (encodeBool x : env) spine1 finalSpine outFam -> PopBoolRes sig n tape cod env spine finalSpine outFam
popBool :: CheckCursor sig n tape (LFPi (famCon FBool) cod) env spine finalSpine outFam -> PopBoolRes sig n tape cod env spine finalSpine outFam
popBool cur = case stepCursor cur of
    StepDonePi res -> PopBoolPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FBool Refl of
            Refl -> case v of
                RVBool x Refl -> PopBoolOk x sp1 eqSp cur1

type PopMatchFlagRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopMatchFlagRes sig n tape cod env spine finalSpine outFam where
    PopMatchFlagPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopMatchFlagRes sig n tape cod env spine finalSpine outFam
    PopMatchFlagOk :: foreach (x :: MatchFlag) (spine1 :: DagObj) -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeMatchFlag x) -> CheckCursor sig n tape cod (encodeMatchFlag x : env) spine1 finalSpine outFam -> PopMatchFlagRes sig n tape cod env spine finalSpine outFam
popMatchFlag :: CheckCursor sig n tape (LFPi (famCon FMatchFlag) cod) env spine finalSpine outFam -> PopMatchFlagRes sig n tape cod env spine finalSpine outFam
popMatchFlag cur = case stepCursor cur of
    StepDonePi res -> PopMatchFlagPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FMatchFlag Refl of
            Refl -> case v of
                RVMatchFlag x Refl -> PopMatchFlagOk x sp1 eqSp cur1

type PopRetVisRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopRetVisRes sig n tape cod env spine finalSpine outFam where
    PopRetVisPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopRetVisRes sig n tape cod env spine finalSpine outFam
    PopRetVisOk :: foreach (x :: RetVis) (spine1 :: DagObj) -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeRetVis x) -> CheckCursor sig n tape cod (encodeRetVis x : env) spine1 finalSpine outFam -> PopRetVisRes sig n tape cod env spine finalSpine outFam
popRetVis :: CheckCursor sig n tape (LFPi (famCon FRetVis) cod) env spine finalSpine outFam -> PopRetVisRes sig n tape cod env spine finalSpine outFam
popRetVis cur = case stepCursor cur of
    StepDonePi res -> PopRetVisPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FRetVis Refl of
            Refl -> case v of
                RVRetVis x Refl -> PopRetVisOk x sp1 eqSp cur1

type PopSlotTagRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopSlotTagRes sig n tape cod env spine finalSpine outFam where
    PopSlotTagPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopSlotTagRes sig n tape cod env spine finalSpine outFam
    PopSlotTagOk :: foreach (x :: SlotTag) (spine1 :: DagObj) -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeSlotTag x) -> CheckCursor sig n tape cod (encodeSlotTag x : env) spine1 finalSpine outFam -> PopSlotTagRes sig n tape cod env spine finalSpine outFam
popSlotTag :: CheckCursor sig n tape (LFPi (famCon FSlotTag) cod) env spine finalSpine outFam -> PopSlotTagRes sig n tape cod env spine finalSpine outFam
popSlotTag cur = case stepCursor cur of
    StepDonePi res -> PopSlotTagPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FSlotTag Refl of
            Refl -> case v of
                RVSlotTag x Refl -> PopSlotTagOk x sp1 eqSp cur1

type PopSlotTagsRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopSlotTagsRes sig n tape cod env spine finalSpine outFam where
    PopSlotTagsPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopSlotTagsRes sig n tape cod env spine finalSpine outFam
    PopSlotTagsOk :: foreach (x :: List SlotTag) (spine1 :: DagObj) -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeSlotTags x) -> CheckCursor sig n tape cod (encodeSlotTags x : env) spine1 finalSpine outFam -> PopSlotTagsRes sig n tape cod env spine finalSpine outFam
popSlotTags :: CheckCursor sig n tape (LFPi (famCon FSlotTags) cod) env spine finalSpine outFam -> PopSlotTagsRes sig n tape cod env spine finalSpine outFam
popSlotTags cur = case stepCursor cur of
    StepDonePi res -> PopSlotTagsPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FSlotTags Refl of
            Refl -> case v of
                RVSlotTags x Refl -> PopSlotTagsOk x sp1 eqSp cur1

type PopKindRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopKindRes sig n tape cod env spine finalSpine outFam where
    PopKindPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopKindRes sig n tape cod env spine finalSpine outFam
    PopKindOk :: foreach (x :: Kind) (spine1 :: DagObj) -> SupKind x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeKind x) -> CheckCursor sig n tape cod (encodeKind x : env) spine1 finalSpine outFam -> PopKindRes sig n tape cod env spine finalSpine outFam
popKind :: CheckCursor sig n tape (LFPi (famCon FKind) cod) env spine finalSpine outFam -> PopKindRes sig n tape cod env spine finalSpine outFam
popKind cur = case stepCursor cur of
    StepDonePi res -> PopKindPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FKind Refl of
            Refl -> case v of
                RVKind x sx Refl -> PopKindOk x sp1 sx eqSp cur1

type PopKindsRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopKindsRes sig n tape cod env spine finalSpine outFam where
    PopKindsPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopKindsRes sig n tape cod env spine finalSpine outFam
    PopKindsOk :: foreach (x :: List Kind) (spine1 :: DagObj) -> SupKinds x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeKinds x) -> CheckCursor sig n tape cod (encodeKinds x : env) spine1 finalSpine outFam -> PopKindsRes sig n tape cod env spine finalSpine outFam
popKinds :: CheckCursor sig n tape (LFPi (famCon FKinds) cod) env spine finalSpine outFam -> PopKindsRes sig n tape cod env spine finalSpine outFam
popKinds cur = case stepCursor cur of
    StepDonePi res -> PopKindsPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FKinds Refl of
            Refl -> case v of
                RVKinds x sx Refl -> PopKindsOk x sp1 sx eqSp cur1

type PopTyRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopTyRes sig n tape cod env spine finalSpine outFam where
    PopTyPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopTyRes sig n tape cod env spine finalSpine outFam
    PopTyOk :: foreach (x :: Ty) (spine1 :: DagObj) -> SupTy x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeTy x) -> CheckCursor sig n tape cod (encodeTy x : env) spine1 finalSpine outFam -> PopTyRes sig n tape cod env spine finalSpine outFam
popTy :: CheckCursor sig n tape (LFPi (famCon FTy) cod) env spine finalSpine outFam -> PopTyRes sig n tape cod env spine finalSpine outFam
popTy cur = case stepCursor cur of
    StepDonePi res -> PopTyPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FTy Refl of
            Refl -> case v of
                RVTy x sx Refl -> PopTyOk x sp1 sx eqSp cur1

type PopTysRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopTysRes sig n tape cod env spine finalSpine outFam where
    PopTysPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopTysRes sig n tape cod env spine finalSpine outFam
    PopTysOk :: foreach (x :: List Ty) (spine1 :: DagObj) -> SupTys x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeTys x) -> CheckCursor sig n tape cod (encodeTys x : env) spine1 finalSpine outFam -> PopTysRes sig n tape cod env spine finalSpine outFam
popTys :: CheckCursor sig n tape (LFPi (famCon FTys) cod) env spine finalSpine outFam -> PopTysRes sig n tape cod env spine finalSpine outFam
popTys cur = case stepCursor cur of
    StepDonePi res -> PopTysPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FTys Refl of
            Refl -> case v of
                RVTys x sx Refl -> PopTysOk x sp1 sx eqSp cur1

type PopCoRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopCoRes sig n tape cod env spine finalSpine outFam where
    PopCoPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopCoRes sig n tape cod env spine finalSpine outFam
    PopCoOk :: foreach (x :: Co) (spine1 :: DagObj) -> SupCo x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeCo x) -> CheckCursor sig n tape cod (encodeCo x : env) spine1 finalSpine outFam -> PopCoRes sig n tape cod env spine finalSpine outFam
popCo :: CheckCursor sig n tape (LFPi (famCon FCo) cod) env spine finalSpine outFam -> PopCoRes sig n tape cod env spine finalSpine outFam
popCo cur = case stepCursor cur of
    StepDonePi res -> PopCoPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FCo Refl of
            Refl -> case v of
                RVCo x sx Refl -> PopCoOk x sp1 sx eqSp cur1

type PopCosRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopCosRes sig n tape cod env spine finalSpine outFam where
    PopCosPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopCosRes sig n tape cod env spine finalSpine outFam
    PopCosOk :: foreach (x :: List Co) (spine1 :: DagObj) -> SupCos x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeCos x) -> CheckCursor sig n tape cod (encodeCos x : env) spine1 finalSpine outFam -> PopCosRes sig n tape cod env spine finalSpine outFam
popCos :: CheckCursor sig n tape (LFPi (famCon FCos) cod) env spine finalSpine outFam -> PopCosRes sig n tape cod env spine finalSpine outFam
popCos cur = case stepCursor cur of
    StepDonePi res -> PopCosPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FCos Refl of
            Refl -> case v of
                RVCos x sx Refl -> PopCosOk x sp1 sx eqSp cur1

type PopRCoRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopRCoRes sig n tape cod env spine finalSpine outFam where
    PopRCoPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopRCoRes sig n tape cod env spine finalSpine outFam
    PopRCoOk :: foreach (x :: RCo) (spine1 :: DagObj) -> SupRCo x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeRCo x) -> CheckCursor sig n tape cod (encodeRCo x : env) spine1 finalSpine outFam -> PopRCoRes sig n tape cod env spine finalSpine outFam
popRCo :: CheckCursor sig n tape (LFPi (famCon FRCo) cod) env spine finalSpine outFam -> PopRCoRes sig n tape cod env spine finalSpine outFam
popRCo cur = case stepCursor cur of
    StepDonePi res -> PopRCoPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FRCo Refl of
            Refl -> case v of
                RVRCo x sx Refl -> PopRCoOk x sp1 sx eqSp cur1

type PopRArgRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopRArgRes sig n tape cod env spine finalSpine outFam where
    PopRArgPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopRArgRes sig n tape cod env spine finalSpine outFam
    PopRArgOk :: foreach (x :: RArg) (spine1 :: DagObj) -> SupRArg x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeRArg x) -> CheckCursor sig n tape cod (encodeRArg x : env) spine1 finalSpine outFam -> PopRArgRes sig n tape cod env spine finalSpine outFam
popRArg :: CheckCursor sig n tape (LFPi (famCon FRArg) cod) env spine finalSpine outFam -> PopRArgRes sig n tape cod env spine finalSpine outFam
popRArg cur = case stepCursor cur of
    StepDonePi res -> PopRArgPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FRArg Refl of
            Refl -> case v of
                RVRArg x sx Refl -> PopRArgOk x sp1 sx eqSp cur1

type PopRArgsRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopRArgsRes sig n tape cod env spine finalSpine outFam where
    PopRArgsPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopRArgsRes sig n tape cod env spine finalSpine outFam
    PopRArgsOk :: foreach (x :: List RArg) (spine1 :: DagObj) -> SupRArgs x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeRArgs x) -> CheckCursor sig n tape cod (encodeRArgs x : env) spine1 finalSpine outFam -> PopRArgsRes sig n tape cod env spine finalSpine outFam
popRArgs :: CheckCursor sig n tape (LFPi (famCon FRArgs) cod) env spine finalSpine outFam -> PopRArgsRes sig n tape cod env spine finalSpine outFam
popRArgs cur = case stepCursor cur of
    StepDonePi res -> PopRArgsPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FRArgs Refl of
            Refl -> case v of
                RVRArgs x sx Refl -> PopRArgsOk x sp1 sx eqSp cur1

type PopExprRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopExprRes sig n tape cod env spine finalSpine outFam where
    PopExprPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopExprRes sig n tape cod env spine finalSpine outFam
    PopExprOk :: foreach (x :: Expr) (spine1 :: DagObj) -> SupExpr x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeExpr x) -> CheckCursor sig n tape cod (encodeExpr x : env) spine1 finalSpine outFam -> PopExprRes sig n tape cod env spine finalSpine outFam
popExpr :: CheckCursor sig n tape (LFPi (famCon FExpr) cod) env spine finalSpine outFam -> PopExprRes sig n tape cod env spine finalSpine outFam
popExpr cur = case stepCursor cur of
    StepDonePi res -> PopExprPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FExpr Refl of
            Refl -> case v of
                RVExpr x sx Refl -> PopExprOk x sp1 sx eqSp cur1

type PopExprsRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopExprsRes sig n tape cod env spine finalSpine outFam where
    PopExprsPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopExprsRes sig n tape cod env spine finalSpine outFam
    PopExprsOk :: foreach (x :: List Expr) (spine1 :: DagObj) -> SupExprs x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeExprs x) -> CheckCursor sig n tape cod (encodeExprs x : env) spine1 finalSpine outFam -> PopExprsRes sig n tape cod env spine finalSpine outFam
popExprs :: CheckCursor sig n tape (LFPi (famCon FExprs) cod) env spine finalSpine outFam -> PopExprsRes sig n tape cod env spine finalSpine outFam
popExprs cur = case stepCursor cur of
    StepDonePi res -> PopExprsPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FExprs Refl of
            Refl -> case v of
                RVExprs x sx Refl -> PopExprsOk x sp1 sx eqSp cur1

type PopReplRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopReplRes sig n tape cod env spine finalSpine outFam where
    PopReplPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopReplRes sig n tape cod env spine finalSpine outFam
    PopReplOk :: foreach (x :: Repl) (spine1 :: DagObj) -> SupRepl x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeRepl x) -> CheckCursor sig n tape cod (encodeRepl x : env) spine1 finalSpine outFam -> PopReplRes sig n tape cod env spine finalSpine outFam
popRepl :: CheckCursor sig n tape (LFPi (famCon FRepl) cod) env spine finalSpine outFam -> PopReplRes sig n tape cod env spine finalSpine outFam
popRepl cur = case stepCursor cur of
    StepDonePi res -> PopReplPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FRepl Refl of
            Refl -> case v of
                RVRepl x sx Refl -> PopReplOk x sp1 sx eqSp cur1

type PopArgRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopArgRes sig n tape cod env spine finalSpine outFam where
    PopArgPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopArgRes sig n tape cod env spine finalSpine outFam
    PopArgOk :: foreach (x :: Arg) (spine1 :: DagObj) -> SupArg x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeArg x) -> CheckCursor sig n tape cod (encodeArg x : env) spine1 finalSpine outFam -> PopArgRes sig n tape cod env spine finalSpine outFam
popArg :: CheckCursor sig n tape (LFPi (famCon FArg) cod) env spine finalSpine outFam -> PopArgRes sig n tape cod env spine finalSpine outFam
popArg cur = case stepCursor cur of
    StepDonePi res -> PopArgPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FArg Refl of
            Refl -> case v of
                RVArg x sx Refl -> PopArgOk x sp1 sx eqSp cur1

type PopArgsRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopArgsRes sig n tape cod env spine finalSpine outFam where
    PopArgsPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopArgsRes sig n tape cod env spine finalSpine outFam
    PopArgsOk :: foreach (x :: List Arg) (spine1 :: DagObj) -> SupArgs x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeArgs x) -> CheckCursor sig n tape cod (encodeArgs x : env) spine1 finalSpine outFam -> PopArgsRes sig n tape cod env spine finalSpine outFam
popArgs :: CheckCursor sig n tape (LFPi (famCon FArgs) cod) env spine finalSpine outFam -> PopArgsRes sig n tape cod env spine finalSpine outFam
popArgs cur = case stepCursor cur of
    StepDonePi res -> PopArgsPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FArgs Refl of
            Refl -> case v of
                RVArgs x sx Refl -> PopArgsOk x sp1 sx eqSp cur1

type PopEntryRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopEntryRes sig n tape cod env spine finalSpine outFam where
    PopEntryPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopEntryRes sig n tape cod env spine finalSpine outFam
    PopEntryOk :: foreach (x :: Entry) (spine1 :: DagObj) -> SupEntry x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeEntry x) -> CheckCursor sig n tape cod (encodeEntry x : env) spine1 finalSpine outFam -> PopEntryRes sig n tape cod env spine finalSpine outFam
popEntry :: CheckCursor sig n tape (LFPi (famCon FEntry) cod) env spine finalSpine outFam -> PopEntryRes sig n tape cod env spine finalSpine outFam
popEntry cur = case stepCursor cur of
    StepDonePi res -> PopEntryPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FEntry Refl of
            Refl -> case v of
                RVEntry x sx Refl -> PopEntryOk x sp1 sx eqSp cur1

type PopCtxRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopCtxRes sig n tape cod env spine finalSpine outFam where
    PopCtxPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopCtxRes sig n tape cod env spine finalSpine outFam
    PopCtxOk :: foreach (x :: List Entry) (spine1 :: DagObj) -> SupCtx x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeCtx x) -> CheckCursor sig n tape cod (encodeCtx x : env) spine1 finalSpine outFam -> PopCtxRes sig n tape cod env spine finalSpine outFam
popCtx :: CheckCursor sig n tape (LFPi (famCon FCtx) cod) env spine finalSpine outFam -> PopCtxRes sig n tape cod env spine finalSpine outFam
popCtx cur = case stepCursor cur of
    StepDonePi res -> PopCtxPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FCtx Refl of
            Refl -> case v of
                RVCtx x sx Refl -> PopCtxOk x sp1 sx eqSp cur1

type PopSlotRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopSlotRes sig n tape cod env spine finalSpine outFam where
    PopSlotPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopSlotRes sig n tape cod env spine finalSpine outFam
    PopSlotOk :: foreach (x :: Slot) (spine1 :: DagObj) -> SupSlot x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeSlot x) -> CheckCursor sig n tape cod (encodeSlot x : env) spine1 finalSpine outFam -> PopSlotRes sig n tape cod env spine finalSpine outFam
popSlot :: CheckCursor sig n tape (LFPi (famCon FSlot) cod) env spine finalSpine outFam -> PopSlotRes sig n tape cod env spine finalSpine outFam
popSlot cur = case stepCursor cur of
    StepDonePi res -> PopSlotPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FSlot Refl of
            Refl -> case v of
                RVSlot x sx Refl -> PopSlotOk x sp1 sx eqSp cur1

type PopSlotsRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopSlotsRes sig n tape cod env spine finalSpine outFam where
    PopSlotsPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopSlotsRes sig n tape cod env spine finalSpine outFam
    PopSlotsOk :: foreach (x :: List Slot) (spine1 :: DagObj) -> SupSlots x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeSlots x) -> CheckCursor sig n tape cod (encodeSlots x : env) spine1 finalSpine outFam -> PopSlotsRes sig n tape cod env spine finalSpine outFam
popSlots :: CheckCursor sig n tape (LFPi (famCon FSlots) cod) env spine finalSpine outFam -> PopSlotsRes sig n tape cod env spine finalSpine outFam
popSlots cur = case stepCursor cur of
    StepDonePi res -> PopSlotsPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FSlots Refl of
            Refl -> case v of
                RVSlots x sx Refl -> PopSlotsOk x sp1 sx eqSp cur1

type PopConRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopConRes sig n tape cod env spine finalSpine outFam where
    PopConPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopConRes sig n tape cod env spine finalSpine outFam
    PopConOk :: foreach (x :: Con) (spine1 :: DagObj) -> SupCon x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeCon x) -> CheckCursor sig n tape cod (encodeCon x : env) spine1 finalSpine outFam -> PopConRes sig n tape cod env spine finalSpine outFam
popCon :: CheckCursor sig n tape (LFPi (famCon FCon) cod) env spine finalSpine outFam -> PopConRes sig n tape cod env spine finalSpine outFam
popCon cur = case stepCursor cur of
    StepDonePi res -> PopConPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FCon Refl of
            Refl -> case v of
                RVCon x sx Refl -> PopConOk x sp1 sx eqSp cur1

type PopConsRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopConsRes sig n tape cod env spine finalSpine outFam where
    PopConsPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopConsRes sig n tape cod env spine finalSpine outFam
    PopConsOk :: foreach (x :: List Con) (spine1 :: DagObj) -> SupCons x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeCons x) -> CheckCursor sig n tape cod (encodeCons x : env) spine1 finalSpine outFam -> PopConsRes sig n tape cod env spine finalSpine outFam
popCons :: CheckCursor sig n tape (LFPi (famCon FCons) cod) env spine finalSpine outFam -> PopConsRes sig n tape cod env spine finalSpine outFam
popCons cur = case stepCursor cur of
    StepDonePi res -> PopConsPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FCons Refl of
            Refl -> case v of
                RVCons x sx Refl -> PopConsOk x sp1 sx eqSp cur1

type PopDeclRes :: Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopDeclRes sig n tape cod env spine finalSpine outFam where
    PopDeclPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopDeclRes sig n tape cod env spine finalSpine outFam
    PopDeclOk :: foreach (x :: Decl) (spine1 :: DagObj) -> SupDecl x -> unfoldObj n tape spine1 :~: LOApp (unfoldObj n tape spine) (encodeDecl x) -> CheckCursor sig n tape cod (encodeDecl x : env) spine1 finalSpine outFam -> PopDeclRes sig n tape cod env spine finalSpine outFam
popDecl :: CheckCursor sig n tape (LFPi (famCon FDecl) cod) env spine finalSpine outFam -> PopDeclRes sig n tape cod env spine finalSpine outFam
popDecl cur = case stepCursor cur of
    StepDonePi res -> PopDeclPi res
    StepArg _ sp1 rv _ eqSp cur1 -> case rv of
        RV0 f0 v -> case famNatInj f0 FDecl Refl of
            Refl -> case v of
                RVDecl x sx Refl -> PopDeclOk x sp1 sx eqSp cur1

--------------------------------------------------------------------------------
-- Generic PopPremRes and typed pop helpers for all 19 judgments + 60 meta-ops
--------------------------------------------------------------------------------

type PopPremRes :: Type -> Sig -> Nat -> List DagSlot -> LFFam -> List LFObj -> DagObj -> DagObj -> DagFam -> Type
data PopPremRes p sig n tape cod env spine finalSpine outFam where
    PopPremPi :: ReflectedEntryRes sig n tape finalSpine outFam -> PopPremRes p sig n tape cod env spine finalSpine outFam
    PopPremOk ::
        forall (p :: Type) (sig :: Sig) (n :: Nat) (tape :: List DagSlot) (cod :: LFFam) (env :: List LFObj) (spine :: DagObj) (finalSpine :: DagObj) (outFam :: DagFam).
        foreach (u :: LFObj) (spine1 :: DagObj) ->
        p ->
        CheckCursor sig n tape cod (u : env) spine1 finalSpine outFam ->
        PopPremRes p sig n tape cod env spine finalSpine outFam

popHasType :: foreach (g :: List Entry) (e :: Expr) (a :: Ty) -> substListFam Zero lfEnv cdom :~: famHasType (encodeCtx g) (encodeExpr e) (encodeTy a) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (HasType sig g e a) sig cn ctape ccod lfEnv csp cfsp cout
popHasType g e a eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FHasType Refl of
                Refl -> case v of
                    RVHasType g' e' a' s_g' s_e' s_a' pf ->
                        case encodeCtxInj g' g s_g' Refl of
                            Refl ->
                                case encodeExprInj e' e s_e' Refl of
                                    Refl ->
                                        case encodeTyInj a' a s_a' Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popHasKind :: foreach (g :: List Entry) (t :: Ty) (k :: Kind) -> substListFam Zero lfEnv cdom :~: famHasKind (encodeCtx g) (encodeTy t) (encodeKind k) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (HasKind sig g t k) sig cn ctape ccod lfEnv csp cfsp cout
popHasKind g t k eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FHasKind Refl of
                Refl -> case v of
                    RVHasKind g' t' k' s_g' s_t' s_k' pf ->
                        case encodeCtxInj g' g s_g' Refl of
                            Refl ->
                                case encodeTyInj t' t s_t' Refl of
                                    Refl ->
                                        case encodeKindInj k' k s_k' Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popCoHas :: foreach (g :: List Entry) (co :: Co) (t1 :: Ty) (t2 :: Ty) -> substListFam Zero lfEnv cdom :~: famCoHas (encodeCtx g) (encodeCo co) (encodeTy t1) (encodeTy t2) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (CoHas sig g co t1 t2) sig cn ctape ccod lfEnv csp cfsp cout
popCoHas g co t1 t2 eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FCoHas Refl of
                Refl -> case v of
                    RVCoHas g' co' t1' t2' s_g' s_co' s_t1' s_t2' pf ->
                        case encodeCtxInj g' g s_g' Refl of
                            Refl ->
                                case encodeCoInj co' co s_co' Refl of
                                    Refl ->
                                        case encodeTyInj t1' t1 s_t1' Refl of
                                            Refl ->
                                                case encodeTyInj t2' t2 s_t2' Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popRCoHas :: foreach (g :: List Entry) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) -> substListFam Zero lfEnv cdom :~: famRCoHas (encodeCtx g) (encodeRCo rco) (encodeTy t1) (encodeTy t2) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (RCoHas sig g rco t1 t2) sig cn ctape ccod lfEnv csp cfsp cout
popRCoHas g rco t1 t2 eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FRCoHas Refl of
                Refl -> case v of
                    RVRCoHas g' rco' t1' t2' s_g' s_rco' s_t1' s_t2' pf ->
                        case encodeCtxInj g' g s_g' Refl of
                            Refl ->
                                case encodeRCoInj rco' rco s_rco' Refl of
                                    Refl ->
                                        case encodeTyInj t1' t1 s_t1' Refl of
                                            Refl ->
                                                case encodeTyInj t2' t2 s_t2' Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popWfKind :: foreach (g :: List Entry) (k :: Kind) -> SupCtx g -> SupKind k -> substListFam Zero lfEnv cdom :~: famWfKind (encodeCtx g) (encodeKind k) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (WfKind sig g k) sig cn ctape ccod lfEnv csp cfsp cout
popWfKind g k s_g s_k eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FWfKind Refl of
                Refl -> case v of
                    RVWfKind g' k' pf ->
                        case encodeCtxInj g g' s_g Refl of
                            Refl ->
                                case encodeKindInj k k' s_k Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popLookupEntry :: foreach (g :: List Entry) (x :: Nat) (en :: Entry) -> SupCtx g -> SupEntry en -> substListFam Zero lfEnv cdom :~: famLookupEntry (encodeCtx g) (encodeNat x) (encodeEntry en) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (LookupEntry g x en) sig cn ctape ccod lfEnv csp cfsp cout
popLookupEntry g x en s_g s_en eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FLookupEntry Refl of
                Refl -> case v of
                    RVLookupEntry g' x' en' pf ->
                        case encodeCtxInj g g' s_g Refl of
                            Refl ->
                                case encodeNatInj x' x Refl of
                                    Refl ->
                                        case encodeEntryInj en en' s_en Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popSigLookup :: foreach (d :: Nat) (decl :: Decl) -> SupDecl decl -> substListFam Zero lfEnv cdom :~: famSigLookup (encodeNat d) (encodeDecl decl) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (Lookup sig d decl) sig cn ctape ccod lfEnv csp cfsp cout
popSigLookup d decl s_decl eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FSigLookup Refl of
                Refl -> case v of
                    RVSigLookup d' decl' pf ->
                        case encodeNatInj d' d Refl of
                            Refl ->
                                case encodeDeclInj decl decl' s_decl Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popLookupCon :: foreach (cs :: List Con) (i :: Nat) (c :: Con) -> SupCons cs -> SupCon c -> substListFam Zero lfEnv cdom :~: famLookupCon (encodeCons cs) (encodeNat i) (encodeCon c) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (Lookup cs i c) sig cn ctape ccod lfEnv csp cfsp cout
popLookupCon cs i c s_cs s_c eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FLookupCon Refl of
                Refl -> case v of
                    RVLookupCon cs' i' c' pf ->
                        case encodeConsInj cs cs' s_cs Refl of
                            Refl ->
                                case encodeNatInj i' i Refl of
                                    Refl ->
                                        case encodeConInj c c' s_c Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popLookupTy :: foreach (ts :: List Ty) (k :: Nat) (t :: Ty) -> SupTys ts -> SupTy t -> substListFam Zero lfEnv cdom :~: famLookupTy (encodeTys ts) (encodeNat k) (encodeTy t) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (Lookup ts k t) sig cn ctape ccod lfEnv csp cfsp cout
popLookupTy ts k t s_ts s_t eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FLookupTy Refl of
                Refl -> case v of
                    RVLookupTy ts' k' t' pf ->
                        case encodeTysInj ts ts' s_ts Refl of
                            Refl ->
                                case encodeNatInj k' k Refl of
                                    Refl ->
                                        case encodeTyInj t t' s_t Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popTypeRetKind :: foreach (k :: Kind) -> SupKind k -> substListFam Zero lfEnv cdom :~: famTypeRetKind (encodeKind k) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (TypeRetKind k) sig cn ctape ccod lfEnv csp cfsp cout
popTypeRetKind k s_k eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV1 f0 v -> case famNatInj f0 FTypeRetKind Refl of
                Refl -> case v of
                    RVTypeRetKind k' pf ->
                        case encodeKindInj k k' s_k Refl of
                            Refl ->
                                PopPremOk u sp1 pf cur1

popFieldsOf :: foreach (slots :: List Slot) (fs :: List Ty) -> SupSlots slots -> SupTys fs -> substListFam Zero lfEnv cdom :~: famFieldsOf (encodeSlots slots) (encodeTys fs) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (FieldsOf slots (slotFieldMults slots) fs) sig cn ctape ccod lfEnv csp cfsp cout
popFieldsOf slots fs s_slots s_fs eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FFieldsOf Refl of
                Refl -> case v of
                    RVFieldsOf slots' fs' pf ->
                        case encodeSlotsInj slots slots' s_slots Refl of
                            Refl ->
                                case encodeTysInj fs fs' s_fs Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popKArgs :: foreach (g :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) -> SupCtx g -> SupTys ts -> SupKinds ks -> SupTys env -> substListFam Zero lfEnv cdom :~: famKArgs (encodeCtx g) (encodeTys ts) (encodeKinds ks) (encodeTys env) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (KArgs sig g ts ks env) sig cn ctape ccod lfEnv csp cfsp cout
popKArgs g ts ks env s_g s_ts s_ks s_env eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FKArgs Refl of
                Refl -> case v of
                    RVKArgs g' ts' ks' env' pf ->
                        case encodeCtxInj g g' s_g Refl of
                            Refl ->
                                case encodeTysInj ts ts' s_ts Refl of
                                    Refl ->
                                        case encodeKindsInj ks ks' s_ks Refl of
                                            Refl ->
                                                case encodeTysInj env env' s_env Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popKFields :: foreach (g :: List Entry) (fs :: List Ty) (fts :: List Ty) (env :: List Arg) -> SupCtx g -> SupTys fs -> SupTys fts -> SupArgs env -> substListFam Zero lfEnv cdom :~: famKFields (encodeCtx g) (encodeTys fs) (encodeTys fts) (encodeArgs env) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (KFields sig g fs fts env) sig cn ctape ccod lfEnv csp cfsp cout
popKFields g fs fts env s_g s_fs s_fts s_env eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FKFields Refl of
                Refl -> case v of
                    RVKFields g' fs' fts' env' pf ->
                        case encodeCtxInj g g' s_g Refl of
                            Refl ->
                                case encodeTysInj fs fs' s_fs Refl of
                                    Refl ->
                                        case encodeTysInj fts fts' s_fts Refl of
                                            Refl ->
                                                case encodeArgsInj env env' s_env Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popCoArgs :: foreach (g :: List Entry) (kos :: List Co) (ts1 :: List Ty) (ts2 :: List Ty) -> SupCtx g -> SupCos kos -> SupTys ts1 -> SupTys ts2 -> substListFam Zero lfEnv cdom :~: famCoArgs (encodeCtx g) (encodeCos kos) (encodeTys ts1) (encodeTys ts2) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (CoArgs sig g kos ts1 ts2) sig cn ctape ccod lfEnv csp cfsp cout
popCoArgs g kos ts1 ts2 s_g s_kos s_ts1 s_ts2 eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FCoArgs Refl of
                Refl -> case v of
                    RVCoArgs g' kos' ts1' ts2' pf ->
                        case encodeCtxInj g g' s_g Refl of
                            Refl ->
                                case encodeCosInj kos kos' s_kos Refl of
                                    Refl ->
                                        case encodeTysInj ts1 ts1' s_ts1 Refl of
                                            Refl ->
                                                case encodeTysInj ts2 ts2' s_ts2 Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popSlotsOk :: foreach (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) -> SupCtx g -> SupSlots slots -> SupTys xs -> SupRArgs kos -> SupExprs es -> SupArgs env -> substListFam Zero lfEnv cdom :~: famSlotsOk (encodeCtx g) (encodeSlots slots) (encodeTys xs) (encodeRArgs kos) (encodeExprs es) (encodeArgs env) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (SlotsOk sig g slots xs kos es env) sig cn ctape ccod lfEnv csp cfsp cout
popSlotsOk g slots xs kos es env s_g s_slots s_xs s_kos s_es s_env eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV6 f0 v -> case famNatInj f0 FSlotsOk Refl of
                Refl -> case v of
                    RVSlotsOk g' slots' xs' kos' es' env' pf ->
                        case encodeCtxInj g g' s_g Refl of
                            Refl ->
                                case encodeSlotsInj slots slots' s_slots Refl of
                                    Refl ->
                                        case encodeTysInj xs xs' s_xs Refl of
                                            Refl ->
                                                case encodeRArgsInj kos kos' s_kos Refl of
                                                    Refl ->
                                                        case encodeExprsInj es es' s_es Refl of
                                                            Refl ->
                                                                case encodeArgsInj env env' s_env Refl of
                                                                    Refl ->
                                                                        PopPremOk u sp1 pf cur1

popAltsOk :: foreach (g :: List Entry) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) -> SupCtx g -> SupExprs alts -> SupCons cs -> SupTys ts -> SupTy r -> substListFam Zero lfEnv cdom :~: famAltsOk (encodeCtx g) (encodeExprs alts) (encodeCons cs) (encodeTys ts) (encodeTy r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (AltsOk sig g TMultMany alts cs ts r) sig cn ctape ccod lfEnv csp cfsp cout
popAltsOk g alts cs ts r s_g s_alts s_cs s_ts s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV5 f0 v -> case famNatInj f0 FAltsOk Refl of
                Refl -> case v of
                    RVAltsOk g' alts' cs' ts' r' pf ->
                        case encodeCtxInj g g' s_g Refl of
                            Refl ->
                                case encodeExprsInj alts alts' s_alts Refl of
                                    Refl ->
                                        case encodeConsInj cs cs' s_cs Refl of
                                            Refl ->
                                                case encodeTysInj ts ts' s_ts Refl of
                                                    Refl ->
                                                        case encodeTyInj r r' s_r Refl of
                                                            Refl ->
                                                                PopPremOk u sp1 pf cur1

popAltsROk :: foreach (g :: List Entry) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) -> SupCtx g -> SupExprs alts -> SupCons cs -> SupTys ts -> SupTy i -> SupTy r -> substListFam Zero lfEnv cdom :~: famAltsROk (encodeCtx g) (encodeExprs alts) (encodeCons cs) (encodeTys ts) (encodeTy i) (encodeNat d) (encodeNat j) (encodeTy r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (AltsROk sig g TMultMany alts cs ts i d j r) sig cn ctape ccod lfEnv csp cfsp cout
popAltsROk g alts cs ts i d j r s_g s_alts s_cs s_ts s_i s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV8 f0 v -> case famNatInj f0 FAltsROk Refl of
                Refl -> case v of
                    RVAltsROk g' alts' cs' ts' i' d' j' r' pf ->
                        case encodeCtxInj g g' s_g Refl of
                            Refl ->
                                case encodeExprsInj alts alts' s_alts Refl of
                                    Refl ->
                                        case encodeConsInj cs cs' s_cs Refl of
                                            Refl ->
                                                case encodeTysInj ts ts' s_ts Refl of
                                                    Refl ->
                                                        case encodeTyInj i i' s_i Refl of
                                                            Refl ->
                                                                case encodeNatInj d' d Refl of
                                                                    Refl ->
                                                                        case encodeNatInj j' j Refl of
                                                                            Refl ->
                                                                                case encodeTyInj r r' s_r Refl of
                                                                                    Refl ->
                                                                                        PopPremOk u sp1 pf cur1

popNeq :: foreach (x :: Nat) (y :: Nat) -> substListFam Zero lfEnv cdom :~: famNeq (encodeNat x) (encodeNat y) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (Neq x y) sig cn ctape ccod lfEnv csp cfsp cout
popNeq x y eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FNeq Refl of
                Refl -> case v of
                    RVNeq x' y' pf ->
                        case encodeNatInj x' x Refl of
                            Refl ->
                                case encodeNatInj y' y Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popApart :: foreach (t1 :: Ty) (t2 :: Ty) -> SupTy t1 -> SupTy t2 -> substListFam Zero lfEnv cdom :~: famApart (encodeTy t1) (encodeTy t2) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (Apart t1 t2) sig cn ctape ccod lfEnv csp cfsp cout
popApart t1 t2 s_t1 s_t2 eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FApart Refl of
                Refl -> case v of
                    RVApart t1' t2' pf ->
                        case encodeTyInj t1 t1' s_t1 Refl of
                            Refl ->
                                case encodeTyInj t2 t2' s_t2 Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popShiftVar :: foreach (c :: Nat) (x :: Nat) (r :: Nat) -> substListFam Zero lfEnv cdom :~: famShiftVar (encodeNat c) (encodeNat x) (encodeNat r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (shiftVar c x :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popShiftVar c x r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FShiftVar Refl of
                Refl -> case v of
                    RVShiftVar c' x' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeNatInj x' x Refl of
                                    Refl ->
                                        case encodeNatInj r' r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popThick :: foreach (c :: Nat) (x :: Nat) (r :: Maybe Nat) -> substListFam Zero lfEnv cdom :~: famThick (encodeNat c) (encodeNat x) (encodeMayNat r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (thick c x :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popThick c x r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FThick Refl of
                Refl -> case v of
                    RVThick c' x' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeNatInj x' x Refl of
                                    Refl ->
                                        case encodeMayNatInj r' r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popShiftKind :: foreach (c :: Nat) (k :: Kind) (r :: Kind) -> SupKind k -> SupKind r -> substListFam Zero lfEnv cdom :~: famShiftKind (encodeNat c) (encodeKind k) (encodeKind r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (shiftKind c k :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popShiftKind c k r s_k s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FShiftKind Refl of
                Refl -> case v of
                    RVShiftKind c' k' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeKindInj k k' s_k Refl of
                                    Refl ->
                                        case encodeKindInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popShiftTy :: foreach (c :: Nat) (t :: Ty) (r :: Ty) -> SupTy t -> SupTy r -> substListFam Zero lfEnv cdom :~: famShiftTy (encodeNat c) (encodeTy t) (encodeTy r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (shiftTy c t :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popShiftTy c t r s_t s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FShiftTy Refl of
                Refl -> case v of
                    RVShiftTy c' t' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeTyInj t t' s_t Refl of
                                    Refl ->
                                        case encodeTyInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popShiftTys :: foreach (c :: Nat) (ts :: List Ty) (r :: List Ty) -> SupTys ts -> SupTys r -> substListFam Zero lfEnv cdom :~: famShiftTys (encodeNat c) (encodeTys ts) (encodeTys r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (shiftTys c ts :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popShiftTys c ts r s_ts s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FShiftTys Refl of
                Refl -> case v of
                    RVShiftTys c' ts' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeTysInj ts ts' s_ts Refl of
                                    Refl ->
                                        case encodeTysInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popShiftCo :: foreach (c :: Nat) (co :: Co) (r :: Co) -> SupCo co -> SupCo r -> substListFam Zero lfEnv cdom :~: famShiftCo (encodeNat c) (encodeCo co) (encodeCo r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (shiftCo c co :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popShiftCo c co r s_co s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FShiftCo Refl of
                Refl -> case v of
                    RVShiftCo c' co' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeCoInj co co' s_co Refl of
                                    Refl ->
                                        case encodeCoInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popShiftCos :: foreach (c :: Nat) (cos :: List Co) (r :: List Co) -> SupCos cos -> SupCos r -> substListFam Zero lfEnv cdom :~: famShiftCos (encodeNat c) (encodeCos cos) (encodeCos r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (shiftCos c cos :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popShiftCos c cos r s_cos s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FShiftCos Refl of
                Refl -> case v of
                    RVShiftCos c' cos' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeCosInj cos cos' s_cos Refl of
                                    Refl ->
                                        case encodeCosInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popShiftRCo :: foreach (c :: Nat) (rco :: RCo) (r :: RCo) -> SupRCo rco -> SupRCo r -> substListFam Zero lfEnv cdom :~: famShiftRCo (encodeNat c) (encodeRCo rco) (encodeRCo r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (shiftRCo c rco :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popShiftRCo c rco r s_rco s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FShiftRCo Refl of
                Refl -> case v of
                    RVShiftRCo c' rco' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeRCoInj rco rco' s_rco Refl of
                                    Refl ->
                                        case encodeRCoInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popShiftRArg :: foreach (c :: Nat) (a :: RArg) (r :: RArg) -> SupRArg a -> SupRArg r -> substListFam Zero lfEnv cdom :~: famShiftRArg (encodeNat c) (encodeRArg a) (encodeRArg r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (shiftRArg c a :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popShiftRArg c a r s_a s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FShiftRArg Refl of
                Refl -> case v of
                    RVShiftRArg c' a' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeRArgInj a a' s_a Refl of
                                    Refl ->
                                        case encodeRArgInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popShiftRArgs :: foreach (c :: Nat) (as :: List RArg) (r :: List RArg) -> SupRArgs as -> SupRArgs r -> substListFam Zero lfEnv cdom :~: famShiftRArgs (encodeNat c) (encodeRArgs as) (encodeRArgs r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (shiftRArgs c as :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popShiftRArgs c as r s_as s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FShiftRArgs Refl of
                Refl -> case v of
                    RVShiftRArgs c' as' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeRArgsInj as as' s_as Refl of
                                    Refl ->
                                        case encodeRArgsInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popShiftE :: foreach (c :: Nat) (e :: Expr) (r :: Expr) -> SupExpr e -> SupExpr r -> substListFam Zero lfEnv cdom :~: famShiftE (encodeNat c) (encodeExpr e) (encodeExpr r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (shiftE c e :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popShiftE c e r s_e s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FShiftE Refl of
                Refl -> case v of
                    RVShiftE c' e' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeExprInj e e' s_e Refl of
                                    Refl ->
                                        case encodeExprInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popShiftEs :: foreach (c :: Nat) (es :: List Expr) (r :: List Expr) -> SupExprs es -> SupExprs r -> substListFam Zero lfEnv cdom :~: famShiftEs (encodeNat c) (encodeExprs es) (encodeExprs r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (shiftEs c es :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popShiftEs c es r s_es s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FShiftEs Refl of
                Refl -> case v of
                    RVShiftEs c' es' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeExprsInj es es' s_es Refl of
                                    Refl ->
                                        case encodeExprsInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popShiftRepl :: foreach (c :: Nat) (s :: Repl) (r :: Repl) -> SupRepl s -> SupRepl r -> substListFam Zero lfEnv cdom :~: famShiftRepl (encodeNat c) (encodeRepl s) (encodeRepl r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (shiftRepl c s :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popShiftRepl c s r s_s s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FShiftRepl Refl of
                Refl -> case v of
                    RVShiftRepl c' s' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeReplInj s s' s_s Refl of
                                    Refl ->
                                        case encodeReplInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popShiftArg :: foreach (c :: Nat) (a :: Arg) (r :: Arg) -> SupArg a -> SupArg r -> substListFam Zero lfEnv cdom :~: famShiftArg (encodeNat c) (encodeArg a) (encodeArg r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (shiftArg c a :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popShiftArg c a r s_a s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FShiftArg Refl of
                Refl -> case v of
                    RVShiftArg c' a' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeArgInj a a' s_a Refl of
                                    Refl ->
                                        case encodeArgInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popShiftArgs :: foreach (c :: Nat) (as :: List Arg) (r :: List Arg) -> SupArgs as -> SupArgs r -> substListFam Zero lfEnv cdom :~: famShiftArgs (encodeNat c) (encodeArgs as) (encodeArgs r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (shiftArgs c as :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popShiftArgs c as r s_as s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FShiftArgs Refl of
                Refl -> case v of
                    RVShiftArgs c' as' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeArgsInj as as' s_as Refl of
                                    Refl ->
                                        case encodeArgsInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popShiftEntry :: foreach (c :: Nat) (en :: Entry) (r :: Entry) -> SupEntry en -> SupEntry r -> substListFam Zero lfEnv cdom :~: famShiftEntry (encodeNat c) (encodeEntry en) (encodeEntry r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (shiftEntry c en :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popShiftEntry c en r s_en s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FShiftEntry Refl of
                Refl -> case v of
                    RVShiftEntry c' en' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeEntryInj en en' s_en Refl of
                                    Refl ->
                                        case encodeEntryInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popSubstVar :: foreach (s :: Repl) (m :: Maybe Nat) (r :: Ty) -> SupRepl s -> SupTy r -> substListFam Zero lfEnv cdom :~: famSubstVar (encodeRepl s) (encodeMayNat m) (encodeTy r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substVar s m :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstVar s m r s_s s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FSubstVar Refl of
                Refl -> case v of
                    RVSubstVar s' m' r' pf ->
                        case encodeReplInj s s' s_s Refl of
                            Refl ->
                                case encodeMayNatInj m' m Refl of
                                    Refl ->
                                        case encodeTyInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popSubstKind :: foreach (c :: Nat) (s :: Repl) (k :: Kind) (r :: Kind) -> SupRepl s -> SupKind k -> SupKind r -> substListFam Zero lfEnv cdom :~: famSubstKind (encodeNat c) (encodeRepl s) (encodeKind k) (encodeKind r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substKind c s k :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstKind c s k r s_s s_k s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FSubstKind Refl of
                Refl -> case v of
                    RVSubstKind c' s' k' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeReplInj s s' s_s Refl of
                                    Refl ->
                                        case encodeKindInj k k' s_k Refl of
                                            Refl ->
                                                case encodeKindInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popSubstTy :: foreach (c :: Nat) (s :: Repl) (t :: Ty) (r :: Ty) -> SupRepl s -> SupTy t -> SupTy r -> substListFam Zero lfEnv cdom :~: famSubstTy (encodeNat c) (encodeRepl s) (encodeTy t) (encodeTy r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substTy c s t :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstTy c s t r s_s s_t s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FSubstTy Refl of
                Refl -> case v of
                    RVSubstTy c' s' t' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeReplInj s s' s_s Refl of
                                    Refl ->
                                        case encodeTyInj t t' s_t Refl of
                                            Refl ->
                                                case encodeTyInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popSubstTys :: foreach (c :: Nat) (s :: Repl) (ts :: List Ty) (r :: List Ty) -> SupRepl s -> SupTys ts -> SupTys r -> substListFam Zero lfEnv cdom :~: famSubstTys (encodeNat c) (encodeRepl s) (encodeTys ts) (encodeTys r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substTys c s ts :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstTys c s ts r s_s s_ts s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FSubstTys Refl of
                Refl -> case v of
                    RVSubstTys c' s' ts' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeReplInj s s' s_s Refl of
                                    Refl ->
                                        case encodeTysInj ts ts' s_ts Refl of
                                            Refl ->
                                                case encodeTysInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popSubstEVar :: foreach (s :: Repl) (m :: Maybe Nat) (r :: Expr) -> SupRepl s -> SupExpr r -> substListFam Zero lfEnv cdom :~: famSubstEVar (encodeRepl s) (encodeMayNat m) (encodeExpr r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substEVar s m :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstEVar s m r s_s s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FSubstEVar Refl of
                Refl -> case v of
                    RVSubstEVar s' m' r' pf ->
                        case encodeReplInj s s' s_s Refl of
                            Refl ->
                                case encodeMayNatInj m' m Refl of
                                    Refl ->
                                        case encodeExprInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popSubstE :: foreach (c :: Nat) (s :: Repl) (e :: Expr) (r :: Expr) -> SupRepl s -> SupExpr e -> SupExpr r -> substListFam Zero lfEnv cdom :~: famSubstE (encodeNat c) (encodeRepl s) (encodeExpr e) (encodeExpr r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substE c s e :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstE c s e r s_s s_e s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FSubstE Refl of
                Refl -> case v of
                    RVSubstE c' s' e' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeReplInj s s' s_s Refl of
                                    Refl ->
                                        case encodeExprInj e e' s_e Refl of
                                            Refl ->
                                                case encodeExprInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popSubstEs :: foreach (c :: Nat) (s :: Repl) (es :: List Expr) (r :: List Expr) -> SupRepl s -> SupExprs es -> SupExprs r -> substListFam Zero lfEnv cdom :~: famSubstEs (encodeNat c) (encodeRepl s) (encodeExprs es) (encodeExprs r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substEs c s es :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstEs c s es r s_s s_es s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FSubstEs Refl of
                Refl -> case v of
                    RVSubstEs c' s' es' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeReplInj s s' s_s Refl of
                                    Refl ->
                                        case encodeExprsInj es es' s_es Refl of
                                            Refl ->
                                                case encodeExprsInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popSubstCoVar :: foreach (s :: Repl) (m :: Maybe Nat) (r :: Co) -> SupRepl s -> SupCo r -> substListFam Zero lfEnv cdom :~: famSubstCoVar (encodeRepl s) (encodeMayNat m) (encodeCo r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substCoVar s m :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstCoVar s m r s_s s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FSubstCoVar Refl of
                Refl -> case v of
                    RVSubstCoVar s' m' r' pf ->
                        case encodeReplInj s s' s_s Refl of
                            Refl ->
                                case encodeMayNatInj m' m Refl of
                                    Refl ->
                                        case encodeCoInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popSubstCo :: foreach (c :: Nat) (s :: Repl) (co :: Co) (r :: Co) -> SupRepl s -> SupCo co -> SupCo r -> substListFam Zero lfEnv cdom :~: famSubstCo (encodeNat c) (encodeRepl s) (encodeCo co) (encodeCo r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substCo c s co :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstCo c s co r s_s s_co s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FSubstCo Refl of
                Refl -> case v of
                    RVSubstCo c' s' co' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeReplInj s s' s_s Refl of
                                    Refl ->
                                        case encodeCoInj co co' s_co Refl of
                                            Refl ->
                                                case encodeCoInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popSubstCos :: foreach (c :: Nat) (s :: Repl) (cos :: List Co) (r :: List Co) -> SupRepl s -> SupCos cos -> SupCos r -> substListFam Zero lfEnv cdom :~: famSubstCos (encodeNat c) (encodeRepl s) (encodeCos cos) (encodeCos r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substCos c s cos :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstCos c s cos r s_s s_cos s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FSubstCos Refl of
                Refl -> case v of
                    RVSubstCos c' s' cos' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeReplInj s s' s_s Refl of
                                    Refl ->
                                        case encodeCosInj cos cos' s_cos Refl of
                                            Refl ->
                                                case encodeCosInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popSubstRCoVar :: foreach (s :: Repl) (m :: Maybe Nat) (r :: RCo) -> SupRepl s -> SupRCo r -> substListFam Zero lfEnv cdom :~: famSubstRCoVar (encodeRepl s) (encodeMayNat m) (encodeRCo r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substRCoVar s m :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstRCoVar s m r s_s s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FSubstRCoVar Refl of
                Refl -> case v of
                    RVSubstRCoVar s' m' r' pf ->
                        case encodeReplInj s s' s_s Refl of
                            Refl ->
                                case encodeMayNatInj m' m Refl of
                                    Refl ->
                                        case encodeRCoInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popSubstRCo :: foreach (c :: Nat) (s :: Repl) (rco :: RCo) (r :: RCo) -> SupRepl s -> SupRCo rco -> SupRCo r -> substListFam Zero lfEnv cdom :~: famSubstRCo (encodeNat c) (encodeRepl s) (encodeRCo rco) (encodeRCo r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substRCo c s rco :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstRCo c s rco r s_s s_rco s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FSubstRCo Refl of
                Refl -> case v of
                    RVSubstRCo c' s' rco' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeReplInj s s' s_s Refl of
                                    Refl ->
                                        case encodeRCoInj rco rco' s_rco Refl of
                                            Refl ->
                                                case encodeRCoInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popSubstRArg :: foreach (c :: Nat) (s :: Repl) (a :: RArg) (r :: RArg) -> SupRepl s -> SupRArg a -> SupRArg r -> substListFam Zero lfEnv cdom :~: famSubstRArg (encodeNat c) (encodeRepl s) (encodeRArg a) (encodeRArg r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substRArg c s a :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstRArg c s a r s_s s_a s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FSubstRArg Refl of
                Refl -> case v of
                    RVSubstRArg c' s' a' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeReplInj s s' s_s Refl of
                                    Refl ->
                                        case encodeRArgInj a a' s_a Refl of
                                            Refl ->
                                                case encodeRArgInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popSubstRArgs :: foreach (c :: Nat) (s :: Repl) (as :: List RArg) (r :: List RArg) -> SupRepl s -> SupRArgs as -> SupRArgs r -> substListFam Zero lfEnv cdom :~: famSubstRArgs (encodeNat c) (encodeRepl s) (encodeRArgs as) (encodeRArgs r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substRArgs c s as :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstRArgs c s as r s_s s_as s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FSubstRArgs Refl of
                Refl -> case v of
                    RVSubstRArgs c' s' as' r' pf ->
                        case encodeNatInj c' c Refl of
                            Refl ->
                                case encodeReplInj s s' s_s Refl of
                                    Refl ->
                                        case encodeRArgsInj as as' s_as Refl of
                                            Refl ->
                                                case encodeRArgsInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popArgAt :: foreach (env :: List Arg) (k :: Nat) (r :: Arg) -> SupArgs env -> SupArg r -> substListFam Zero lfEnv cdom :~: famArgAt (encodeArgs env) (encodeNat k) (encodeArg r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (argAt env k :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popArgAt env k r s_env s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FArgAt Refl of
                Refl -> case v of
                    RVArgAt env' k' r' pf ->
                        case encodeArgsInj env env' s_env Refl of
                            Refl ->
                                case encodeNatInj k' k Refl of
                                    Refl ->
                                        case encodeArgInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popArgTy :: foreach (a :: Arg) (r :: Ty) -> SupArg a -> SupTy r -> substListFam Zero lfEnv cdom :~: famArgTy (encodeArg a) (encodeTy r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (argTy a :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popArgTy a r s_a s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FArgTy Refl of
                Refl -> case v of
                    RVArgTy a' r' pf ->
                        case encodeArgInj a a' s_a Refl of
                            Refl ->
                                case encodeTyInj r r' s_r Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popSubstParamsKindD :: foreach (d :: Nat) (env :: List Arg) (k :: Kind) (r :: Kind) -> SupArgs env -> SupKind k -> SupKind r -> substListFam Zero lfEnv cdom :~: famSubstParamsKindD (encodeNat d) (encodeArgs env) (encodeKind k) (encodeKind r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substParamsKindD d env k :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstParamsKindD d env k r s_env s_k s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FSubstParamsKindD Refl of
                Refl -> case v of
                    RVSubstParamsKindD d' env' k' r' pf ->
                        case encodeNatInj d' d Refl of
                            Refl ->
                                case encodeArgsInj env env' s_env Refl of
                                    Refl ->
                                        case encodeKindInj k k' s_k Refl of
                                            Refl ->
                                                case encodeKindInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popSubstParamsD :: foreach (d :: Nat) (env :: List Arg) (t :: Ty) (r :: Ty) -> SupArgs env -> SupTy t -> SupTy r -> substListFam Zero lfEnv cdom :~: famSubstParamsD (encodeNat d) (encodeArgs env) (encodeTy t) (encodeTy r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substParamsD d env t :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstParamsD d env t r s_env s_t s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FSubstParamsD Refl of
                Refl -> case v of
                    RVSubstParamsD d' env' t' r' pf ->
                        case encodeNatInj d' d Refl of
                            Refl ->
                                case encodeArgsInj env env' s_env Refl of
                                    Refl ->
                                        case encodeTyInj t t' s_t Refl of
                                            Refl ->
                                                case encodeTyInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popSubstParamsListD :: foreach (d :: Nat) (env :: List Arg) (ts :: List Ty) (r :: List Ty) -> SupArgs env -> SupTys ts -> SupTys r -> substListFam Zero lfEnv cdom :~: famSubstParamsListD (encodeNat d) (encodeArgs env) (encodeTys ts) (encodeTys r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substParamsListD d env ts :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstParamsListD d env ts r s_env s_ts s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FSubstParamsListD Refl of
                Refl -> case v of
                    RVSubstParamsListD d' env' ts' r' pf ->
                        case encodeNatInj d' d Refl of
                            Refl ->
                                case encodeArgsInj env env' s_env Refl of
                                    Refl ->
                                        case encodeTysInj ts ts' s_ts Refl of
                                            Refl ->
                                                case encodeTysInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popSubstParamsED :: foreach (d :: Nat) (env :: List Arg) (e :: Expr) (r :: Expr) -> SupArgs env -> SupExpr e -> SupExpr r -> substListFam Zero lfEnv cdom :~: famSubstParamsED (encodeNat d) (encodeArgs env) (encodeExpr e) (encodeExpr r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substParamsED d env e :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstParamsED d env e r s_env s_e s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FSubstParamsED Refl of
                Refl -> case v of
                    RVSubstParamsED d' env' e' r' pf ->
                        case encodeNatInj d' d Refl of
                            Refl ->
                                case encodeArgsInj env env' s_env Refl of
                                    Refl ->
                                        case encodeExprInj e e' s_e Refl of
                                            Refl ->
                                                case encodeExprInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popSubstParamsEsD :: foreach (d :: Nat) (env :: List Arg) (es :: List Expr) (r :: List Expr) -> SupArgs env -> SupExprs es -> SupExprs r -> substListFam Zero lfEnv cdom :~: famSubstParamsEsD (encodeNat d) (encodeArgs env) (encodeExprs es) (encodeExprs r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (substParamsEsD d env es :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSubstParamsEsD d env es r s_env s_es s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FSubstParamsEsD Refl of
                Refl -> case v of
                    RVSubstParamsEsD d' env' es' r' pf ->
                        case encodeNatInj d' d Refl of
                            Refl ->
                                case encodeArgsInj env env' s_env Refl of
                                    Refl ->
                                        case encodeExprsInj es es' s_es Refl of
                                            Refl ->
                                                case encodeExprsInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popFreshIndex :: foreach (x :: Nat) (y :: Nat) (r :: Bool) -> substListFam Zero lfEnv cdom :~: famFreshIndex (encodeNat x) (encodeNat y) (encodeBool r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (freshIndex x y :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popFreshIndex x y r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FFreshIndex Refl of
                Refl -> case v of
                    RVFreshIndex x' y' r' pf ->
                        case encodeNatInj x' x Refl of
                            Refl ->
                                case encodeNatInj y' y Refl of
                                    Refl ->
                                        case encodeBoolInj r' r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popFreshBoth :: foreach (a :: Bool) (b :: Bool) (r :: Bool) -> substListFam Zero lfEnv cdom :~: famFreshBoth (encodeBool a) (encodeBool b) (encodeBool r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (freshBoth a b :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popFreshBoth a b r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FFreshBoth Refl of
                Refl -> case v of
                    RVFreshBoth a' b' r' pf ->
                        case encodeBoolInj a' a Refl of
                            Refl ->
                                case encodeBoolInj b' b Refl of
                                    Refl ->
                                        case encodeBoolInj r' r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popFreshFlagK :: foreach (x :: Nat) (k :: Kind) (r :: Bool) -> SupKind k -> substListFam Zero lfEnv cdom :~: famFreshFlagK (encodeNat x) (encodeKind k) (encodeBool r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (freshFlagK x k :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popFreshFlagK x k r s_k eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FFreshFlagK Refl of
                Refl -> case v of
                    RVFreshFlagK x' k' r' pf ->
                        case encodeNatInj x' x Refl of
                            Refl ->
                                case encodeKindInj k k' s_k Refl of
                                    Refl ->
                                        case encodeBoolInj r' r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popFreshFlagTy :: foreach (x :: Nat) (t :: Ty) (r :: Bool) -> SupTy t -> substListFam Zero lfEnv cdom :~: famFreshFlagTy (encodeNat x) (encodeTy t) (encodeBool r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (freshFlagTy x t :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popFreshFlagTy x t r s_t eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FFreshFlagTy Refl of
                Refl -> case v of
                    RVFreshFlagTy x' t' r' pf ->
                        case encodeNatInj x' x Refl of
                            Refl ->
                                case encodeTyInj t t' s_t Refl of
                                    Refl ->
                                        case encodeBoolInj r' r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popFreshFlagTys :: foreach (x :: Nat) (ts :: List Ty) (r :: Bool) -> SupTys ts -> substListFam Zero lfEnv cdom :~: famFreshFlagTys (encodeNat x) (encodeTys ts) (encodeBool r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (freshFlagTys x ts :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popFreshFlagTys x ts r s_ts eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FFreshFlagTys Refl of
                Refl -> case v of
                    RVFreshFlagTys x' ts' r' pf ->
                        case encodeNatInj x' x Refl of
                            Refl ->
                                case encodeTysInj ts ts' s_ts Refl of
                                    Refl ->
                                        case encodeBoolInj r' r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popFreshFlagE :: foreach (x :: Nat) (e :: Expr) (r :: Bool) -> SupExpr e -> substListFam Zero lfEnv cdom :~: famFreshFlagE (encodeNat x) (encodeExpr e) (encodeBool r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (freshFlagE x e :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popFreshFlagE x e r s_e eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FFreshFlagE Refl of
                Refl -> case v of
                    RVFreshFlagE x' e' r' pf ->
                        case encodeNatInj x' x Refl of
                            Refl ->
                                case encodeExprInj e e' s_e Refl of
                                    Refl ->
                                        case encodeBoolInj r' r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popFreshFlagEs :: foreach (x :: Nat) (es :: List Expr) (r :: Bool) -> SupExprs es -> substListFam Zero lfEnv cdom :~: famFreshFlagEs (encodeNat x) (encodeExprs es) (encodeBool r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (freshFlagEs x es :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popFreshFlagEs x es r s_es eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FFreshFlagEs Refl of
                Refl -> case v of
                    RVFreshFlagEs x' es' r' pf ->
                        case encodeNatInj x' x Refl of
                            Refl ->
                                case encodeExprsInj es es' s_es Refl of
                                    Refl ->
                                        case encodeBoolInj r' r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popAllTagTmLen :: foreach (ord :: List SlotTag) (es :: List Expr) (r :: Bool) -> SupExprs es -> substListFam Zero lfEnv cdom :~: famAllTagTmLen (encodeSlotTags ord) (encodeExprs es) (encodeBool r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (allTagTmLen ord es :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popAllTagTmLen ord es r s_es eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FAllTagTmLen Refl of
                Refl -> case v of
                    RVAllTagTmLen ord' es' r' pf ->
                        case encodeSlotTagsInj ord' ord Refl of
                            Refl ->
                                case encodeExprsInj es es' s_es Refl of
                                    Refl ->
                                        case encodeBoolInj r' r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popReflect :: foreach (e :: Expr) (r :: Ty) -> SupExpr e -> SupTy r -> substListFam Zero lfEnv cdom :~: famReflect (encodeExpr e) (encodeTy r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (reflect e :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popReflect e r s_e s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FReflect Refl of
                Refl -> case v of
                    RVReflect e' r' pf ->
                        case encodeExprInj e e' s_e Refl of
                            Refl ->
                                case encodeTyInj r r' s_r Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popReflects :: foreach (es :: List Expr) (r :: List Ty) -> SupExprs es -> SupTys r -> substListFam Zero lfEnv cdom :~: famReflects (encodeExprs es) (encodeTys r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (reflects es :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popReflects es r s_es s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FReflects Refl of
                Refl -> case v of
                    RVReflects es' r' pf ->
                        case encodeExprsInj es es' s_es Refl of
                            Refl ->
                                case encodeTysInj r r' s_r Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popTagsTmTys :: foreach (fs :: List Ty) (r :: List SlotTag) -> SupTys fs -> substListFam Zero lfEnv cdom :~: famTagsTmTys (encodeTys fs) (encodeSlotTags r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (tagsTmTys fs :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popTagsTmTys fs r s_fs eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FTagsTmTys Refl of
                Refl -> case v of
                    RVTagsTmTys fs' r' pf ->
                        case encodeTysInj fs fs' s_fs Refl of
                            Refl ->
                                case encodeSlotTagsInj r' r Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popUnreflect :: foreach (t :: Ty) (r :: Expr) -> SupTy t -> SupExpr r -> substListFam Zero lfEnv cdom :~: famUnreflect (encodeTy t) (encodeExpr r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (unreflect t :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popUnreflect t r s_t s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FUnreflect Refl of
                Refl -> case v of
                    RVUnreflect t' r' pf ->
                        case encodeTyInj t t' s_t Refl of
                            Refl ->
                                case encodeExprInj r r' s_r Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popUnreflects :: foreach (ts :: List Ty) (r :: List Expr) -> SupTys ts -> SupExprs r -> substListFam Zero lfEnv cdom :~: famUnreflects (encodeTys ts) (encodeExprs r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (unreflects ts :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popUnreflects ts r s_ts s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FUnreflects Refl of
                Refl -> case v of
                    RVUnreflects ts' r' pf ->
                        case encodeTysInj ts ts' s_ts Refl of
                            Refl ->
                                case encodeExprsInj r r' s_r Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popApplyTyArgs :: foreach (f :: Ty) (ts :: List Ty) (r :: Ty) -> SupTy f -> SupTys ts -> SupTy r -> substListFam Zero lfEnv cdom :~: famApplyTyArgs (encodeTy f) (encodeTys ts) (encodeTy r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (applyTyArgs f ts :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popApplyTyArgs f ts r s_f s_ts s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FApplyTyArgs Refl of
                Refl -> case v of
                    RVApplyTyArgs f' ts' r' pf ->
                        case encodeTyInj f f' s_f Refl of
                            Refl ->
                                case encodeTysInj ts ts' s_ts Refl of
                                    Refl ->
                                        case encodeTyInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popRevAppendTys :: foreach (ts :: List Ty) (acc :: List Ty) (r :: List Ty) -> SupTys ts -> SupTys acc -> SupTys r -> substListFam Zero lfEnv cdom :~: famRevAppendTys (encodeTys ts) (encodeTys acc) (encodeTys r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (revAppendTys ts acc :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popRevAppendTys ts acc r s_ts s_acc s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV3 f0 v -> case famNatInj f0 FRevAppendTys Refl of
                Refl -> case v of
                    RVRevAppendTys ts' acc' r' pf ->
                        case encodeTysInj ts ts' s_ts Refl of
                            Refl ->
                                case encodeTysInj acc acc' s_acc Refl of
                                    Refl ->
                                        case encodeTysInj r r' s_r Refl of
                                            Refl ->
                                                PopPremOk u sp1 pf cur1

popTyArgs :: foreach (ts :: List Ty) (r :: List Arg) -> SupTys ts -> SupArgs r -> substListFam Zero lfEnv cdom :~: famTyArgs (encodeTys ts) (encodeArgs r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (tyArgs ts :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popTyArgs ts r s_ts s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FTyArgs Refl of
                Refl -> case v of
                    RVTyArgs ts' r' pf ->
                        case encodeTysInj ts ts' s_ts Refl of
                            Refl ->
                                case encodeArgsInj r r' s_r Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popSlotOrder :: foreach (ss :: List Slot) (r :: List SlotTag) -> SupSlots ss -> substListFam Zero lfEnv cdom :~: famSlotOrder (encodeSlots ss) (encodeSlotTags r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (slotOrder ss :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popSlotOrder ss r s_ss eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FSlotOrder Refl of
                Refl -> case v of
                    RVSlotOrder ss' r' pf ->
                        case encodeSlotsInj ss ss' s_ss Refl of
                            Refl ->
                                case encodeSlotTagsInj r' r Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popDeclKind :: foreach (ks :: List Kind) (r :: Kind) -> SupKinds ks -> SupKind r -> substListFam Zero lfEnv cdom :~: famDeclKind (encodeKinds ks) (encodeKind r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (declKind ks :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popDeclKind ks r s_ks s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FDeclKind Refl of
                Refl -> case v of
                    RVDeclKind ks' r' pf ->
                        case encodeKindsInj ks ks' s_ks Refl of
                            Refl ->
                                case encodeKindInj r r' s_r Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popRelEntry :: foreach (en :: Entry) (r :: Entry) -> SupEntry en -> SupEntry r -> substListFam Zero lfEnv cdom :~: famRelEntry (encodeEntry en) (encodeEntry r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (relEntry en :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popRelEntry en r s_en s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FRelEntry Refl of
                Refl -> case v of
                    RVRelEntry en' r' pf ->
                        case encodeEntryInj en en' s_en Refl of
                            Refl ->
                                case encodeEntryInj r r' s_r Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popRelCtx :: foreach (g :: List Entry) (r :: List Entry) -> SupCtx g -> SupCtx r -> substListFam Zero lfEnv cdom :~: famRelCtx (encodeCtx g) (encodeCtx r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (relCtx g :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popRelCtx g r s_g s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV2 f0 v -> case famNatInj f0 FRelCtx Refl of
                Refl -> case v of
                    RVRelCtx g' r' pf ->
                        case encodeCtxInj g g' s_g Refl of
                            Refl ->
                                case encodeCtxInj r r' s_r Refl of
                                    Refl ->
                                        PopPremOk u sp1 pf cur1

popMkRetFun :: foreach (vis :: RetVis) (a :: Ty) (b :: Ty) (r :: Ty) -> SupTy a -> SupTy b -> SupTy r -> substListFam Zero lfEnv cdom :~: famMkRetFun (encodeRetVis vis) (encodeTy a) (encodeTy b) (encodeTy r) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (mkRetFun ModeP vis TMultMany a b :~: r) sig cn ctape ccod lfEnv csp cfsp cout
popMkRetFun vis a b r s_a s_b s_r eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FMkRetFun Refl of
                Refl -> case v of
                    RVMkRetFun vis' a' b' r' pf ->
                        case encodeRetVisInj vis' vis Refl of
                            Refl ->
                                case encodeTyInj a a' s_a Refl of
                                    Refl ->
                                        case encodeTyInj b b' s_b Refl of
                                            Refl ->
                                                case encodeTyInj r r' s_r Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popGaltTy :: foreach (ss :: List Slot) (env :: List Arg) (r :: Ty) (out :: Ty) -> SupSlots ss -> SupArgs env -> SupTy r -> SupTy out -> substListFam Zero lfEnv cdom :~: famGaltTy (encodeSlots ss) (encodeArgs env) (encodeTy r) (encodeTy out) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (galtTy ss (slotManyMults ss) env r :~: out) sig cn ctape ccod lfEnv csp cfsp cout
popGaltTy ss env r out s_ss s_env s_r s_out eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV4 f0 v -> case famNatInj f0 FGaltTy Refl of
                Refl -> case v of
                    RVGaltTy ss' env' r' out' pf ->
                        case encodeSlotsInj ss ss' s_ss Refl of
                            Refl ->
                                case encodeArgsInj env env' s_env Refl of
                                    Refl ->
                                        case encodeTyInj r r' s_r Refl of
                                            Refl ->
                                                case encodeTyInj out out' s_out Refl of
                                                    Refl ->
                                                        PopPremOk u sp1 pf cur1

popAltTy :: foreach (fs :: List Ty) (env :: List Arg) (i :: Ty) (d :: Nat) (j :: Nat) (ts :: List Ty) (r :: Ty) (acc :: List Ty) (out :: Ty) -> SupTys fs -> SupArgs env -> SupTy i -> SupTys ts -> SupTy r -> SupTys acc -> SupTy out -> substListFam Zero lfEnv cdom :~: famAltTy (encodeTys fs) (encodeArgs env) (encodeTy i) (encodeNat d) (encodeNat j) (encodeTys ts) (encodeTy r) (encodeTys acc) (encodeTy out) -> CheckCursor sig cn ctape (LFPi cdom ccod) lfEnv csp cfsp cout -> PopPremRes (altTy (manyMults fs) fs env i d j ts r acc :~: out) sig cn ctape ccod lfEnv csp cfsp cout
popAltTy fs env i d j ts r acc out s_fs s_env s_i s_ts s_r s_acc s_out eqDom cur = case stepCursor cur of
    StepDonePi res -> PopPremPi res
    StepArg u sp1 rv _ _ cur1 -> case eqDom of
        Refl -> case rv of
            RV9 f0 v -> case famNatInj f0 FAltTy Refl of
                Refl -> case v of
                    RVAltTy fs' env' i' d' j' ts' r' acc' out' pf ->
                        case encodeTysInj fs fs' s_fs Refl of
                            Refl ->
                                case encodeArgsInj env env' s_env Refl of
                                    Refl ->
                                        case encodeTyInj i i' s_i Refl of
                                            Refl ->
                                                case encodeNatInj d' d Refl of
                                                    Refl ->
                                                        case encodeNatInj j' j Refl of
                                                            Refl ->
                                                                case encodeTysInj ts ts' s_ts Refl of
                                                                    Refl ->
                                                                        case encodeTyInj r r' s_r Refl of
                                                                            Refl ->
                                                                                case encodeTysInj acc acc' s_acc Refl of
                                                                                    Refl ->
                                                                                        case encodeTyInj out out' s_out Refl of
                                                                                            Refl ->
                                                                                                PopPremOk u sp1 pf cur1

--------------------------------------------------------------------------------
-- Decomposing sigObjDecls (coreSig sig) into syntax / meta / judge / decl rules
--------------------------------------------------------------------------------

type SplitSyn :: Nat -> List SynRule -> List LFFam -> Nat -> LFFam -> Type
data SplitSyn base rs ys c fam where
    SSInLeft :: FoundSynAt (addBase base c) fam -> SplitSyn base rs ys c fam
    SSInRight ::
        foreach (k :: Nat) ->
        addBase (addBase base (lenSynList rs)) k :~: addBase base c ->
        lookupFam k ys :~: Just fam ->
        SplitSyn base rs ys c fam

splitSynAppend ::
    foreach (base :: Nat) (rs :: List SynRule) (ys :: List LFFam) (c :: Nat) (fam :: LFFam) ->
    AllSynIndices base rs ->
    lookupFam c (appendFams (mapSynFams rs) ys) :~: Just fam ->
    SplitSyn base rs ys c fam
splitSynAppend _ [] _ c _ ASINil eq = SSInRight c Refl eq
splitSynAppend base (r : _) _ Zero _ (ASICons eqIdx _) eq = case eq of
    Refl -> SSInLeft (FoundSynAt r eqIdx Refl)
splitSynAppend base (_ : rs) ys (Succ c) fam (ASICons _ rest) eq =
    case splitSynAppend (Succ base) rs ys c fam rest eq of
        SSInLeft found -> SSInLeft found
        SSInRight k eqK eqR -> SSInRight k eqK eqR

type SplitMeta :: List MetaRule -> List LFFam -> Nat -> LFFam -> Type
data SplitMeta rs ys c fam where
    SMInLeft :: foreach (r :: MetaRule) -> fam :~: metaRuleFam r -> SplitMeta rs ys c fam
    SMInRight :: foreach (k :: Nat) -> lookupFam k ys :~: Just fam -> SplitMeta rs ys c fam

splitMetaAppend ::
    foreach (rs :: List MetaRule) (ys :: List LFFam) (c :: Nat) (fam :: LFFam) ->
    lookupFam c (appendFams (mapMetaFams rs) ys) :~: Just fam ->
    SplitMeta rs ys c fam
splitMetaAppend [] _ c _ eq = SMInRight c eq
splitMetaAppend (r : _) _ Zero _ eq = case eq of Refl -> SMInLeft r Refl
splitMetaAppend (_ : rs) ys (Succ c) fam eq = case splitMetaAppend rs ys c fam eq of
    SMInLeft r eqF -> SMInLeft r eqF
    SMInRight k eqR -> SMInRight k eqR

type SplitJudge :: List JudgeRule -> List LFFam -> Nat -> LFFam -> Type
data SplitJudge rs ys c fam where
    SJInLeft :: foreach (r :: JudgeRule) -> fam :~: judgeRuleFam r -> SplitJudge rs ys c fam
    SJInRight :: foreach (k :: Nat) -> lookupFam k ys :~: Just fam -> SplitJudge rs ys c fam

splitJudgeAppend ::
    foreach (rs :: List JudgeRule) (ys :: List LFFam) (c :: Nat) (fam :: LFFam) ->
    lookupFam c (appendFams (mapJudgeFams rs) ys) :~: Just fam ->
    SplitJudge rs ys c fam
splitJudgeAppend [] _ c _ eq = SJInRight c eq
splitJudgeAppend (r : _) _ Zero _ eq = case eq of Refl -> SJInLeft r Refl
splitJudgeAppend (_ : rs) ys (Succ c) fam eq = case splitJudgeAppend rs ys c fam eq of
    SJInLeft r eqF -> SJInLeft r eqF
    SJInRight k eqR -> SJInRight k eqR

type FoundSigDeclAt :: Nat -> Sig -> Nat -> LFFam -> Type
data FoundSigDeclAt base sig k fam where
    MkFoundSigDeclAt ::
        foreach (decl :: Decl) ->
        Lookup sig k decl ->
        fam :~: famSigLookup (encodeNat (plus base k)) (encodeDecl decl) ->
        FoundSigDeclAt base sig k fam

lookupSigDeclAxiom ::
    foreach (base :: Nat) (sig :: Sig) (k :: Nat) (fam :: LFFam) ->
    lookupFam k (sigDeclAxioms base sig) :~: Just fam ->
    FoundSigDeclAt base sig k fam
lookupSigDeclAxiom _ [] _ _ eq = case eq of {}
lookupSigDeclAxiom base (decl : _) Zero _ eq = case eq of
    Refl -> case plusZeroR base of Refl -> MkFoundSigDeclAt decl LHere Refl
lookupSigDeclAxiom base (_ : rest) (Succ k) fam eq =
    case lookupSigDeclAxiom (Succ base) rest k fam eq of
        MkFoundSigDeclAt decl lk eqF ->
            case plusSuccR base k of
                Refl -> MkFoundSigDeclAt decl (LThere lk) eqF

-- | Result of classifying constant @c@ in @coreSig sig@.
type FoundCoreRule :: Sig -> Nat -> LFFam -> Type
data FoundCoreRule sig c fam where
    FoundSyn :: foreach (r :: SynRule) -> synRuleNat r :~: c -> fam :~: synRuleFam r -> FoundCoreRule sig c fam
    FoundMeta :: foreach (r :: MetaRule) -> fam :~: metaRuleFam r -> FoundCoreRule sig c fam
    FoundJudge :: foreach (r :: JudgeRule) -> fam :~: judgeRuleFam r -> FoundCoreRule sig c fam
    FoundDeclAxiom ::
        foreach (d :: Nat) (decl :: Decl) ->
        Lookup sig d decl ->
        fam :~: famSigLookup (encodeNat d) (encodeDecl decl) ->
        FoundCoreRule sig c fam

{- | The complete first-order Edinburgh LF signature for Dependent Core over
datatype signature @sig@. All syntax constructors occupy indices @0..109@,
followed by relational meta-operations, Dependent Core typing/kinding/coercion
rules, and one lookup axiom per declaration in @sig@.

The rule-list generators ('synRulesA'..'synRulesD', 'metaRulesAt',
'judgeRulesAt', 'coreFamDeclsAt') withhold their 'SourceTable' bodies across
module boundaries so type-level reduction of @sigObjDecls (coreSig sig)@
stops immediately at the symbolic rule lists rather than normalizing all 430
LF families at compile time.
-}
coreSig :: Sig -> LFSig
coreSig sig =
    MkLFSig
        (coreFamDeclsAt MkSigTag)
        ( appendFams
            (mapSynFams (synRulesA MkSigTag))
            ( appendFams
                (mapSynFams (synRulesB MkSigTag))
                ( appendFams
                    (mapSynFams (synRulesC MkSigTag))
                    ( appendFams
                        (mapSynFams (synRulesD MkSigTag))
                        ( appendFams
                            (mapMetaFams (metaRulesAt MkSigTag))
                            (appendFams (mapJudgeFams (judgeRulesAt MkSigTag)) (sigDeclAxioms Zero sig))
                        )
                    )
                )
            )
        )
        []

-- | Classify constant @c@ looked up in @sigObjDecls (coreSig sig)@.
lookupCoreSig ::
    foreach (sig :: Sig) (c :: Nat) (fam :: LFFam) ->
    lookupFam c (sigObjDecls (coreSig sig)) :~: Just fam ->
    FoundCoreRule sig c fam
lookupCoreSig sig c fam eq =
    case splitSynAppend
        Zero
        (synRulesA MkSigTag)
        ( appendFams
            (mapSynFams (synRulesB MkSigTag))
            ( appendFams
                (mapSynFams (synRulesC MkSigTag))
                ( appendFams
                    (mapSynFams (synRulesD MkSigTag))
                    (appendFams (mapMetaFams (metaRulesAt MkSigTag)) (appendFams (mapJudgeFams (judgeRulesAt MkSigTag)) (sigDeclAxioms Zero sig)))
                )
            )
        )
        c
        fam
        allSynIndicesA
        eq of
        SSInLeft (FoundSynAt r eqIdx eqF) -> case addBasePlus Zero c of
            Refl -> FoundSyn r eqIdx eqF
        SSInRight k1 eqK1 eq1 ->
            case splitSynAppend
                (addBase Zero (lenSynList (synRulesA MkSigTag)))
                (synRulesB MkSigTag)
                ( appendFams
                    (mapSynFams (synRulesC MkSigTag))
                    ( appendFams
                        (mapSynFams (synRulesD MkSigTag))
                        (appendFams (mapMetaFams (metaRulesAt MkSigTag)) (appendFams (mapJudgeFams (judgeRulesAt MkSigTag)) (sigDeclAxioms Zero sig)))
                    )
                )
                k1
                fam
                allSynIndicesB
                eq1 of
                SSInLeft (FoundSynAt r eqIdx eqF) -> case eqK1 of
                    Refl -> case addBasePlus Zero c of
                        Refl -> FoundSyn r eqIdx eqF
                SSInRight k2 eqK2 eq2 ->
                    case splitSynAppend
                        (addBase (addBase Zero (lenSynList (synRulesA MkSigTag))) (lenSynList (synRulesB MkSigTag)))
                        (synRulesC MkSigTag)
                        ( appendFams
                            (mapSynFams (synRulesD MkSigTag))
                            (appendFams (mapMetaFams (metaRulesAt MkSigTag)) (appendFams (mapJudgeFams (judgeRulesAt MkSigTag)) (sigDeclAxioms Zero sig)))
                        )
                        k2
                        fam
                        allSynIndicesC
                        eq2 of
                        SSInLeft (FoundSynAt r eqIdx eqF) -> case eqK2 of
                            Refl -> case eqK1 of
                                Refl -> case addBasePlus Zero c of
                                    Refl -> FoundSyn r eqIdx eqF
                        SSInRight k3 eqK3 eq3 ->
                            case splitSynAppend
                                (addBase (addBase (addBase Zero (lenSynList (synRulesA MkSigTag))) (lenSynList (synRulesB MkSigTag))) (lenSynList (synRulesC MkSigTag)))
                                (synRulesD MkSigTag)
                                (appendFams (mapMetaFams (metaRulesAt MkSigTag)) (appendFams (mapJudgeFams (judgeRulesAt MkSigTag)) (sigDeclAxioms Zero sig)))
                                k3
                                fam
                                allSynIndicesD
                                eq3 of
                                SSInLeft (FoundSynAt r eqIdx eqF) -> case eqK3 of
                                    Refl -> case eqK2 of
                                        Refl -> case eqK1 of
                                            Refl -> case addBasePlus Zero c of
                                                Refl -> FoundSyn r eqIdx eqF
                                SSInRight k4 _ eq4 ->
                                    case splitMetaAppend
                                        (metaRulesAt MkSigTag)
                                        (appendFams (mapJudgeFams (judgeRulesAt MkSigTag)) (sigDeclAxioms Zero sig))
                                        k4
                                        fam
                                        eq4 of
                                        SMInLeft r eqF -> FoundMeta r eqF
                                        SMInRight k5 eq5 ->
                                            case splitJudgeAppend
                                                (judgeRulesAt MkSigTag)
                                                (sigDeclAxioms Zero sig)
                                                k5
                                                fam
                                                eq5 of
                                                SJInLeft r eqF -> FoundJudge r eqF
                                                SJInRight k6 eq6 ->
                                                    case lookupSigDeclAxiom Zero sig k6 fam eq6 of
                                                        MkFoundSigDeclAt decl lk eqF -> FoundDeclAxiom k6 decl lk eqF
