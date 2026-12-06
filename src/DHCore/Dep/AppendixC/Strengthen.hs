{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | General structural strengthening for the second kernel (Eisenberg's thesis,
Appendix C, Lemma C.11, parts 1 to 7).

Drops any unused binder @h@ at position @c@ witnessed by @Insert c h g g'@ —
including irrelevant type binders ('EType'), nominal and representational
coercion binders ('ECoer', 'ECoerR'), and unboxed term binders — without
requiring inhabitation of @h@.

Both shifted-syntax forms (@*StrengthenShift@ / @*StrengthenShiftEq@) and
freshness-based forms (@*Strengthen@ using "DHCore.Dep.Fresh") are exported.
-}
module DHCore.Dep.AppendixC.Strengthen (
    StrengthenKind (..),
    StrengthenCo (..),
    StrengthenCoArgs (..),
    StrengthenRCo (..),
    StrengthenRCoArgs (..),
    StrengthenTy (..),
    wfKindStrengthenShift (..),
    kindStrengthenShift (..),
    kindStrengthenShiftEq (..),
    kargsStrengthenShift (..),
    kfieldsStrengthenShift (..),
    matchHeadStrengthenShift (..),
    coStrengthenShift (..),
    coStrengthenShiftEq (..),
    coArgsStrengthenShift (..),
    rcoStrengthenShift (..),
    rcoStrengthenShiftEq (..),
    rcoArgsStrengthenShift (..),
    tyStrengthenShift (..),
    tyStrengthenShiftEq (..),
    altsStrengthenShift (..),
    altsRStrengthenShift (..),
    slotsOkStrengthenShift (..),
    slotsOkStrengthenShiftEnv (..),
    runtimeStrengthenShift (..),
    litBranchesStrengthenShift (..),
    wfEntryStrengthenShift (..),
    wfCtxStrengthen (..),
    StrengthenedWfKind (..),
    StrengthenedKind (..),
    StrengthenedCo (..),
    StrengthenedRCo (..),
    StrengthenedTy (..),
    StrengthenedStep (..),
    wfKindStrengthen (..),
    kindStrengthen (..),
    coStrengthen (..),
    rcoStrengthen (..),
    tyStrengthen (..),
    stepStrengthen (..),
    stepStrengthenShift (..),
    stepStrengthenShiftEq (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.AppendixC.Strengthen.Syntax (
    FunViewUnshift (..),
    InstSlotAtShiftInv (..),
    LookupShiftTyInv (..),
    LookupStr (..),
    ShiftConSpineInv (..),
    ShiftTwoSwap (..),
    StrengthenStep (..),
    WitnessStr (..),
    apartStrengthen,
    freshZeroUnshift,
    funViewUnshift,
    instSlotAtShiftInv,
    lookupShiftTyInv,
    lookupStrengthen,
    rigidHeadUnshift,
    selectedStrengthen,
    shiftKindInj,
    shiftSubstFreshCo,
    shiftSubstFreshE,
    shiftSubstFreshK,
    shiftSubstFreshRCo,
    shiftSubstFreshTy,
    shiftTConSpineInv,
    shiftTwoSwap,
    shiftTyInj,
    shiftTysInj,
    stepStrengthenShift,
    stepStrengthenShiftEq,
    stepsToStrengthenShiftEq,
    typeRetKindUnshift,
    valueStrengthenShift,
    witnessStrengthenShift,
 )
import DHCore.Dep.Context (
    Insert (..),
    Is (..),
    Is2 (..),
    conPartsKArgs,
    declKinds,
    fieldsVal,
    insertRel,
    lookupVal,
    slotVal,
    tConSpineConApp,
    tConSpineSound,
 )
import DHCore.Dep.Ends (pushEsOrd (..), pushEsOrdR (..), pushKosOrd (..), pushKosOrdR (..), pushXsOrd (..), pushXsOrdR (..))
import DHCore.Dep.Erase (eraseShiftTys, eraseTys (..))
import DHCore.Dep.Family.Equation (FamilyRule (..), patternArgs (..))
import DHCore.Dep.Fresh (FreshCo, FreshE, FreshK, FreshRCo, FreshTy)
import DHCore.Dep.Lemmas (shiftInstK, shiftInstTy, shiftShiftTy, shiftShiftTys)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Params (shiftParamsDK, shiftParamsDTy, shiftParamsKindU, shiftParamsListU, shiftParamsU, shiftTyArgs)
import DHCore.Dep.Prim (litType (..), primRep (..))
import DHCore.Dep.Retained (mkRetFun (..), shiftRetFun)
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Slot (..), galtTy (..), slotOrder (..))
import DHCore.Dep.Step (Step)
import DHCore.Dep.StepLemmas (
    shiftAdjusted,
    shiftApplyTyArgs,
    shiftCall,
    shiftCohRepl,
    shiftPackInst,
    shiftPiDRight,
    shiftPushEsOrd,
    shiftPushEsOrdR,
    shiftPushKosOrd,
    shiftPushKosOrdR,
    shiftPushXsOrd,
    shiftPushXsOrdR,
    shiftReflect,
    shiftRevTys,
    shiftUnreflect,
    shiftUnreflects,
    shiftWitnessInst,
 )
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    Ty (..),
    adjustPackWitness (..),
    altTy (..),
    applyArgs (..),
    caseTerm (..),
    coerRepl (..),
    cohEvidence (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    lowerTy (..),
    reflect (..),
    repRepl (..),
    retainedCaseTerm (..),
    revTys (..),
    shiftArgs (..),
    shiftCo (..),
    shiftCos (..),
    shiftE (..),
    shiftEs (..),
    shiftKind (..),
    shiftRArgs (..),
    shiftRCo (..),
    shiftTy (..),
    shiftTys (..),
    substCo (..),
    substE (..),
    substKind (..),
    substParams (..),
    substParamsD (..),
    substParamsKind (..),
    substParamsKindD (..),
    substParamsList (..),
    substRCo (..),
    substTy (..),
    tConApp (..),
    termRepl (..),
    tyArgs (..),
    typeRepl (..),
    unitBody (..),
    unreflect (..),
    unreflects (..),
 )
import DHCore.Dep.Typing (
    AltsOk (..),
    AltsROk (..),
    CoArgs (..),
    CoHas (..),
    Entry (..),
    HasKind (..),
    HasType (..),
    KArgs (..),
    KFields (..),
    LitBranches (..),
    MatchHead (..),
    RCoArgs (..),
    RCoHas (..),
    Role,
    RuntimeType (..),
    Sig,
    SlotsOk (..),
    WfKind (..),
    declKind (..),
    declParams (..),
    relCtx (..),
    sameLenKindsShift,
    shiftEntry (..),
 )
import DHCore.Dep.Weaken (consVal, shiftAltTy, shiftGAltTy)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Outcome of strengthening a kinding derivation for @shiftTy c t@.
type StrengthenKind :: Sig -> Nat -> List Entry -> Ty -> Kind -> Type
data StrengthenKind sig c g t k' where
    StrengthenKind ::
        Is k ->
        k' :~: shiftKind c k ->
        HasKind sig g t k ->
        StrengthenKind sig c g t k'

-- | Outcome of strengthening a nominal coercion derivation for @shiftCo c co@.
type StrengthenCo :: Sig -> Nat -> List Entry -> Co -> Ty -> Ty -> Type
data StrengthenCo sig c g co t1' t2' where
    StrengthenCo ::
        Is t1 ->
        Is t2 ->
        t1' :~: shiftTy c t1 ->
        t2' :~: shiftTy c t2 ->
        CoHas sig g co t1 t2 ->
        StrengthenCo sig c g co t1' t2'

-- | Outcome of strengthening a list of nominal coercions.
type StrengthenCoArgs :: Sig -> Nat -> List Entry -> List Co -> List Ty -> List Ty -> Type
data StrengthenCoArgs sig c g kos ts1' ts2' where
    StrengthenCoArgs ::
        Is ts1 ->
        Is ts2 ->
        ts1' :~: shiftTys c ts1 ->
        ts2' :~: shiftTys c ts2 ->
        CoArgs sig g kos ts1 ts2 ->
        StrengthenCoArgs sig c g kos ts1' ts2'

-- | Outcome of strengthening a representational coercion derivation for @shiftRCo c rco@.
type StrengthenRCo :: Sig -> Nat -> List Entry -> RCo -> Ty -> Ty -> Type
data StrengthenRCo sig c g rco t1' t2' where
    StrengthenRCo ::
        Is t1 ->
        Is t2 ->
        t1' :~: shiftTy c t1 ->
        t2' :~: shiftTy c t2 ->
        RCoHas sig g rco t1 t2 ->
        StrengthenRCo sig c g rco t1' t2'

-- | Outcome of strengthening a list of role-tagged coercion arguments.
type StrengthenRCoArgs :: Sig -> Nat -> List Entry -> List RArg -> List Role -> List Ty -> List Ty -> Type
data StrengthenRCoArgs sig c g rargs rs ts1' ts2' where
    StrengthenRCoArgs ::
        Is ts1 ->
        Is ts2 ->
        ts1' :~: shiftTys c ts1 ->
        ts2' :~: shiftTys c ts2 ->
        RCoArgs sig g rargs rs ts1 ts2 ->
        StrengthenRCoArgs sig c g rargs rs ts1' ts2'

-- | Outcome of strengthening a typing derivation for @shiftE c e@.
type StrengthenTy :: Sig -> Nat -> List Entry -> Expr -> Ty -> Type
data StrengthenTy sig c g e a' where
    StrengthenTy ::
        Is a ->
        a' :~: shiftTy c a ->
        HasType sig g e a ->
        StrengthenTy sig c g e a'

-- | Lemma C.11 (shifted kind well-formedness): strengthen 'WfKind' past 'Insert'.
wfKindStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (k :: Kind) ->
    Insert c en g g' ->
    WfKind sig g' (shiftKind c k) ->
    WfKind sig g k
wfKindStrengthenShift _ _ _ KType _ WfKType = WfKType
wfKindStrengthenShift _ _ _ (KTy (TPrim _)) _ WfKPrimIndex = WfKPrimIndex
wfKindStrengthenShift sig c g (KTy a) ins (WfKTy ka) = case kindStrengthenShift sig c g a ins ka of
    StrengthenKind (Is KType) Refl ka0 -> WfKTy ka0
    StrengthenKind (Is (KUnboxed _)) eq _ -> case eq of {}
    StrengthenKind (Is (KTy _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun _ _ _)) eq _ -> case eq of {}
wfKindStrengthenShift sig c g (KFun m k1 k2) ins (WfKFun km wk1 wk2 trk) =
    case kindStrengthenShift sig c g m ins km of
        StrengthenKind (Is (KTy TMatchability)) Refl km0 ->
            WfKFun
                km0
                (wfKindStrengthenShift sig c g k1 ins wk1)
                (wfKindStrengthenShift sig (Succ c) (EType k1 : g) k2 (InsS ins) wk2)
                (typeRetKindUnshift (Succ c) k2 trk)
        StrengthenKind (Is (KTy (TVar _))) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (THidden _))) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (TArr _ _ _))) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (TAll _ _ _))) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (TExists _ _ _))) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (TPi _ _ _))) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (TCoArr _ _ _))) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (TCoArrR _ _ _))) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (TCon _))) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (TFam _ _))) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (TPrim _))) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (TApp _ _))) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (TCast _ _))) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (TCo _))) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (TPro _ _ _ _))) eq _ -> case eq of {}
        StrengthenKind (Is (KTy (TTm _))) eq _ -> case eq of {}
        StrengthenKind (Is KType) eq _ -> case eq of {}
        StrengthenKind (Is (KUnboxed _)) eq _ -> case eq of {}
        StrengthenKind (Is (KFun _ _ _)) eq _ -> case eq of {}
wfKindStrengthenShift _ _ _ (KUnboxed _) _ wk = case wk of {}

-- | Match a shifted kind equality against 'KType'.
expectKType :: foreach (c :: Nat) (k :: Kind) -> KType :~: shiftKind c k -> k :~: KType
expectKType _ KType Refl = Refl
expectKType _ (KUnboxed _) eq = case eq of {}
expectKType _ (KTy _) eq = case eq of {}
expectKType _ (KFun _ _ _) eq = case eq of {}

-- | Match a shifted kind equality against @KTy TMatchability@.
expectKMatch :: foreach (c :: Nat) (k :: Kind) -> KTy TMatchability :~: shiftKind c k -> k :~: KTy TMatchability
expectKMatch _ (KTy TMatchability) Refl = Refl
expectKMatch _ (KTy (TVar _)) eq = case eq of {}
expectKMatch _ (KTy (THidden _)) eq = case eq of {}
expectKMatch _ (KTy (TArr _ _ _)) eq = case eq of {}
expectKMatch _ (KTy (TAll _ _ _)) eq = case eq of {}
expectKMatch _ (KTy (TExists _ _ _)) eq = case eq of {}
expectKMatch _ (KTy (TPi _ _ _)) eq = case eq of {}
expectKMatch _ (KTy (TCoArr _ _ _)) eq = case eq of {}
expectKMatch _ (KTy (TCoArrR _ _ _)) eq = case eq of {}
expectKMatch _ (KTy (TCon _)) eq = case eq of {}
expectKMatch _ (KTy (TFam _ _)) eq = case eq of {}
expectKMatch _ (KTy (TPrim _)) eq = case eq of {}
expectKMatch _ (KTy (TApp _ _)) eq = case eq of {}
expectKMatch _ (KTy (TCast _ _)) eq = case eq of {}
expectKMatch _ (KTy (TCo _)) eq = case eq of {}
expectKMatch _ (KTy (TPro _ _ _ _)) eq = case eq of {}
expectKMatch _ (KTy (TTm _)) eq = case eq of {}
expectKMatch _ KType eq = case eq of {}
expectKMatch _ (KUnboxed _) eq = case eq of {}
expectKMatch _ (KFun _ _ _) eq = case eq of {}

-- | Lemma C.11 part 1 (kinding, shifted form): strengthen 'HasKind' past 'Insert'.
kindStrengthenShift ::
    forall en g' k'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) ->
    Insert c en g g' ->
    HasKind sig g' (shiftTy c t) k' ->
    StrengthenKind sig c g t k'
kindStrengthenShift _ _ _ TMatchability _ KMatchability = StrengthenKind (Is KType) Refl KMatchability
kindStrengthenShift _ c g (TVar x) ins (KVarT l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (EType k0)) Refl l0 -> StrengthenKind (Is k0) Refl (KVarT l0)
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
kindStrengthenShift _ c g (TVar x) ins (KVarTR l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ETypeR a0)) Refl l0 -> StrengthenKind (Is (KTy a0)) Refl (KVarTR l0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
kindStrengthenShift _ c g (TVar x) ins (KVarR l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ERet a0)) Refl l0 -> StrengthenKind (Is (KTy a0)) Refl (KVarR l0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
kindStrengthenShift _ c g (TVar x) ins (KVarO l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ETerm a0)) Refl l0 -> StrengthenKind (Is (KTy a0)) Refl (KVarO l0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
kindStrengthenShift _ _ _ (TPrim p) _ KPrim = StrengthenKind (Is (KUnboxed (primRep p))) Refl KPrim
kindStrengthenShift sig c g (TArr m a (TPrim _)) ins (KArrPrim km ka) =
    case kindStrengthenShift sig c g m ins km of
        StrengthenKind (Is kmk) eqm km0 -> case expectKMatch c kmk eqm of
            Refl -> case kindStrengthenShift sig c g a ins ka of
                StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
                    Refl -> StrengthenKind (Is KType) Refl (KArrPrim km0 ka0)
kindStrengthenShift sig c g (TArr m a b) ins (KArr km ka kb) =
    case kindStrengthenShift sig c g m ins km of
        StrengthenKind (Is kmk) eqm km0 -> case expectKMatch c kmk eqm of
            Refl -> case kindStrengthenShift sig c g a ins ka of
                StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
                    Refl -> case kindStrengthenShift sig c g b ins kb of
                        StrengthenKind (Is kbk) eqb kb0 -> case expectKType c kbk eqb of
                            Refl -> StrengthenKind (Is KType) Refl (KArr km0 ka0 kb0)
kindStrengthenShift sig c g (TAll m k b) ins (KAll km wk kb) =
    case kindStrengthenShift sig c g m ins km of
        StrengthenKind (Is kmk) eqm km0 -> case expectKMatch c kmk eqm of
            Refl -> case kindStrengthenShift sig (Succ c) (EType k : g) b (InsS ins) kb of
                StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                    Refl -> StrengthenKind (Is KType) Refl (KAll km0 (wfKindStrengthenShift sig c g k ins wk) kb0)
kindStrengthenShift sig c g (TExists _ k b) ins (KExists wk kb) =
    case kindStrengthenShift sig (Succ c) (EType k : g) b (InsS ins) kb of
        StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
            Refl -> StrengthenKind (Is KType) Refl (KExists (wfKindStrengthenShift sig c g k ins wk) kb0)
kindStrengthenShift sig c g (TPi vis a b) ins (KPi eqPi ka kb) =
    case shiftRetFun c vis a b of
        Refl -> case shiftTyInj c (mkRetFun vis a b) (TPi vis a b) eqPi of
            eqPi0 -> case kindStrengthenShift sig c g a ins ka of
                StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
                    Refl -> case kindStrengthenShift sig (Succ c) (ERet a : g) b (InsS ins) kb of
                        StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                            Refl -> StrengthenKind (Is KType) Refl (KPi eqPi0 ka0 kb0)
kindStrengthenShift sig c g (TCoArr t1 t2 b) ins (KCoArr k1 k2 kb) =
    case kindStrengthenShift sig c g t1 ins k1 of
        StrengthenKind (Is kk1) Refl k10 -> case kindStrengthenShift sig c g t2 ins k2 of
            StrengthenKind (Is kk2) eq2 k20 -> case shiftKindInj c kk1 kk2 eq2 of
                Refl -> case kindStrengthenShift sig (Succ c) (ECoer t1 t2 : g) b (InsS ins) kb of
                    StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                        Refl -> StrengthenKind (Is KType) Refl (KCoArr k10 k20 kb0)
kindStrengthenShift sig c g (TCoArrR t1 t2 b) ins (KCoArrR k1 k2 kb) =
    case kindStrengthenShift sig c g t1 ins k1 of
        StrengthenKind (Is kk1) eq1 k10 -> case expectKType c kk1 eq1 of
            Refl -> case kindStrengthenShift sig c g t2 ins k2 of
                StrengthenKind (Is kk2) eq2 k20 -> case expectKType c kk2 eq2 of
                    Refl -> case kindStrengthenShift sig (Succ c) (ECoerR t1 t2 : g) b (InsS ins) kb of
                        StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                            Refl -> StrengthenKind (Is KType) Refl (KCoArrR k10 k20 kb0)
kindStrengthenShift sig c _ (TCon _) _ (KCon l) = case lookupVal sig l of
    Is decl -> case shiftParamsKindU c [] (declKind (declParams decl)) of
        Refl -> StrengthenKind (Is (substParamsKind [] (declKind (declParams decl)))) Refl (KCon l)
kindStrengthenShift sig c g (TApp f a) ins (KApp hf ha trk) =
    case kindStrengthenShift sig c g f ins hf of
        StrengthenKind (Is (KFun _ k1 k2)) Refl hf0 ->
            case kindStrengthenShift sig c g a ins ha of
                StrengthenKind (Is k1') eq1 ha0 -> case shiftKindInj c k1 k1' eq1 of
                    Refl -> case shiftInstK Zero c LEZero (typeRepl a) k2 of
                        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect a) of
                            Refl -> case shiftUnreflect c a of
                                Refl ->
                                    StrengthenKind
                                        (Is (substKind Zero (typeRepl a) k2))
                                        Refl
                                        (KApp hf0 ha0 (typeRetKindUnshift (Succ c) k2 trk))
        StrengthenKind (Is KType) eq _ -> case eq of {}
        StrengthenKind (Is (KUnboxed _)) eq _ -> case eq of {}
        StrengthenKind (Is (KTy _)) eq _ -> case eq of {}
kindStrengthenShift sig c g (TCast t rco) ins (KCast ht hr) =
    case kindStrengthenShift sig c g t ins ht of
        StrengthenKind (Is (KFun m2 k2a k2b)) Refl ht0 ->
            case rcoStrengthenShift sig c g rco ins hr of
                StrengthenRCo (Is (TAll _ (KFun m1 k1a k1b) _)) (Is (TAll _ (KFun m2' k2a' k2b') _)) Refl eq2 hr0 ->
                    case shiftKindInj c (KFun m2 k2a k2b) (KFun m2' k2a' k2b') (case eq2 of Refl -> Refl) of
                        Refl -> StrengthenKind (Is (KFun m1 k1a k1b)) Refl (KCast ht0 hr0)
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TAll _ KType _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TAll _ (KUnboxed _) _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TAll _ (KTy _) _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TVar _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is TMatchability) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (THidden _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TArr _ _ _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TExists _ _ _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TPi _ _ _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TCoArr _ _ _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TCoArrR _ _ _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TCon _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TFam _ _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TPrim _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TApp _ _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TCast _ _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TCo _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TPro _ _ _ _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ (KFun _ _ _) _)) (Is (TTm _)) Refl eq2 _ -> case eq2 of {}
                StrengthenRCo (Is (TAll _ KType _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TAll _ (KUnboxed _) _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TAll _ (KTy _) _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TVar _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is TMatchability) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (THidden _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TArr _ _ _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TExists _ _ _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TPi _ _ _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TCoArr _ _ _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TCoArrR _ _ _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TCon _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TFam _ _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TPrim _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TApp _ _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TCast _ _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TCo _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TPro _ _ _ _)) _ eq1 _ _ -> case eq1 of {}
                StrengthenRCo (Is (TTm _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenKind (Is KType) eq _ -> case eq of {}
        StrengthenKind (Is (KUnboxed _)) eq _ -> case eq of {}
        StrengthenKind (Is (KTy _)) eq _ -> case eq of {}
kindStrengthenShift sig c g (THidden p) ins (KHidden trk dp) =
    case tyStrengthenShift sig c (relCtx g) p (insertRel g ins) dp of
        StrengthenTy (Is (TExists _ k _)) Refl dp0 ->
            StrengthenKind (Is k) Refl (KHidden (typeRetKindUnshift c k trk) dp0)
        StrengthenTy (Is (TVar _)) eq _ -> case eq of {}
        StrengthenTy (Is TMatchability) eq _ -> case eq of {}
        StrengthenTy (Is (THidden _)) eq _ -> case eq of {}
        StrengthenTy (Is (TArr _ _ _)) eq _ -> case eq of {}
        StrengthenTy (Is (TAll _ _ _)) eq _ -> case eq of {}
        StrengthenTy (Is (TPi _ _ _)) eq _ -> case eq of {}
        StrengthenTy (Is (TCoArr _ _ _)) eq _ -> case eq of {}
        StrengthenTy (Is (TCoArrR _ _ _)) eq _ -> case eq of {}
        StrengthenTy (Is (TCon _)) eq _ -> case eq of {}
        StrengthenTy (Is (TFam _ _)) eq _ -> case eq of {}
        StrengthenTy (Is (TPrim _)) eq _ -> case eq of {}
        StrengthenTy (Is (TApp _ _)) eq _ -> case eq of {}
        StrengthenTy (Is (TCast _ _)) eq _ -> case eq of {}
        StrengthenTy (Is (TCo _)) eq _ -> case eq of {}
        StrengthenTy (Is (TPro _ _ _ _)) eq _ -> case eq of {}
        StrengthenTy (Is (TTm _)) eq _ -> case eq of {}
kindStrengthenShift sig c g (TFam _ args) ins (KFamily l ka) = case lookupVal sig l of
    Is (MkFamilyDecl ks _ _) -> StrengthenKind (Is KType) Refl (KFamily l (kargsStrengthenShift sig c g args ks [] ins ka))
kindStrengthenShift sig c g (TPro d _ ts fs) ins (KPro l ka lc fo kf) =
    case declKinds sig l of
        Is ks -> case consVal sig l of
            Is cs -> case lookupVal cs lc of
                Is (MkCon slots) -> case fieldsVal slots fo of
                    Is fts -> case shiftRevTys c ts of
                        Refl -> case shiftParamsListU c (revTys ts) fts of
                            Refl -> case shiftApplyTyArgs c (TCon d) ts of
                                Refl ->
                                    StrengthenKind
                                        (Is (KTy (tConApp d ts)))
                                        Refl
                                        (KPro l (kargsStrengthenShift sig c g ts ks [] ins ka) lc fo (kfieldsStrengthenShift sig c g fs (substParamsList (revTys ts) fts) ins kf))
kindStrengthenShift sig c g (TTm e) ins (KTm de eq) =
    case tyStrengthenShift sig c (relCtx g) e (insertRel g ins) de of
        StrengthenTy (Is a) Refl de0 -> case shiftReflect c e of
            Refl -> StrengthenKind (Is (KTy a)) Refl (KTm de0 (shiftTyInj c (reflect e) (TTm e) eq))
kindStrengthenShift _ _ _ (TCo _) _ hk = case hk of {}

-- | Strengthen 'KArgs' past 'Insert'.
kargsStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    Insert c en g g' ->
    KArgs sig g' (shiftTys c ts) ks (shiftTys c env) ->
    KArgs sig g ts ks env
kargsStrengthenShift _ _ _ [] [] _ _ KArgsNil = KArgsNil
kargsStrengthenShift sig c g (t : ts) (k : ks) env ins (KArgsCons hk ka) =
    case shiftParamsKindU c env k of
        Refl -> case kindStrengthenShift sig c g t ins hk of
            StrengthenKind (Is k0) eq hk0 -> case shiftKindInj c (substParamsKind env k) k0 eq of
                Refl -> KArgsCons hk0 (kargsStrengthenShift sig c g ts ks (t : env) ins ka)
kargsStrengthenShift _ _ _ [] (_ : _) _ _ ka = case ka of {}
kargsStrengthenShift _ _ _ (_ : _) [] _ _ ka = case ka of {}

-- | Strengthen 'KFields' past 'Insert'.
kfieldsStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (fs :: List Ty) (fts :: List Ty) ->
    Insert c en g g' ->
    KFields sig g' (shiftTys c fs) (shiftTys c fts) ->
    KFields sig g fs fts
kfieldsStrengthenShift _ _ _ [] [] _ KFieldsNil = KFieldsNil
kfieldsStrengthenShift sig c g (f : fs) (ft : fts) ins (KFieldsCons hk kf) =
    case kindStrengthenShift sig c g f ins hk of
        StrengthenKind (Is k0) eq hk0 -> case shiftKindInj c (KTy ft) k0 eq of
            Refl -> KFieldsCons hk0 (kfieldsStrengthenShift sig c g fs fts ins kf)
kfieldsStrengthenShift _ _ _ [] (_ : _) _ kf = case kf of {}
kfieldsStrengthenShift _ _ _ (_ : _) [] _ kf = case kf of {}

-- | Strengthen 'MatchHead' past 'Insert'.
matchHeadStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (f :: Ty) ->
    Insert c en g g' ->
    MatchHead sig g' (shiftTy c f) ->
    MatchHead sig g f
matchHeadStrengthenShift _ c _ f _ (MHRigid h) = MHRigid (rigidHeadUnshift c f h)
matchHeadStrengthenShift sig c g f ins (MHTyped hk) = case kindStrengthenShift sig c g f ins hk of
    StrengthenKind (Is (KFun (TTm (EMatch Matchable)) _ _)) Refl hk0 -> MHTyped hk0
    StrengthenKind (Is (KFun (TTm (EMatch Unmatchable)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (EVar _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ELam _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ELamR _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (EApp _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ETLam _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ETApp _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ECoLam _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ECoLamR _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (EPack _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (EUnpack _ _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (EObservedCase _ _ _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (EObservedField _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (EPrivateField _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (EUnpackNested _ _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (EUnpackCase _ _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (EUnpackPack _ _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ECoApp _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ECoAppR _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ECast _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ECastR _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ECon _ _ _ _ _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ECaseLit _ _ _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ECase _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ECaseMatch _ _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ECaseR _ _ _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ELet _ _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (EFix _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ELit _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (ETy _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TTm (EAbsurd _ _)) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TVar _) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun TMatchability _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (THidden _) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TArr _ _ _) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TAll _ _ _) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TExists _ _ _) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TPi _ _ _) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TCoArr _ _ _) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TCoArrR _ _ _) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TCon _) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TFam _ _) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TPrim _) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TApp _ _) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TCast _ _) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TCo _) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is (KFun (TPro _ _ _ _) _ _)) eq _ -> case eq of {}
    StrengthenKind (Is KType) eq _ -> case eq of {}
    StrengthenKind (Is (KUnboxed _)) eq _ -> case eq of {}
    StrengthenKind (Is (KTy _)) eq _ -> case eq of {}

-- | Lemma C.11 part 2 (nominal coercions, shifted form): strengthen 'CoHas' past 'Insert'.
coStrengthenShift ::
    forall en g' t1' t2'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (co :: Co) ->
    Insert c en g g' ->
    CoHas sig g' (shiftCo c co) t1' t2' ->
    StrengthenCo sig c g co t1' t2'
coStrengthenShift _ _ _ (CoRefl t) _ CRefl = StrengthenCo (Is t) (Is t) Refl Refl CRefl
coStrengthenShift sig c g (CoSym co) ins (CSym d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo t1 t2 Refl Refl d0 -> StrengthenCo t2 t1 Refl Refl (CSym d0)
coStrengthenShift sig c g (CoTrans c1 c2) ins (CTrans d1 d2) =
    case coStrengthenShift sig c g c1 ins d1 of
        StrengthenCo t1 (Is t2) Refl Refl d10 -> case coStrengthenShift sig c g c2 ins d2 of
            StrengthenCo (Is t2') t3 eq2 Refl d20 -> case shiftTyInj c t2 t2' eq2 of
                Refl -> StrengthenCo t1 t3 Refl Refl (CTrans d10 d20)
coStrengthenShift _ c g (CoVar x) ins (CVar l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ECoer t1 t2)) Refl l0 -> StrengthenCo (Is t1) (Is t2) Refl Refl (CVar l0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
coStrengthenShift sig c g (CoFamily f _ ts pats) ins (CFamily l li ka chosen) =
    case lookupVal sig l of
        Is (MkFamilyDecl _ _ rules) -> case lookupVal rules li of
            Is (MkFamilyRule binds ps rhs) -> case shiftRevTys c ts of
                Refl -> case shiftParamsListU c (revTys ts) (patternArgs Zero ps) of
                    Refl -> case shiftParamsU c (revTys ts) rhs of
                        Refl -> case shiftTysInj c pats (substParamsList (revTys ts) (patternArgs Zero ps)) Refl of
                            Refl -> case eraseShiftTys c (substParamsList (revTys ts) (patternArgs Zero ps)) of
                                Refl -> case eraseShiftTys c (revTys ts) of
                                    Refl ->
                                        StrengthenCo
                                            (Is (TFam f (substParamsList (revTys ts) (patternArgs Zero ps))))
                                            (Is (substParams (revTys ts) rhs))
                                            Refl
                                            Refl
                                            ( CFamily
                                                l
                                                li
                                                (kargsStrengthenShift sig c g ts binds [] ins ka)
                                                (selectedStrengthen c rules (eraseTys (substParamsList (revTys ts) (patternArgs Zero ps))) (eraseTys (revTys ts)) chosen)
                                            )
coStrengthenShift sig c g (CoFamilyCong f cs) ins (CFamilyCong l ds ka kb) =
    case lookupVal sig l of
        Is (MkFamilyDecl ks _ _) -> case coArgsStrengthenShift sig c g cs ins ds of
            StrengthenCoArgs (Is as) (Is bs) Refl Refl ds0 ->
                StrengthenCo
                    (Is (TFam f as))
                    (Is (TFam f bs))
                    Refl
                    Refl
                    (CFamilyCong l ds0 (kargsStrengthenShift sig c g as ks [] ins ka) (kargsStrengthenShift sig c g bs ks [] ins kb))
coStrengthenShift sig c g (CoCon d kos) ins (CCon ks) =
    case coArgsStrengthenShift sig c g kos ins ks of
        StrengthenCoArgs (Is ts1) (Is ts2) Refl Refl ks0 ->
            case shiftApplyTyArgs c (TCon d) ts1 of
                Refl -> case shiftApplyTyArgs c (TCon d) ts2 of
                    Refl -> StrengthenCo (Is (tConApp d ts1)) (Is (tConApp d ts2)) Refl Refl (CCon ks0)
coStrengthenShift sig c g (CoApp c1 c2) ins (CApp d1 d2 k1 k2) =
    case coStrengthenShift sig c g c1 ins d1 of
        StrengthenCo (Is f1) (Is f2) Refl Refl d10 ->
            case coStrengthenShift sig c g c2 ins d2 of
                StrengthenCo (Is a1) (Is a2) Refl Refl d20 ->
                    case kindStrengthenShift sig c g (TApp f1 a1) ins k1 of
                        StrengthenKind (Is kk1) Refl k10 ->
                            case kindStrengthenShift sig c g (TApp f2 a2) ins k2 of
                                StrengthenKind (Is kk2) eqk k20 -> case shiftKindInj c kk1 kk2 eqk of
                                    Refl -> StrengthenCo (Is (TApp f1 a1)) (Is (TApp f2 a2)) Refl Refl (CApp d10 d20 k10 k20)
coStrengthenShift sig c g (CoAppL co) ins (CAppL h1 h2 d) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is (TApp f1 _)) (Is (TApp f2 _)) Refl Refl d0 ->
            StrengthenCo (Is f1) (Is f2) Refl Refl (CAppL (matchHeadStrengthenShift sig c g f1 ins h1) (matchHeadStrengthenShift sig c g f2 ins h2) d0)
        StrengthenCo (Is (TApp _ _)) (Is (TVar _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is TMatchability) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (THidden _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TArr _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TAll _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TExists _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TPi _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TCoArr _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TCoArrR _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TCon _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TFam _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TPrim _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TCast _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TCo _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TPro _ _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TTm _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TVar _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is TMatchability) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (THidden _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TArr _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TAll _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TExists _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TPi _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TCoArr _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TCoArrR _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TCon _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TFam _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TPrim _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TCast _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TCo _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TPro _ _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TTm _)) _ eq1 _ _ -> case eq1 of {}
coStrengthenShift sig c g (CoAppR co) ins (CAppR h1 h2 d) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is (TApp f1 a1)) (Is (TApp f2 a2)) Refl Refl d0 ->
            StrengthenCo (Is a1) (Is a2) Refl Refl (CAppR (matchHeadStrengthenShift sig c g f1 ins h1) (matchHeadStrengthenShift sig c g f2 ins h2) d0)
        StrengthenCo (Is (TApp _ _)) (Is (TVar _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is TMatchability) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (THidden _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TArr _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TAll _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TExists _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TPi _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TCoArr _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TCoArrR _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TCon _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TFam _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TPrim _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TCast _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TCo _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TPro _ _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TApp _ _)) (Is (TTm _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TVar _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is TMatchability) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (THidden _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TArr _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TAll _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TExists _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TPi _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TCoArr _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TCoArrR _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TCon _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TFam _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TPrim _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TCast _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TCo _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TPro _ _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TTm _)) _ eq1 _ _ -> case eq1 of {}
coStrengthenShift sig c g (CoPro d i ts kos) ins (CPro ks) =
    case coArgsStrengthenShift sig c g kos ins ks of
        StrengthenCoArgs (Is fs1) (Is fs2) Refl Refl ks0 ->
            StrengthenCo (Is (TPro d i ts fs1)) (Is (TPro d i ts fs2)) Refl Refl (CPro ks0)
coStrengthenShift sig c g (CoStep e e') ins (CStep st de') =
    case tyStrengthenShift sig c (relCtx g) e' (insertRel g ins) de' of
        StrengthenTy _ _ de0' -> case shiftReflect c e' of
            Refl -> StrengthenCo (Is (TTm e)) (Is (reflect e')) Refl Refl (CStep (stepStrengthenShiftEq sig c e e' st) de0')
coStrengthenShift sig c g (CoNth _ co) ins (CNthCon d eq1 eq2 l1 l2) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is u1) (Is u2) Refl Refl d0 ->
            case shiftTConSpineInv c u1 eq1 of
                ShiftConSpineInv (Is ts1) Refl eq10 ->
                    case shiftTConSpineInv c u2 eq2 of
                        ShiftConSpineInv (Is ts2) Refl eq20 ->
                            case lookupShiftTyInv c ts1 l1 of
                                LookupShiftTyInv t1 Refl l10 ->
                                    case lookupShiftTyInv c ts2 l2 of
                                        LookupShiftTyInv t2 Refl l20 ->
                                            StrengthenCo t1 t2 Refl Refl (CNthCon d0 eq10 eq20 l10 l20)
coStrengthenShift sig c g (CoNth _ co) ins (CNthPro d l1 l2) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is (TPro _ _ _ fs1)) (Is (TPro _ _ _ fs2)) Refl Refl d0 ->
            case lookupShiftTyInv c fs1 l1 of
                LookupShiftTyInv f1 Refl l10 ->
                    case lookupShiftTyInv c fs2 l2 of
                        LookupShiftTyInv f2 Refl l20 ->
                            StrengthenCo f1 f2 Refl Refl (CNthPro d0 l10 l20)
        StrengthenCo (Is (TPro _ _ _ _)) (Is (TVar _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TPro _ _ _ _)) (Is TMatchability) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TPro _ _ _ _)) (Is (THidden _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TPro _ _ _ _)) (Is (TArr _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TPro _ _ _ _)) (Is (TAll _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TPro _ _ _ _)) (Is (TExists _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TPro _ _ _ _)) (Is (TPi _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TPro _ _ _ _)) (Is (TCoArr _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TPro _ _ _ _)) (Is (TCoArrR _ _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TPro _ _ _ _)) (Is (TCon _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TPro _ _ _ _)) (Is (TFam _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TPro _ _ _ _)) (Is (TPrim _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TPro _ _ _ _)) (Is (TApp _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TPro _ _ _ _)) (Is (TCast _ _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TPro _ _ _ _)) (Is (TCo _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TPro _ _ _ _)) (Is (TTm _)) Refl eq2 _ -> case eq2 of {}
        StrengthenCo (Is (TVar _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is TMatchability) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (THidden _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TArr _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TAll _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TExists _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TPi _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TCoArr _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TCoArrR _ _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TCon _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TFam _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TPrim _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TApp _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TCast _ _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TCo _)) _ eq1 _ _ -> case eq1 of {}
        StrengthenCo (Is (TTm _)) _ eq1 _ _ -> case eq1 of {}
coStrengthenShift sig c g (CoCaseR i k1 k2 r s ks) ins (CCaseR di dr ds dks dl du) =
    case coStrengthenShift sig c g i ins di of
        StrengthenCo (Is i1) (Is i2) Refl Refl di0 ->
            case coStrengthenShift sig c g r ins dr of
                StrengthenCo (Is r1) (Is r2) Refl Refl dr0 ->
                    case coStrengthenShift sig c g s ins ds of
                        StrengthenCo (Is s1) (Is s2) Refl Refl ds0 ->
                            case coArgsStrengthenShift sig c g ks ins dks of
                                StrengthenCoArgs (Is as) (Is bs) Refl Refl dks0 ->
                                    case shiftUnreflect c s1 of
                                        Refl -> case shiftUnreflect c s2 of
                                            Refl -> case shiftUnreflects c as of
                                                Refl -> case shiftUnreflects c bs of
                                                    Refl ->
                                                        case tyStrengthenShift sig c (relCtx g) (retainedCaseTerm i1 k1 r1 s1 as) (insertRel g ins) dl of
                                                            StrengthenTy (Is r1') eq1 dl0 -> case shiftTyInj c r1 r1' eq1 of
                                                                Refl -> case tyStrengthenShift sig c (relCtx g) (retainedCaseTerm i2 k2 r2 s2 bs) (insertRel g ins) du of
                                                                    StrengthenTy (Is r2') eq2 du0 -> case shiftTyInj c r2 r2' eq2 of
                                                                        Refl ->
                                                                            StrengthenCo
                                                                                (Is (TTm (retainedCaseTerm i1 k1 r1 s1 as)))
                                                                                (Is (TTm (retainedCaseTerm i2 k2 r2 s2 bs)))
                                                                                Refl
                                                                                Refl
                                                                                (CCaseR di0 dr0 ds0 dks0 dl0 du0)
coStrengthenShift sig c g (CoCase r s ks) ins (CCase dr ds dks dl du) =
    case coStrengthenShift sig c g r ins dr of
        StrengthenCo (Is r1) (Is r2) Refl Refl dr0 ->
            case coStrengthenShift sig c g s ins ds of
                StrengthenCo (Is s1) (Is s2) Refl Refl ds0 ->
                    case coArgsStrengthenShift sig c g ks ins dks of
                        StrengthenCoArgs (Is as) (Is bs) Refl Refl dks0 ->
                            case shiftUnreflect c s1 of
                                Refl -> case shiftUnreflect c s2 of
                                    Refl -> case shiftUnreflects c as of
                                        Refl -> case shiftUnreflects c bs of
                                            Refl ->
                                                case tyStrengthenShift sig c (relCtx g) (caseTerm r1 s1 as) (insertRel g ins) dl of
                                                    StrengthenTy (Is r1') eq1 dl0 -> case shiftTyInj c r1 r1' eq1 of
                                                        Refl -> case tyStrengthenShift sig c (relCtx g) (caseTerm r2 s2 bs) (insertRel g ins) du of
                                                            StrengthenTy (Is r2') eq2 du0 -> case shiftTyInj c r2 r2' eq2 of
                                                                Refl ->
                                                                    StrengthenCo
                                                                        (Is (TTm (caseTerm r1 s1 as)))
                                                                        (Is (TTm (caseTerm r2 s2 bs)))
                                                                        Refl
                                                                        Refl
                                                                        (CCase dr0 ds0 dks0 dl0 du0)
coStrengthenShift sig c g (CoCall f kos) ins (CCall ks) =
    case coArgsStrengthenShift sig c g kos ins ks of
        StrengthenCoArgs (Is ts1) (Is ts2) Refl Refl ks0 ->
            case shiftCall c f ts1 of
                Refl -> case shiftCall c f ts2 of
                    Refl -> StrengthenCo (Is (reflect (applyArgs f (unreflects ts1)))) (Is (reflect (applyArgs f (unreflects ts2)))) Refl Refl (CCall ks0)
coStrengthenShift sig c g (CoArr m c1 c2) ins (CArr km d1 d2) =
    case kindStrengthenShift sig c g m ins km of
        StrengthenKind (Is kmk) eqm km0 -> case expectKMatch c kmk eqm of
            Refl -> case coStrengthenShift sig c g c1 ins d1 of
                StrengthenCo (Is a1) (Is a2) Refl Refl d10 ->
                    case coStrengthenShift sig c g c2 ins d2 of
                        StrengthenCo (Is b1) (Is b2) Refl Refl d20 ->
                            StrengthenCo (Is (TArr m a1 b1)) (Is (TArr m a2 b2)) Refl Refl (CArr km0 d10 d20)
coStrengthenShift sig c g (CoAllFunBody mf fc a b r) ins (CAllFunBody df kl kh) =
    case coStrengthenShift sig c g fc ins df of
        StrengthenCo (Is m1) (Is m2) Refl Refl df0 ->
            case shiftAdjusted c (RCoSub (CoAllFunFlag mf fc a b TMatchability)) r of
                Refl -> case kindStrengthenShift sig c g (TAll mf (KFun m1 a b) r) ins kl of
                    StrengthenKind (Is kkl) eql kl0 -> case expectKType c kkl eql of
                        Refl ->
                            case kindStrengthenShift sig c g (TAll mf (KFun m2 a b) (instTy (shiftTy (Succ Zero) r) (TCast (TVar Zero) (shiftRCo Zero (RCoSub (CoAllFunFlag mf fc a b TMatchability)))))) ins kh of
                                StrengthenKind (Is kkh) eqh kh0 -> case expectKType c kkh eqh of
                                    Refl ->
                                        StrengthenCo
                                            (Is (TAll mf (KFun m1 a b) r))
                                            (Is (TAll mf (KFun m2 a b) (instTy (shiftTy (Succ Zero) r) (TCast (TVar Zero) (shiftRCo Zero (RCoSub (CoAllFunFlag mf fc a b TMatchability)))))))
                                            Refl
                                            Refl
                                            (CAllFunBody df0 kl0 kh0)
coStrengthenShift sig c g (CoAllIndexDom mf m dc r) ins (CAllIndexDom df kr kl kh) =
    case coStrengthenShift sig c g dc ins df of
        StrengthenCo (Is a1) (Is a2) Refl Refl df0 ->
            case shiftShiftTy (LEZero :: LE Zero c) r of
                Refl -> case kindStrengthenShift sig c g r ins kr of
                    StrengthenKind (Is kkr) eqr kr0 -> case expectKType c kkr eqr of
                        Refl -> case kindStrengthenShift sig c g (TAll mf (KFun m (KTy a1) KType) (shiftTy Zero r)) ins kl of
                            StrengthenKind (Is kkl) eql kl0 -> case expectKType c kkl eql of
                                Refl -> case kindStrengthenShift sig c g (TAll mf (KFun m (KTy a2) KType) (shiftTy Zero r)) ins kh of
                                    StrengthenKind (Is kkh) eqh kh0 -> case expectKType c kkh eqh of
                                        Refl ->
                                            StrengthenCo
                                                (Is (TAll mf (KFun m (KTy a1) KType) (shiftTy Zero r)))
                                                (Is (TAll mf (KFun m (KTy a2) KType) (shiftTy Zero r)))
                                                Refl
                                                Refl
                                                (CAllIndexDom df0 kr0 kl0 kh0)
coStrengthenShift sig c g (CoAllFunFlag mf fc a b r) ins (CAllFunFlag df kr kl kh) =
    case coStrengthenShift sig c g fc ins df of
        StrengthenCo (Is m1) (Is m2) Refl Refl df0 ->
            case shiftShiftTy (LEZero :: LE Zero c) r of
                Refl -> case kindStrengthenShift sig c g r ins kr of
                    StrengthenKind (Is kkr) eqr kr0 -> case expectKType c kkr eqr of
                        Refl -> case kindStrengthenShift sig c g (TAll mf (KFun m1 a b) (shiftTy Zero r)) ins kl of
                            StrengthenKind (Is kkl) eql kl0 -> case expectKType c kkl eql of
                                Refl -> case kindStrengthenShift sig c g (TAll mf (KFun m2 a b) (shiftTy Zero r)) ins kh of
                                    StrengthenKind (Is kkh) eqh kh0 -> case expectKType c kkh eqh of
                                        Refl ->
                                            StrengthenCo
                                                (Is (TAll mf (KFun m1 a b) (shiftTy Zero r)))
                                                (Is (TAll mf (KFun m2 a b) (shiftTy Zero r)))
                                                Refl
                                                Refl
                                                (CAllFunFlag df0 kr0 kl0 kh0)
coStrengthenShift sig c g (CoAll m k co) ins (CAll km wk d) =
    case kindStrengthenShift sig c g m ins km of
        StrengthenKind (Is kmk) eqm km0 -> case expectKMatch c kmk eqm of
            Refl -> case coStrengthenShift sig (Succ c) (EType k : g) co (InsS ins) d of
                StrengthenCo (Is b1) (Is b2) Refl Refl d0 ->
                    StrengthenCo (Is (TAll m k b1)) (Is (TAll m k b2)) Refl Refl (CAll km0 (wfKindStrengthenShift sig c g k ins wk) d0)
coStrengthenShift sig c g (CoExists flag scoped) ins (CExists d h1 h2) =
    case coStrengthenShift sig c g scoped ins d of
        StrengthenCo (Is u1) (Is u2) Refl Refl d0 -> case u1 of
            TAll m1 k1 b1 -> case m1 of
                TTm e1 -> case e1 of
                    EMatch Unmatchable -> case u2 of
                        TAll m2 k2 b2 -> case m2 of
                            TTm e2 -> case e2 of
                                EMatch Unmatchable ->
                                    case kindStrengthenShift sig c g (TAll (TTm (EMatch Unmatchable)) k1 b1) ins h1 of
                                        StrengthenKind (Is kk1) eq1 h10 -> case expectKType c kk1 eq1 of
                                            Refl -> case kindStrengthenShift sig c g (TAll (TTm (EMatch Unmatchable)) k2 b2) ins h2 of
                                                StrengthenKind (Is kk2) eq2 h20 -> case expectKType c kk2 eq2 of
                                                    Refl -> StrengthenCo (Is (TExists flag k1 b1)) (Is (TExists flag k2 b2)) Refl Refl (CExists d0 h10 h20)
coStrengthenShift sig c g (CoPi vl vr a co) ins (CPi v ka k1 k2 d) =
    case kindStrengthenShift sig c g a ins ka of
        StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
            Refl -> case coStrengthenShift sig (Succ c) (ERet a : g) co (InsS ins) d of
                StrengthenCo (Is b1) (Is b2) Refl Refl d0 ->
                    case kindStrengthenShift sig (Succ c) (ERet a : g) b1 (InsS ins) k1 of
                        StrengthenKind (Is kk1) eq1 k10 -> case expectKType (Succ c) kk1 eq1 of
                            Refl -> case kindStrengthenShift sig (Succ c) (ERet a : g) b2 (InsS ins) k2 of
                                StrengthenKind (Is kk2) eq2 k20 -> case expectKType (Succ c) kk2 eq2 of
                                    Refl -> case shiftRetFun c vl a b1 of
                                        Refl -> case shiftRetFun c vr a b2 of
                                            Refl -> StrengthenCo (Is (mkRetFun vl a b1)) (Is (mkRetFun vr a b2)) Refl Refl (CPi v ka0 k10 k20 d0)
coStrengthenShift sig c g (CoPiD vl vr c1 c2) ins (CPiD v d1 ka1 ka2 k1 k2 d2) =
    case coStrengthenShift sig c g c1 ins d1 of
        StrengthenCo (Is a1) (Is a2) Refl Refl d10 ->
            case kindStrengthenShift sig c g a1 ins ka1 of
                StrengthenKind (Is kk1) eq1 ka10 -> case expectKType c kk1 eq1 of
                    Refl -> case kindStrengthenShift sig c g a2 ins ka2 of
                        StrengthenKind (Is kk2) eq2 ka20 -> case expectKType c kk2 eq2 of
                            Refl -> case coStrengthenShift sig (Succ c) (ERet a1 : g) c2 (InsS ins) d2 of
                                StrengthenCo (Is b1) (Is b2) Refl Refl d20 ->
                                    case kindStrengthenShift sig (Succ c) (ERet a1 : g) b1 (InsS ins) k1 of
                                        StrengthenKind (Is kb1) eqb1 k10 -> case expectKType (Succ c) kb1 eqb1 of
                                            Refl -> case kindStrengthenShift sig (Succ c) (ERet a1 : g) b2 (InsS ins) k2 of
                                                StrengthenKind (Is kb2) eqb2 k20 -> case expectKType (Succ c) kb2 eqb2 of
                                                    Refl -> case shiftRetFun c vl a1 b1 of
                                                        Refl -> case shiftRetFun c vr a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) of
                                                            Refl -> case shiftPiDRight c c1 b2 of
                                                                Refl ->
                                                                    StrengthenCo
                                                                        (Is (mkRetFun vl a1 b1))
                                                                        (Is (mkRetFun vr a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1))))))
                                                                        Refl
                                                                        Refl
                                                                        (CPiD v d10 ka10 ka20 k10 k20 d20)
coStrengthenShift sig c g (CoPiDom co) ins (CPiDom d) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is u1) (Is u2) Refl Refl d0 -> case u1 of
            TPi _ a1 _ -> case u2 of
                TPi _ a2 _ -> StrengthenCo (Is a1) (Is a2) Refl Refl (CPiDom d0)
coStrengthenShift sig c g (CoDom co) ins (CDom v1 v2 d) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is t1) (Is t2) Refl Refl d0 ->
            case funViewUnshift c t1 v1 of
                FunViewUnshift (Is a1) _ Refl Refl v10 ->
                    case funViewUnshift c t2 v2 of
                        FunViewUnshift (Is a2) _ Refl Refl v20 ->
                            StrengthenCo (Is a1) (Is a2) Refl Refl (CDom v10 v20 d0)
coStrengthenShift sig c g (CoCod co) ins (CCod d) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is u1) (Is u2) Refl Refl d0 -> case u1 of
            TArr _ _ b1 -> case u2 of
                TArr _ _ b2 -> StrengthenCo (Is b1) (Is b2) Refl Refl (CCod d0)
coStrengthenShift sig c g (CoInst co arg) ins (CInst d da kt1 kt2) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is u1) (Is u2) Refl Refl d0 -> case u1 of
            TAll _ k1 b1 -> case u2 of
                TAll _ k2 b2 -> case coStrengthenShift sig c g arg ins da of
                    StrengthenCo (Is t1) (Is t2) Refl Refl da0 ->
                        case kindStrengthenShift sig c g t1 ins kt1 of
                            StrengthenKind (Is kk1) eq1 kt1' -> case shiftKindInj c k1 kk1 eq1 of
                                Refl -> case kindStrengthenShift sig c g t2 ins kt2 of
                                    StrengthenKind (Is kk2) eq2 kt2' -> case shiftKindInj c k2 kk2 eq2 of
                                        Refl -> case shiftInstTy Zero c LEZero (typeRepl t1) b1 of
                                            Refl -> case shiftInstTy Zero c LEZero (typeRepl t2) b2 of
                                                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t1) of
                                                    Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t2) of
                                                        Refl -> case shiftUnreflect c t1 of
                                                            Refl -> case shiftUnreflect c t2 of
                                                                Refl -> StrengthenCo (Is (instTy b1 t1)) (Is (instTy b2 t2)) Refl Refl (CInst d0 da0 kt1' kt2')
coStrengthenShift sig c g (CoInstR co arg) ins (CInstR d da kt1 kt2) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is u1) (Is u2) Refl Refl d0 -> case u1 of
            TPi _ a1 b1 -> case u2 of
                TPi _ a2 b2 -> case coStrengthenShift sig c g arg ins da of
                    StrengthenCo (Is t1) (Is t2) Refl Refl da0 ->
                        case kindStrengthenShift sig c g t1 ins kt1 of
                            StrengthenKind (Is kk1) eq1 kt1' -> case shiftKindInj c (KTy a1) kk1 eq1 of
                                Refl -> case kindStrengthenShift sig c g t2 ins kt2 of
                                    StrengthenKind (Is kk2) eq2 kt2' -> case shiftKindInj c (KTy a2) kk2 eq2 of
                                        Refl -> case shiftInstTy Zero c LEZero (typeRepl t1) b1 of
                                            Refl -> case shiftInstTy Zero c LEZero (typeRepl t2) b2 of
                                                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t1) of
                                                    Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t2) of
                                                        Refl -> case shiftUnreflect c t1 of
                                                            Refl -> case shiftUnreflect c t2 of
                                                                Refl -> StrengthenCo (Is (instTy b1 t1)) (Is (instTy b2 t2)) Refl Refl (CInstR d0 da0 kt1' kt2')
coStrengthenShift sig c g (CoCoInst co c1 c2) ins (CCoInst d dc1 dc2) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is u1) (Is u2) Refl Refl d0 -> case u1 of
            TCoArr l1 r1 b1 -> case u2 of
                TCoArr l2 r2 b2 -> case coStrengthenShift sig c g c1 ins dc1 of
                    StrengthenCo (Is l1') (Is r1') eql1 eqr1 dc10 -> case shiftTyInj c l1 l1' eql1 of
                        Refl -> case shiftTyInj c r1 r1' eqr1 of
                            Refl -> case coStrengthenShift sig c g c2 ins dc2 of
                                StrengthenCo (Is l2') (Is r2') eql2 eqr2 dc20 -> case shiftTyInj c l2 l2' eql2 of
                                    Refl -> case shiftTyInj c r2 r2' eqr2 of
                                        Refl -> case shiftInstTy Zero c LEZero (coerRepl c1) b1 of
                                            Refl -> case shiftInstTy Zero c LEZero (coerRepl c2) b2 of
                                                Refl -> StrengthenCo (Is (instCo b1 c1)) (Is (instCo b2 c2)) Refl Refl (CCoInst d0 dc10 dc20)
coStrengthenShift sig c g (CoGReflFun h scoped) ins (CGReflFun kt) =
    case kindStrengthenShift sig c g (TCast h scoped) ins kt of
        StrengthenKind (Is (KFun _ _ _)) Refl kt0 -> StrengthenCo (Is h) (Is (TCast h scoped)) Refl Refl (CGReflFun kt0)
        StrengthenKind (Is KType) eq _ -> case eq of {}
        StrengthenKind (Is (KUnboxed _)) eq _ -> case eq of {}
        StrengthenKind (Is (KTy _)) eq _ -> case eq of {}
coStrengthenShift sig c g (CoGRefl t co) ins (CGRefl kt d) =
    case kindStrengthenShift sig c g t ins kt of
        StrengthenKind (Is (KTy a1)) Refl kt0 ->
            case coStrengthenShift sig c g co ins d of
                StrengthenCo (Is a1') _ eq1 Refl d0 -> case shiftTyInj c a1 a1' eq1 of
                    Refl -> case shiftUnreflect c t of
                        Refl -> StrengthenCo (Is t) (Is (TTm (ECast (unreflect t) co))) Refl Refl (CGRefl kt0 d0)
        StrengthenKind (Is KType) eq _ -> case eq of {}
        StrengthenKind (Is (KUnboxed _)) eq _ -> case eq of {}
        StrengthenKind (Is (KFun _ _ _)) eq _ -> case eq of {}
coStrengthenShift sig c g (CoField j k xs kos es co) ins (CField dk eqSp1 eqSp2 ld lc sa ok eq1 eq2) =
    case coStrengthenShift sig c g co ins dk of
        StrengthenCo (Is u1) (Is u2) Refl Refl dk0 ->
            case shiftTConSpineInv c u1 eqSp1 of
                ShiftConSpineInv (Is ts1) Refl eqSp10 ->
                    case shiftTConSpineInv c u2 eqSp2 of
                        ShiftConSpineInv (Is ts2) Refl eqSp20 ->
                            case slotVal sig ld lc sa of
                                Is2 slots _ -> case shiftRevTys c ts1 of
                                    Refl -> case shiftRevTys c ts2 of
                                        Refl -> case shiftPushXsOrd c (slotOrder slots) j co xs Zero xs kos es of
                                            Refl -> case shiftPushKosOrd c (slotOrder slots) j co xs Zero kos es kos es of
                                                Refl -> case shiftPushEsOrd c (slotOrder slots) j co xs Zero kos es kos es of
                                                    Refl ->
                                                        case instSlotAtShiftInv c slots k (revTys ts1) xs kos es eq1 of
                                                            InstSlotAtShiftInv t1 Refl eq10 ->
                                                                case instSlotAtShiftInv
                                                                    c
                                                                    slots
                                                                    k
                                                                    (revTys ts2)
                                                                    (pushXsOrd (slotOrder slots) j co xs Zero xs kos es)
                                                                    (pushKosOrd (slotOrder slots) j co xs Zero kos es kos es)
                                                                    (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es)
                                                                    eq2 of
                                                                    InstSlotAtShiftInv t2 Refl eq20 ->
                                                                        StrengthenCo
                                                                            t1
                                                                            t2
                                                                            Refl
                                                                            Refl
                                                                            (CField dk0 eqSp10 eqSp20 ld lc sa (slotsOkStrengthenShift sig c g slots xs kos es (revTys ts1) ins ok) eq10 eq20)
coStrengthenShift sig c g (CoFieldR j k xs kos es rco) ins (CFieldR r eqSp1 eqSp2 ld lc sl sa ok eq1 eq2) =
    case rcoStrengthenShift sig c g rco ins r of
        StrengthenRCo (Is u1) (Is u2) Refl Refl r0 ->
            case shiftTConSpineInv c u1 eqSp1 of
                ShiftConSpineInv (Is ts1) Refl eqSp10 ->
                    case shiftTConSpineInv c u2 eqSp2 of
                        ShiftConSpineInv (Is ts2) Refl eqSp20 ->
                            case declKinds sig ld of
                                Is ks -> case sameLenKindsShift c ks ts1 of
                                    Refl -> case slotVal sig ld lc sa of
                                        Is2 slots _ -> case shiftRevTys c ts1 of
                                            Refl -> case shiftRevTys c ts2 of
                                                Refl -> case shiftPushXsOrdR c (slotOrder slots) j rco xs Zero xs kos es of
                                                    Refl -> case shiftPushKosOrdR c (slotOrder slots) j rco xs Zero kos es kos es of
                                                        Refl -> case shiftPushEsOrdR c (slotOrder slots) j rco xs Zero kos es kos es of
                                                            Refl ->
                                                                case instSlotAtShiftInv c slots k (revTys ts1) xs kos es eq1 of
                                                                    InstSlotAtShiftInv t1 Refl eq10 ->
                                                                        case instSlotAtShiftInv
                                                                            c
                                                                            slots
                                                                            k
                                                                            (revTys ts2)
                                                                            (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                                                                            (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                                            (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                                            eq2 of
                                                                            InstSlotAtShiftInv t2 Refl eq20 ->
                                                                                StrengthenCo
                                                                                    t1
                                                                                    t2
                                                                                    Refl
                                                                                    Refl
                                                                                    (CFieldR r0 eqSp10 eqSp20 ld lc sl sa (slotsOkStrengthenShift sig c g slots xs kos es (revTys ts1) ins ok) eq10 eq20)
coStrengthenShift sig c g (CoCoArrL rco) ins (CCoArrL r) =
    case rcoStrengthenShift sig c g rco ins r of
        StrengthenRCo (Is w1) (Is w2) Refl Refl r0 -> case w1 of
            TCoArr t1 _ _ -> case w2 of
                TCoArr u1 _ _ -> StrengthenCo (Is t1) (Is u1) Refl Refl (CCoArrL r0)
coStrengthenShift sig c g (CoCoArrR rco) ins (CCoArrR r) =
    case rcoStrengthenShift sig c g rco ins r of
        StrengthenRCo (Is w1) (Is w2) Refl Refl r0 -> case w1 of
            TCoArr _ t2 _ -> case w2 of
                TCoArr _ u2 _ -> StrengthenCo (Is t2) (Is u2) Refl Refl (CCoArrR r0)
coStrengthenShift sig c g (CoAllDom rco) ins (CAllDom r) =
    case rcoStrengthenShift sig c g rco ins r of
        StrengthenRCo (Is w1) (Is w2) Refl Refl r0 -> case w1 of
            TAll _ k1 _ -> case k1 of
                KTy a1 -> case w2 of
                    TAll _ k2 _ -> case k2 of
                        KTy a2 -> StrengthenCo (Is a1) (Is a2) Refl Refl (CAllDom r0)

-- | Strengthen 'CoArgs' past 'Insert'.
coArgsStrengthenShift ::
    forall en g' ts1' ts2'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (kos :: List Co) ->
    Insert c en g g' ->
    CoArgs sig g' (shiftCos c kos) ts1' ts2' ->
    StrengthenCoArgs sig c g kos ts1' ts2'
coArgsStrengthenShift _ _ _ [] _ CoArgsNil = StrengthenCoArgs (Is []) (Is []) Refl Refl CoArgsNil
coArgsStrengthenShift sig c g (co : kos) ins (CoArgsCons k ks) =
    case coStrengthenShift sig c g co ins k of
        StrengthenCo (Is t1) (Is t2) Refl Refl k0 ->
            case coArgsStrengthenShift sig c g kos ins ks of
                StrengthenCoArgs (Is ts1) (Is ts2) Refl Refl ks0 ->
                    StrengthenCoArgs (Is (t1 : ts1)) (Is (t2 : ts2)) Refl Refl (CoArgsCons k0 ks0)

-- | Lemma C.11 part 2 (representational coercions, shifted form): strengthen 'RCoHas' past 'Insert'.
rcoStrengthenShift ::
    forall en g' t1' t2'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rco :: RCo) ->
    Insert c en g g' ->
    RCoHas sig g' (shiftRCo c rco) t1' t2' ->
    StrengthenRCo sig c g rco t1' t2'
rcoStrengthenShift sig c g (RCoPackPush u1 u2 pkg@(EPack (TExists f k1 b1) w e) co) ins (RCPackKind v dp kt dc) =
    case rcoStrengthenShift sig c g co ins dc of
        StrengthenRCo (Is src0) (Is target) eqSrc Refl dc0 -> case target of
            TExists h k2 b2 ->
                case shiftTyInj c (TExists f k1 b1) src0 eqSrc of
                    Refl -> case tyStrengthenShift sig c g pkg ins dp of
                        StrengthenTy (Is pty) eqp dp0 -> case shiftTyInj c (TExists f k1 b1) pty eqp of
                            Refl -> case kindStrengthenShift sig c g (TExists h k2 b2) ins kt of
                                StrengthenKind (Is kkt) eqkt kt0 -> case expectKType c kkt eqkt of
                                    Refl ->
                                        case shiftTyInj c u1 (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) Refl of
                                            Refl -> case shiftTyInj c u2 (TAll (TTm (EMatch Unmatchable)) k2 TMatchability) Refl of
                                                Refl ->
                                                    StrengthenRCo
                                                        (Is (TAll (TTm (EMatch Unmatchable)) k1 TMatchability))
                                                        (Is (TAll (TTm (EMatch Unmatchable)) k2 TMatchability))
                                                        Refl
                                                        Refl
                                                        (RCPackKind (valueStrengthenShift sig c e v) dp0 kt0 dc0)
rcoStrengthenShift sig c g (RCoPackPush u1 u2 (EPack (TExists f k1 b1) w e) co) ins (RCPackField v dp kt dc) =
    case rcoStrengthenShift sig c g co ins dc of
        StrengthenRCo (Is src0) (Is target) eqSrc Refl dc0 -> case target of
            TExists h k2 b2 ->
                case shiftTyInj c (TExists f k1 b1) src0 eqSrc of
                    Refl -> case tyStrengthenShift sig c g (EPack (TExists f k1 b1) w e) ins dp of
                        StrengthenTy (Is pty) eqp dp0 -> case shiftTyInj c (TExists f k1 b1) pty eqp of
                            Refl -> case kindStrengthenShift sig c g (TExists h k2 b2) ins kt of
                                StrengthenKind (Is kkt) eqkt kt0 -> case expectKType c kkt eqkt of
                                    Refl -> case shiftWitnessInst c w b1 of
                                        Refl ->
                                            case shiftPackInst
                                                c
                                                k2
                                                w
                                                (RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k2 TMatchability) (EPack (TExists f k1 b1) w e) co)
                                                b2 of
                                                Refl -> case shiftTyInj c u1 (instTy b1 w) Refl of
                                                    Refl ->
                                                        case shiftTyInj
                                                            c
                                                            u2
                                                            (instTy b2 (adjustPackWitness k2 w (RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k2 TMatchability) (EPack (TExists f k1 b1) w e) co)))
                                                            Refl of
                                                            Refl ->
                                                                StrengthenRCo
                                                                    (Is (instTy b1 w))
                                                                    (Is (instTy b2 (adjustPackWitness k2 w (RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k2 TMatchability) (EPack (TExists f k1 b1) w e) co))))
                                                                    Refl
                                                                    Refl
                                                                    (RCPackField (valueStrengthenShift sig c e v) dp0 kt0 dc0)
rcoStrengthenShift sig c g (RCoReplay u1 u2 orig cur) ins (RCReplay trk obs dp dq kw tr) =
    case tyStrengthenShift sig c g orig ins dp of
        StrengthenTy (Is schema) Refl dp0 -> case schema of
            TExists f k b ->
                case tyStrengthenShift sig c g cur ins dq of
                    StrengthenTy (Is schema2) eqs dq0 -> case shiftTyInj c (TExists f k b) schema2 eqs of
                        Refl -> case witnessStrengthenShift sig c cur (TExists f k b) obs of
                            WitnessStr (Is w) Refl obs0 ->
                                case kindStrengthenShift sig c g w ins kw of
                                    StrengthenKind (Is kwk) eqk kw0 -> case shiftKindInj c k kwk eqk of
                                        Refl -> case shiftWitnessInst c w b of
                                            Refl -> case shiftWitnessInst c (THidden orig) b of
                                                Refl -> case shiftTyInj c u1 (instTy b w) Refl of
                                                    Refl -> case shiftTyInj c u2 (instTy b (THidden orig)) Refl of
                                                        Refl ->
                                                            StrengthenRCo
                                                                (Is (instTy b w))
                                                                (Is (instTy b (THidden orig)))
                                                                Refl
                                                                Refl
                                                                (RCReplay (typeRetKindUnshift c k trk) obs0 dp0 dq0 kw0 (stepsToStrengthenShiftEq sig c orig cur tr))
rcoStrengthenShift _ _ _ (RCoRefl t) _ RCRefl = StrengthenRCo (Is t) (Is t) Refl Refl RCRefl
rcoStrengthenShift sig c g (RCoSym r) ins (RCSym d) = case rcoStrengthenShift sig c g r ins d of
    StrengthenRCo t1 t2 Refl Refl d0 -> StrengthenRCo t2 t1 Refl Refl (RCSym d0)
rcoStrengthenShift sig c g (RCoTrans r1 r2) ins (RCTrans d1 d2) =
    case rcoStrengthenShift sig c g r1 ins d1 of
        StrengthenRCo t1 (Is t2) Refl Refl d10 -> case rcoStrengthenShift sig c g r2 ins d2 of
            StrengthenRCo (Is t2') t3 eq2 Refl d20 -> case shiftTyInj c t2 t2' eq2 of
                Refl -> StrengthenRCo t1 t3 Refl Refl (RCTrans d10 d20)
rcoStrengthenShift sig c g (RCoSub co) ins (RCSub d) = case coStrengthenShift sig c g co ins d of
    StrengthenCo t1 t2 Refl Refl d0 -> StrengthenRCo t1 t2 Refl Refl (RCSub d0)
rcoStrengthenShift sig c g (RCoRCoArrR rco) ins (RCCoArrRR r) =
    case rcoStrengthenShift sig c g rco ins r of
        StrengthenRCo (Is w1) (Is w2) Refl Refl r0 -> case w1 of
            TCoArrR _ t2 _ -> case w2 of
                TCoArrR _ u2 _ -> StrengthenRCo (Is t2) (Is u2) Refl Refl (RCCoArrRR r0)
rcoStrengthenShift sig c g (RCoRCoArrL rco) ins (RCCoArrLR r) =
    case rcoStrengthenShift sig c g rco ins r of
        StrengthenRCo (Is w1) (Is w2) Refl Refl r0 -> case w1 of
            TCoArrR t1 _ _ -> case w2 of
                TCoArrR u1 _ _ -> StrengthenRCo (Is t1) (Is u1) Refl Refl (RCCoArrLR r0)
rcoStrengthenShift _ c g (RCoVar x) ins (RCVar l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ECoerR t1 t2)) Refl l0 -> StrengthenRCo (Is t1) (Is t2) Refl Refl (RCVar l0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
rcoStrengthenShift sig c g (RCoNew d ts) ins (RCNew ld ka) = case lookupVal sig ld of
    Is (MkNewDecl ks rep) -> case shiftRevTys c ts of
        Refl -> case shiftParamsU c (revTys ts) rep of
            Refl -> case shiftApplyTyArgs c (TCon d) ts of
                Refl -> StrengthenRCo (Is (tConApp d ts)) (Is (substParams (revTys ts) rep)) Refl Refl (RCNew ld (kargsStrengthenShift sig c g ts ks [] ins ka))
rcoStrengthenShift sig c g (RCoArr m r1 r2) ins (RCArr km d1 d2) =
    case kindStrengthenShift sig c g m ins km of
        StrengthenKind (Is kmk) eqm km0 -> case expectKMatch c kmk eqm of
            Refl -> case rcoStrengthenShift sig c g r1 ins d1 of
                StrengthenRCo (Is a1) (Is a2) Refl Refl d10 ->
                    case rcoStrengthenShift sig c g r2 ins d2 of
                        StrengthenRCo (Is b1) (Is b2) Refl Refl d20 ->
                            StrengthenRCo (Is (TArr m a1 b1)) (Is (TArr m a2 b2)) Refl Refl (RCArr km0 d10 d20)
rcoStrengthenShift sig c g (RCoAll m k r) ins (RCAll km wk d) =
    case kindStrengthenShift sig c g m ins km of
        StrengthenKind (Is kmk) eqm km0 -> case expectKMatch c kmk eqm of
            Refl -> case rcoStrengthenShift sig (Succ c) (EType k : g) r (InsS ins) d of
                StrengthenRCo (Is b1) (Is b2) Refl Refl d0 ->
                    StrengthenRCo (Is (TAll m k b1)) (Is (TAll m k b2)) Refl Refl (RCAll km0 (wfKindStrengthenShift sig c g k ins wk) d0)
rcoStrengthenShift sig c g (RCoExists flag scoped) ins (RCExists d h1 h2) =
    case rcoStrengthenShift sig c g scoped ins d of
        StrengthenRCo (Is u1) (Is u2) Refl Refl d0 -> case u1 of
            TAll m1 k1 b1 -> case m1 of
                TTm e1 -> case e1 of
                    EMatch Unmatchable -> case u2 of
                        TAll m2 k2 b2 -> case m2 of
                            TTm e2 -> case e2 of
                                EMatch Unmatchable ->
                                    case kindStrengthenShift sig c g (TAll (TTm (EMatch Unmatchable)) k1 b1) ins h1 of
                                        StrengthenKind (Is kk1) eq1 h10 -> case expectKType c kk1 eq1 of
                                            Refl -> case kindStrengthenShift sig c g (TAll (TTm (EMatch Unmatchable)) k2 b2) ins h2 of
                                                StrengthenKind (Is kk2) eq2 h20 -> case expectKType c kk2 eq2 of
                                                    Refl -> StrengthenRCo (Is (TExists flag k1 b1)) (Is (TExists flag k2 b2)) Refl Refl (RCExists d0 h10 h20)
rcoStrengthenShift sig c g (RCoPi vl vr a r) ins (RCPi origin ka k1 k2 d) =
    case kindStrengthenShift sig c g a ins ka of
        StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
            Refl -> case rcoStrengthenShift sig (Succ c) (ERet a : g) r (InsS ins) d of
                StrengthenRCo (Is b1) (Is b2) Refl Refl d0 ->
                    case kindStrengthenShift sig (Succ c) (ERet a : g) b1 (InsS ins) k1 of
                        StrengthenKind (Is kk1) eq1 k10 -> case expectKType (Succ c) kk1 eq1 of
                            Refl -> case kindStrengthenShift sig (Succ c) (ERet a : g) b2 (InsS ins) k2 of
                                StrengthenKind (Is kk2) eq2 k20 -> case expectKType (Succ c) kk2 eq2 of
                                    Refl -> case shiftRetFun c vl a b1 of
                                        Refl -> case shiftRetFun c vr a b2 of
                                            Refl -> StrengthenRCo (Is (mkRetFun vl a b1)) (Is (mkRetFun vr a b2)) Refl Refl (RCPi origin ka0 k10 k20 d0)
rcoStrengthenShift sig c g (RCoPiD vl vr c1 c2) ins (RCPiD origin d1 ka1 ka2 k1 k2 d2) =
    case coStrengthenShift sig c g c1 ins d1 of
        StrengthenCo (Is a1) (Is a2) Refl Refl d10 ->
            case kindStrengthenShift sig c g a1 ins ka1 of
                StrengthenKind (Is kk1) eq1 ka10 -> case expectKType c kk1 eq1 of
                    Refl -> case kindStrengthenShift sig c g a2 ins ka2 of
                        StrengthenKind (Is kk2) eq2 ka20 -> case expectKType c kk2 eq2 of
                            Refl -> case rcoStrengthenShift sig (Succ c) (ERet a1 : g) c2 (InsS ins) d2 of
                                StrengthenRCo (Is b1) (Is b2) Refl Refl d20 ->
                                    case kindStrengthenShift sig (Succ c) (ERet a1 : g) b1 (InsS ins) k1 of
                                        StrengthenKind (Is kb1) eqb1 k10 -> case expectKType (Succ c) kb1 eqb1 of
                                            Refl -> case kindStrengthenShift sig (Succ c) (ERet a1 : g) b2 (InsS ins) k2 of
                                                StrengthenKind (Is kb2) eqb2 k20 -> case expectKType (Succ c) kb2 eqb2 of
                                                    Refl -> case shiftRetFun c vl a1 b1 of
                                                        Refl -> case shiftRetFun c vr a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) of
                                                            Refl -> case shiftPiDRight c c1 b2 of
                                                                Refl ->
                                                                    StrengthenRCo
                                                                        (Is (mkRetFun vl a1 b1))
                                                                        (Is (mkRetFun vr a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1))))))
                                                                        Refl
                                                                        Refl
                                                                        (RCPiD origin d10 ka10 ka20 k10 k20 d20)
rcoStrengthenShift sig c g (RCoCon d rargs) ins (RCCon rsig lr drs) =
    case rcoArgsStrengthenShift sig c g rargs ins drs of
        StrengthenRCoArgs (Is ts1) (Is ts2) Refl Refl drs0 ->
            case shiftApplyTyArgs c (TCon d) ts1 of
                Refl -> case shiftApplyTyArgs c (TCon d) ts2 of
                    Refl -> StrengthenRCo (Is (tConApp d ts1)) (Is (tConApp d ts2)) Refl Refl (RCCon rsig lr drs0)
rcoStrengthenShift sig c g (RCoApp r co) ins (RCApp dr dc k1 k2) =
    case rcoStrengthenShift sig c g r ins dr of
        StrengthenRCo (Is f1) (Is f2) Refl Refl dr0 ->
            case coStrengthenShift sig c g co ins dc of
                StrengthenCo (Is a1) (Is a2) Refl Refl dc0 ->
                    case kindStrengthenShift sig c g (TApp f1 a1) ins k1 of
                        StrengthenKind (Is kk1) Refl k10 ->
                            case kindStrengthenShift sig c g (TApp f2 a2) ins k2 of
                                StrengthenKind (Is kk2) eqk k20 -> case shiftKindInj c kk1 kk2 eqk of
                                    Refl -> StrengthenRCo (Is (TApp f1 a1)) (Is (TApp f2 a2)) Refl Refl (RCApp dr0 dc0 k10 k20)
rcoStrengthenShift sig c g (RCoFunDom r) ins (RCFunDom v1 v2 d) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is t1) (Is t2) Refl Refl d0 ->
            case funViewUnshift c t1 v1 of
                FunViewUnshift (Is a1) _ Refl Refl v10 ->
                    case funViewUnshift c t2 v2 of
                        FunViewUnshift (Is a2) _ Refl Refl v20 ->
                            StrengthenRCo (Is a1) (Is a2) Refl Refl (RCFunDom v10 v20 d0)
rcoStrengthenShift sig c g (RCoFunInst r e) ins (RCFunInst v1 v2 d de) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is t1) (Is t2) Refl Refl d0 ->
            case funViewUnshift c t1 v1 of
                FunViewUnshift _ (Is b1) Refl Refl v10 ->
                    case funViewUnshift c t2 v2 of
                        FunViewUnshift (Is a2) (Is b2) Refl Refl v20 ->
                            case tyStrengthenShift sig c g e ins de of
                                StrengthenTy (Is a2') eqa de0 -> case shiftTyInj c a2 a2' eqa of
                                    Refl -> case shiftInstTy Zero c LEZero (termRepl (ECastR e (RCoSym (RCoFunDom r)))) b1 of
                                        Refl -> case shiftInstTy Zero c LEZero (termRepl e) b2 of
                                            Refl -> case shiftCohRepl c (CoRefl unitBody) (ECastR e (RCoSym (RCoFunDom r))) of
                                                Refl -> case shiftCohRepl c (CoRefl unitBody) e of
                                                    Refl ->
                                                        StrengthenRCo
                                                            (Is (instTm b1 (ECastR e (RCoSym (RCoFunDom r)))))
                                                            (Is (instTm b2 e))
                                                            Refl
                                                            Refl
                                                            (RCFunInst v10 v20 d0 de0)
rcoStrengthenShift sig c g (RCoDom r) ins (RCDom d) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TArr _ a1 _ -> case w2 of
                TArr _ a2 _ -> StrengthenRCo (Is a1) (Is a2) Refl Refl (RCDom d0)
rcoStrengthenShift sig c g (RCoCod r) ins (RCCod d) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TArr _ _ b1 -> case w2 of
                TArr _ _ b2 -> StrengthenRCo (Is b1) (Is b2) Refl Refl (RCCod d0)
rcoStrengthenShift sig c g (RCoInst r t) ins (RCInst d kt) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TAll _ k1 b1 -> case w2 of
                TAll _ k2 b2 -> case shiftKindInj c k1 k2 Refl of
                    Refl -> case kindStrengthenShift sig c g t ins kt of
                        StrengthenKind (Is kt0) eqkt kt' -> case shiftKindInj c k1 kt0 eqkt of
                            Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b1 of
                                Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b2 of
                                    Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                                        Refl -> case shiftUnreflect c t of
                                            Refl -> StrengthenRCo (Is (instTy b1 t)) (Is (instTy b2 t)) Refl Refl (RCInst d0 kt')
rcoStrengthenShift sig c g (RCoInstK r t) ins (RCInstK d kt) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TAll _ k1 b1 -> case k1 of
                KTy _ -> case w2 of
                    TAll _ k2 b2 -> case k2 of
                        KTy a2 ->
                            case kindStrengthenShift sig c g t ins kt of
                                StrengthenKind (Is kt0) eqkt kt' -> case shiftKindInj c (KTy a2) kt0 eqkt of
                                    Refl -> case shiftInstTy Zero c LEZero (typeRepl (TTm (ECast (unreflect t) (CoSym (CoAllDom r))))) b1 of
                                        Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b2 of
                                            Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                                                Refl -> case shiftUnreflect c t of
                                                    Refl ->
                                                        StrengthenRCo
                                                            (Is (instTy b1 (TTm (ECast (unreflect t) (CoSym (CoAllDom r))))))
                                                            (Is (instTy b2 t))
                                                            Refl
                                                            Refl
                                                            (RCInstK d0 kt')
rcoStrengthenShift sig c g (RCoInstArr r t) ins (RCInstArr d kt) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TAll _ k1 b1 -> case k1 of
                KFun _ _ _ -> case w2 of
                    TAll _ k2 b2 -> case k2 of
                        KFun m2 k2a k2b ->
                            case kindStrengthenShift sig c g t ins kt of
                                StrengthenKind (Is kt0) eqkt kt' -> case shiftKindInj c (KFun m2 k2a k2b) kt0 eqkt of
                                    Refl -> case shiftInstTy Zero c LEZero (typeRepl (TCast t r)) b1 of
                                        Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b2 of
                                            Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                                                Refl -> case shiftUnreflect c t of
                                                    Refl -> StrengthenRCo (Is (instTy b1 (TCast t r))) (Is (instTy b2 t)) Refl Refl (RCInstArr d0 kt')
rcoStrengthenShift sig c g (RCoPiDom r) ins (RCPiDom d) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TPi _ a1 _ -> case w2 of
                TPi _ a2 _ -> StrengthenRCo (Is a1) (Is a2) Refl Refl (RCPiDom d0)
rcoStrengthenShift sig c g (RCoInstR r e) ins (RCInstR d de) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TPi _ _ b1 -> case w2 of
                TPi _ a2 b2 ->
                    case tyStrengthenShift sig c g e ins de of
                        StrengthenTy (Is a2') eqa de0 -> case shiftTyInj c a2 a2' eqa of
                            Refl -> case shiftInstTy Zero c LEZero (termRepl (ECastR e (RCoSym (RCoPiDom r)))) b1 of
                                Refl -> case shiftInstTy Zero c LEZero (termRepl e) b2 of
                                    Refl -> case shiftCohRepl c (CoRefl unitBody) (ECastR e (RCoSym (RCoPiDom r))) of
                                        Refl -> case shiftCohRepl c (CoRefl unitBody) e of
                                            Refl ->
                                                StrengthenRCo
                                                    (Is (instTm b1 (ECastR e (RCoSym (RCoPiDom r)))))
                                                    (Is (instTm b2 e))
                                                    Refl
                                                    Refl
                                                    (RCInstR d0 de0)
rcoStrengthenShift sig c g (RCoCoInst r co) ins (RCCoInst d dco) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TCoArr _ _ b1 -> case w2 of
                TCoArr u1 u2 b2 ->
                    case coStrengthenShift sig c g co ins dco of
                        StrengthenCo (Is u1') (Is u2') eq1 eq2 dco0 ->
                            case shiftTyInj c u1 u1' eq1 of
                                Refl -> case shiftTyInj c u2 u2' eq2 of
                                    Refl -> case shiftInstTy Zero c LEZero (coerRepl (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r))))) b1 of
                                        Refl -> case shiftInstTy Zero c LEZero (coerRepl co) b2 of
                                            Refl ->
                                                StrengthenRCo
                                                    (Is (instCo b1 (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r))))))
                                                    (Is (instCo b2 co))
                                                    Refl
                                                    Refl
                                                    (RCCoInst d0 dco0)
rcoStrengthenShift sig c g (RCoRCoInst r co) ins (RCCoInstR d dco) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is w1) (Is w2) Refl Refl d0 -> case w1 of
            TCoArrR _ _ b1 -> case w2 of
                TCoArrR u1 u2 b2 ->
                    case rcoStrengthenShift sig c g co ins dco of
                        StrengthenRCo (Is u1') (Is u2') eq1 eq2 dco0 ->
                            case shiftTyInj c u1 u1' eq1 of
                                Refl -> case shiftTyInj c u2 u2' eq2 of
                                    Refl -> case shiftInstTy Zero c LEZero (repRepl (RCoTrans (RCoRCoArrL r) (RCoTrans co (RCoSym (RCoRCoArrR r))))) b1 of
                                        Refl -> case shiftInstTy Zero c LEZero (repRepl co) b2 of
                                            Refl ->
                                                StrengthenRCo
                                                    (Is (instRCo b1 (RCoTrans (RCoRCoArrL r) (RCoTrans co (RCoSym (RCoRCoArrR r))))))
                                                    (Is (instRCo b2 co))
                                                    Refl
                                                    Refl
                                                    (RCCoInstR d0 dco0)
rcoStrengthenShift sig c g (RCoField j k xs kos es r) ins (RCField d eqSp1 eqSp2 ld lc sl sa ok eq1 eq2) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is u1) (Is u2) Refl Refl d0 ->
            case shiftTConSpineInv c u1 eqSp1 of
                ShiftConSpineInv (Is ts1) Refl eqSp10 ->
                    case shiftTConSpineInv c u2 eqSp2 of
                        ShiftConSpineInv (Is ts2) Refl eqSp20 ->
                            case declKinds sig ld of
                                Is ks -> case sameLenKindsShift c ks ts1 of
                                    Refl -> case slotVal sig ld lc sa of
                                        Is2 slots _ -> case shiftRevTys c ts1 of
                                            Refl -> case shiftRevTys c ts2 of
                                                Refl -> case shiftPushXsOrdR c (slotOrder slots) j r xs Zero xs kos es of
                                                    Refl -> case shiftPushKosOrdR c (slotOrder slots) j r xs Zero kos es kos es of
                                                        Refl -> case shiftPushEsOrdR c (slotOrder slots) j r xs Zero kos es kos es of
                                                            Refl ->
                                                                case instSlotAtShiftInv c slots k (revTys ts1) xs kos es eq1 of
                                                                    InstSlotAtShiftInv t1 Refl eq10 ->
                                                                        case instSlotAtShiftInv
                                                                            c
                                                                            slots
                                                                            k
                                                                            (revTys ts2)
                                                                            (pushXsOrdR (slotOrder slots) j r xs Zero xs kos es)
                                                                            (pushKosOrdR (slotOrder slots) j r xs Zero kos es kos es)
                                                                            (pushEsOrdR (slotOrder slots) j r xs Zero kos es kos es)
                                                                            eq2 of
                                                                            InstSlotAtShiftInv t2 Refl eq20 ->
                                                                                StrengthenRCo
                                                                                    t1
                                                                                    t2
                                                                                    Refl
                                                                                    Refl
                                                                                    (RCField d0 eqSp10 eqSp20 ld lc sl sa (slotsOkStrengthenShift sig c g slots xs kos es (revTys ts1) ins ok) eq10 eq20)

-- | Strengthen 'RCoArgs' past 'Insert'.
rcoArgsStrengthenShift ::
    forall en g' rs ts1' ts2'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rargs :: List RArg) ->
    Insert c en g g' ->
    RCoArgs sig g' (shiftRArgs c rargs) rs ts1' ts2' ->
    StrengthenRCoArgs sig c g rargs rs ts1' ts2'
rcoArgsStrengthenShift _ _ _ [] _ RCoArgsNil = StrengthenRCoArgs (Is []) (Is []) Refl Refl RCoArgsNil
rcoArgsStrengthenShift sig c g (RANom co : rargs) ins (RCoArgsNom d rest) =
    case coStrengthenShift sig c g co ins d of
        StrengthenCo (Is t1) (Is t2) Refl Refl d0 ->
            case rcoArgsStrengthenShift sig c g rargs ins rest of
                StrengthenRCoArgs (Is ts1) (Is ts2) Refl Refl rest0 ->
                    StrengthenRCoArgs (Is (t1 : ts1)) (Is (t2 : ts2)) Refl Refl (RCoArgsNom d0 rest0)
rcoArgsStrengthenShift sig c g (RARep r : rargs) ins (RCoArgsRep d rest) =
    case rcoStrengthenShift sig c g r ins d of
        StrengthenRCo (Is t1) (Is t2) Refl Refl d0 ->
            case rcoArgsStrengthenShift sig c g rargs ins rest of
                StrengthenRCoArgs (Is ts1) (Is ts2) Refl Refl rest0 ->
                    StrengthenRCoArgs (Is (t1 : ts1)) (Is (t2 : ts2)) Refl Refl (RCoArgsRep d0 rest0)
rcoArgsStrengthenShift sig c g (RAPhant t1 t2 : rargs) ins (RCoArgsPhant rest) =
    case rcoArgsStrengthenShift sig c g rargs ins rest of
        StrengthenRCoArgs (Is ts1) (Is ts2) Refl Refl rest0 ->
            StrengthenRCoArgs (Is (t1 : ts1)) (Is (t2 : ts2)) Refl Refl (RCoArgsPhant rest0)

-- | Lemma C.11 part 1 (typing, shifted form): strengthen 'HasType' past 'Insert'.
tyStrengthenShift ::
    forall en g' a'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    HasType sig g' (shiftE c e) a' ->
    StrengthenTy sig c g e a'
tyStrengthenShift _ _ _ (EMatch _) _ TyMatch = StrengthenTy (Is TMatchability) Refl TyMatch
tyStrengthenShift _ _ _ (ELit l) _ TyLit = StrengthenTy (Is (TPrim (litType l))) Refl TyLit
tyStrengthenShift _ c g (EVar x) ins (TyVar l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ETerm a0)) Refl l0 -> StrengthenTy (Is a0) Refl (TyVar l0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
tyStrengthenShift _ c g (EVar x) ins (TyVarR l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ERet a0)) Refl l0 -> StrengthenTy (Is a0) Refl (TyVarR l0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
    LookupStr (Is (ETypeR _)) eq _ -> case eq of {}
tyStrengthenShift _ c g (EVar x) ins (TyVarTR l) = case lookupStrengthen c g x ins l of
    LookupStr (Is (ETypeR a0)) Refl l0 -> StrengthenTy (Is a0) Refl (TyVarTR l0)
    LookupStr (Is (EType _)) eq _ -> case eq of {}
    LookupStr (Is (ETerm _)) eq _ -> case eq of {}
    LookupStr (Is (ERet _)) eq _ -> case eq of {}
    LookupStr (Is (ECoer _ _)) eq _ -> case eq of {}
    LookupStr (Is (ECoerR _ _)) eq _ -> case eq of {}
tyStrengthenShift sig c g (ELam a body) ins (TyLam ka db fr) =
    case kindStrengthenShift sig c g a ins ka of
        StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
            Refl -> case tyStrengthenShift sig (Succ c) (ETerm a : g) body (InsS ins) db of
                StrengthenTy (Is b) Refl db0 ->
                    case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) b of
                        Refl ->
                            StrengthenTy
                                (Is (TArr (TTm (EMatch Unmatchable)) a (lowerTy b)))
                                Refl
                                (TyLam ka0 db0 (freshZeroUnshift c b fr))
tyStrengthenShift sig c g (ELamR vis a body) ins (TyLamR ka kb db) =
    case kindStrengthenShift sig c g a ins ka of
        StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
            Refl -> case tyStrengthenShift sig (Succ c) (ERet a : g) body (InsS ins) db of
                StrengthenTy (Is b) Refl db0 ->
                    case kindStrengthenShift sig (Succ c) (ERet a : g) b (InsS ins) kb of
                        StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                            Refl -> case shiftRetFun c vis a b of
                                Refl -> StrengthenTy (Is (mkRetFun vis a b)) Refl (TyLamR ka0 kb0 db0)
tyStrengthenShift sig c g (EApp f e) ins (TyApp df de) =
    case tyStrengthenShift sig c g f ins df of
        StrengthenTy (Is tf) Refl df0 -> case tf of
            TArr _ a b ->
                case tyStrengthenShift sig c g e ins de of
                    StrengthenTy (Is a') eqa de0 -> case shiftTyInj c a a' eqa of
                        Refl -> StrengthenTy (Is b) Refl (TyApp df0 de0)
tyStrengthenShift sig c g (EApp f e) ins (TyAppR df de) =
    case tyStrengthenShift sig c g f ins df of
        StrengthenTy (Is tf) Refl df0 -> case tf of
            TPi _ a b ->
                case tyStrengthenShift sig c g e ins de of
                    StrengthenTy (Is a') eqa de0 -> case shiftTyInj c a a' eqa of
                        Refl -> case shiftInstTy Zero c LEZero (termRepl e) b of
                            Refl -> case shiftCohRepl c (CoRefl unitBody) e of
                                Refl -> StrengthenTy (Is (instTm b e)) Refl (TyAppR df0 de0)
tyStrengthenShift sig c g (ETLam k body) ins (TyTLam wk kb db) =
    case tyStrengthenShift sig (Succ c) (EType k : g) body (InsS ins) db of
        StrengthenTy (Is b) Refl db0 ->
            case kindStrengthenShift sig (Succ c) (EType k : g) b (InsS ins) kb of
                StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                    Refl -> StrengthenTy (Is (TAll (TTm (EMatch Unmatchable)) k b)) Refl (TyTLam (wfKindStrengthenShift sig c g k ins wk) kb0 db0)
tyStrengthenShift sig c g (ETApp e t) ins (TyTApp de kt) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is te) Refl de0 -> case te of
            TAll _ k b ->
                case kindStrengthenShift sig c g t ins kt of
                    StrengthenKind (Is k') eqk kt0 -> case shiftKindInj c k k' eqk of
                        Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b of
                            Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                                Refl -> case shiftUnreflect c t of
                                    Refl -> StrengthenTy (Is (instTy b t)) Refl (TyTApp de0 kt0)
tyStrengthenShift sig c g (ECoLam t1 t2 body) ins (TyCoLam k1 k2 kb db) =
    case kindStrengthenShift sig c g t1 ins k1 of
        StrengthenKind (Is kk1) Refl k10 ->
            case kindStrengthenShift sig c g t2 ins k2 of
                StrengthenKind (Is kk2) eq2 k20 -> case shiftKindInj c kk1 kk2 eq2 of
                    Refl -> case tyStrengthenShift sig (Succ c) (ECoer t1 t2 : g) body (InsS ins) db of
                        StrengthenTy (Is b) Refl db0 ->
                            case kindStrengthenShift sig (Succ c) (ECoer t1 t2 : g) b (InsS ins) kb of
                                StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                                    Refl -> StrengthenTy (Is (TCoArr t1 t2 b)) Refl (TyCoLam k10 k20 kb0 db0)
tyStrengthenShift sig c g (ECoLamR t1 t2 body) ins (TyCoLamR k1 k2 kb db) =
    case kindStrengthenShift sig c g t1 ins k1 of
        StrengthenKind (Is kk1) eq1 k10 -> case expectKType c kk1 eq1 of
            Refl -> case kindStrengthenShift sig c g t2 ins k2 of
                StrengthenKind (Is kk2) eq2 k20 -> case expectKType c kk2 eq2 of
                    Refl -> case tyStrengthenShift sig (Succ c) (ECoerR t1 t2 : g) body (InsS ins) db of
                        StrengthenTy (Is b) Refl db0 ->
                            case kindStrengthenShift sig (Succ c) (ECoerR t1 t2 : g) b (InsS ins) kb of
                                StrengthenKind (Is kbk) eqb kb0 -> case expectKType (Succ c) kbk eqb of
                                    Refl -> StrengthenTy (Is (TCoArrR t1 t2 b)) Refl (TyCoLamR k10 k20 kb0 db0)
tyStrengthenShift sig c g (EPack schema@(TExists _ k b) w e) ins (TyPack ks kw de) =
    case kindStrengthenShift sig c g schema ins ks of
        StrengthenKind (Is kks) eqs ks0 -> case expectKType c kks eqs of
            Refl -> case kindStrengthenShift sig c g w ins kw of
                StrengthenKind (Is kwk) eqw kw0 -> case shiftKindInj c k kwk eqw of
                    Refl -> case shiftInstTy Zero c LEZero (typeRepl w) b of
                        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
                            Refl -> case shiftUnreflect c w of
                                Refl -> case tyStrengthenShift sig c g e ins de of
                                    StrengthenTy (Is te) eqe de0 -> case shiftTyInj c (instTy b w) te eqe of
                                        Refl -> StrengthenTy (Is schema) Refl (TyPack ks0 kw0 de0)
tyStrengthenShift sig c g (EUnpack schema@(TExists _ k b) p r body) ins (TyUnpack trk ks dp db) =
    case kindStrengthenShift sig c g schema ins ks of
        StrengthenKind (Is kks) eqs ks0 -> case expectKType c kks eqs of
            Refl -> case tyStrengthenShift sig c g p ins dp of
                StrengthenTy (Is tp) eqp dp0 -> case shiftTyInj c schema tp eqp of
                    Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
                        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                            Refl -> case tyStrengthenShift sig (Succ (Succ c)) (ETerm b : EType k : g) body (InsS (InsS ins)) db of
                                StrengthenTy (Is tb) eqb db0 -> case shiftTyInj (Succ (Succ c)) (shiftTy Zero (shiftTy Zero r)) tb eqb of
                                    Refl -> StrengthenTy (Is r) Refl (TyUnpack (typeRetKindUnshift c k trk) ks0 dp0 db0)
tyStrengthenShift sig c g (EPrivateField schema@(TExists _ k b) orig cur) ins (TyPrivateField trk ks dp dq tr) =
    case kindStrengthenShift sig c g schema ins ks of
        StrengthenKind (Is kks) eqs ks0 -> case expectKType c kks eqs of
            Refl -> case tyStrengthenShift sig c g orig ins dp of
                StrengthenTy (Is tp) eqp dp0 -> case shiftTyInj c schema tp eqp of
                    Refl -> case tyStrengthenShift sig c g cur ins dq of
                        StrengthenTy (Is tq) eqq dq0 -> case shiftTyInj c schema tq eqq of
                            Refl -> case shiftWitnessInst c (THidden orig) b of
                                Refl ->
                                    StrengthenTy
                                        (Is (instTy b (THidden orig)))
                                        Refl
                                        (TyPrivateField (typeRetKindUnshift c k trk) ks0 dp0 dq0 (stepsToStrengthenShiftEq sig c orig cur tr))
tyStrengthenShift sig c g (EObservedField schema@(TExists _ _ b) q z) ins (TyObservedField obs dq dz tr) =
    case witnessStrengthenShift sig c z schema obs of
        WitnessStr (Is w) Refl obs0 ->
            case tyStrengthenShift sig c g q ins dq of
                StrengthenTy (Is tq) eqq dq0 -> case shiftTyInj c schema tq eqq of
                    Refl -> case tyStrengthenShift sig c g z ins dz of
                        StrengthenTy (Is tz) eqz dz0 -> case shiftTyInj c schema tz eqz of
                            Refl -> case shiftWitnessInst c w b of
                                Refl -> StrengthenTy (Is (instTy b w)) Refl (TyObservedField obs0 dq0 dz0 (stepsToStrengthenShiftEq sig c q z tr))
tyStrengthenShift sig c g (EObservedCase schema@(TExists f k b) orig cur r arms) ins (TyObservedCase (Is d) (Is ts') ks dp dq tr l ka kr da) =
    case shiftTConSpineInv (Succ c) b (tConSpineConApp d ts') of
        ShiftConSpineInv (Is ts) Refl spB -> case tConSpineSound b spB of
            Refl -> case kindStrengthenShift sig c g (TExists f k (tConApp d ts)) ins ks of
                StrengthenKind (Is kks) eqs ks0 -> case expectKType c kks eqs of
                    Refl -> case tyStrengthenShift sig c g orig ins dp of
                        StrengthenTy (Is tp) eqp dp0 -> case shiftTyInj c (TExists f k (tConApp d ts)) tp eqp of
                            Refl -> case tyStrengthenShift sig c g cur ins dq of
                                StrengthenTy (Is tq) eqq dq0 -> case shiftTyInj c (TExists f k (tConApp d ts)) tq eqq of
                                    Refl -> case declKinds sig l of
                                        Is kinds -> case consVal sig l of
                                            Is cs -> case shiftShiftTys (LEZero :: LE Zero (Succ c)) ts of
                                                Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
                                                    Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                                                        Refl ->
                                                            StrengthenTy
                                                                (Is r)
                                                                Refl
                                                                ( TyObservedCase
                                                                    (Is d)
                                                                    (Is ts)
                                                                    ks0
                                                                    dp0
                                                                    dq0
                                                                    (stepsToStrengthenShiftEq sig c orig cur tr)
                                                                    l
                                                                    (kargsStrengthenShift sig (Succ c) (EType k : g) ts kinds [] (InsS ins) ka)
                                                                    (runtimeStrengthenShift sig c g r ins kr)
                                                                    (altsStrengthenShift sig (Succ (Succ c)) (ETerm (tConApp d ts) : EType k : g) arms cs (shiftTys Zero ts) (shiftTy Zero (shiftTy Zero r)) (InsS (InsS ins)) da)
                                                                )
tyStrengthenShift sig c g (EUnpackNested schema@(TExists f k1 (TExists h k2 b)) p r arms) ins (TyUnpackNested (Is d) (Is ts') ks dp l ka kr da) =
    case shiftTConSpineInv (Succ (Succ c)) b (tConSpineConApp d ts') of
        ShiftConSpineInv (Is ts) Refl spB -> case tConSpineSound b spB of
            Refl -> case kindStrengthenShift sig c g (TExists f k1 (TExists h k2 (tConApp d ts))) ins ks of
                StrengthenKind (Is kks) eqs ks0 -> case expectKType c kks eqs of
                    Refl -> case tyStrengthenShift sig c g p ins dp of
                        StrengthenTy (Is tp) eqp dp0 -> case shiftTyInj c (TExists f k1 (TExists h k2 (tConApp d ts))) tp eqp of
                            Refl -> case declKinds sig l of
                                Is kinds -> case consVal sig l of
                                    Is cs -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
                                        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                                            Refl ->
                                                StrengthenTy
                                                    (Is r)
                                                    Refl
                                                    ( TyUnpackNested
                                                        (Is d)
                                                        (Is ts)
                                                        ks0
                                                        dp0
                                                        l
                                                        (kargsStrengthenShift sig (Succ (Succ c)) (EType k2 : EType k1 : g) ts kinds [] (InsS (InsS ins)) ka)
                                                        (runtimeStrengthenShift sig c g r ins kr)
                                                        (altsStrengthenShift sig (Succ (Succ c)) (EType k2 : EType k1 : g) arms cs ts (shiftTy Zero (shiftTy Zero r)) (InsS (InsS ins)) da)
                                                    )
tyStrengthenShift sig c g (EUnpackCase schema@(TExists f k b) p r arms) ins (TyUnpackCase (Is d) (Is ts') ks dp l ka kr da) =
    case shiftTConSpineInv (Succ c) b (tConSpineConApp d ts') of
        ShiftConSpineInv (Is ts) Refl spB -> case tConSpineSound b spB of
            Refl -> case kindStrengthenShift sig c g (TExists f k (tConApp d ts)) ins ks of
                StrengthenKind (Is kks) eqs ks0 -> case expectKType c kks eqs of
                    Refl -> case tyStrengthenShift sig c g p ins dp of
                        StrengthenTy (Is tp) eqp dp0 -> case shiftTyInj c (TExists f k (tConApp d ts)) tp eqp of
                            Refl -> case declKinds sig l of
                                Is kinds -> case consVal sig l of
                                    Is cs -> case shiftShiftTy (LEZero :: LE Zero c) r of
                                        Refl ->
                                            StrengthenTy
                                                (Is r)
                                                Refl
                                                ( TyUnpackCase
                                                    (Is d)
                                                    (Is ts)
                                                    ks0
                                                    dp0
                                                    l
                                                    (kargsStrengthenShift sig (Succ c) (EType k : g) ts kinds [] (InsS ins) ka)
                                                    (runtimeStrengthenShift sig c g r ins kr)
                                                    (altsStrengthenShift sig (Succ c) (EType k : g) arms cs ts (shiftTy Zero r) (InsS ins) da)
                                                )
tyStrengthenShift sig c g (EUnpackPack schema@(TExists flag k b) w payload body) ins (TyUnpackPack (Is r') dp db) =
    case tyStrengthenShift sig c g (EPack (TExists flag k b) w payload) ins dp of
        StrengthenTy (Is tp) eqp dp0 -> case shiftTyInj c schema tp eqp of
            Refl -> case tyStrengthenShift sig (Succ (Succ c)) (ETerm b : EType k : g) body (InsS (InsS ins)) db of
                StrengthenTy (Is b0) eqb db0 -> case shiftTwoSwap c r' b0 eqb of
                    ShiftTwoSwap (Is r0) eqR Refl -> StrengthenTy (Is r0) eqR (TyUnpackPack (Is r0) dp0 db0)
tyStrengthenShift sig c g (ECoApp f co) ins (TyCoApp df dco) =
    case tyStrengthenShift sig c g f ins df of
        StrengthenTy (Is tf) Refl df0 -> case tf of
            TCoArr t1 t2 b ->
                case coStrengthenShift sig c g co ins dco of
                    StrengthenCo (Is t1') (Is t2') eq1 eq2 dco0 ->
                        case shiftTyInj c t1 t1' eq1 of
                            Refl -> case shiftTyInj c t2 t2' eq2 of
                                Refl -> case shiftInstTy Zero c LEZero (coerRepl co) b of
                                    Refl -> StrengthenTy (Is (instCo b co)) Refl (TyCoApp df0 dco0)
tyStrengthenShift sig c g (ECoAppR f co) ins (TyCoAppR df dco) =
    case tyStrengthenShift sig c g f ins df of
        StrengthenTy (Is tf) Refl df0 -> case tf of
            TCoArrR t1 t2 b ->
                case rcoStrengthenShift sig c g co ins dco of
                    StrengthenRCo (Is t1') (Is t2') eq1 eq2 dco0 ->
                        case shiftTyInj c t1 t1' eq1 of
                            Refl -> case shiftTyInj c t2 t2' eq2 of
                                Refl -> case shiftInstTy Zero c LEZero (repRepl co) b of
                                    Refl -> StrengthenTy (Is (instRCo b co)) Refl (TyCoAppR df0 dco0)
tyStrengthenShift sig c g (ECast e co) ins (TyCastPrim de d) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is t1) Refl de0 ->
            case coStrengthenShift sig c g co ins d of
                StrengthenCo (Is t1') (Is t2) eq1 Refl d0 -> case t2 of
                    TPrim p -> case shiftTyInj c t1 t1' eq1 of
                        Refl -> StrengthenTy (Is (TPrim p)) Refl (TyCastPrim de0 d0)
tyStrengthenShift sig c g (ECast e co) ins (TyCast de dco kt) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is t1) Refl de0 ->
            case coStrengthenShift sig c g co ins dco of
                StrengthenCo (Is t1') (Is t2) eq1 Refl dco0 -> case shiftTyInj c t1 t1' eq1 of
                    Refl -> case kindStrengthenShift sig c g t2 ins kt of
                        StrengthenKind (Is kkt) eqkt kt0 -> case expectKType c kkt eqkt of
                            Refl -> StrengthenTy (Is t2) Refl (TyCast de0 dco0 kt0)
tyStrengthenShift sig c g (ECastR e rco) ins (TyCastRPrim de d) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is t1) Refl de0 ->
            case rcoStrengthenShift sig c g rco ins d of
                StrengthenRCo (Is t1') (Is t2) eq1 Refl d0 -> case t2 of
                    TPrim p -> case shiftTyInj c t1 t1' eq1 of
                        Refl -> StrengthenTy (Is (TPrim p)) Refl (TyCastRPrim de0 d0)
tyStrengthenShift sig c g (ECastR e rco) ins (TyCastR de drco kt) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is t1) Refl de0 ->
            case rcoStrengthenShift sig c g rco ins drco of
                StrengthenRCo (Is t1') (Is t2) eq1 Refl drco0 -> case shiftTyInj c t1 t1' eq1 of
                    Refl -> case kindStrengthenShift sig c g t2 ins kt of
                        StrengthenKind (Is kkt) eqkt kt0 -> case expectKType c kkt eqkt of
                            Refl -> StrengthenTy (Is t2) Refl (TyCastR de0 drco0 kt0)
tyStrengthenShift sig c g (ECon d _ ts _ xs kos es) ins (TyCon l lc ka slotsOk) =
    case declKinds sig l of
        Is ks -> case consVal sig l of
            Is cs -> case lookupVal cs lc of
                Is (MkCon slots) -> case shiftRevTys c ts of
                    Refl -> case shiftApplyTyArgs c (TCon d) ts of
                        Refl ->
                            StrengthenTy
                                (Is (tConApp d ts))
                                Refl
                                ( TyCon
                                    l
                                    lc
                                    (kargsStrengthenShift sig c g ts ks [] ins ka)
                                    (slotsOkStrengthenShift sig c g slots xs kos es (revTys ts) ins slotsOk)
                                )
tyStrengthenShift sig c g (ECaseMatch e r m u) ins (TyCaseMatch de kr dm du) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is te) Refl de0 -> case te of
            TMatchability ->
                case tyStrengthenShift sig c g m ins dm of
                    StrengthenTy (Is rm) eqm dm0 -> case shiftTyInj c r rm eqm of
                        Refl -> case tyStrengthenShift sig c g u ins du of
                            StrengthenTy (Is ru) equ du0 -> case shiftTyInj c r ru equ of
                                Refl -> StrengthenTy (Is r) Refl (TyCaseMatch de0 (runtimeStrengthenShift sig c g r ins kr) dm0 du0)
tyStrengthenShift sig c g (ECaseLit e r _ arms def) ins (TyCaseLit de result valid ds df) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is te) Refl de0 -> case te of
            TPrim p ->
                case shiftShiftTy (LEZero :: LE Zero c) r of
                    Refl -> case tyStrengthenShift sig (Succ c) (ETerm (TPrim p) : g) def (InsS ins) df of
                        StrengthenTy (Is rdef) eqdef df0 -> case shiftTyInj (Succ c) (shiftTy Zero r) rdef eqdef of
                            Refl ->
                                StrengthenTy
                                    (Is r)
                                    Refl
                                    ( TyCaseLit
                                        de0
                                        (runtimeStrengthenShift sig c g r ins result)
                                        valid
                                        (litBranchesStrengthenShift sig (Succ c) (ETerm (TPrim p) : g) arms (shiftTy Zero r) (InsS ins) ds)
                                        df0
                                    )
tyStrengthenShift sig c g (ECase e r alts) ins (TyCase de l ka kr ok) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is te) eqe de0 -> case eqe of
            Refl -> case conPartsKArgs l (Is (shiftTy c te)) ka of
                Is2 d ts' -> case shiftTConSpineInv c te (tConSpineConApp d ts') of
                    ShiftConSpineInv (Is ts) Refl spTe -> case tConSpineSound te spTe of
                        Refl -> case declKinds sig l of
                            Is ks -> case consVal sig l of
                                Is cs ->
                                    StrengthenTy
                                        (Is r)
                                        Refl
                                        ( TyCase
                                            de0
                                            l
                                            (kargsStrengthenShift sig c g ts ks [] ins ka)
                                            (runtimeStrengthenShift sig c g r ins kr)
                                            (altsStrengthenShift sig c g alts cs ts r ins ok)
                                        )
tyStrengthenShift sig c g (ECaseR i e co r alts) ins (TyCaseR de ki dco l ka kr ok) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is te) eqe de0 -> case eqe of
            Refl -> case conPartsKArgs l (Is (shiftTy c te)) ka of
                Is2 d ts' -> case shiftTConSpineInv c te (tConSpineConApp d ts') of
                    ShiftConSpineInv (Is ts) Refl spTe -> case tConSpineSound te spTe of
                        Refl -> case kindStrengthenShift sig c g i ins ki of
                            StrengthenKind (Is ki0) eqki ki' -> case shiftKindInj c (KTy (tConApp d ts)) ki0 eqki of
                                Refl -> case shiftReflect c e of
                                    Refl -> case coStrengthenShift sig c g co ins dco of
                                        StrengthenCo (Is ci1) (Is ci2) eqc1 eqc2 dco0 ->
                                            case shiftTyInj c i ci1 eqc1 of
                                                Refl -> case shiftTyInj c (reflect e) ci2 eqc2 of
                                                    Refl -> case kindStrengthenShift sig c g r ins kr of
                                                        StrengthenKind (Is kkr) eqr kr0 -> case expectKType c kkr eqr of
                                                            Refl -> case declKinds sig l of
                                                                Is ks -> case consVal sig l of
                                                                    Is cs ->
                                                                        StrengthenTy
                                                                            (Is r)
                                                                            Refl
                                                                            ( TyCaseR
                                                                                de0
                                                                                ki'
                                                                                dco0
                                                                                l
                                                                                (kargsStrengthenShift sig c g ts ks [] ins ka)
                                                                                kr0
                                                                                (altsRStrengthenShift sig c g alts cs ts i d Zero r ins ok)
                                                                            )
tyStrengthenShift sig c g (ELet a e b) ins (TyLet ka de db fr) =
    case kindStrengthenShift sig c g a ins ka of
        StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
            Refl -> case tyStrengthenShift sig c g e ins de of
                StrengthenTy (Is a') eqa' de0 -> case shiftTyInj c a a' eqa' of
                    Refl -> case tyStrengthenShift sig (Succ c) (ETerm a : g) b (InsS ins) db of
                        StrengthenTy (Is r) Refl db0 ->
                            case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) r of
                                Refl -> StrengthenTy (Is (lowerTy r)) Refl (TyLet ka0 de0 db0 (freshZeroUnshift c r fr))
tyStrengthenShift sig c g (EFix a e) ins (TyFix ka de) =
    case kindStrengthenShift sig c g a ins ka of
        StrengthenKind (Is kak) eqa ka0 -> case expectKType c kak eqa of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) a of
                Refl -> case tyStrengthenShift sig (Succ c) (ETerm a : g) e (InsS ins) de of
                    StrengthenTy (Is a') eqa' de0 -> case shiftTyInj (Succ c) (shiftTy Zero a) a' eqa' of
                        Refl -> StrengthenTy (Is a) Refl (TyFix ka0 de0)
tyStrengthenShift sig c g (EAbsurd r co) ins (TyAbsurd dco ap kr) =
    case coStrengthenShift sig c g co ins dco of
        StrengthenCo (Is t1) (Is t2) Refl Refl dco0 ->
            case kindStrengthenShift sig c g r ins kr of
                StrengthenKind (Is kkr) eqr kr0 -> case expectKType c kkr eqr of
                    Refl -> StrengthenTy (Is r) Refl (TyAbsurd dco0 (apartStrengthen c t1 t2 ap) kr0)
tyStrengthenShift _ _ _ (ETy _) _ d = case d of {}

-- | Strengthen 'AltsOk' past 'Insert'.
altsStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    Insert c en g g' ->
    AltsOk sig g' (shiftEs c alts) cs (shiftTys c ts) (shiftTy c r) ->
    AltsOk sig g alts cs ts r
altsStrengthenShift _ _ _ [] [] _ _ _ AltsNil = AltsNil
altsStrengthenShift sig c g (alt : alts) (MkCon slots : cs) ts r ins (AltsCons d ds) =
    case shiftRevTys c ts of
        Refl -> case shiftGAltTy c slots (revTys ts) r of
            Refl -> case tyStrengthenShift sig c g alt ins d of
                StrengthenTy (Is talt) eq d0 -> case shiftTyInj c (galtTy slots (tyArgs (revTys ts)) r) talt eq of
                    Refl -> AltsCons d0 (altsStrengthenShift sig c g alts cs ts r ins ds)
altsStrengthenShift _ _ _ (_ : _) [] _ _ _ ok = case ok of {}
altsStrengthenShift _ _ _ [] (_ : _) _ _ _ ok = case ok of {}

-- | Strengthen 'AltsROk' past 'Insert'.
altsRStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) ->
    Insert c en g g' ->
    AltsROk sig g' (shiftEs c alts) cs (shiftTys c ts) (shiftTy c i) d j (shiftTy c r) ->
    AltsROk sig g alts cs ts i d j r
altsRStrengthenShift _ _ _ [] [] _ _ _ _ _ _ AltsRNil = AltsRNil
altsRStrengthenShift sig c g (alt : alts) (MkCon slots : cs) ts i d j r ins ok = case ok of
    AltsRCons fo dAlt ds -> case fieldsVal slots fo of
        Is fs -> case shiftAltTy @d @j c fs i ts r [] of
            Refl -> case tyStrengthenShift sig c g alt ins dAlt of
                StrengthenTy (Is talt) eq d0 -> case shiftTyInj c (altTy fs i d j ts r []) talt eq of
                    Refl -> AltsRCons fo d0 (altsRStrengthenShift sig c g alts cs ts i d (Succ j) r ins ds)
altsRStrengthenShift _ _ _ (_ : _) [] _ _ _ _ _ _ ok = case ok of {}
altsRStrengthenShift _ _ _ [] (_ : _) _ _ _ _ _ _ ok = case ok of {}

-- | Strengthen 'SlotsOk' past 'Insert' in an arbitrary argument environment.
slotsOkStrengthenShiftEnv ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    Insert c en g g' ->
    SlotsOk sig g' slots (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (shiftArgs c env) ->
    SlotsOk sig g slots xs kos es env
slotsOkStrengthenShiftEnv _ _ _ [] [] [] [] _ _ SlotsNil = SlotsNil
slotsOkStrengthenShiftEnv sig c g (SEx k : slots) (x : xs) kos es env ins (SlotsEx kx rest) =
    case shiftParamsDK Zero c env k of
        Refl -> case kindStrengthenShift sig c g x ins kx of
            StrengthenKind (Is kx0) eq kx' -> case shiftKindInj c (substParamsKindD Zero env k) kx0 eq of
                Refl -> SlotsEx kx' (slotsOkStrengthenShiftEnv sig c g slots xs kos es (ArgTy x : env) ins rest)
slotsOkStrengthenShiftEnv sig c g (SEq (MkEqn l rt) : slots) xs (RANom k : kos) es env ins (SlotsEq dk rest) =
    case shiftParamsDTy Zero c env l of
        Refl -> case shiftParamsDTy Zero c env rt of
            Refl -> case coStrengthenShift sig c g k ins dk of
                StrengthenCo (Is l0) (Is rt0) eql eqrt dk0 ->
                    case shiftTyInj c (substParamsD Zero env l) l0 eql of
                        Refl -> case shiftTyInj c (substParamsD Zero env rt) rt0 eqrt of
                            Refl -> SlotsEq dk0 (slotsOkStrengthenShiftEnv sig c g slots xs kos es (ArgCo k : env) ins rest)
slotsOkStrengthenShiftEnv sig c g (SEqR (MkEqn l rt) : slots) xs (RARep k : kos) es env ins (SlotsEqR dk rest) =
    case shiftParamsDTy Zero c env l of
        Refl -> case shiftParamsDTy Zero c env rt of
            Refl -> case rcoStrengthenShift sig c g k ins dk of
                StrengthenRCo (Is l0) (Is rt0) eql eqrt dk0 ->
                    case shiftTyInj c (substParamsD Zero env l) l0 eql of
                        Refl -> case shiftTyInj c (substParamsD Zero env rt) rt0 eqrt of
                            Refl -> SlotsEqR dk0 (slotsOkStrengthenShiftEnv sig c g slots xs kos es env ins rest)
slotsOkStrengthenShiftEnv sig c g (SField f : slots) xs kos (e : es) env ins (SlotsField de rest) =
    case shiftParamsDTy Zero c env f of
        Refl -> case tyStrengthenShift sig c g e ins de of
            StrengthenTy (Is te) eqe de0 -> case shiftTyInj c (substParamsD Zero env f) te eqe of
                Refl -> SlotsField de0 (slotsOkStrengthenShiftEnv sig c g slots xs kos es env ins rest)
slotsOkStrengthenShiftEnv sig c g (SPrimField p : slots) xs kos (e : es) env ins (SlotsPrim de rest) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is te) eqe de0 -> case shiftTyInj c (TPrim p) te eqe of
            Refl -> SlotsPrim de0 (slotsOkStrengthenShiftEnv sig c g slots xs kos es env ins rest)
slotsOkStrengthenShiftEnv sig c g (SRField f : slots) xs kos (e : es) env ins (SlotsFieldR de rest) =
    case shiftParamsDTy Zero c env f of
        Refl -> case shiftReflect c e of
            Refl -> case tyStrengthenShift sig c g e ins de of
                StrengthenTy (Is te) eqe de0 -> case shiftTyInj c (substParamsD Zero env f) te eqe of
                    Refl -> SlotsFieldR de0 (slotsOkStrengthenShiftEnv sig c g slots xs kos es (ArgTy (reflect e) : env) ins rest)
slotsOkStrengthenShiftEnv _ _ _ [] (_ : _) _ _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ [] [] (_ : _) _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ [] [] [] (_ : _) _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEx _ : _) [] _ _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEq _ : _) _ [] _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEq _ : _) _ (RARep _ : _) _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEq _ : _) _ (RAPhant _ _ : _) _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEqR _ : _) _ [] _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEqR _ : _) _ (RANom _ : _) _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SEqR _ : _) _ (RAPhant _ _ : _) _ _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SField _ : _) _ _ [] _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SPrimField _ : _) _ _ [] _ _ ok = case ok of {}
slotsOkStrengthenShiftEnv _ _ _ (SRField _ : _) _ _ [] _ _ ok = case ok of {}

-- | Strengthen 'SlotsOk' past 'Insert' at a parameter type list.
slotsOkStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Ty) ->
    Insert c en g g' ->
    SlotsOk sig g' slots (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (tyArgs (shiftTys c env)) ->
    SlotsOk sig g slots xs kos es (tyArgs env)
slotsOkStrengthenShift sig c g slots xs kos es env ins ok = case shiftTyArgs c env of
    Refl -> slotsOkStrengthenShiftEnv sig c g slots xs kos es (tyArgs env) ins ok

-- | Strengthen 'RuntimeType' past 'Insert'.
runtimeStrengthenShift ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) ->
    Insert c en g g' ->
    RuntimeType sig g' (shiftTy c t) ->
    RuntimeType sig g t
runtimeStrengthenShift sig c g t ins (LiftedResult hk) = case kindStrengthenShift sig c g t ins hk of
    StrengthenKind (Is kk) eq hk0 -> case expectKType c kk eq of
        Refl -> LiftedResult hk0
runtimeStrengthenShift _ _ _ (TPrim _) _ PrimitiveResult = PrimitiveResult

-- | Strengthen 'LitBranches' past 'Insert'.
litBranchesStrengthenShift ::
    forall en g' ks.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (es :: List Expr) (t :: Ty) ->
    Insert c en g g' ->
    LitBranches sig g' ks (shiftEs c es) (shiftTy c t) ->
    LitBranches sig g ks es t
litBranchesStrengthenShift _ _ _ [] _ _ LBNil = LBNil
litBranchesStrengthenShift sig c g (e : es) t ins (LBCons de ds) =
    case tyStrengthenShift sig c g e ins de of
        StrengthenTy (Is te) eq de0 -> case shiftTyInj c t te eq of
            Refl -> LBCons de0 (litBranchesStrengthenShift sig c g es t ins ds)

-- | Exact shifted-kind corollary of 'kindStrengthenShift'.
kindStrengthenShiftEq ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) (k :: Kind) ->
    Insert c en g g' ->
    HasKind sig g' (shiftTy c t) (shiftKind c k) ->
    HasKind sig g t k
kindStrengthenShiftEq sig c g t k ins hk = case kindStrengthenShift sig c g t ins hk of
    StrengthenKind (Is k0) eq hk0 -> case shiftKindInj c k k0 eq of
        Refl -> hk0

-- | Exact shifted-endpoints corollary of 'coStrengthenShift'.
coStrengthenShiftEq ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    Insert c en g g' ->
    CoHas sig g' (shiftCo c co) (shiftTy c t1) (shiftTy c t2) ->
    CoHas sig g co t1 t2
coStrengthenShiftEq sig c g co t1 t2 ins d = case coStrengthenShift sig c g co ins d of
    StrengthenCo (Is t10) (Is t20) eq1 eq2 d0 -> case shiftTyInj c t1 t10 eq1 of
        Refl -> case shiftTyInj c t2 t20 eq2 of
            Refl -> d0

-- | Exact shifted-endpoints corollary of 'rcoStrengthenShift'.
rcoStrengthenShiftEq ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    Insert c en g g' ->
    RCoHas sig g' (shiftRCo c rco) (shiftTy c t1) (shiftTy c t2) ->
    RCoHas sig g rco t1 t2
rcoStrengthenShiftEq sig c g rco t1 t2 ins d = case rcoStrengthenShift sig c g rco ins d of
    StrengthenRCo (Is t10) (Is t20) eq1 eq2 d0 -> case shiftTyInj c t1 t10 eq1 of
        Refl -> case shiftTyInj c t2 t20 eq2 of
            Refl -> d0

-- | Exact shifted-type corollary of 'tyStrengthenShift'.
tyStrengthenShiftEq ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) (a :: Ty) ->
    Insert c en g g' ->
    HasType sig g' (shiftE c e) (shiftTy c a) ->
    HasType sig g e a
tyStrengthenShiftEq sig c g e a ins d = case tyStrengthenShift sig c g e ins d of
    StrengthenTy (Is a0) eq d0 -> case shiftTyInj c a a0 eq of
        Refl -> d0

-- | Strengthen a single 'WfEntry' past 'Insert'.
wfEntryStrengthenShift ::
    forall h g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (en :: Entry) ->
    Insert c h g g' ->
    WfEntry sig g' (shiftEntry c en) ->
    WfEntry sig g en
wfEntryStrengthenShift sig c g (EType k) ins (TypeEntry wk) = TypeEntry (wfKindStrengthenShift sig c g k ins wk)
wfEntryStrengthenShift sig c g (ETerm a) ins (TermEntry ka) = TermEntry (runtimeStrengthenShift sig c g a ins ka)
wfEntryStrengthenShift sig c g (ERet a) ins (RetEntry ka) = RetEntry (runtimeStrengthenShift sig c g a ins ka)
wfEntryStrengthenShift sig c g (ETypeR a) ins (RelevantEntry ka) = RelevantEntry (runtimeStrengthenShift sig c g a ins ka)
wfEntryStrengthenShift sig c g (ECoer a b) ins (NomEntry ka kb) =
    case kindStrengthenShift sig c g a ins ka of
        StrengthenKind (Is k1) Refl ka0 -> case kindStrengthenShift sig c g b ins kb of
            StrengthenKind (Is k2) eq2 kb0 -> case shiftKindInj c k1 k2 eq2 of
                Refl -> NomEntry ka0 kb0
wfEntryStrengthenShift sig c g (ECoerR a b) ins (RepEntry ka kb) =
    RepEntry (kindStrengthenShiftEq sig c g a KType ins ka) (kindStrengthenShiftEq sig c g b KType ins kb)
wfEntryStrengthenShift _ _ _ (ECoerR (TPrim _) (TPrim _)) _ (RepPrimEntry eq) = RepPrimEntry eq

-- | Lemma C.11 part 6: 'WfCtx' strengthens past any 'Insert' (dropping an unused entry).
wfCtxStrengthen ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) ->
    Insert c h g g' ->
    WfCtx sig g' ->
    WfCtx sig g
wfCtxStrengthen _ Zero _ (_ : _) InsZ (ExtendCtx _ wg) = wg
wfCtxStrengthen sig (Succ c) (b : g) (_ : g') (InsS ins) (ExtendCtx wb wg) =
    ExtendCtx (wfEntryStrengthenShift sig c g b ins wb) (wfCtxStrengthen sig c g g' ins wg)

-- | Outcome of freshness-based strengthening of 'WfKind'.
type StrengthenedWfKind :: Sig -> Nat -> List Entry -> Kind -> Type
data StrengthenedWfKind sig c g k where
    StrengthenedWfKind ::
        Is k0 ->
        k :~: shiftKind c k0 ->
        WfKind sig g k0 ->
        StrengthenedWfKind sig c g k

-- | Outcome of freshness-based strengthening of 'HasKind'.
type StrengthenedKind :: Sig -> Nat -> List Entry -> Ty -> Kind -> Type
data StrengthenedKind sig c g t k where
    StrengthenedKind ::
        Is t0 ->
        Is k0 ->
        t :~: shiftTy c t0 ->
        k :~: shiftKind c k0 ->
        HasKind sig g t0 k0 ->
        StrengthenedKind sig c g t k

-- | Outcome of freshness-based strengthening of 'CoHas'.
type StrengthenedCo :: Sig -> Nat -> List Entry -> Co -> Ty -> Ty -> Type
data StrengthenedCo sig c g co t1 t2 where
    StrengthenedCo ::
        Is co0 ->
        Is t10 ->
        Is t20 ->
        co :~: shiftCo c co0 ->
        t1 :~: shiftTy c t10 ->
        t2 :~: shiftTy c t20 ->
        CoHas sig g co0 t10 t20 ->
        StrengthenedCo sig c g co t1 t2

-- | Outcome of freshness-based strengthening of 'RCoHas'.
type StrengthenedRCo :: Sig -> Nat -> List Entry -> RCo -> Ty -> Ty -> Type
data StrengthenedRCo sig c g rco t1 t2 where
    StrengthenedRCo ::
        Is rco0 ->
        Is t10 ->
        Is t20 ->
        rco :~: shiftRCo c rco0 ->
        t1 :~: shiftTy c t10 ->
        t2 :~: shiftTy c t20 ->
        RCoHas sig g rco0 t10 t20 ->
        StrengthenedRCo sig c g rco t1 t2

-- | Outcome of freshness-based strengthening of 'HasType'.
type StrengthenedTy :: Sig -> Nat -> List Entry -> Expr -> Ty -> Type
data StrengthenedTy sig c g e a where
    StrengthenedTy ::
        Is e0 ->
        Is a0 ->
        e :~: shiftE c e0 ->
        a :~: shiftTy c a0 ->
        HasType sig g e0 a0 ->
        StrengthenedTy sig c g e a

-- | Outcome of freshness-based strengthening of 'Step'.
type StrengthenedStep :: Sig -> Nat -> Expr -> Expr -> Type
data StrengthenedStep sig c e e' where
    StrengthenedStep ::
        Is e0 ->
        Is e0' ->
        e :~: shiftE c e0 ->
        e' :~: shiftE c e0' ->
        Step sig e0 e0' ->
        StrengthenedStep sig c e e'

-- | Lemma C.11 (freshness form) for 'WfKind'.
wfKindStrengthen ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (k :: Kind) ->
    Insert c en g g' ->
    FreshK c k ->
    WfKind sig g' k ->
    StrengthenedWfKind sig c g k
wfKindStrengthen sig c g k ins fr wk =
    case shiftSubstFreshK c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) k fr of
        Refl ->
            StrengthenedWfKind
                (Is (substKind c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) k))
                Refl
                (wfKindStrengthenShift sig c g (substKind c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) k) ins wk)

-- | Lemma C.11 part 1 (freshness form) for 'HasKind'.
kindStrengthen ::
    forall en g' k.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) ->
    Insert c en g g' ->
    FreshTy c t ->
    HasKind sig g' t k ->
    StrengthenedKind sig c g t k
kindStrengthen sig c g t ins fr hk =
    case shiftSubstFreshTy c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) t fr of
        Refl -> case kindStrengthenShift sig c g (substTy c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) t) ins hk of
            StrengthenKind k0 eqk hk0 ->
                StrengthenedKind (Is (substTy c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) t)) k0 Refl eqk hk0

-- | Lemma C.11 part 2 (freshness form) for 'CoHas'.
coStrengthen ::
    forall en g' t1 t2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (co :: Co) ->
    Insert c en g g' ->
    FreshCo c co ->
    CoHas sig g' co t1 t2 ->
    StrengthenedCo sig c g co t1 t2
coStrengthen sig c g co ins fr d =
    case shiftSubstFreshCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) co fr of
        Refl -> case coStrengthenShift sig c g (substCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) co) ins d of
            StrengthenCo t10 t20 eq1 eq2 d0 ->
                StrengthenedCo (Is (substCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) co)) t10 t20 Refl eq1 eq2 d0

-- | Lemma C.11 part 2 (freshness form) for 'RCoHas'.
rcoStrengthen ::
    forall en g' t1 t2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rco :: RCo) ->
    Insert c en g g' ->
    FreshRCo c rco ->
    RCoHas sig g' rco t1 t2 ->
    StrengthenedRCo sig c g rco t1 t2
rcoStrengthen sig c g rco ins fr d =
    case shiftSubstFreshRCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) rco fr of
        Refl -> case rcoStrengthenShift sig c g (substRCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) rco) ins d of
            StrengthenRCo t10 t20 eq1 eq2 d0 ->
                StrengthenedRCo (Is (substRCo c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) rco)) t10 t20 Refl eq1 eq2 d0

-- | Lemma C.11 part 1 (freshness form) for 'HasType'.
tyStrengthen ::
    forall en g' a.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    FreshE c e ->
    HasType sig g' e a ->
    StrengthenedTy sig c g e a
tyStrengthen sig c g e ins fr d =
    case shiftSubstFreshE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e fr of
        Refl -> case tyStrengthenShift sig c g (substE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e) ins d of
            StrengthenTy a0 eqa d0 ->
                StrengthenedTy (Is (substE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e)) a0 Refl eqa d0

-- | Lemma C.11 part 7 (freshness form) for 'Step'.
stepStrengthen ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (e :: Expr) ->
    FreshE c e ->
    Step sig e e' ->
    StrengthenedStep sig c e e'
stepStrengthen sig c e fr st =
    case shiftSubstFreshE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e fr of
        Refl -> case stepStrengthenShift sig c (substE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e) st of
            StrengthenStep e0' eq' st0 ->
                StrengthenedStep (Is (substE c (cohEvidence (RANom (CoRefl unitBody)) (ETy unitBody)) e)) e0' Refl eq' st0
