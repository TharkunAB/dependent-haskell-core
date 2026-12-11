{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Weakening the logical judgments]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module weakens 'LogicalHasType' and its helper judgments at a general
cutoff @c@ with @Insert c en g g'@, in the way that 'DHCore.Dep.Weaken.tyWk',
'altsWk', 'altsRWk', 'slotsOkWkEnv' and 'litBranchesWk' weaken 'HasType'.

The kernel lemma 'tyWk' cannot carry the proof. 'logicalToHasType' maps a
logical derivation to a kernel derivation. No map goes the other way. A
weakened 'HasType' derivation does not give a 'LogicalHasType' derivation,
because the logical level and the stratification side conditions are not
recorded in 'HasType'. So the five functions here are new. They are mutually
recursive with the same call pattern as the 'tyWk' family, and so they are
structural.

What the proof reuses, unchanged:

  * The kernel lemmas for the premises that are not logical: 'kindWk',
    'coWk', 'rcoWk', 'freshShiftTy', 'letIndexShift', 'apartShift',
    'shiftSlotMultsOk', 'shiftFieldMultsOk', 'lookupWk', 'slotMultsPis',
    'fieldsMultsVal' and 'fieldMultsPis'.
  * The shift laws of 'tyWk': 'shiftInstTy', 'shiftRetFun', 'shiftCohRepl',
    'shiftUnreflect', 'shiftShiftTy', 'shiftApplyTyArgs', 'shiftRevTys',
    'shiftGAltTy', 'shiftAltTy', 'shiftReflect', 'shiftParamsDK' and
    'shiftParamsDTy'.
  * The logical kind helpers of "DHCore.Dep.Logical.NbE": 'logicalKindWk',
    'logicalWfIdxWk', 'logicalKArgsWk' and 'logicalRuntimeWk'. They are
    already stated at a general cutoff.
  * The body type that 'tyWk' reads with 'typeOfD'. Here 'tyOf' applies
    'typeOfD' to @logicalToHasType sig d@. This needs no separate logical
    type reconstruction.
-}

module DHCore.Dep.Logical.Weaken (
    logicalHasTypeWk (..),
    logicalLitBranchesWk (..),
    logicalSlotsOkWk (..),
    logicalAltsOkWk (..),
    logicalAltsROkWk (..),
) where

import DHCore.Arith (
    LE (..),
    plusAssoc,
 )
import DHCore.Dep.AlmostDevoid (devoidKShift, devoidShift)
import DHCore.Dep.Context
import DHCore.Dep.Ends (conPushTy (..), kpushEs (..), kpushKos (..), kpushParams (..), kpushXs (..), pushEsOrdR (..), pushKosOrdR (..), pushXsOrdR (..))
import DHCore.Dep.Erase (eraseShiftTys (..), eraseTys (..))
import DHCore.Dep.Family.Equation (FamilyRule (..), patternArgs (..))
import DHCore.Dep.Fresh (freshShiftTy, letIndexShift)
import DHCore.Dep.Lemmas
import DHCore.Dep.Logical.FixDataAct (actDataFix, actStructuralAlts (..))
import DHCore.Dep.Logical.FixDataShape (actFixAltsShapeAt, fixAltScope)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt (..), DataPremises (..), dataFix (..), ihContext (..), positionCount (..))
import DHCore.Dep.Logical.FixDataTransport (actWeakLamBs, branchCutoffTransport, ihInsert)
import DHCore.Dep.Logical.FixNat (
    arrsTy (..),
    arrsTyShift,
    insTerm,
    lamsLen (..),
    lamsLenPlus,
    lamsLenShift,
    lamsLenShiftCbs,
    lamsLenSucc,
    lamsLenTelLift,
    natFixN (..),
    shiftCbs (..),
    shiftLamBs (..),
    shiftNatFixN,
    shiftTyNComm,
    telCtx (..),
    telIns,
    telLift (..),
    telLiftShift,
 )
import DHCore.Dep.Logical.FixNatRTransport (shiftNatFixR, shiftRetIhTy)
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), natFixR (..), retSuccCtx (..), retZeroCtx (..))
import DHCore.Dep.Logical.NbE (SubList (SLNil), logicalKArgsWk (..), logicalKindWk (..), logicalRuntimeWk (..), logicalWfIdxWk (..))
import DHCore.Dep.Logical.SubActionCon (actTyAtConApp)
import DHCore.Dep.Logical.Typing
import DHCore.Dep.Logical.Typing (FieldKinds (..), LogicalBranch (..))
import DHCore.Dep.Par (shiftSelected (..))
import DHCore.Dep.Params (shiftParamsDK, shiftParamsDTy, shiftShiftArgs, shiftTyArgs)
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Retained
import DHCore.Dep.Sig (AlgDecl (..), LookupAlg (..), galtTy (..), shiftFieldPis (..), shiftSlotPis (..), slotOrder (..))
import DHCore.Dep.Step (stepTarget, witnessOfPack)
import DHCore.Dep.StepLemmas (funSubMultShift, lamShift, lookupShiftE, readyShift, shiftAllDRight, shiftApplyOrd, shiftApplyTyArgs, shiftBranchAt, shiftCall, shiftCanonTm, shiftCoArrRight, shiftCoLamBody, shiftCohRepl, shiftFieldMultsOk, shiftFixBody, shiftInstSizeSubDelay, shiftInstSlotAt, shiftKCoFunRight, shiftKFunRight, shiftKPushEs, shiftKPushKos, shiftKPushParams, shiftKPushXs, shiftLamBody, shiftNestedArms, shiftNestedPackArms, shiftObservedArms, shiftPackArms, shiftPackInst, shiftPackWitness, shiftParamsKindU, shiftParamsListU, shiftParamsU, shiftPiDRight, shiftPiDRightR, shiftPushEsOrdR, shiftPushKosOrdR, shiftPushXsOrdR, shiftReflect, shiftRevTys, shiftSlotMultsOk, shiftTConSpine, shiftTConSpineCast, shiftTLamBody, shiftUnreflect, shiftUnreflects, shiftWitnessArms, shiftWitnessInst)
import DHCore.Dep.StrictFields (FieldStep (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (apartShift (..), coWk (..), kindWk (..), rcoWk (..), shiftAltTy (..), shiftGAltTy (..), tyWk (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The type of a logical derivation, read through the kernel derivation.
tyOf :: foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> LogicalHasType sig g lvl e a -> Is a
tyOf sig g e d = typeOfD sig g e (logicalToHasType sig d)

-- | Weakening for logical typing.
logicalHasTypeWk ::
    forall en g' lvl r.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    LogicalHasType sig g lvl e r ->
    LogicalHasType sig g' lvl (shiftE c e) (shiftTy c r)
logicalHasTypeWk _ _ _ (EMatch _) _ LTyMatch = LTyMatch
logicalHasTypeWk _ _ _ EMultOne _ LTyMultOne = LTyMultOne
logicalHasTypeWk _ _ _ EMultMany _ LTyMultMany = LTyMultMany
logicalHasTypeWk sig c g (EMultMul p q) ins (LTyMultMul dp dq) = LTyMultMul (logicalHasTypeWk sig c g p ins dp) (logicalHasTypeWk sig c g q ins dq)
logicalHasTypeWk sig c g (EVar x) ins d@(LTyVar l rt) = case tyOf sig g (EVar x) d of
    Is a -> LTyVar (lookupWk g ins l) (logicalRuntimeWk sig c g a ins rt)
logicalHasTypeWk sig c g (EVar x) ins d@(LTyVarR l kt) = case tyOf sig g (EVar x) d of
    Is a -> LTyVarR (lookupWk g ins l) (logicalKindWk sig c g a ins kt)
logicalHasTypeWk sig c g (EVar x) ins d@(LTyVarTR l kt) = case tyOf sig g (EVar x) d of
    Is a -> LTyVarTR (lookupWk g ins l) (logicalKindWk sig c g a ins kt)
logicalHasTypeWk _ _ _ (ELit _) _ LTyLit = LTyLit
logicalHasTypeWk sig c g (ELam _ mp a body) ins (LTyLam kpi ka db fr) = case tyOf sig (ETerm a : g) body db of
    Is b -> case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) b of
        Refl ->
            LTyLam
                (kindWk sig c g mp ins kpi)
                (logicalKindWk sig c g a ins ka)
                (logicalHasTypeWk sig (Succ c) (ETerm a : g) body (InsS ins) db)
                (freshShiftTy (Succ c) fr)
logicalHasTypeWk sig c g (ELamR tm vis mp a body) ins (LTyLamR kpi ka kb db) = case tyOf sig (ERet a : g) body db of
    Is b -> case shiftRetFun c tm vis mp a b of
        Refl ->
            LTyLamR
                (kindWk sig c g mp ins kpi)
                (logicalKindWk sig c g a ins ka)
                (logicalKindWk sig (Succ c) (ERet a : g) b (InsS ins) kb)
                (logicalHasTypeWk sig (Succ c) (ERet a : g) body (InsS ins) db)
logicalHasTypeWk sig c g (EApp f e) ins (LTyApp df de) = LTyApp (logicalHasTypeWk sig c g f ins df) (logicalHasTypeWk sig c g e ins de)
logicalHasTypeWk sig c g (EApp f e) ins (LTyAppR df re) = case piBody (tyOf sig g f df) of
    Is b -> case shiftInstTy Zero c LEZero (termRepl e) b of
        Refl -> case shiftCohRepl c (CoRefl unitBody) e of
            Refl -> LTyAppR (logicalHasTypeWk sig c g f ins df) (logicalHasTypeWk sig c g e ins re)
logicalHasTypeWk sig c g (ETLam _ k body) ins (LTyTLamIdx wk kb db) = case tyOf sig (EType k : g) body db of
    Is b -> LTyTLamIdx (logicalWfIdxWk sig c g k ins wk) (logicalKindWk sig (Succ c) (EType k : g) b (InsS ins) kb) (logicalHasTypeWk sig (Succ c) (EType k : g) body (InsS ins) db)
logicalHasTypeWk sig c g (ETLam _ _ body) ins (LTyTLamType kb db) = case tyOf sig (EType KType : g) body db of
    Is b -> LTyTLamType (logicalKindWk sig (Succ c) (EType KType : g) b (InsS ins) kb) (logicalHasTypeWk sig (Succ c) (EType KType : g) body (InsS ins) db)
logicalHasTypeWk sig c g (ETApp e t) ins (LTyTAppIdx de kt) = case allBody (tyOf sig g e de) of
    Is b -> case shiftInstTy Zero c LEZero (typeRepl t) b of
        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
            Refl -> case shiftUnreflect c t of
                Refl -> LTyTAppIdx (logicalHasTypeWk sig c g e ins de) (kindWk sig c g t ins kt)
logicalHasTypeWk sig c g (ETApp e t) ins (LTyTAppType de kt) = case allBody (tyOf sig g e de) of
    Is b -> case shiftInstTy Zero c LEZero (typeRepl t) b of
        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
            Refl -> case shiftUnreflect c t of
                Refl -> LTyTAppType (logicalHasTypeWk sig c g e ins de) (logicalKindWk sig c g t ins kt)
logicalHasTypeWk sig c g (ECoLam t1 t2 body) ins (LTyCoLam k1 k2 kb db) = case tyOf sig (ECoer t1 t2 : g) body db of
    Is b -> LTyCoLam (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2) (logicalKindWk sig (Succ c) (ECoer t1 t2 : g) b (InsS ins) kb) (logicalHasTypeWk sig (Succ c) (ECoer t1 t2 : g) body (InsS ins) db)
logicalHasTypeWk sig c g (ECoLamR t1 t2 body) ins (LTyCoLamR k1 k2 kb db) = case tyOf sig (ECoerR t1 t2 : g) body db of
    Is b -> LTyCoLamR (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2) (logicalKindWk sig (Succ c) (ECoerR t1 t2 : g) b (InsS ins) kb) (logicalHasTypeWk sig (Succ c) (ECoerR t1 t2 : g) body (InsS ins) db)
logicalHasTypeWk sig c g (ECoApp f co) ins (LTyCoApp df dco) = case coArrBody (tyOf sig g f df) of
    Is b -> case shiftInstTy Zero c LEZero (coerRepl co) b of
        Refl -> LTyCoApp (logicalHasTypeWk sig c g f ins df) (coWk sig c g co ins dco)
logicalHasTypeWk sig c g (ECoAppR f co) ins (LTyCoAppR df dco) = case rcoArrBody (tyOf sig g f df) of
    Is b -> case shiftInstTy Zero c LEZero (repRepl co) b of
        Refl -> LTyCoAppR (logicalHasTypeWk sig c g f ins df) (rcoWk sig c g co ins dco)
logicalHasTypeWk sig c g (ECast e co) ins (LTyCastPrim de d) = LTyCastPrim (logicalHasTypeWk sig c g e ins de) (coWk sig c g co ins d)
logicalHasTypeWk sig c g (ECast e co) ins (LTyCast de dco kt) = case coEnds sig g co dco of
    Is2 _ t2 -> LTyCast (logicalHasTypeWk sig c g e ins de) (coWk sig c g co ins dco) (logicalKindWk sig c g t2 ins kt)
logicalHasTypeWk sig c g (ECastR e rco) ins (LTyCastRPrim de d) = LTyCastRPrim (logicalHasTypeWk sig c g e ins de) (rcoWk sig c g rco ins d)
logicalHasTypeWk sig c g (ECastR e rco) ins (LTyCastR de drco kt) = case rcoEnds sig g rco drco of
    Is2 _ t2 -> LTyCastR (logicalHasTypeWk sig c g e ins de) (rcoWk sig c g rco ins drco) (logicalKindWk sig c g t2 ins kt)
logicalHasTypeWk sig c g (ECon d _ ts _ xs kos es) ins (LTyCon ld lc lka lsok) = case lookupVal sig ld of
    Is (MkDecl ks cs) -> case lookupVal cs lc of
        Is (MkCon slots) -> case shiftRevTys c ts of
            Refl -> case shiftApplyTyArgs c (TCon d) ts of
                Refl ->
                    LTyCon
                        ld
                        lc
                        (logicalKArgsWk sig c g ts ks [] ins lka)
                        (logicalSlotsOkWk sig c g slots xs kos es (revTys ts) ins lsok)
logicalHasTypeWk sig c g (ECaseMatch e r m u) ins (LTyCaseMatch de kr dm du) = LTyCaseMatch (logicalHasTypeWk sig c g e ins de) (logicalRuntimeWk sig c g r ins kr) (logicalHasTypeWk sig c g m ins dm) (logicalHasTypeWk sig c g u ins du)
logicalHasTypeWk sig c g (ECaseLit e r _ arms def) ins (LTyCaseLit de result valid ds df) = case tyOf sig g e de of
    Is (TPrim p) -> case shiftShiftTy (LEZero :: LE Zero c) r of
        Refl -> LTyCaseLit (logicalHasTypeWk sig c g e ins de) (logicalRuntimeWk sig c g r ins result) valid (logicalLitBranchesWk sig (Succ c) (ETerm (TPrim p) : g) arms (InsS ins) ds) (logicalHasTypeWk sig (Succ c) (ETerm (TPrim p) : g) def (InsS ins) df)
logicalHasTypeWk sig c g (ECase q e r alts) ins (LTyCase kq de ld lka kr ok) = case conPartsKArgs ld (tyOf sig g e de) (logicalKArgsToKArgs sig lka) of
    Is2 d ts -> case lookupVal sig ld of
        Is (MkDecl ks cs) -> case shiftApplyTyArgs c (TCon d) ts of
            Refl ->
                LTyCase
                    (kindWk sig c g q ins kq)
                    (logicalHasTypeWk sig c g e ins de)
                    ld
                    (logicalKArgsWk sig c g ts ks [] ins lka)
                    (logicalRuntimeWk sig c g r ins kr)
                    (logicalAltsOkWk sig c g q alts cs ts r ins ok)
logicalHasTypeWk sig c g (ECaseR q i e co r alts) ins (LTyCaseR kq de ki dco ld lka kr ok) = case shiftReflect c e of
    Refl -> case conPartsKArgs ld (tyOf sig g e de) (logicalKArgsToKArgs sig lka) of
        Is2 d ts -> case lookupVal sig ld of
            Is (MkDecl ks cs) -> case shiftApplyTyArgs c (TCon d) ts of
                Refl ->
                    LTyCaseR
                        (kindWk sig c g q ins kq)
                        (logicalHasTypeWk sig c g e ins de)
                        (kindWk sig c g i ins ki)
                        (coWk sig c g co ins dco)
                        ld
                        (logicalKArgsWk sig c g ts ks [] ins lka)
                        (logicalKindWk sig c g r ins kr)
                        (logicalAltsROkWk sig c g q alts cs ts i r ins ok)
logicalHasTypeWk sig c g (ELet mp a e b) ins (LTyLet kpi ka de db fr li) = case tyOf sig (ETerm a : g) b db of
    Is r -> case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) r of
        Refl ->
            LTyLet
                (kindWk sig c g mp ins kpi)
                (logicalKindWk sig c g a ins ka)
                (logicalHasTypeWk sig c g e ins de)
                (logicalHasTypeWk sig (Succ c) (ETerm a : g) b (InsS ins) db)
                (freshShiftTy (Succ c) fr)
                (letIndexShift c mp b li)
logicalHasTypeWk sig c g (EAbsurd r co) ins (LTyAbsurd dco ap kr) = LTyAbsurd (coWk sig c g co ins dco) (apartShift @c ap) (logicalKindWk sig c g r ins kr)
logicalHasTypeWk sig c g _ ins (LTyFixNat (Is d) (Is m) (Is a) (Is tm) (Is mp) (Is cbs) (Is rB) (Is q) (Is res) (Is z) (Is tm2) (Is mp2) (Is a2) (Is s) (Is tmA) (Is mfA) (Is mpA) lNat dF kF dz ds) =
    case shiftNatFixN c d a tm mp (telLift (Succ Zero) cbs) q res z tm2 mp2 a2 s of
        Refl -> case telLiftShift (Succ Zero) c cbs of
            Refl -> case arrsTyShift c cbs rB of
                Refl -> case lamsLenTelLift (Succ c) (Succ Zero) cbs of
                    Refl -> case lamsLenTelLift (Succ (Succ c)) (Succ Zero) cbs of
                        Refl -> case lamsLenTelLift (Succ (Succ (Succ c))) (Succ Zero) cbs of
                            Refl -> case lamsLenShiftCbs Zero c cbs of
                                Refl -> case lamsLenSucc Zero cbs of
                                    Refl -> case lamsLenPlus (Succ Zero) c cbs of
                                        Refl -> case lamsLenSucc (Succ c) cbs of
                                            Refl -> case lamsLenSucc (Succ (Succ c)) cbs of
                                                Refl -> case shiftTyNComm (Succ (lamsLen Zero cbs)) c rB of
                                                    Refl -> case shiftTyNComm (Succ (Succ (lamsLen Zero cbs))) c (arrsTy cbs rB) of
                                                        Refl -> case shiftTyNComm (Succ (Succ (Succ (lamsLen Zero cbs)))) c rB of
                                                            Refl ->
                                                                LTyFixNat
                                                                    (Is d)
                                                                    (Is m)
                                                                    (Is (shiftTy c a))
                                                                    (Is tm)
                                                                    (Is (shiftTy (Succ c) mp))
                                                                    (Is (shiftCbs c cbs))
                                                                    (Is (shiftTy c rB))
                                                                    (Is (shiftTy (lamsLen (Succ (Succ c)) cbs) q))
                                                                    (Is (shiftTy (lamsLen (Succ (Succ c)) cbs) res))
                                                                    (Is (shiftE (lamsLen (Succ c) cbs) z))
                                                                    (Is tm2)
                                                                    (Is (shiftTy (lamsLen (Succ (Succ c)) cbs) mp2))
                                                                    (Is (shiftTy (lamsLen (Succ (Succ c)) cbs) a2))
                                                                    (Is (shiftE (lamsLen (Succ (Succ (Succ c))) cbs) s))
                                                                    (Is tmA)
                                                                    (Is (shiftTy c mfA))
                                                                    (Is (shiftTy c mpA))
                                                                    lNat
                                                                    (tyWk sig c g (natFixN d a tm mp (telLift (Succ Zero) cbs) q res z tm2 mp2 a2 s) ins dF)
                                                                    (logicalKindWk sig c g (TArr tmA mfA mpA (TCon d) (arrsTy cbs rB)) ins kF)
                                                                    (logicalHasTypeWk sig (lamsLen (Succ c) cbs) (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) z (telIns (telLift (Succ Zero) cbs) (insTerm (TCon d) ins)) dz)
                                                                    ( logicalHasTypeWk
                                                                        sig
                                                                        (Succ (Succ (lamsLen (Succ c) cbs)))
                                                                        (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g))
                                                                        s
                                                                        (insTerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) (insTerm (TCon d) (telIns (telLift (Succ Zero) cbs) (insTerm (TCon d) ins))))
                                                                        ds
                                                                    )
logicalHasTypeWk sig c g _ ins (LTyFixData (Is d) (Is ks) (Is ts) (Is cbs) (Is b) (Is a) (Is dom) (Is tm) (Is mp) (Is q) (Is r) (Is alts) (Is tmA) (Is mfA) (Is mpA) ld df kf lka shape branches) =
    let bs = telLift (Succ Zero) cbs
        width = lamsLen Zero cbs
        base = lamsLen (Succ Zero) cbs
        cutoff = plus base c
        src = tConApp d ts
        rec = arrsTy cbs b
     in case lamsLenTelLift Zero (Succ Zero) cbs of
            Refl -> case actDataFix (Succ Zero) c SLNil a dom tm mp bs q r alts (fixAltScope width alts shape) of
                Refl -> case actTyAtConApp (Succ Zero) c SLNil d ts of
                    Refl -> case actWeakLamBs (Succ c) bs of
                        Refl -> case telLiftShift (Succ Zero) c cbs of
                            Refl -> case arrsTyShift c cbs b of
                                Refl -> case lamsLenShiftCbs Zero c cbs of
                                    Refl -> case lamsLenShiftCbs (Succ Zero) c cbs of
                                        Refl -> case lamsLenTelLift (Succ c) (Succ Zero) cbs of
                                            Refl -> case lamsLenPlus (Succ Zero) c cbs of
                                                Refl -> case lamsLenSucc Zero cbs of
                                                    Refl ->
                                                        LTyFixData
                                                            (Is d)
                                                            (Is ks)
                                                            (Is (shiftTys c ts))
                                                            (Is (shiftCbs c cbs))
                                                            (Is (shiftTy c b))
                                                            (Is (shiftTy c a))
                                                            (Is (shiftTy (Succ c) dom))
                                                            (Is tm)
                                                            (Is (shiftTy (Succ c) mp))
                                                            (Is (shiftTy (Succ cutoff) q))
                                                            (Is (shiftTy (Succ cutoff) r))
                                                            (Is (actStructuralAlts (Succ Zero) cutoff SLNil alts))
                                                            (Is tmA)
                                                            (Is (shiftTy c mfA))
                                                            (Is (shiftTy c mpA))
                                                            ld
                                                            (tyWk sig c g (dataFix a dom tm mp bs q r alts) ins df)
                                                            (logicalKindWk sig c g (TArr tmA mfA mpA src rec) ins kf)
                                                            (logicalKArgsWk sig c g ts ks [] ins lka)
                                                            (actFixAltsShapeAt (Succ Zero) c width SLNil src alts shape)
                                                            (weakenStructuralPremises sig c base (telCtx bs (ETerm src : g)) rec b alts (telIns bs (insTerm src ins)) branches)
logicalHasTypeWk sig c g _ ins (LTyFixNatR (Is d) (Is m) (Is a) (Is tm) (Is vis) (Is mp) (Is cbs) (Is rB) (Is q) (Is i) (Is co) (Is r) (Is z) (Is tm2) (Is vis2) (Is mp2) (Is a2) (Is s) (Is tmA) (Is visA) (Is mpA) lNat dF kF dz ds) =
    case shiftNatFixR c d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s of
        Refl -> case telLiftShift Zero (Succ c) cbs of
            Refl -> case arrsTyShift (Succ c) cbs rB of
                Refl -> case lamsLenTelLift (Succ c) Zero cbs of
                    Refl -> case lamsLenShiftCbs Zero (Succ c) cbs of
                        Refl -> case lamsLenPlus Zero (Succ c) cbs of
                            Refl -> case shiftTyNComm (Succ (lamsLen Zero cbs)) (Succ c) rB of
                                Refl -> case shiftTyNComm (Succ (Succ (Succ (lamsLen Zero cbs)))) (Succ c) rB of
                                    Refl -> case shiftShiftTy @Zero @(lamsLen (Succ c) cbs) LEZero i of
                                        Refl -> case shiftRetIhTy (lamsLen Zero cbs) c (arrsTy cbs rB) of
                                            Refl ->
                                                LTyFixNatR
                                                    (Is d)
                                                    (Is m)
                                                    (Is (shiftTy c a))
                                                    (Is tm)
                                                    (Is vis)
                                                    (Is (shiftTy (Succ c) mp))
                                                    (Is (shiftCbs (Succ c) cbs))
                                                    (Is (shiftTy (Succ c) rB))
                                                    (Is (shiftTy (Succ (lamsLen (Succ c) cbs)) q))
                                                    (Is (shiftTy (lamsLen (Succ c) cbs) i))
                                                    (Is (shiftCo (Succ (lamsLen (Succ c) cbs)) co))
                                                    (Is (shiftTy (Succ (lamsLen (Succ c) cbs)) r))
                                                    (Is (shiftE (Succ (lamsLen (Succ c) cbs)) z))
                                                    (Is tm2)
                                                    (Is vis2)
                                                    (Is (shiftTy (Succ (lamsLen (Succ c) cbs)) mp2))
                                                    (Is (shiftTy (Succ (lamsLen (Succ c) cbs)) a2))
                                                    (Is (shiftE (Succ (Succ (Succ (lamsLen (Succ c) cbs)))) s))
                                                    (Is tmA)
                                                    (Is visA)
                                                    (Is (shiftTy c mpA))
                                                    lNat
                                                    (tyWk sig c g (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) ins dF)
                                                    (logicalKindWk sig c g (TPi tmA visA mpA (TCon d) (arrsTy cbs rB)) ins kF)
                                                    ( logicalHasTypeWk
                                                        sig
                                                        (Succ (lamsLen (Succ c) cbs))
                                                        (retZeroCtx d cbs i g)
                                                        z
                                                        (InsS (telIns (telLift Zero cbs) (insRet (TCon d) ins)))
                                                        dz
                                                    )
                                                    ( logicalHasTypeWk
                                                        sig
                                                        (Succ (Succ (Succ (lamsLen (Succ c) cbs))))
                                                        (retSuccCtx d cbs i rB g)
                                                        s
                                                        (InsS (InsS (InsS (telIns (telLift Zero cbs) (insRet (TCon d) ins)))))
                                                        ds
                                                    )
logicalHasTypeWk sig c g e ins (LTy0To1 d) = LTy0To1 (logicalHasTypeWk sig c g e ins d)

-- | Lift an insertion across one retained binder.
insRet :: foreach (a :: Ty) -> Insert c en g g' -> Insert (Succ c) en (ERet a : g) (ERet (shiftTy c a) : g')
insRet _ = InsS

-- | 'logicalHasTypeWk' on literal branches.
logicalLitBranchesWk ::
    forall en g' lvl ks t.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (es :: List Expr) ->
    Insert c en g g' ->
    LogicalLitBranches sig g lvl ks es t ->
    LogicalLitBranches sig g' lvl ks (shiftEs c es) (shiftTy c t)
logicalLitBranchesWk _ _ _ [] _ LLBNil = LLBNil
logicalLitBranchesWk sig c g (e : es) ins (LLBCons de ds) = LLBCons (logicalHasTypeWk sig c g e ins de) (logicalLitBranchesWk sig c g es ins ds)

-- | 'logicalHasTypeWk' on the alternatives of an ordinary match.
logicalAltsOkWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    Insert c en g g' ->
    LogicalAltsOk sig g q alts cs ts r ->
    LogicalAltsOk sig g' (shiftTy c q) (shiftEs c alts) cs (shiftTys c ts) (shiftTy c r)
logicalAltsOkWk _ _ _ _ [] _ _ _ _ LAltsNil = LAltsNil
logicalAltsOkWk sig c g q (alt : alts) (MkCon slots : cs) ts r ins (LAltsCons sm d ds) =
    case slotMultsPis q slots (tyArgs (revTys ts)) sm of
        Is pis -> case shiftRevTys c ts of
            Refl -> case shiftTyArgs c (revTys ts) of
                Refl -> case shiftGAltTy c slots pis (revTys ts) r of
                    Refl -> LAltsCons (shiftSlotMultsOk c q slots (tyArgs (revTys ts)) sm) (logicalHasTypeWk sig c g alt ins d) (logicalAltsOkWk sig c g q alts cs ts r ins ds)
logicalAltsOkWk _ _ _ _ (_ : _) [] _ _ _ ok = case ok of {}

-- | 'logicalHasTypeWk' on the alternatives of a retained match.
logicalAltsROkWk ::
    forall en g' d j.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (r :: Ty) ->
    Insert c en g g' ->
    LogicalAltsROk sig g q alts cs ts i d j r ->
    LogicalAltsROk sig g' (shiftTy c q) (shiftEs c alts) cs (shiftTys c ts) (shiftTy c i) d j (shiftTy c r)
logicalAltsROkWk _ _ _ _ [] [] _ _ _ _ LAltsRNil = LAltsRNil
logicalAltsROkWk sig c g q (alt : alts) (MkCon slots : cs) ts i r ins (LAltsRCons fo fm d ds) =
    case fieldsMultsVal slots fo of
        Is2 mpis fs -> case fieldMultsPis q mpis (tyArgs (revTys ts)) fm of
            Is pis -> case shiftRevTys c ts of
                Refl -> case shiftTyArgs c (revTys ts) of
                    Refl -> case shiftAltTy @d @j c pis fs (tyArgs (revTys ts)) i ts r [] of
                        Refl -> LAltsRCons fo (shiftFieldMultsOk c q mpis (tyArgs (revTys ts)) fm) (logicalHasTypeWk sig c g alt ins d) (logicalAltsROkWk sig c g q alts cs ts i r ins ds)
logicalAltsROkWk _ _ _ _ (_ : _) [] _ _ _ _ ok = case ok of {}
logicalAltsROkWk _ _ _ _ [] (_ : _) _ _ _ _ ok = case ok of {}

-- | Weakening on the arguments of a logical construction.
logicalSlotsOkWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Ty) ->
    Insert c en g g' ->
    LogicalSlotsOk sig g slots xs kos es (tyArgs env) ->
    LogicalSlotsOk sig g' slots (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (tyArgs (shiftTys c env))
logicalSlotsOkWk sig c g slots xs kos es env ins ok = case shiftTyArgs c env of
    Refl -> logicalSlotsOkWkEnv sig c g slots xs kos es (tyArgs env) ins ok

-- | 'logicalSlotsOkWk' at a general environment.
logicalSlotsOkWkEnv ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    Insert c en g g' ->
    LogicalSlotsOk sig g slots xs kos es env ->
    LogicalSlotsOk sig g' slots (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (shiftArgs c env)
logicalSlotsOkWkEnv _ _ _ [] [] [] [] _ _ LSlotsNil = LSlotsNil
logicalSlotsOkWkEnv sig c g (SEx k : slots) (x : xs) kos es env ins (LSlotsExIdx kx rest) =
    case shiftParamsDK Zero c env k of
        Refl -> LSlotsExIdx (kindWk sig c g x ins kx) (logicalSlotsOkWkEnv sig c g slots xs kos es (ArgTy x : env) ins rest)
logicalSlotsOkWkEnv sig c g (SEq (MkEqn l rt) : slots) xs (RANom k : kos) es env ins (LSlotsEq dk rest) =
    case shiftParamsDTy Zero c env l of
        Refl -> case shiftParamsDTy Zero c env rt of
            Refl -> LSlotsEq (coWk sig c g k ins dk) (logicalSlotsOkWkEnv sig c g slots xs kos es (ArgCo k : env) ins rest)
logicalSlotsOkWkEnv sig c g (SEqR (MkEqn l rt) : slots) xs (RARep k : kos) es env ins (LSlotsEqR dk rest) =
    case shiftParamsDTy Zero c env l of
        Refl -> case shiftParamsDTy Zero c env rt of
            Refl -> LSlotsEqR (rcoWk sig c g k ins dk) (logicalSlotsOkWkEnv sig c g slots xs kos es env ins rest)
logicalSlotsOkWkEnv sig c g (SField _ f : slots) xs kos (e : es) env ins (LSlotsField de rest) =
    case shiftParamsDTy Zero c env f of
        Refl -> case shiftReflect c e of
            Refl -> LSlotsField (logicalHasTypeWk sig c g e ins de) (logicalSlotsOkWkEnv sig c g slots xs kos es (ArgTy (reflect e) : env) ins rest)
logicalSlotsOkWkEnv sig c g (SPrimField _ : slots) xs kos (e : es) env ins (LSlotsPrim de rest) =
    LSlotsPrim (logicalHasTypeWk sig c g e ins de) (logicalSlotsOkWkEnv sig c g slots xs kos es env ins rest)
logicalSlotsOkWkEnv _ _ _ [] (_ : _) _ _ _ _ ok = case ok of {}
logicalSlotsOkWkEnv _ _ _ [] [] (_ : _) _ _ _ ok = case ok of {}
logicalSlotsOkWkEnv _ _ _ [] [] [] (_ : _) _ _ ok = case ok of {}

-- | Weaken the kind of each field annotation in its own scope.
weakenStructuralFields ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (bs :: List LamB) ->
    Insert c en g g' ->
    FieldKinds sig g bs ->
    FieldKinds sig g' (shiftLamBs c bs)
weakenStructuralFields _ _ _ [] _ FieldKindsEnd = FieldKindsEnd
weakenStructuralFields sig c g (MkLamB _ _ a : bs) ins (FieldKindsCons k rest) =
    FieldKindsCons
        (logicalRuntimeWk sig c g a ins k)
        (weakenStructuralFields sig (Succ c) (ETerm a : g) bs (insTerm a ins) rest)

-- | Weaken each branch below the scrutinee, fields and hypotheses.
weakenStructuralPremises ::
    foreach (sig :: Sig) (c :: Nat) (base :: Nat) (g :: List Entry) (rec :: Ty) (result :: Ty) (alts :: List DataFixAlt) ->
    Insert (plus base c) en g g' ->
    DataPremises (FieldKinds sig) (LogicalBranch sig) base rec result g alts ->
    DataPremises (FieldKinds sig) (LogicalBranch sig) base (shiftTy c rec) (shiftTy c result) g' (actStructuralAlts (Succ Zero) (plus base c) SLNil alts)
weakenStructuralPremises _ _ _ _ _ _ [] _ PremisesEnd = PremisesEnd
weakenStructuralPremises sig c base g rec result (MkDataFixAlt bs ps e : as) ins (PremiseCons kinds (LogicalBranch de) rest) =
    let depth = lamsLen base bs
        ihs = positionCount ps
        total = plus ihs depth
     in case actWeakLamBs (plus base c) bs of
            Refl -> case lamsLenShift base (plus base c) bs of
                Refl -> case lamsLenPlus base c bs of
                    Refl -> case branchCutoffTransport base c bs ps of
                        Refl -> case shiftTyNComm total c result of
                            Refl -> case plusAssoc ihs depth c of
                                Refl ->
                                    PremiseCons
                                        (weakenStructuralFields sig (plus base c) g bs ins kinds)
                                        ( LogicalBranch
                                            ( logicalHasTypeWk
                                                sig
                                                (plus total c)
                                                (ihContext depth rec ihs (telCtx bs g))
                                                e
                                                (ihInsert c depth rec ihs (telIns bs ins))
                                                de
                                            )
                                        )
                                        (weakenStructuralPremises sig c base g rec result as ins rest)
