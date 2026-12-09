{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Machine-checked flat DAG Edinburgh LF reflection theorem into Dependent
Core ("DHCore.Dep.Typing").

The headline theorem 'reflectLFDag' proves in a single linear pass over a flat
DAG LF certificate (reflecting each shared node ONCE without unfolding the DAG
into an exponential proof tree):

@
reflectLFDag ::
    foreach (sig :: Sig) (dag :: LFDag) (j :: CoreJudgment) ->
    checkLFDag (coreSig sig) dag (encodeJudgment j) :~: True ->
    ValidCoreJudgment sig j
@

yielding genuine 'HasType', 'HasKind', 'CoHas', or 'RCoHas' derivations in
"DHCore.Dep.Typing". This shrinks the operational logical checking TCB for
Dependent Core certificates to the ~80-line logic-agnostic 'checkLFDag' checker
in "DHCore.Dep.Hilbert.LFDagSyntax" plus the first-order 'coreSig' encoding.

See Note [Flat DAG LF certificates and linear-time checking] and
Note [Flat DAG LF vs MM0] in "DHCore.Dep.Hilbert.LFDagSyntax".
-}
module DHCore.Dep.Hilbert.LFReflect (
    -- * Reflected Dependent Core judgment wrapper
    ValidCoreJudgment (..),
    CoreJudgment (..),
    coreSig,
    encodeJudgment,

    -- * Linear single-pass DAG reflection theorem and corollaries
    reflectJudgeRule,
    reflectEntry,
    reflectSteps,
    reflectLFDag,
    reflectLFDagHasType,
    reflectLFDagHasKind,
    reflectLFDagCoHas,
    reflectLFDagRCoHas,

    -- * Kernel-checked flat DAG example (id :: Bool -> Bool)
    coreDagIdSig,
    coreDagIdJudgment,
    coreDagIdExample,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Fresh (FreshTy (..), LetIndexOk (..))
import DHCore.Dep.Hilbert.LFDag (
    DRefsBelow (..),
    eqDagFamSound,
    liftFamZeroRefs,
    substDRefAboveFam,
    unfoldLiftFam,
    unfoldObjCon,
    weakenFRB,
 )
import DHCore.Dep.Hilbert.LFDagSyntax (
    DagFam,
    DagObj (..),
    DagSlot (..),
    LFDag,
    LFDagEntry (..),
    checkDagEntry (..),
    checkLFDag (..),
    checkLFDagHead (..),
    checkLFDagList (..),
    checkLFDagNext (..),
    checkLFDagPair (..),
    checkLFDagRes (..),
    checkLFDagSteps (..),
    checkLFDagTarget (..),
    dagAppSpineAcc (..),
    entryToDagObj (..),
    eqDagFam (..),
    eqDagFuel (..),
    liftFam (..),
    unfoldObj (..),
 )
import DHCore.Dep.Hilbert.LFReflectBase
import DHCore.Dep.Hilbert.LFReflectInj (
    encodeCoInj,
    encodeCtxInj,
    encodeExprInj,
    encodeKindInj,
    encodeRCoInj,
    encodeTyInj,
    famNatInj,
    supArgCo,
    supArgTy,
    supArgsCons,
    supArgsNil,
    supCoAll,
    supCoApp,
    supCoArr,
    supCoCon,
    supCoNth,
    supCoPro,
    supCoRefl,
    supCoSym,
    supCoTrans,
    supCoVar,
    supConsCons,
    supConsNil,
    supCosCons,
    supCosNil,
    supCtxCons,
    supCtxNil,
    supEAbsurd,
    supEApp,
    supECase,
    supECaseMatch,
    supECaseR,
    supECast,
    supECastR,
    supECoApp,
    supECoAppR,
    supECoLam,
    supECoLamR,
    supECoer,
    supECoerR,
    supECon,
    supEFix,
    supELam,
    supELamR,
    supELet,
    supEMatch,
    supERet,
    supETApp,
    supETLam,
    supETerm,
    supETy,
    supEType,
    supETypeR,
    supEVar,
    supExprsCons,
    supExprsNil,
    supKFun,
    supKTy,
    supKType,
    supKindsCons,
    supKindsNil,
    supLowerRepl,
    supMatchableTy,
    supMkCon,
    supMkDecl,
    supMkNewDecl,
    supRANom,
    supRAPhant,
    supRARep,
    supRArgsCons,
    supRArgsNil,
    supRCoAll,
    supRCoArr,
    supRCoNew,
    supRCoRefl,
    supRCoSub,
    supRCoSym,
    supRCoTrans,
    supRCoVar,
    supRepl,
    supSEq,
    supSEqR,
    supSEx,
    supSField,
    supSlotsCons,
    supSlotsNil,
    supTAll,
    supTApp,
    supTArr,
    supTCoArr,
    supTCoArrR,
    supTCon,
    supTMatchability,
    supTPi,
    supTPro,
    supTTm,
    supTVar,
    supTysCons,
    supTysNil,
    supUnitBody,
    supUnmatchableTy,
 )
import DHCore.Dep.Hilbert.LFReflectMeta (reflectMetaRule, reflectSynRule)
import DHCore.Dep.Hilbert.LFReflectSig (JudgeRule (..), judgeRuleFam (..))
import DHCore.Dep.Hilbert.LFReflectSyntax (CoreFam (..), CoreJudgment (..), encodeDecl (..), encodeJudgment (..), encodeNat (..), famSigLookup (..))
import DHCore.Dep.Hilbert.LFSyntax (lookupFam (..), sigObjDecls (..))
import DHCore.Dep.Sig (
    Con (..),
    Decl (..),
    Eqn (..),
    FieldsOf (..),
    Lookup (..),
    MultProd (..),
    Sig,
    Slot (..),
    TypeRetKind (..),
    lookupAlgInd,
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
    TermMode (..),
    Ty (..),
    shiftArgs (..),
 )
import DHCore.Dep.Typing (
    AltsOk (..),
    AltsROk (..),
    Apart (..),
    CoArgs (..),
    CoHas (..),
    Entry (..),
    FieldMultsOk (..),
    HasKind (..),
    HasType (..),
    KArgs (..),
    KFields (..),
    LookupEntry (..),
    RCoHas (..),
    RuntimeType (..),
    SlotMultsOk (..),
    SlotsOk (..),
    WfKind (..),
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Order.Dependent (Neq (..), leRefl, ltZeroSucc)
import Data.Type.Equality (sym, (:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)

reveal :: forall {a :: Type}. foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

slotMultsMany :: foreach (slots :: List Slot) (env :: List Arg) -> SlotMultsOk TMultMany slots env (slotManyMults slots)
slotMultsMany [] _ = SlotMultsNil
slotMultsMany (SEx _ : slots) env = SlotMultsEx (slotMultsMany slots (ArgTy (TVar Zero) : shiftArgs Zero env))
slotMultsMany (SEq (MkEqn _ _) : slots) env = SlotMultsEq (slotMultsMany slots (ArgCo (CoVar Zero) : shiftArgs Zero env))
slotMultsMany (SEqR (MkEqn _ _) : slots) env = SlotMultsEqR (slotMultsMany slots (shiftArgs Zero env))
slotMultsMany (SSizeOrd _ _ _ _ : slots) env = SlotMultsSizeOrd (slotMultsMany slots env)
slotMultsMany (SPrimField _ : slots) env = SlotMultsPrim (slotMultsMany slots env)
slotMultsMany (SField _ _ : slots) env = SlotMultsField MPManyL (slotMultsMany slots (ArgTy (TVar Zero) : shiftArgs Zero env))

fieldMultsManyOf ::
    forall slots mpis fs.
    FieldsOf slots mpis fs ->
    foreach (env :: List Arg) ->
    FieldMultsOk TMultMany mpis env (manyMults fs)
fieldMultsManyOf FieldsOfNil _ = FieldMultsNil
fieldMultsManyOf (FieldsOfCons fo) env = FieldMultsCons MPManyL (fieldMultsManyOf fo (ArgTy (TVar Zero) : shiftArgs Zero env))

-- | A machine-checked Dependent Core derivation recovered from a flat DAG LF certificate.
type ValidCoreJudgment :: Sig -> CoreJudgment -> Type
data ValidCoreJudgment sig j where
    VCHasType :: HasType sig g e a -> ValidCoreJudgment sig (CJHasType g e a)
    VCHasKind :: HasKind sig g t k -> ValidCoreJudgment sig (CJHasKind g t k)
    VCCoHas :: CoHas sig g co t1 t2 -> ValidCoreJudgment sig (CJCoHas g co t1 t2)
    VCRCoHas :: RCoHas sig g rco t1 t2 -> ValidCoreJudgment sig (CJRCoHas g rco t1 t2)

--------------------------------------------------------------------------------
-- Part 1: Reflection of all 90 Dependent Core judgment rules
--------------------------------------------------------------------------------

-- | Reflect any of the 90 Dependent Core judgment rules in 'coreSig' directly into "DHCore.Dep.Typing".
reflectJudgeRule ::
    foreach (sig :: Sig) (n :: Nat) (tape :: List DagSlot) (r :: JudgeRule) (spine :: DagObj) (finalSpine :: DagObj) (outFam :: DagFam) ->
    CheckCursor sig n tape (judgeRuleFam r) [] spine finalSpine outFam ->
    ReflectedEntryRes sig n tape finalSpine outFam
reflectJudgeRule _ _ _ JEHere _ _ _ cur0 =
    case popEntry cur0 of
        PopEntryPi res -> res
        PopEntryOk x0 _ s0 _ cur1 ->
            case popCtx cur1 of
                PopCtxPi res -> res
                PopCtxOk x1 _ s1 _ cur2 ->
                    case popEntry cur2 of
                        PopEntryPi res -> res
                        PopEntryOk x2 _ s2 _ cur3 ->
                            case popShiftEntry Zero x0 x2 s0 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ p0 cur4 ->
                                    case p0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FLookupEntry (RVLookupEntry (x0 : x1) Zero x2 (EHere)))
reflectJudgeRule _ _ _ JEThere _ _ _ cur0 =
    case popEntry cur0 of
        PopEntryPi res -> res
        PopEntryOk x0 _ s0 _ cur1 ->
            case popCtx cur1 of
                PopCtxPi res -> res
                PopCtxOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popEntry cur3 of
                                PopEntryPi res -> res
                                PopEntryOk x3 _ s3 _ cur4 ->
                                    case popEntry cur4 of
                                        PopEntryPi res -> res
                                        PopEntryOk x4 _ s4 _ cur5 ->
                                            case popLookupEntry x1 x2 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ p0 cur6 ->
                                                    case popShiftEntry Zero x3 x4 s3 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p1 cur7 ->
                                                            case p1 of
                                                                Refl ->
                                                                    finishCursor NPApp Refl cur7 (RV3 FLookupEntry (RVLookupEntry (x0 : x1) (Succ x2) x4 (EThere p0)))
reflectJudgeRule _ _ _ JLConHere _ _ _ cur0 =
    case popCon cur0 of
        PopConPi res -> res
        PopConOk x0 _ s0 _ cur1 ->
            case popCons cur1 of
                PopConsPi res -> res
                PopConsOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV3 FLookupCon (RVLookupCon (x0 : x1) Zero x0 (LHere)))
reflectJudgeRule _ _ _ JLConThere _ _ _ cur0 =
    case popCon cur0 of
        PopConPi res -> res
        PopConOk x0 _ s0 _ cur1 ->
            case popCons cur1 of
                PopConsPi res -> res
                PopConsOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popCon cur3 of
                                PopConPi res -> res
                                PopConOk x3 _ s3 _ cur4 ->
                                    case popLookupCon x1 x2 x3 s1 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur5 ->
                                            finishCursor NPApp Refl cur5 (RV3 FLookupCon (RVLookupCon (x0 : x1) (Succ x2) x3 (LThere p0)))
reflectJudgeRule _ _ _ JLTyHere _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTys cur1 of
                PopTysPi res -> res
                PopTysOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV3 FLookupTy (RVLookupTy (x0 : x1) Zero x0 (LHere)))
reflectJudgeRule _ _ _ JLTyThere _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTys cur1 of
                PopTysPi res -> res
                PopTysOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popLookupTy x1 x2 x3 s1 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur5 ->
                                            finishCursor NPApp Refl cur5 (RV3 FLookupTy (RVLookupTy (x0 : x1) (Succ x2) x3 (LThere p0)))
reflectJudgeRule _ _ _ JTRKType _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV1 FTypeRetKind (RVTypeRetKind KType (TRKType)))
reflectJudgeRule _ _ _ JTRKFun _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popKind cur1 of
                PopKindPi res -> res
                PopKindOk x1 _ s1 _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV1 FTypeRetKind (RVTypeRetKind (KFun x0 x1 x2) (TRKFun)))
reflectJudgeRule _ _ _ JFieldsOfNil _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV2 FFieldsOf (RVFieldsOf [] [] (FieldsOfNil)))
reflectJudgeRule _ _ _ JFieldsOfCons _ _ _ cur0 =
    case popBool cur0 of
        PopBoolPi res -> res
        PopBoolOk m _ _ cur0b ->
            case popTy cur0b of
                PopTyPi res -> res
                PopTyOk x0 _ s0 _ cur1 ->
                    case popSlots cur1 of
                        PopSlotsPi res -> res
                        PopSlotsOk x1 _ s1 _ cur2 ->
                            case popTys cur2 of
                                PopTysPi res -> res
                                PopTysOk x2 _ s2 _ cur3 ->
                                    case popFieldsOf x1 x2 s1 s2 Refl cur3 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur4 -> case reveal m of
                                            Reveal False Refl -> finishCursor NPApp Refl cur4 (RV2 FFieldsOf (RVFieldsOf ((SField TMultMany x0) : x1) (x0 : x2) (FieldsOfCons p0)))
                                            Reveal True Refl -> finishCursor NPApp Refl cur4 (RV2 FFieldsOf (RVFieldsOf ((SField TMultOne x0) : x1) (x0 : x2) (FieldsOfCons p0)))
reflectJudgeRule _ _ _ JNeqZeroSucc _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV2 FNeq (RVNeq Zero (Succ x0) (NeqLt ltZeroSucc)))
reflectJudgeRule _ _ _ JNeqSuccZero _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV2 FNeq (RVNeq (Succ x0) Zero (NeqGt ltZeroSucc)))
reflectJudgeRule _ _ _ JNeqSuccSucc _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popNeq x0 x1 Refl cur2 of
                        PopPremPi res -> res
                        PopPremOk _ _ p0 cur3 ->
                            finishCursor NPApp Refl cur3 (RV2 FNeq (RVNeq (Succ x0) (Succ x1) ((case p0 of NeqLt lt -> NeqLt (LESucc lt); NeqGt gt -> NeqGt (LESucc gt)))))
reflectJudgeRule _ _ _ JApartPro _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popTys cur2 of
                        PopTysPi res -> res
                        PopTysOk x2 _ s2 _ cur3 ->
                            case popTys cur3 of
                                PopTysPi res -> res
                                PopTysOk x3 _ s3 _ cur4 ->
                                    case popNat cur4 of
                                        PopNatPi res -> res
                                        PopNatOk x4 _ _ cur5 ->
                                            case popNat cur5 of
                                                PopNatPi res -> res
                                                PopNatOk x5 _ _ cur6 ->
                                                    case popTys cur6 of
                                                        PopTysPi res -> res
                                                        PopTysOk x6 _ s6 _ cur7 ->
                                                            case popTys cur7 of
                                                                PopTysPi res -> res
                                                                PopTysOk x7 _ s7 _ cur8 ->
                                                                    case popNeq x1 x5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p0 cur9 ->
                                                                            finishCursor NPApp Refl cur9 (RV2 FApart (RVApart (TPro x0 x1 x2 x3) (TPro x4 x5 x6 x7) (ApartPro p0)))
reflectJudgeRule _ _ _ JApartCon _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popNeq x0 x1 Refl cur2 of
                        PopPremPi res -> res
                        PopPremOk _ _ p0 cur3 ->
                            finishCursor NPApp Refl cur3 (RV2 FApart (RVApart (TCon x0) (TCon x1) (ApartCon p0)))
reflectJudgeRule _ _ _ JApartMatchMU _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV2 FApart (RVApart (TTm (EMatch Matchable)) (TTm (EMatch Unmatchable)) (ApartMatch (NeqLt ltZeroSucc))))
reflectJudgeRule _ _ _ JApartMatchUM _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV2 FApart (RVApart (TTm (EMatch Unmatchable)) (TTm (EMatch Matchable)) (ApartMatch (NeqGt ltZeroSucc))))
reflectJudgeRule _ _ _ JWfKType _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            finishCursor NPApp Refl cur1 (RV2 FWfKind (RVWfKind x0 KType (WfKType)))
reflectJudgeRule _ _ _ JWfKTy _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popHasKind x0 x1 KType Refl cur2 of
                        PopPremPi res -> res
                        PopPremOk _ _ p0 cur3 ->
                            finishCursor NPApp Refl cur3 (RV2 FWfKind (RVWfKind x0 (KTy x1) (WfKTy p0)))
reflectJudgeRule _ _ _ JWfKFun _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            case popKind cur3 of
                                PopKindPi res -> res
                                PopKindOk x3 _ s3 _ cur4 ->
                                    case popHasKind x0 x1 (KTy TMatchability) Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur5 ->
                                            case popWfKind x0 x2 s0 s2 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ p1 cur6 ->
                                                    case popWfKind ((EType x2) : x0) x3 (supCtxCons (supEType s2) s0) s3 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p2 cur7 ->
                                                            case popTypeRetKind x3 s3 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p3 cur8 ->
                                                                    finishCursor NPApp Refl cur8 (RV2 FWfKind (RVWfKind x0 (KFun x1 x2 x3) (WfKFun p0 p1 p2 p3)))
reflectJudgeRule _ _ _ JKVarT _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            case popLookupEntry x0 x1 (EType x2) s0 (supEType s2) Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ p0 cur4 ->
                                    finishCursor NPApp Refl cur4 (RV3 FHasKind (RVHasKind x0 (TVar x1) x2 s0 (supTVar x1) s2 (KVarT p0)))
reflectJudgeRule _ _ _ JKVarTR _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popLookupEntry x0 x1 (ETypeR x2) s0 (supETypeR s2) Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ p0 cur4 ->
                                    finishCursor NPApp Refl cur4 (RV3 FHasKind (RVHasKind x0 (TVar x1) (KTy x2) s0 (supTVar x1) (supKTy s2) (KVarTR p0)))
reflectJudgeRule _ _ _ JKVarR _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popLookupEntry x0 x1 (ERet x2) s0 (supERet s2) Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ p0 cur4 ->
                                    finishCursor NPApp Refl cur4 (RV3 FHasKind (RVHasKind x0 (TVar x1) (KTy x2) s0 (supTVar x1) (supKTy s2) (KVarR p0)))
reflectJudgeRule _ _ _ JKVarO _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popLookupEntry x0 x1 (ETerm x2) s0 (supETerm s2) Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ p0 cur4 ->
                                    finishCursor NPApp Refl cur4 (RV3 FHasKind (RVHasKind x0 (TVar x1) (KTy x2) s0 (supTVar x1) (supKTy s2) (KVarO p0)))
reflectJudgeRule _ _ _ JKMatchability _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FHasKind (RVHasKind x0 TMatchability KType s0 supTMatchability supKType (KMatchability)))
reflectJudgeRule _ _ _ JKArr _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popHasKind x0 x1 (KTy TMatchability) Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur5 ->
                                            case popHasKind x0 x2 KType Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ p1 cur6 ->
                                                    case popHasKind x0 x3 KType Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p2 cur7 ->
                                                            finishCursor NPApp Refl cur7 (RV3 FHasKind (RVHasKind x0 (TArr ModeP x1 TMultMany x2 x3) KType s0 (supTArr s1 s2 s3) supKType (KArr p0 KMultMany p1 p2)))
reflectJudgeRule _ _ _ JKAll _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popHasKind x0 x1 (KTy TMatchability) Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur5 ->
                                            case popWfKind x0 x2 s0 s2 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ p1 cur6 ->
                                                    case popHasKind ((EType x2) : x0) x3 KType Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p2 cur7 ->
                                                            finishCursor NPApp Refl cur7 (RV3 FHasKind (RVHasKind x0 (TAll ModeP x1 x2 x3) KType s0 (supTAll s1 s2 s3) supKType (KAll p0 p1 p2)))
reflectJudgeRule _ _ _ JKPi _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popRetVis cur1 of
                PopRetVisPi res -> res
                PopRetVisOk x1 _ _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popMkRetFun x1 x2 x3 (TPi ModeP x1 TMultMany x2 x3) s2 s3 (supTPi x1 s2 s3) Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur5 ->
                                            case popHasKind x0 x2 KType Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ p1 cur6 ->
                                                    case popHasKind ((ERet x2) : x0) x3 KType Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p2 cur7 ->
                                                            finishCursor NPApp Refl cur7 (RV3 FHasKind (RVHasKind x0 (TPi ModeP x1 TMultMany x2 x3) KType s0 (supTPi x1 s2 s3) supKType (KPi p0 KMultMany p1 p2)))
reflectJudgeRule _ _ _ JKCoArr _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popKind cur4 of
                                        PopKindPi res -> res
                                        PopKindOk x4 _ s4 _ cur5 ->
                                            case popKind cur5 of
                                                PopKindPi res -> res
                                                PopKindOk x5 _ s5 _ cur6 ->
                                                    case popHasKind x0 x1 x4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p0 cur7 ->
                                                            case popHasKind x0 x2 x5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p1 cur8 ->
                                                                    case popHasKind ((ECoer x1 x2) : x0) x3 KType Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p2 cur9 ->
                                                                            finishCursor NPApp Refl cur9 (RV3 FHasKind (RVHasKind x0 (TCoArr x1 x2 x3) KType s0 (supTCoArr s1 s2 s3) supKType (KCoArr p0 p1 p2)))
reflectJudgeRule _ _ _ JKCoArrR _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popHasKind x0 x1 KType Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur5 ->
                                            case popHasKind x0 x2 KType Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ p1 cur6 ->
                                                    case popHasKind ((ECoerR x1 x2) : x0) x3 KType Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p2 cur7 ->
                                                            finishCursor NPApp Refl cur7 (RV3 FHasKind (RVHasKind x0 (TCoArrR x1 x2 x3) KType s0 (supTCoArrR s1 s2 s3) supKType (KCoArrR p0 p1 p2)))
reflectJudgeRule _ _ _ JKConData _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popKinds cur2 of
                        PopKindsPi res -> res
                        PopKindsOk x2 _ s2 _ cur3 ->
                            case popCons cur3 of
                                PopConsPi res -> res
                                PopConsOk x3 _ s3 _ cur4 ->
                                    case popKind cur4 of
                                        PopKindPi res -> res
                                        PopKindOk x4 _ s4 _ cur5 ->
                                            case popKind cur5 of
                                                PopKindPi res -> res
                                                PopKindOk x5 _ s5 _ cur6 ->
                                                    case popSigLookup x1 (MkDecl x2 x3) (supMkDecl s2 s3) Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p0 cur7 ->
                                                            case popDeclKind x2 x4 s2 s4 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p1 cur8 ->
                                                                    case popSubstParamsKindD Zero [] x4 x5 supArgsNil s4 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p2 cur9 ->
                                                                            case p1 of
                                                                                Refl ->
                                                                                    case p2 of
                                                                                        Refl ->
                                                                                            finishCursor NPApp Refl cur9 (RV3 FHasKind (RVHasKind x0 (TCon x1) x5 s0 (supTCon x1) s5 (KCon p0)))
reflectJudgeRule _ _ _ JKConNew _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popKinds cur2 of
                        PopKindsPi res -> res
                        PopKindsOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popKind cur4 of
                                        PopKindPi res -> res
                                        PopKindOk x4 _ s4 _ cur5 ->
                                            case popKind cur5 of
                                                PopKindPi res -> res
                                                PopKindOk x5 _ s5 _ cur6 ->
                                                    case popSigLookup x1 (MkNewDecl x2 x3) (supMkNewDecl s2 s3) Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p0 cur7 ->
                                                            case popDeclKind x2 x4 s2 s4 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p1 cur8 ->
                                                                    case popSubstParamsKindD Zero [] x4 x5 supArgsNil s4 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p2 cur9 ->
                                                                            case p1 of
                                                                                Refl ->
                                                                                    case p2 of
                                                                                        Refl ->
                                                                                            finishCursor NPApp Refl cur9 (RV3 FHasKind (RVHasKind x0 (TCon x1) x5 s0 (supTCon x1) s5 (KCon p0)))
reflectJudgeRule _ _ _ JKApp _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popKind cur4 of
                                        PopKindPi res -> res
                                        PopKindOk x4 _ s4 _ cur5 ->
                                            case popKind cur5 of
                                                PopKindPi res -> res
                                                PopKindOk x5 _ s5 _ cur6 ->
                                                    case popExpr cur6 of
                                                        PopExprPi res -> res
                                                        PopExprOk x6 _ s6 _ cur7 ->
                                                            case popTy cur7 of
                                                                PopTyPi res -> res
                                                                PopTyOk x7 _ s7 _ cur8 ->
                                                                    case popKind cur8 of
                                                                        PopKindPi res -> res
                                                                        PopKindOk x8 _ s8 _ cur9 ->
                                                                            case popHasKind x0 x1 (KFun x3 x4 x5) Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p0 cur10 ->
                                                                                    case popHasKind x0 x2 x4 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ p1 cur11 ->
                                                                                            case popTypeRetKind x5 s5 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ p2 cur12 ->
                                                                                                    case popUnreflect x2 x6 s2 s6 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ p3 cur13 ->
                                                                                                            case popReflect x6 x7 s6 s7 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ p4 cur14 ->
                                                                                                                    case popSubstKind Zero (Repl x7 (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) x6) x5 x8 (supRepl s7 (supRANom (supCoRefl supUnitBody)) s6) s5 s8 Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ p5 cur15 ->
                                                                                                                            case p3 of
                                                                                                                                Refl ->
                                                                                                                                    case p4 of
                                                                                                                                        Refl ->
                                                                                                                                            case p5 of
                                                                                                                                                Refl ->
                                                                                                                                                    finishCursor NPApp Refl cur15 (RV3 FHasKind (RVHasKind x0 (TApp x1 x2) x8 s0 (supTApp s1 s2) s8 (KApp p0 p1 p2)))
reflectJudgeRule _ _ _ JKPro _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popTys cur3 of
                                PopTysPi res -> res
                                PopTysOk x3 _ s3 _ cur4 ->
                                    case popTys cur4 of
                                        PopTysPi res -> res
                                        PopTysOk x4 _ s4 _ cur5 ->
                                            case popKinds cur5 of
                                                PopKindsPi res -> res
                                                PopKindsOk x5 _ s5 _ cur6 ->
                                                    case popCons cur6 of
                                                        PopConsPi res -> res
                                                        PopConsOk x6 _ s6 _ cur7 ->
                                                            case popSlots cur7 of
                                                                PopSlotsPi res -> res
                                                                PopSlotsOk x7 _ s7 _ cur8 ->
                                                                    case popTys cur8 of
                                                                        PopTysPi res -> res
                                                                        PopTysOk x8 _ s8 _ cur9 ->
                                                                            case popTys cur9 of
                                                                                PopTysPi res -> res
                                                                                PopTysOk x9 _ s9 _ cur10 ->
                                                                                    case popArgs cur10 of
                                                                                        PopArgsPi res -> res
                                                                                        PopArgsOk x10 _ s10 _ cur11 ->
                                                                                            case popTy cur11 of
                                                                                                PopTyPi res -> res
                                                                                                PopTyOk x11 _ s11 _ cur12 ->
                                                                                                    case popSigLookup x1 (MkDecl x5 x6) (supMkDecl s5 s6) Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ p0 cur13 ->
                                                                                                            case popKArgs x0 x3 x5 [] s0 s3 s5 supTysNil Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ p1 cur14 ->
                                                                                                                    case popLookupCon x6 x2 (MkCon x7) s6 (supMkCon s7) Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ p2 cur15 ->
                                                                                                                            case popFieldsOf x7 x8 s7 s8 Refl cur15 of
                                                                                                                                PopPremPi res -> res
                                                                                                                                PopPremOk _ _ p3 cur16 ->
                                                                                                                                    case popRevAppendTys x3 [] x9 s3 supTysNil s9 Refl cur16 of
                                                                                                                                        PopPremPi res -> res
                                                                                                                                        PopPremOk _ _ p4 cur17 ->
                                                                                                                                            case popTyArgs x9 x10 s9 s10 Refl cur17 of
                                                                                                                                                PopPremPi res -> res
                                                                                                                                                PopPremOk _ _ p5 cur18 ->
                                                                                                                                                    case popKFields x0 x4 x8 x10 s0 s4 s8 s10 Refl cur18 of
                                                                                                                                                        PopPremPi res -> res
                                                                                                                                                        PopPremOk _ _ p6 cur19 ->
                                                                                                                                                            case popApplyTyArgs (TCon x1) x3 x11 (supTCon x1) s3 s11 Refl cur19 of
                                                                                                                                                                PopPremPi res -> res
                                                                                                                                                                PopPremOk _ _ p7 cur20 ->
                                                                                                                                                                    case p4 of
                                                                                                                                                                        Refl ->
                                                                                                                                                                            case p5 of
                                                                                                                                                                                Refl ->
                                                                                                                                                                                    case p7 of
                                                                                                                                                                                        Refl ->
                                                                                                                                                                                            finishCursor NPApp Refl cur20 (RV3 FHasKind (RVHasKind x0 (TPro x1 x2 x3 x4) (KTy x11) s0 (supTPro x1 x2 s3 s4) (supKTy s11) (KPro (lookupAlgInd p0) p1 p2 p3 p6)))
reflectJudgeRule _ _ _ JKTm _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popCtx cur1 of
                PopCtxPi res -> res
                PopCtxOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popRelCtx x0 x1 s0 s1 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur5 ->
                                            case popHasType x1 x2 x3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ p1 cur6 ->
                                                    case popReflect x2 (TTm x2) s2 (supTTm s2) Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p2 cur7 ->
                                                            case p0 of
                                                                Refl ->
                                                                    finishCursor NPApp Refl cur7 (RV3 FHasKind (RVHasKind x0 (TTm x2) (KTy x3) s0 (supTTm s2) (supKTy s3) (KTm p1 p2)))
reflectJudgeRule _ _ _ JKArgsNil _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTys cur1 of
                PopTysPi res -> res
                PopTysOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FKArgs (RVKArgs x0 [] [] x1 (KArgsNil)))
reflectJudgeRule _ _ _ JKArgsCons _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTys cur2 of
                        PopTysPi res -> res
                        PopTysOk x2 _ s2 _ cur3 ->
                            case popKind cur3 of
                                PopKindPi res -> res
                                PopKindOk x3 _ s3 _ cur4 ->
                                    case popKinds cur4 of
                                        PopKindsPi res -> res
                                        PopKindsOk x4 _ s4 _ cur5 ->
                                            case popTys cur5 of
                                                PopTysPi res -> res
                                                PopTysOk x5 _ s5 _ cur6 ->
                                                    case popArgs cur6 of
                                                        PopArgsPi res -> res
                                                        PopArgsOk x6 _ s6 _ cur7 ->
                                                            case popKind cur7 of
                                                                PopKindPi res -> res
                                                                PopKindOk x7 _ s7 _ cur8 ->
                                                                    case popTyArgs x5 x6 s5 s6 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p0 cur9 ->
                                                                            case popSubstParamsKindD Zero x6 x3 x7 s6 s3 s7 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p1 cur10 ->
                                                                                    case popHasKind x0 x1 x7 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ p2 cur11 ->
                                                                                            case popKArgs x0 x2 x4 (x1 : x5) s0 s2 s4 (supTysCons s1 s5) Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ p3 cur12 ->
                                                                                                    case p0 of
                                                                                                        Refl ->
                                                                                                            case p1 of
                                                                                                                Refl ->
                                                                                                                    finishCursor NPApp Refl cur12 (RV4 FKArgs (RVKArgs x0 (x1 : x2) (x3 : x4) x5 (KArgsCons p2 p3)))
reflectJudgeRule _ _ _ JKFieldsNil _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FKFields (RVKFields x0 [] [] x1 (KFieldsNil)))
reflectJudgeRule _ _ _ JKFieldsCons _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTys cur2 of
                        PopTysPi res -> res
                        PopTysOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTys cur4 of
                                        PopTysPi res -> res
                                        PopTysOk x4 _ s4 _ cur5 ->
                                            case popArgs cur5 of
                                                PopArgsPi res -> res
                                                PopArgsOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popSubstParamsD Zero x5 x3 x6 s5 s3 s6 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p0 cur8 ->
                                                                    case popHasKind x0 x1 (KTy x6) Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p1 cur9 ->
                                                                            case popKFields x0 x2 x4 ((ArgTy x1) : x5) s0 s2 s4 (supArgsCons (supArgTy s1) s5) Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p2 cur10 ->
                                                                                    case p0 of
                                                                                        Refl ->
                                                                                            finishCursor NPApp Refl cur10 (RV4 FKFields (RVKFields x0 (x1 : x2) (x3 : x4) x5 (KFieldsCons p1 p2)))
reflectJudgeRule _ _ _ JCoArgsNil _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            finishCursor NPApp Refl cur1 (RV4 FCoArgs (RVCoArgs x0 [] [] [] (CoArgsNil)))
reflectJudgeRule _ _ _ JCoArgsCons _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    case popCos cur2 of
                        PopCosPi res -> res
                        PopCosOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTys cur4 of
                                        PopTysPi res -> res
                                        PopTysOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popTys cur6 of
                                                        PopTysPi res -> res
                                                        PopTysOk x6 _ s6 _ cur7 ->
                                                            case popCoHas x0 x1 x3 x5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p0 cur8 ->
                                                                    case popCoArgs x0 x2 x4 x6 s0 s2 s4 s6 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p1 cur9 ->
                                                                            finishCursor NPApp Refl cur9 (RV4 FCoArgs (RVCoArgs x0 (x1 : x2) (x3 : x4) (x5 : x6) (CoArgsCons p0 p1)))
reflectJudgeRule _ _ _ JCRefl _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            case popHasKind x0 x1 x2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ p0 cur4 ->
                                    finishCursor NPApp Refl cur4 (RV4 FCoHas (RVCoHas x0 (CoRefl x1) x1 x1 s0 (supCoRefl s1) s1 s1 (CRefl p0)))
reflectJudgeRule _ _ _ JCSym _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popCoHas x0 x1 x2 x3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur5 ->
                                            finishCursor NPApp Refl cur5 (RV4 FCoHas (RVCoHas x0 (CoSym x1) x3 x2 s0 (supCoSym s1) s3 s2 (CSym p0)))
reflectJudgeRule _ _ _ JCTrans _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popCoHas x0 x1 x3 x4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p0 cur7 ->
                                                            case popCoHas x0 x2 x4 x5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p1 cur8 ->
                                                                    finishCursor NPApp Refl cur8 (RV4 FCoHas (RVCoHas x0 (CoTrans x1 x2) x3 x5 s0 (supCoTrans s1 s2) s3 s5 (CTrans p0 p1)))
reflectJudgeRule _ _ _ JCVar _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popLookupEntry x0 x1 (ECoer x2 x3) s0 (supECoer s2 s3) Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur5 ->
                                            finishCursor NPApp Refl cur5 (RV4 FCoHas (RVCoHas x0 (CoVar x1) x2 x3 s0 (supCoVar x1) s2 s3 (CVar p0)))
reflectJudgeRule _ _ _ JCCon _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popCos cur2 of
                        PopCosPi res -> res
                        PopCosOk x2 _ s2 _ cur3 ->
                            case popTys cur3 of
                                PopTysPi res -> res
                                PopTysOk x3 _ s3 _ cur4 ->
                                    case popTys cur4 of
                                        PopTysPi res -> res
                                        PopTysOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popKind cur7 of
                                                                PopKindPi res -> res
                                                                PopKindOk x7 _ s7 _ cur7a ->
                                                                    case popKind cur7a of
                                                                        PopKindPi res -> res
                                                                        PopKindOk x8 _ s8 _ cur7b ->
                                                                            case popCoArgs x0 x2 x3 x4 s0 s2 s3 s4 Refl cur7b of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p0 cur8 ->
                                                                                    case popApplyTyArgs (TCon x1) x3 x5 (supTCon x1) s3 s5 Refl cur8 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ p1 cur9 ->
                                                                                            case popApplyTyArgs (TCon x1) x4 x6 (supTCon x1) s4 s6 Refl cur9 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ p2 cur10 ->
                                                                                                    case p1 of
                                                                                                        Refl ->
                                                                                                            case p2 of
                                                                                                                Refl ->
                                                                                                                    case popHasKind x0 x5 x7 Refl cur10 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ p3 cur11 ->
                                                                                                                            case popHasKind x0 x6 x8 Refl cur11 of
                                                                                                                                PopPremPi res -> res
                                                                                                                                PopPremOk _ _ p4 cur12 ->
                                                                                                                                    finishCursor NPApp Refl cur12 (RV4 FCoHas (RVCoHas x0 (CoCon x1 x2) x5 x6 s0 (supCoCon x1 s2) s5 s6 (CCon p0 p3 p4)))
reflectJudgeRule _ _ _ JCApp _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popKind cur7 of
                                                                PopKindPi res -> res
                                                                PopKindOk x7 _ s7 _ cur8 ->
                                                                    case popKind cur8 of
                                                                        PopKindPi res -> res
                                                                        PopKindOk x8 _ s8 _ cur9 ->
                                                                            case popCoHas x0 x1 x3 x5 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p0 cur10 ->
                                                                                    case popCoHas x0 x2 x4 x6 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ p1 cur11 ->
                                                                                            case popHasKind x0 (TApp x3 x4) x7 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ p2 cur12 ->
                                                                                                    case popHasKind x0 (TApp x5 x6) x8 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ p3 cur13 ->
                                                                                                            finishCursor NPApp Refl cur13 (RV4 FCoHas (RVCoHas x0 (CoApp x1 x2) (TApp x3 x4) (TApp x5 x6) s0 (supCoApp s1 s2) (supTApp s3 s4) (supTApp s5 s6) (CApp p0 p1 p2 p3)))
reflectJudgeRule _ _ _ JCPro _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popTys cur3 of
                                PopTysPi res -> res
                                PopTysOk x3 _ s3 _ cur4 ->
                                    case popCos cur4 of
                                        PopCosPi res -> res
                                        PopCosOk x4 _ s4 _ cur5 ->
                                            case popTys cur5 of
                                                PopTysPi res -> res
                                                PopTysOk x5 _ s5 _ cur6 ->
                                                    case popTys cur6 of
                                                        PopTysPi res -> res
                                                        PopTysOk x6 _ s6 _ cur7 ->
                                                            case popKind cur7 of
                                                                PopKindPi res -> res
                                                                PopKindOk x7 _ s7 _ cur7a ->
                                                                    case popKind cur7a of
                                                                        PopKindPi res -> res
                                                                        PopKindOk x8 _ s8 _ cur7b ->
                                                                            case popCoArgs x0 x4 x5 x6 s0 s4 s5 s6 Refl cur7b of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p0 cur8 ->
                                                                                    case popHasKind x0 (TPro x1 x2 x3 x5) x7 Refl cur8 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ p1 cur9 ->
                                                                                            case popHasKind x0 (TPro x1 x2 x3 x6) x8 Refl cur9 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ p2 cur10 ->
                                                                                                    finishCursor NPApp Refl cur10 (RV4 FCoHas (RVCoHas x0 (CoPro x1 x2 x3 x4) (TPro x1 x2 x3 x5) (TPro x1 x2 x3 x6) s0 (supCoPro x1 x2 s3 s4) (supTPro x1 x2 s3 s5) (supTPro x1 x2 s3 s6) (CPro p0 p1 p2)))
reflectJudgeRule _ _ _ JCNthPro _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popNat cur3 of
                                PopNatPi res -> res
                                PopNatOk x3 _ _ cur4 ->
                                    case popTys cur4 of
                                        PopTysPi res -> res
                                        PopTysOk x4 _ s4 _ cur5 ->
                                            case popTys cur5 of
                                                PopTysPi res -> res
                                                PopTysOk x5 _ s5 _ cur6 ->
                                                    case popNat cur6 of
                                                        PopNatPi res -> res
                                                        PopNatOk x6 _ _ cur7 ->
                                                            case popNat cur7 of
                                                                PopNatPi res -> res
                                                                PopNatOk x7 _ _ cur8 ->
                                                                    case popTys cur8 of
                                                                        PopTysPi res -> res
                                                                        PopTysOk x8 _ s8 _ cur9 ->
                                                                            case popTys cur9 of
                                                                                PopTysPi res -> res
                                                                                PopTysOk x9 _ s9 _ cur10 ->
                                                                                    case popNat cur10 of
                                                                                        PopNatPi res -> res
                                                                                        PopNatOk x10 _ _ cur11 ->
                                                                                            case popTy cur11 of
                                                                                                PopTyPi res -> res
                                                                                                PopTyOk x11 _ s11 _ cur12 ->
                                                                                                    case popTy cur12 of
                                                                                                        PopTyPi res -> res
                                                                                                        PopTyOk x12 _ s12 _ cur13 ->
                                                                                                            case popCoHas x0 x1 (TPro x2 x3 x4 x5) (TPro x6 x7 x8 x9) Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ p0 cur14 ->
                                                                                                                    case popLookupTy x5 x10 x11 s5 s11 Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ p1 cur15 ->
                                                                                                                            case popLookupTy x9 x10 x12 s9 s12 Refl cur15 of
                                                                                                                                PopPremPi res -> res
                                                                                                                                PopPremOk _ _ p2 cur16 ->
                                                                                                                                    finishCursor NPApp Refl cur16 (RV4 FCoHas (RVCoHas x0 (CoNth x10 x1) x11 x12 s0 (supCoNth x10 s1) s11 s12 (CNthPro p0 p1 p2)))
reflectJudgeRule _ _ _ JCArr _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popCo cur3 of
                                PopCoPi res -> res
                                PopCoOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popTy cur7 of
                                                                PopTyPi res -> res
                                                                PopTyOk x7 _ s7 _ cur8 ->
                                                                    case popHasKind x0 x1 (KTy TMatchability) Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p0 cur9 ->
                                                                            case popCoHas x0 x2 x4 x5 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p1 cur10 ->
                                                                                    case popCoHas x0 x3 x6 x7 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ p2 cur11 ->
                                                                                            finishCursor NPApp Refl cur11 (RV4 FCoHas (RVCoHas x0 (CoArr ModeP x1 (CoRefl TMultMany) x2 x3) (TArr ModeP x1 TMultMany x4 x6) (TArr ModeP x1 TMultMany x5 x7) s0 (supCoArr s1 s2 s3) (supTArr s1 s4 s6) (supTArr s1 s5 s7) (CArr p0 (CRefl KMultMany) p1 p2)))
reflectJudgeRule _ _ _ JCAll _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            case popCo cur3 of
                                PopCoPi res -> res
                                PopCoOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popHasKind x0 x1 (KTy TMatchability) Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p0 cur7 ->
                                                            case popWfKind x0 x2 s0 s2 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p1 cur8 ->
                                                                    case popCoHas ((EType x2) : x0) x3 x4 x5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p2 cur9 ->
                                                                            finishCursor NPApp Refl cur9 (RV4 FCoHas (RVCoHas x0 (CoAll ModeP x1 x2 x3) (TAll ModeP x1 x2 x4) (TAll ModeP x1 x2 x5) s0 (supCoAll s1 s2 s3) (supTAll s1 s2 s4) (supTAll s1 s2 s5) (CAll p0 p1 p2)))
reflectJudgeRule _ _ _ JRCRefl _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            case popHasKind x0 x1 x2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ p0 cur4 ->
                                    finishCursor NPApp Refl cur4 (RV4 FRCoHas (RVRCoHas x0 (RCoRefl x1) x1 x1 s0 (supRCoRefl s1) s1 s1 (RCRefl p0)))
reflectJudgeRule _ _ _ JRCVar _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popLookupEntry x0 x1 (ECoerR x2 x3) s0 (supECoerR s2 s3) Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur5 ->
                                            finishCursor NPApp Refl cur5 (RV4 FRCoHas (RVRCoHas x0 (RCoVar x1) x2 x3 s0 (supRCoVar x1) s2 s3 (RCVar p0)))
reflectJudgeRule _ _ _ JRCSym _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popRCo cur1 of
                PopRCoPi res -> res
                PopRCoOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popRCoHas x0 x1 x2 x3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur5 ->
                                            finishCursor NPApp Refl cur5 (RV4 FRCoHas (RVRCoHas x0 (RCoSym x1) x3 x2 s0 (supRCoSym s1) s3 s2 (RCSym p0)))
reflectJudgeRule _ _ _ JRCTrans _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popRCo cur1 of
                PopRCoPi res -> res
                PopRCoOk x1 _ s1 _ cur2 ->
                    case popRCo cur2 of
                        PopRCoPi res -> res
                        PopRCoOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popRCoHas x0 x1 x3 x4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p0 cur7 ->
                                                            case popRCoHas x0 x2 x4 x5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p1 cur8 ->
                                                                    finishCursor NPApp Refl cur8 (RV4 FRCoHas (RVRCoHas x0 (RCoTrans x1 x2) x3 x5 s0 (supRCoTrans s1 s2) s3 s5 (RCTrans p0 p1)))
reflectJudgeRule _ _ _ JRCSub _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popCoHas x0 x1 x2 x3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur5 ->
                                            finishCursor NPApp Refl cur5 (RV4 FRCoHas (RVRCoHas x0 (RCoSub x1) x2 x3 s0 (supRCoSub s1) s2 s3 (RCSub p0)))
reflectJudgeRule _ _ _ JRCNew _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popTys cur2 of
                        PopTysPi res -> res
                        PopTysOk x2 _ s2 _ cur3 ->
                            case popKinds cur3 of
                                PopKindsPi res -> res
                                PopKindsOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popTys cur6 of
                                                        PopTysPi res -> res
                                                        PopTysOk x6 _ s6 _ cur7 ->
                                                            case popArgs cur7 of
                                                                PopArgsPi res -> res
                                                                PopArgsOk x7 _ s7 _ cur8 ->
                                                                    case popTy cur8 of
                                                                        PopTyPi res -> res
                                                                        PopTyOk x8 _ s8 _ cur9 ->
                                                                            case popSigLookup x1 (MkNewDecl x3 x4) (supMkNewDecl s3 s4) Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p0 cur10 ->
                                                                                    case popKArgs x0 x2 x3 [] s0 s2 s3 supTysNil Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ p1 cur11 ->
                                                                                            case popApplyTyArgs (TCon x1) x2 x5 (supTCon x1) s2 s5 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ p2 cur12 ->
                                                                                                    case popRevAppendTys x2 [] x6 s2 supTysNil s6 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ p3 cur13 ->
                                                                                                            case popTyArgs x6 x7 s6 s7 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ p4 cur14 ->
                                                                                                                    case popSubstParamsD Zero x7 x4 x8 s7 s4 s8 Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ p5 cur15 ->
                                                                                                                            case p2 of
                                                                                                                                Refl ->
                                                                                                                                    case p3 of
                                                                                                                                        Refl ->
                                                                                                                                            case p4 of
                                                                                                                                                Refl ->
                                                                                                                                                    case p5 of
                                                                                                                                                        Refl ->
                                                                                                                                                            finishCursor NPApp Refl cur15 (RV4 FRCoHas (RVRCoHas x0 (RCoNew x1 x2) x5 x8 s0 (supRCoNew x1 s2) s5 s8 (RCNew p0 p1)))
reflectJudgeRule _ _ _ JRCArr _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popRCo cur2 of
                        PopRCoPi res -> res
                        PopRCoOk x2 _ s2 _ cur3 ->
                            case popRCo cur3 of
                                PopRCoPi res -> res
                                PopRCoOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popTy cur7 of
                                                                PopTyPi res -> res
                                                                PopTyOk x7 _ s7 _ cur8 ->
                                                                    case popHasKind x0 x1 (KTy TMatchability) Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p0 cur9 ->
                                                                            case popRCoHas x0 x2 x4 x5 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p1 cur10 ->
                                                                                    case popRCoHas x0 x3 x6 x7 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ p2 cur11 ->
                                                                                            finishCursor NPApp Refl cur11 (RV4 FRCoHas (RVRCoHas x0 (RCoArr ModeP x1 (CoRefl TMultMany) x2 x3) (TArr ModeP x1 TMultMany x4 x6) (TArr ModeP x1 TMultMany x5 x7) s0 (supRCoArr s1 s2 s3) (supTArr s1 s4 s6) (supTArr s1 s5 s7) (RCArr p0 (CRefl KMultMany) p1 p2)))
reflectJudgeRule _ _ _ JRCAll _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            case popRCo cur3 of
                                PopRCoPi res -> res
                                PopRCoOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popHasKind x0 x1 (KTy TMatchability) Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p0 cur7 ->
                                                            case popWfKind x0 x2 s0 s2 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p1 cur8 ->
                                                                    case popRCoHas ((EType x2) : x0) x3 x4 x5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p2 cur9 ->
                                                                            finishCursor NPApp Refl cur9 (RV4 FRCoHas (RVRCoHas x0 (RCoAll ModeP x1 x2 x3) (TAll ModeP x1 x2 x4) (TAll ModeP x1 x2 x5) s0 (supRCoAll s1 s2 s3) (supTAll s1 s2 s4) (supTAll s1 s2 s5) (RCAll p0 p1 p2)))
reflectJudgeRule _ _ _ JSlotsNil _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV6 FSlotsOk (RVSlotsOk x0 [] [] [] [] x1 (SlotsNil)))
reflectJudgeRule _ _ _ JSlotsEx _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popKind cur1 of
                PopKindPi res -> res
                PopKindOk x1 _ s1 _ cur2 ->
                    case popSlots cur2 of
                        PopSlotsPi res -> res
                        PopSlotsOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTys cur4 of
                                        PopTysPi res -> res
                                        PopTysOk x4 _ s4 _ cur5 ->
                                            case popRArgs cur5 of
                                                PopRArgsPi res -> res
                                                PopRArgsOk x5 _ s5 _ cur6 ->
                                                    case popExprs cur6 of
                                                        PopExprsPi res -> res
                                                        PopExprsOk x6 _ s6 _ cur7 ->
                                                            case popArgs cur7 of
                                                                PopArgsPi res -> res
                                                                PopArgsOk x7 _ s7 _ cur8 ->
                                                                    case popKind cur8 of
                                                                        PopKindPi res -> res
                                                                        PopKindOk x8 _ s8 _ cur9 ->
                                                                            case popSubstParamsKindD Zero x7 x1 x8 s7 s1 s8 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p0 cur10 ->
                                                                                    case popHasKind x0 x3 x8 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ p1 cur11 ->
                                                                                            case popSlotsOk x0 x2 x4 x5 x6 ((ArgTy x3) : x7) s0 s2 s4 s5 s6 (supArgsCons (supArgTy s3) s7) Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ p2 cur12 ->
                                                                                                    case p0 of
                                                                                                        Refl ->
                                                                                                            finishCursor NPApp Refl cur12 (RV6 FSlotsOk (RVSlotsOk x0 ((SEx x1) : x2) (x3 : x4) x5 x6 x7 (SlotsEx p1 p2)))
reflectJudgeRule _ _ _ JSlotsEq _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popSlots cur3 of
                                PopSlotsPi res -> res
                                PopSlotsOk x3 _ s3 _ cur4 ->
                                    case popTys cur4 of
                                        PopTysPi res -> res
                                        PopTysOk x4 _ s4 _ cur5 ->
                                            case popCo cur5 of
                                                PopCoPi res -> res
                                                PopCoOk x5 _ s5 _ cur6 ->
                                                    case popRArgs cur6 of
                                                        PopRArgsPi res -> res
                                                        PopRArgsOk x6 _ s6 _ cur7 ->
                                                            case popExprs cur7 of
                                                                PopExprsPi res -> res
                                                                PopExprsOk x7 _ s7 _ cur8 ->
                                                                    case popArgs cur8 of
                                                                        PopArgsPi res -> res
                                                                        PopArgsOk x8 _ s8 _ cur9 ->
                                                                            case popTy cur9 of
                                                                                PopTyPi res -> res
                                                                                PopTyOk x9 _ s9 _ cur10 ->
                                                                                    case popTy cur10 of
                                                                                        PopTyPi res -> res
                                                                                        PopTyOk x10 _ s10 _ cur11 ->
                                                                                            case popSubstParamsD Zero x8 x1 x9 s8 s1 s9 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ p0 cur12 ->
                                                                                                    case popSubstParamsD Zero x8 x2 x10 s8 s2 s10 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ p1 cur13 ->
                                                                                                            case popCoHas x0 x5 x9 x10 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ p2 cur14 ->
                                                                                                                    case popSlotsOk x0 x3 x4 x6 x7 ((ArgCo x5) : x8) s0 s3 s4 s6 s7 (supArgsCons (supArgCo s5) s8) Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ p3 cur15 ->
                                                                                                                            case p0 of
                                                                                                                                Refl ->
                                                                                                                                    case p1 of
                                                                                                                                        Refl ->
                                                                                                                                            finishCursor NPApp Refl cur15 (RV6 FSlotsOk (RVSlotsOk x0 ((SEq (MkEqn x1 x2)) : x3) x4 ((RANom x5) : x6) x7 x8 (SlotsEq p2 p3)))
reflectJudgeRule _ _ _ JSlotsEqR _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popSlots cur3 of
                                PopSlotsPi res -> res
                                PopSlotsOk x3 _ s3 _ cur4 ->
                                    case popTys cur4 of
                                        PopTysPi res -> res
                                        PopTysOk x4 _ s4 _ cur5 ->
                                            case popRCo cur5 of
                                                PopRCoPi res -> res
                                                PopRCoOk x5 _ s5 _ cur6 ->
                                                    case popRArgs cur6 of
                                                        PopRArgsPi res -> res
                                                        PopRArgsOk x6 _ s6 _ cur7 ->
                                                            case popExprs cur7 of
                                                                PopExprsPi res -> res
                                                                PopExprsOk x7 _ s7 _ cur8 ->
                                                                    case popArgs cur8 of
                                                                        PopArgsPi res -> res
                                                                        PopArgsOk x8 _ s8 _ cur9 ->
                                                                            case popTy cur9 of
                                                                                PopTyPi res -> res
                                                                                PopTyOk x9 _ s9 _ cur10 ->
                                                                                    case popTy cur10 of
                                                                                        PopTyPi res -> res
                                                                                        PopTyOk x10 _ s10 _ cur11 ->
                                                                                            case popSubstParamsD Zero x8 x1 x9 s8 s1 s9 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ p0 cur12 ->
                                                                                                    case popSubstParamsD Zero x8 x2 x10 s8 s2 s10 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ p1 cur13 ->
                                                                                                            case popRCoHas x0 x5 x9 x10 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ p2 cur14 ->
                                                                                                                    case popSlotsOk x0 x3 x4 x6 x7 x8 s0 s3 s4 s6 s7 s8 Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ p3 cur15 ->
                                                                                                                            case p0 of
                                                                                                                                Refl ->
                                                                                                                                    case p1 of
                                                                                                                                        Refl ->
                                                                                                                                            finishCursor NPApp Refl cur15 (RV6 FSlotsOk (RVSlotsOk x0 ((SEqR (MkEqn x1 x2)) : x3) x4 ((RARep x5) : x6) x7 x8 (SlotsEqR p2 p3)))
reflectJudgeRule _ _ _ JSlotsField _ _ _ cur0 =
    case popBool cur0 of
        PopBoolPi res -> res
        PopBoolOk m _ _ cur0b ->
            case popCtx cur0b of
                PopCtxPi res -> res
                PopCtxOk x0 _ s0 _ cur1 ->
                    case popTy cur1 of
                        PopTyPi res -> res
                        PopTyOk x1 _ s1 _ cur2 ->
                            case popSlots cur2 of
                                PopSlotsPi res -> res
                                PopSlotsOk x2 _ s2 _ cur3 ->
                                    case popTys cur3 of
                                        PopTysPi res -> res
                                        PopTysOk x3 _ s3 _ cur4 ->
                                            case popRArgs cur4 of
                                                PopRArgsPi res -> res
                                                PopRArgsOk x4 _ s4 _ cur5 ->
                                                    case popExpr cur5 of
                                                        PopExprPi res -> res
                                                        PopExprOk x5 _ s5 _ cur6 ->
                                                            case popExprs cur6 of
                                                                PopExprsPi res -> res
                                                                PopExprsOk x6 _ s6 _ cur7 ->
                                                                    case popArgs cur7 of
                                                                        PopArgsPi res -> res
                                                                        PopArgsOk x7 _ s7 _ cur8 ->
                                                                            case popTy cur8 of
                                                                                PopTyPi res -> res
                                                                                PopTyOk x8 _ s8 _ cur9 ->
                                                                                    case popTy cur9 of
                                                                                        PopTyPi res -> res
                                                                                        PopTyOk x9 _ s9 _ cur10 ->
                                                                                            case popSubstParamsD Zero x7 x1 x8 s7 s1 s8 Refl cur10 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ p0 cur11 ->
                                                                                                    case popHasType x0 x5 x8 Refl cur11 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ p1 cur12 ->
                                                                                                            case popReflect x5 x9 s5 s9 Refl cur12 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ p2 cur13 ->
                                                                                                                    case popSlotsOk x0 x2 x3 x4 x6 ((ArgTy x9) : x7) s0 s2 s3 s4 s6 (supArgsCons (supArgTy s9) s7) Refl cur13 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ p3 cur14 ->
                                                                                                                            case p0 of
                                                                                                                                Refl ->
                                                                                                                                    case p2 of
                                                                                                                                        Refl -> case reveal m of
                                                                                                                                            Reveal False Refl -> finishCursor NPApp Refl cur14 (RV6 FSlotsOk (RVSlotsOk x0 ((SField TMultMany x1) : x2) x3 x4 (x5 : x6) x7 (SlotsField p1 p3)))
                                                                                                                                            Reveal True Refl -> finishCursor NPApp Refl cur14 (RV6 FSlotsOk (RVSlotsOk x0 ((SField TMultOne x1) : x2) x3 x4 (x5 : x6) x7 (SlotsField p1 p3)))
reflectJudgeRule _ _ _ JAltsNil _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTys cur1 of
                PopTysPi res -> res
                PopTysOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV5 FAltsOk (RVAltsOk x0 [] [] x1 x2 (AltsNil)))
reflectJudgeRule _ _ _ JAltsCons _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popExprs cur2 of
                        PopExprsPi res -> res
                        PopExprsOk x2 _ s2 _ cur3 ->
                            case popSlots cur3 of
                                PopSlotsPi res -> res
                                PopSlotsOk x3 _ s3 _ cur4 ->
                                    case popCons cur4 of
                                        PopConsPi res -> res
                                        PopConsOk x4 _ s4 _ cur5 ->
                                            case popTys cur5 of
                                                PopTysPi res -> res
                                                PopTysOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popTys cur7 of
                                                                PopTysPi res -> res
                                                                PopTysOk x7 _ s7 _ cur8 ->
                                                                    case popArgs cur8 of
                                                                        PopArgsPi res -> res
                                                                        PopArgsOk x8 _ s8 _ cur9 ->
                                                                            case popTy cur9 of
                                                                                PopTyPi res -> res
                                                                                PopTyOk x9 _ s9 _ cur10 ->
                                                                                    case popRevAppendTys x5 [] x7 s5 supTysNil s7 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ p0 cur11 ->
                                                                                            case popTyArgs x7 x8 s7 s8 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ p1 cur12 ->
                                                                                                    case popGaltTy x3 x8 x6 x9 s3 s8 s6 s9 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ p2 cur13 ->
                                                                                                            case popHasType x0 x1 x9 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ p3 cur14 ->
                                                                                                                    case popAltsOk x0 x2 x4 x5 x6 s0 s2 s4 s5 s6 Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ p4 cur15 ->
                                                                                                                            case p0 of
                                                                                                                                Refl ->
                                                                                                                                    case p1 of
                                                                                                                                        Refl ->
                                                                                                                                            case p2 of
                                                                                                                                                Refl ->
                                                                                                                                                    finishCursor NPApp Refl cur15 (RV5 FAltsOk (RVAltsOk x0 (x1 : x2) ((MkCon x3) : x4) x5 x6 (AltsCons (slotMultsMany x3 x8) p3 p4)))
reflectJudgeRule _ _ _ JAltsRNil _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTys cur1 of
                PopTysPi res -> res
                PopTysOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popNat cur3 of
                                PopNatPi res -> res
                                PopNatOk x3 _ _ cur4 ->
                                    case popNat cur4 of
                                        PopNatPi res -> res
                                        PopNatOk x4 _ _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    finishCursor NPApp Refl cur6 (RV8 FAltsROk (RVAltsROk x0 [] [] x1 x2 x3 x4 x5 (AltsRNil)))
reflectJudgeRule _ _ _ JAltsRCons _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popExprs cur2 of
                        PopExprsPi res -> res
                        PopExprsOk x2 _ s2 _ cur3 ->
                            case popSlots cur3 of
                                PopSlotsPi res -> res
                                PopSlotsOk x3 _ s3 _ cur4 ->
                                    case popCons cur4 of
                                        PopConsPi res -> res
                                        PopConsOk x4 _ s4 _ cur5 ->
                                            case popTys cur5 of
                                                PopTysPi res -> res
                                                PopTysOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popNat cur7 of
                                                                PopNatPi res -> res
                                                                PopNatOk x7 _ _ cur8 ->
                                                                    case popNat cur8 of
                                                                        PopNatPi res -> res
                                                                        PopNatOk x8 _ _ cur9 ->
                                                                            case popTy cur9 of
                                                                                PopTyPi res -> res
                                                                                PopTyOk x9 _ s9 _ cur10 ->
                                                                                    case popTys cur10 of
                                                                                        PopTysPi res -> res
                                                                                        PopTysOk x10 _ s10 _ cur11 ->
                                                                                            case popTys cur11 of
                                                                                                PopTysPi res -> res
                                                                                                PopTysOk x11 _ s11 _ cur12 ->
                                                                                                    case popArgs cur12 of
                                                                                                        PopArgsPi res -> res
                                                                                                        PopArgsOk x12 _ s12 _ cur13 ->
                                                                                                            case popTy cur13 of
                                                                                                                PopTyPi res -> res
                                                                                                                PopTyOk x13 _ s13 _ cur14 ->
                                                                                                                    case popFieldsOf x3 x10 s3 s10 Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ p0 cur15 ->
                                                                                                                            case popRevAppendTys x5 [] x11 s5 supTysNil s11 Refl cur15 of
                                                                                                                                PopPremPi res -> res
                                                                                                                                PopPremOk _ _ p1 cur16 ->
                                                                                                                                    case popTyArgs x11 x12 s11 s12 Refl cur16 of
                                                                                                                                        PopPremPi res -> res
                                                                                                                                        PopPremOk _ _ p2 cur17 ->
                                                                                                                                            case popAltTy x10 x12 x6 x7 x8 x5 x9 [] x13 s10 s12 s6 s5 s9 supTysNil s13 Refl cur17 of
                                                                                                                                                PopPremPi res -> res
                                                                                                                                                PopPremOk _ _ p3 cur18 ->
                                                                                                                                                    case popHasType x0 x1 x13 Refl cur18 of
                                                                                                                                                        PopPremPi res -> res
                                                                                                                                                        PopPremOk _ _ p4 cur19 ->
                                                                                                                                                            case popAltsROk x0 x2 x4 x5 x6 x7 (Succ x8) x9 s0 s2 s4 s5 s6 s9 Refl cur19 of
                                                                                                                                                                PopPremPi res -> res
                                                                                                                                                                PopPremOk _ _ p5 cur20 ->
                                                                                                                                                                    case p1 of
                                                                                                                                                                        Refl ->
                                                                                                                                                                            case p2 of
                                                                                                                                                                                Refl ->
                                                                                                                                                                                    case p3 of
                                                                                                                                                                                        Refl ->
                                                                                                                                                                                            finishCursor NPApp Refl cur20 (RV8 FAltsROk (RVAltsROk x0 (x1 : x2) ((MkCon x3) : x4) x5 x6 x7 x8 x9 (AltsRCons p0 (fieldMultsManyOf p0 x12) p4 p5)))
reflectJudgeRule _ _ _ JTyVar _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popLookupEntry x0 x1 (ETerm x2) s0 (supETerm s2) Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ p0 cur4 ->
                                    finishCursor NPApp Refl cur4 (RV3 FHasType (RVHasType x0 (EVar x1) x2 s0 (supEVar x1) s2 (TyVar p0)))
reflectJudgeRule _ _ _ JTyVarR _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popLookupEntry x0 x1 (ERet x2) s0 (supERet s2) Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ p0 cur4 ->
                                    finishCursor NPApp Refl cur4 (RV3 FHasType (RVHasType x0 (EVar x1) x2 s0 (supEVar x1) s2 (TyVarR p0)))
reflectJudgeRule _ _ _ JTyVarTR _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popLookupEntry x0 x1 (ETypeR x2) s0 (supETypeR s2) Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ p0 cur4 ->
                                    finishCursor NPApp Refl cur4 (RV3 FHasType (RVHasType x0 (EVar x1) x2 s0 (supEVar x1) s2 (TyVarTR p0)))
reflectJudgeRule _ _ _ JTyMatch _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popMatchFlag cur1 of
                PopMatchFlagPi res -> res
                PopMatchFlagOk x1 _ _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV3 FHasType (RVHasType x0 (EMatch x1) TMatchability s0 (supEMatch x1) supTMatchability (TyMatch)))
reflectJudgeRule _ _ _ JTyLam _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popHasKind x0 x1 KType Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ p0 cur6 ->
                                                    case popHasType ((ETerm x1) : x0) x2 x3 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p1 cur7 ->
                                                            case popFreshFlagTy Zero x3 True s3 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p2 cur8 ->
                                                                    case popSubstTy Zero (Repl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) x3 x4 supLowerRepl s3 s4 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p3 cur9 ->
                                                                            case p3 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur9 (RV3 FHasType (RVHasType x0 (ELam ModeP TMultMany x1 x2) (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany x1 x4) s0 (supELam s1 s2) (supTArr supUnmatchableTy s1 s4) (TyLam KMultMany p0 p1 (FreshTyFlag Zero x3 p2))))
reflectJudgeRule _ _ _ JTyLamR _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popRetVis cur1 of
                PopRetVisPi res -> res
                PopRetVisOk x1 _ _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popHasKind x0 x2 KType Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p0 cur7 ->
                                                            case popHasKind ((ERet x2) : x0) x4 KType Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p1 cur8 ->
                                                                    case popHasType ((ERet x2) : x0) x3 x4 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p2 cur9 ->
                                                                            case popMkRetFun x1 x2 x4 x5 s2 s4 s5 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p3 cur10 ->
                                                                                    case p3 of
                                                                                        Refl ->
                                                                                            finishCursor NPApp Refl cur10 (RV3 FHasType (RVHasType x0 (ELamR ModeP x1 TMultMany x2 x3) x5 s0 (supELamR x1 s2 s3) s5 (TyLamR KMultMany p0 p1 p2)))
reflectJudgeRule _ _ _ JTyApp _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popHasType x0 x1 (TArr ModeP x3 TMultMany x4 x5) Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p0 cur7 ->
                                                            case popHasType x0 x2 x4 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p1 cur8 ->
                                                                    finishCursor NPApp Refl cur8 (RV3 FHasType (RVHasType x0 (EApp x1 x2) x5 s0 (supEApp s1 s2) s5 (TyApp p0 p1)))
reflectJudgeRule _ _ _ JTyAppR _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popRetVis cur3 of
                                PopRetVisPi res -> res
                                PopRetVisOk x3 _ _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popTy cur7 of
                                                                PopTyPi res -> res
                                                                PopTyOk x7 _ s7 _ cur8 ->
                                                                    case popHasType x0 x1 (TPi ModeP x3 TMultMany x4 x5) Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p0 cur9 ->
                                                                            case popHasType x0 x2 x4 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p1 cur10 ->
                                                                                    case popReflect x2 x6 s2 s6 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ p2 cur11 ->
                                                                                            case popSubstTy Zero (Repl x6 (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) x2) x5 x7 (supRepl s6 (supRANom (supCoRefl supUnitBody)) s2) s5 s7 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ p3 cur12 ->
                                                                                                    case p2 of
                                                                                                        Refl ->
                                                                                                            case p3 of
                                                                                                                Refl ->
                                                                                                                    finishCursor NPApp Refl cur12 (RV3 FHasType (RVHasType x0 (EApp x1 x2) x7 s0 (supEApp s1 s2) s7 (TyAppR p0 p1)))
reflectJudgeRule _ _ _ JTyTLam _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popKind cur1 of
                PopKindPi res -> res
                PopKindOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popWfKind x0 x1 s0 s1 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur5 ->
                                            case popHasKind ((EType x1) : x0) x3 KType Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ p1 cur6 ->
                                                    case popHasType ((EType x1) : x0) x2 x3 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p2 cur7 ->
                                                            finishCursor NPApp Refl cur7 (RV3 FHasType (RVHasType x0 (ETLam ModeP x1 x2) (TAll ModeP (TTm (EMatch Unmatchable)) x1 x3) s0 (supETLam s1 s2) (supTAll supUnmatchableTy s1 s3) (TyTLam p0 p1 p2)))
reflectJudgeRule _ _ _ JTyTApp _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popKind cur4 of
                                        PopKindPi res -> res
                                        PopKindOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popExpr cur6 of
                                                        PopExprPi res -> res
                                                        PopExprOk x6 _ s6 _ cur7 ->
                                                            case popTy cur7 of
                                                                PopTyPi res -> res
                                                                PopTyOk x7 _ s7 _ cur8 ->
                                                                    case popTy cur8 of
                                                                        PopTyPi res -> res
                                                                        PopTyOk x8 _ s8 _ cur9 ->
                                                                            case popHasType x0 x1 (TAll ModeP x3 x4 x5) Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p0 cur10 ->
                                                                                    case popHasKind x0 x2 x4 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ p1 cur11 ->
                                                                                            case popUnreflect x2 x6 s2 s6 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ p2 cur12 ->
                                                                                                    case popReflect x6 x7 s6 s7 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ p3 cur13 ->
                                                                                                            case popSubstTy Zero (Repl x7 (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) x6) x5 x8 (supRepl s7 (supRANom (supCoRefl supUnitBody)) s6) s5 s8 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ p4 cur14 ->
                                                                                                                    case p2 of
                                                                                                                        Refl ->
                                                                                                                            case p3 of
                                                                                                                                Refl ->
                                                                                                                                    case p4 of
                                                                                                                                        Refl ->
                                                                                                                                            finishCursor NPApp Refl cur14 (RV3 FHasType (RVHasType x0 (ETApp x1 x2) x8 s0 (supETApp s1 s2) s8 (TyTApp p0 p1)))
reflectJudgeRule _ _ _ JTyCoLam _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popKind cur5 of
                                                PopKindPi res -> res
                                                PopKindOk x5 _ s5 _ cur6 ->
                                                    case popKind cur6 of
                                                        PopKindPi res -> res
                                                        PopKindOk x6 _ s6 _ cur7 ->
                                                            case popHasKind x0 x1 x5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p0 cur8 ->
                                                                    case popHasKind x0 x2 x6 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p1 cur9 ->
                                                                            case popHasKind ((ECoer x1 x2) : x0) x4 KType Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p2 cur10 ->
                                                                                    case popHasType ((ECoer x1 x2) : x0) x3 x4 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ p3 cur11 ->
                                                                                            finishCursor NPApp Refl cur11 (RV3 FHasType (RVHasType x0 (ECoLam x1 x2 x3) (TCoArr x1 x2 x4) s0 (supECoLam s1 s2 s3) (supTCoArr s1 s2 s4) (TyCoLam p0 p1 p2 p3)))
reflectJudgeRule _ _ _ JTyCoLamR _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popHasKind x0 x1 KType Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ p0 cur6 ->
                                                    case popHasKind x0 x2 KType Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p1 cur7 ->
                                                            case popHasKind ((ECoerR x1 x2) : x0) x4 KType Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p2 cur8 ->
                                                                    case popHasType ((ECoerR x1 x2) : x0) x3 x4 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p3 cur9 ->
                                                                            finishCursor NPApp Refl cur9 (RV3 FHasType (RVHasType x0 (ECoLamR x1 x2 x3) (TCoArrR x1 x2 x4) s0 (supECoLamR s1 s2 s3) (supTCoArrR s1 s2 s4) (TyCoLamR p0 p1 p2 p3)))
reflectJudgeRule _ _ _ JTyCoApp _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popHasType x0 x1 (TCoArr x3 x4 x5) Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p0 cur8 ->
                                                                    case popCoHas x0 x2 x3 x4 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p1 cur9 ->
                                                                            case popSubstTy Zero (Repl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) (RANom x2) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) x5 x6 (supRepl supUnitBody (supRANom s2) (supETy supUnitBody)) s5 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p2 cur10 ->
                                                                                    case p2 of
                                                                                        Refl ->
                                                                                            finishCursor NPApp Refl cur10 (RV3 FHasType (RVHasType x0 (ECoApp x1 x2) x6 s0 (supECoApp s1 s2) s6 (TyCoApp p0 p1)))
reflectJudgeRule _ _ _ JTyCoAppR _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popRCo cur2 of
                        PopRCoPi res -> res
                        PopRCoOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popHasType x0 x1 (TCoArrR x3 x4 x5) Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p0 cur8 ->
                                                                    case popRCoHas x0 x2 x3 x4 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p1 cur9 ->
                                                                            case popSubstTy Zero (Repl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) (RARep x2) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) x5 x6 (supRepl supUnitBody (supRARep s2) (supETy supUnitBody)) s5 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p2 cur10 ->
                                                                                    case p2 of
                                                                                        Refl ->
                                                                                            finishCursor NPApp Refl cur10 (RV3 FHasType (RVHasType x0 (ECoAppR x1 x2) x6 s0 (supECoAppR s1 s2) s6 (TyCoAppR p0 p1)))
reflectJudgeRule _ _ _ JTyCast _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popHasType x0 x1 x3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ p0 cur6 ->
                                                    case popCoHas x0 x2 x3 x4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p1 cur7 ->
                                                            case popHasKind x0 x4 KType Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p2 cur8 ->
                                                                    finishCursor NPApp Refl cur8 (RV3 FHasType (RVHasType x0 (ECast x1 x2) x4 s0 (supECast s1 s2) s4 (TyCast p0 p1 p2)))
reflectJudgeRule _ _ _ JTyCastR _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popRCo cur2 of
                        PopRCoPi res -> res
                        PopRCoOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popHasType x0 x1 x3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ p0 cur6 ->
                                                    case popRCoHas x0 x2 x3 x4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p1 cur7 ->
                                                            case popHasKind x0 x4 KType Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p2 cur8 ->
                                                                    finishCursor NPApp Refl cur8 (RV3 FHasType (RVHasType x0 (ECastR x1 x2) x4 s0 (supECastR s1 s2) s4 (TyCastR p0 p1 p2)))
reflectJudgeRule _ _ _ JTyCon _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popTys cur3 of
                                PopTysPi res -> res
                                PopTysOk x3 _ s3 _ cur4 ->
                                    case popSlotTags cur4 of
                                        PopSlotTagsPi res -> res
                                        PopSlotTagsOk x4 _ _ cur5 ->
                                            case popTys cur5 of
                                                PopTysPi res -> res
                                                PopTysOk x5 _ s5 _ cur6 ->
                                                    case popRArgs cur6 of
                                                        PopRArgsPi res -> res
                                                        PopRArgsOk x6 _ s6 _ cur7 ->
                                                            case popExprs cur7 of
                                                                PopExprsPi res -> res
                                                                PopExprsOk x7 _ s7 _ cur8 ->
                                                                    case popKinds cur8 of
                                                                        PopKindsPi res -> res
                                                                        PopKindsOk x8 _ s8 _ cur9 ->
                                                                            case popCons cur9 of
                                                                                PopConsPi res -> res
                                                                                PopConsOk x9 _ s9 _ cur10 ->
                                                                                    case popSlots cur10 of
                                                                                        PopSlotsPi res -> res
                                                                                        PopSlotsOk x10 _ s10 _ cur11 ->
                                                                                            case popTys cur11 of
                                                                                                PopTysPi res -> res
                                                                                                PopTysOk x11 _ s11 _ cur12 ->
                                                                                                    case popArgs cur12 of
                                                                                                        PopArgsPi res -> res
                                                                                                        PopArgsOk x12 _ s12 _ cur13 ->
                                                                                                            case popTy cur13 of
                                                                                                                PopTyPi res -> res
                                                                                                                PopTyOk x13 _ s13 _ cur14 ->
                                                                                                                    case popSigLookup x1 (MkDecl x8 x9) (supMkDecl s8 s9) Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ p0 cur15 ->
                                                                                                                            case popLookupCon x9 x2 (MkCon x10) s9 (supMkCon s10) Refl cur15 of
                                                                                                                                PopPremPi res -> res
                                                                                                                                PopPremOk _ _ p1 cur16 ->
                                                                                                                                    case popKArgs x0 x3 x8 [] s0 s3 s8 supTysNil Refl cur16 of
                                                                                                                                        PopPremPi res -> res
                                                                                                                                        PopPremOk _ _ p2 cur17 ->
                                                                                                                                            case popRevAppendTys x3 [] x11 s3 supTysNil s11 Refl cur17 of
                                                                                                                                                PopPremPi res -> res
                                                                                                                                                PopPremOk _ _ p3 cur18 ->
                                                                                                                                                    case popTyArgs x11 x12 s11 s12 Refl cur18 of
                                                                                                                                                        PopPremPi res -> res
                                                                                                                                                        PopPremOk _ _ p4 cur19 ->
                                                                                                                                                            case popSlotsOk x0 x10 x5 x6 x7 x12 s0 s10 s5 s6 s7 s12 Refl cur19 of
                                                                                                                                                                PopPremPi res -> res
                                                                                                                                                                PopPremOk _ _ p5 cur20 ->
                                                                                                                                                                    case popSlotOrder x10 x4 s10 Refl cur20 of
                                                                                                                                                                        PopPremPi res -> res
                                                                                                                                                                        PopPremOk _ _ p6 cur21 ->
                                                                                                                                                                            case popApplyTyArgs (TCon x1) x3 x13 (supTCon x1) s3 s13 Refl cur21 of
                                                                                                                                                                                PopPremPi res -> res
                                                                                                                                                                                PopPremOk _ _ p7 cur22 ->
                                                                                                                                                                                    case p3 of
                                                                                                                                                                                        Refl ->
                                                                                                                                                                                            case p4 of
                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                    case p6 of
                                                                                                                                                                                                        Refl ->
                                                                                                                                                                                                            case p7 of
                                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                                    finishCursor NPApp Refl cur22 (RV3 FHasType (RVHasType x0 (ECon x1 x2 x3 x4 x5 x6 x7) x13 s0 (supECon x1 x2 x4 s3 s5 s6 s7) s13 (TyCon (lookupAlgInd p0) p1 p2 p5)))
reflectJudgeRule _ _ _ JTyCaseMatch _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    case popExpr cur4 of
                                        PopExprPi res -> res
                                        PopExprOk x4 _ s4 _ cur5 ->
                                            case popHasType x0 x1 TMatchability Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ p0 cur6 ->
                                                    case popHasKind x0 x2 KType Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p1 cur7 ->
                                                            case popHasType x0 x3 x2 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p2 cur8 ->
                                                                    case popHasType x0 x4 x2 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p3 cur9 ->
                                                                            finishCursor NPApp Refl cur9 (RV3 FHasType (RVHasType x0 (ECaseMatch x1 x2 x3 x4) x2 s0 (supECaseMatch s1 s2 s3 s4) s2 (TyCaseMatch p0 (LiftedResult p1) p2 p3)))
reflectJudgeRule _ _ _ JTyCase _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popExprs cur3 of
                                PopExprsPi res -> res
                                PopExprsOk x3 _ s3 _ cur4 ->
                                    case popNat cur4 of
                                        PopNatPi res -> res
                                        PopNatOk x4 _ _ cur5 ->
                                            case popTys cur5 of
                                                PopTysPi res -> res
                                                PopTysOk x5 _ s5 _ cur6 ->
                                                    case popKinds cur6 of
                                                        PopKindsPi res -> res
                                                        PopKindsOk x6 _ s6 _ cur7 ->
                                                            case popCons cur7 of
                                                                PopConsPi res -> res
                                                                PopConsOk x7 _ s7 _ cur8 ->
                                                                    case popTy cur8 of
                                                                        PopTyPi res -> res
                                                                        PopTyOk x8 _ s8 _ cur9 ->
                                                                            case popApplyTyArgs (TCon x4) x5 x8 (supTCon x4) s5 s8 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p0 cur10 ->
                                                                                    case popHasType x0 x1 x8 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ p1 cur11 ->
                                                                                            case popSigLookup x4 (MkDecl x6 x7) (supMkDecl s6 s7) Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ p2 cur12 ->
                                                                                                    case popKArgs x0 x5 x6 [] s0 s5 s6 supTysNil Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ p3 cur13 ->
                                                                                                            case popHasKind x0 x2 KType Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ p4 cur14 ->
                                                                                                                    case popAltsOk x0 x3 x7 x5 x2 s0 s3 s7 s5 s2 Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ p5 cur15 ->
                                                                                                                            case p0 of
                                                                                                                                Refl ->
                                                                                                                                    finishCursor NPApp Refl cur15 (RV3 FHasType (RVHasType x0 (ECase TMultMany x1 x2 x3) x2 s0 (supECase s1 s2 s3) s2 (TyCase KMultMany p1 (lookupAlgInd p2) p3 (LiftedResult p4) p5)))
reflectJudgeRule _ _ _ JTyCaseR _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popCo cur3 of
                                PopCoPi res -> res
                                PopCoOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popExprs cur5 of
                                                PopExprsPi res -> res
                                                PopExprsOk x5 _ s5 _ cur6 ->
                                                    case popNat cur6 of
                                                        PopNatPi res -> res
                                                        PopNatOk x6 _ _ cur7 ->
                                                            case popTys cur7 of
                                                                PopTysPi res -> res
                                                                PopTysOk x7 _ s7 _ cur8 ->
                                                                    case popKinds cur8 of
                                                                        PopKindsPi res -> res
                                                                        PopKindsOk x8 _ s8 _ cur9 ->
                                                                            case popCons cur9 of
                                                                                PopConsPi res -> res
                                                                                PopConsOk x9 _ s9 _ cur10 ->
                                                                                    case popTy cur10 of
                                                                                        PopTyPi res -> res
                                                                                        PopTyOk x10 _ s10 _ cur11 ->
                                                                                            case popTy cur11 of
                                                                                                PopTyPi res -> res
                                                                                                PopTyOk x11 _ s11 _ cur12 ->
                                                                                                    case popApplyTyArgs (TCon x6) x7 x10 (supTCon x6) s7 s10 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ p0 cur13 ->
                                                                                                            case popHasType x0 x2 x10 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ p1 cur14 ->
                                                                                                                    case popHasKind x0 x1 (KTy x10) Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ p2 cur15 ->
                                                                                                                            case popReflect x2 x11 s2 s11 Refl cur15 of
                                                                                                                                PopPremPi res -> res
                                                                                                                                PopPremOk _ _ p3 cur16 ->
                                                                                                                                    case popCoHas x0 x3 x1 x11 Refl cur16 of
                                                                                                                                        PopPremPi res -> res
                                                                                                                                        PopPremOk _ _ p4 cur17 ->
                                                                                                                                            case popSigLookup x6 (MkDecl x8 x9) (supMkDecl s8 s9) Refl cur17 of
                                                                                                                                                PopPremPi res -> res
                                                                                                                                                PopPremOk _ _ p5 cur18 ->
                                                                                                                                                    case popKArgs x0 x7 x8 [] s0 s7 s8 supTysNil Refl cur18 of
                                                                                                                                                        PopPremPi res -> res
                                                                                                                                                        PopPremOk _ _ p6 cur19 ->
                                                                                                                                                            case popHasKind x0 x4 KType Refl cur19 of
                                                                                                                                                                PopPremPi res -> res
                                                                                                                                                                PopPremOk _ _ p7 cur20 ->
                                                                                                                                                                    case popAltsROk x0 x5 x9 x7 x1 x6 Zero x4 s0 s5 s9 s7 s1 s4 Refl cur20 of
                                                                                                                                                                        PopPremPi res -> res
                                                                                                                                                                        PopPremOk _ _ p8 cur21 ->
                                                                                                                                                                            case p0 of
                                                                                                                                                                                Refl ->
                                                                                                                                                                                    case p3 of
                                                                                                                                                                                        Refl ->
                                                                                                                                                                                            finishCursor NPApp Refl cur21 (RV3 FHasType (RVHasType x0 (ECaseR TMultMany x1 x2 x3 x4 x5) x4 s0 (supECaseR s1 s2 s3 s4 s5) s4 (TyCaseR KMultMany p1 p2 p4 (lookupAlgInd p5) p6 p7 p8)))
reflectJudgeRule _ _ _ JTyLet _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popHasKind x0 x1 KType Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p0 cur7 ->
                                                            case popHasType x0 x2 x1 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p1 cur8 ->
                                                                    case popHasType ((ETerm x1) : x0) x3 x4 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ p2 cur9 ->
                                                                            case popFreshFlagTy Zero x4 True s4 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ p3 cur10 ->
                                                                                    case popSubstTy Zero (Repl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) x4 x5 supLowerRepl s4 s5 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ p4 cur11 ->
                                                                                            case p4 of
                                                                                                Refl ->
                                                                                                    finishCursor NPApp Refl cur11 (RV3 FHasType (RVHasType x0 (ELet TMultMany x1 x2 x3) x5 s0 (supELet s1 s2 s3) s5 (TyLet KMultMany p0 p1 p2 (FreshTyFlag Zero x4 p3) LetIndexMany)))
reflectJudgeRule _ _ _ JTyFix _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popHasKind x0 x1 KType Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ p0 cur5 ->
                                            case popShiftTy Zero x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ p1 cur6 ->
                                                    case popHasType ((ETerm x1) : x0) x2 x3 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p2 cur7 ->
                                                            case p1 of
                                                                Refl ->
                                                                    finishCursor NPApp Refl cur7 (RV3 FHasType (RVHasType x0 (EFix x1 x2) x1 s0 (supEFix s1 s2) s1 (TyFix p0 p2)))
reflectJudgeRule _ _ _ JTyAbsurd _ _ _ cur0 =
    case popCtx cur0 of
        PopCtxPi res -> res
        PopCtxOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popCoHas x0 x2 x3 x4 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ p0 cur6 ->
                                                    case popApart x3 x4 s3 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ p1 cur7 ->
                                                            case popHasKind x0 x1 KType Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ p2 cur8 ->
                                                                    finishCursor NPApp Refl cur8 (RV3 FHasType (RVHasType x0 (EAbsurd x1 x2) x1 s0 (supEAbsurd s1 s2) s1 (TyAbsurd p0 p1 p2)))

--------------------------------------------------------------------------------
-- Part 2: Linear single-pass DAG reflection (reflectLFDag)
--------------------------------------------------------------------------------

-- | Reflect one verified 'LFDagEntry' in a single step against 'ReflectedTape'.
reflectEntry ::
    foreach (sig :: Sig) (n :: Nat) (tape :: List DagSlot) (entry :: LFDagEntry) (outFam :: DagFam) ->
    ReflectedTape sig n tape ->
    checkDagEntry (coreSig sig) n tape entry :~: Just outFam ->
    ReflectedEntryRes sig n tape (entryToDagObj entry) outFam
reflectEntry sig n tape (DagApp c args) outFam rt eq =
    case reveal (lookupFam c (sigObjDecls (coreSig sig))) of
        Reveal Nothing eqF -> case eqF of Refl -> case eq of {}
        Reveal (Just rawFam) eqF -> case eqF of
            Refl -> case reveal (liftFam rawFam) of
                Reveal Nothing eqL -> case eqL of Refl -> case eq of {}
                Reveal (Just dfam) eqL -> case eqL of
                    Refl -> case liftFamZeroRefs rawFam dfam eqL of
                        (frb0, _) ->
                            let foRaw = liftFamFO rawFam dfam eqL
                                eqCon = unfoldObjCon n tape c
                                coCon :: ClosedObj (unfoldObj n tape (DCon c))
                                coCon = case eqCon of Refl -> COCon
                                eqCur0 =
                                    case unfoldLiftFam n tape rawFam dfam eqL of
                                        Refl -> sym (substListFamNil Zero rawFam foRaw)
                                cur0 =
                                    MkCursor
                                        sig
                                        n
                                        tape
                                        rawFam
                                        []
                                        (DCon c)
                                        (dagAppSpineAcc (DCon c) args)
                                        outFam
                                        dfam
                                        args
                                        rt
                                        DRBCon
                                        (weakenFRB LEZero frb0)
                                        coCon
                                        ACNil
                                        foRaw
                                        Refl
                                        eqCur0
                                        eq
                             in case lookupCoreSig sig c rawFam eqF of
                                    FoundSyn r eqIdx Refl ->
                                        reflectSynRule sig n tape c r (dagAppSpineAcc (DCon c) args) outFam eqIdx eqCon cur0
                                    FoundMeta r Refl ->
                                        reflectMetaRule sig n tape r (DCon c) (dagAppSpineAcc (DCon c) args) outFam cur0
                                    FoundJudge r Refl ->
                                        reflectJudgeRule sig n tape r (DCon c) (dagAppSpineAcc (DCon c) args) outFam cur0
                                    FoundDeclAxiom d decl lk Refl ->
                                        finishCursor
                                            NPApp
                                            (substListFamNil Zero (famSigLookup (encodeNat d) (encodeDecl decl)) foRaw)
                                            cur0
                                            (RV2 FSigLookup (RVSigLookup d decl lk))

-- | Single-pass linear reflection of all steps of a flat 'LFDag'.
reflectSteps ::
    foreach (sig :: Sig) (n :: Nat) (tape :: List DagSlot) (dag :: LFDag) (nFinal :: Nat) (tapeFinal :: List DagSlot) ->
    ReflectedTape sig n tape ->
    checkLFDagSteps (coreSig sig) n tape dag :~: Just (nFinal, tapeFinal) ->
    ReflectedTape sig nFinal tapeFinal
reflectSteps _ _ _ [] _ _ rt eq = case eq of Refl -> rt
reflectSteps sig n tape (entry : rest) nFinal tapeFinal rt eq =
    case reveal (checkDagEntry (coreSig sig) n tape entry) of
        Reveal Nothing eqE -> case eqE of Refl -> case eq of {}
        Reveal (Just fam) eqE -> case eqE of
            Refl -> case reflectEntry sig n tape entry fam rt eqE of
                MkReflectedEntryRes drb frb co rv ->
                    reflectSteps sig (Succ n) (MkDagSlot entry fam : tape) rest nFinal tapeFinal (RTCons drb frb co rv rt) eq

-- | Extract the final Dependent Core derivation from a reflected judgment value.
extractValidJudgment ::
    foreach (sig :: Sig) (j :: CoreJudgment) ->
    ReflectedVal sig obj (encodeJudgment j) ->
    ValidCoreJudgment sig j
extractValidJudgment _ (CJHasType g e a) rvLast = case rvLast of
    RV3 f0 v -> case famNatInj f0 FHasType Refl of
        Refl -> case v of
            RVHasType g' e' a' sg' se' sa' ht ->
                case encodeCtxInj g' g sg' Refl of
                    Refl -> case encodeExprInj e' e se' Refl of
                        Refl -> case encodeTyInj a' a sa' Refl of
                            Refl -> VCHasType ht
extractValidJudgment _ (CJHasKind g t k) rvLast = case rvLast of
    RV3 f0 v -> case famNatInj f0 FHasKind Refl of
        Refl -> case v of
            RVHasKind g' t' k' sg' st' sk' hk ->
                case encodeCtxInj g' g sg' Refl of
                    Refl -> case encodeTyInj t' t st' Refl of
                        Refl -> case encodeKindInj k' k sk' Refl of
                            Refl -> VCHasKind hk
extractValidJudgment _ (CJCoHas g co t1 t2) rvLast = case rvLast of
    RV4 f0 v -> case famNatInj f0 FCoHas Refl of
        Refl -> case v of
            RVCoHas g' co' t1' t2' sg' sco' st1' st2' ch ->
                case encodeCtxInj g' g sg' Refl of
                    Refl -> case encodeCoInj co' co sco' Refl of
                        Refl -> case encodeTyInj t1' t1 st1' Refl of
                            Refl -> case encodeTyInj t2' t2 st2' Refl of
                                Refl -> VCCoHas ch
extractValidJudgment _ (CJRCoHas g rco t1 t2) rvLast = case rvLast of
    RV4 f0 v -> case famNatInj f0 FRCoHas Refl of
        Refl -> case v of
            RVRCoHas g' rco' t1' t2' sg' srco' st1' st2' rch ->
                case encodeCtxInj g' g sg' Refl of
                    Refl -> case encodeRCoInj rco' rco srco' Refl of
                        Refl -> case encodeTyInj t1' t1 st1' Refl of
                            Refl -> case encodeTyInj t2' t2 st2' Refl of
                                Refl -> VCRCoHas rch

{- | Headline reflection theorem: every flat DAG LF certificate accepted by the
logic-agnostic ~80-line 'checkLFDag' checker against 'coreSig' reflects in a
single linear pass into a genuine Dependent Core derivation in
"DHCore.Dep.Typing" ('HasType', 'HasKind', 'CoHas', or 'RCoHas').
-}
reflectLFDag ::
    foreach (sig :: Sig) (dag :: LFDag) (j :: CoreJudgment) ->
    checkLFDag (coreSig sig) dag (encodeJudgment j) :~: True ->
    ValidCoreJudgment sig j
reflectLFDag sig dag j eq = case reveal (checkLFDagSteps (coreSig sig) Zero [] dag) of
    Reveal Nothing eqS -> case eqS of Refl -> case eq of {}
    Reveal (Just (_, [])) eqS -> case eqS of Refl -> case eq of {}
    Reveal (Just (Zero, s0 : rs0)) eqS -> case eqS of
        Refl -> case reflectSteps sig Zero [] dag Zero (s0 : rs0) RTNil eqS of {}
    Reveal (Just (Succ m, MkDagSlot eLast got : rest)) eqS -> case eqS of
        Refl -> case reflectSteps sig Zero [] dag (Succ m) (MkDagSlot eLast got : rest) RTNil eqS of
            rt@(RTCons _ frb _ rvLast _) -> case reveal (liftFam (encodeJudgment j)) of
                Reveal Nothing eqL -> case eqL of Refl -> case eq of {}
                Reveal (Just expFam) eqL -> case eqL of
                    Refl ->
                        let fuel = eqDagFuel (Succ m) got expFam
                            ta = reflectedTapeAcyclic rt
                         in case eqDagFamSound fuel (Succ m) (MkDagSlot eLast got : rest) got expFam ta eq of
                                eqUnf ->
                                    case unfoldLiftFam (Succ m) (MkDagSlot eLast got : rest) (encodeJudgment j) expFam eqL of
                                        Refl ->
                                            case substDRefAboveFam m m (entryToDagObj eLast) got (leRefl m) frb of
                                                Refl -> case eqUnf of
                                                    Refl -> extractValidJudgment sig j rvLast

-- | Reflection corollary returning a direct 'HasType' derivation.
reflectLFDagHasType ::
    foreach (sig :: Sig) (dag :: LFDag) (g :: List Entry) (e :: Expr) (a :: Ty) ->
    checkLFDag (coreSig sig) dag (encodeJudgment (CJHasType g e a)) :~: True ->
    HasType sig g e a
reflectLFDagHasType sig dag g e a eq = case reflectLFDag sig dag (CJHasType g e a) eq of
    VCHasType ht -> ht

-- | Reflection corollary returning a direct 'HasKind' derivation.
reflectLFDagHasKind ::
    foreach (sig :: Sig) (dag :: LFDag) (g :: List Entry) (t :: Ty) (k :: Kind) ->
    checkLFDag (coreSig sig) dag (encodeJudgment (CJHasKind g t k)) :~: True ->
    HasKind sig g t k
reflectLFDagHasKind sig dag g t k eq = case reflectLFDag sig dag (CJHasKind g t k) eq of
    VCHasKind hk -> hk

-- | Reflection corollary returning a direct 'CoHas' derivation.
reflectLFDagCoHas ::
    foreach (sig :: Sig) (dag :: LFDag) (g :: List Entry) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    checkLFDag (coreSig sig) dag (encodeJudgment (CJCoHas g co t1 t2)) :~: True ->
    CoHas sig g co t1 t2
reflectLFDagCoHas sig dag g co t1 t2 eq = case reflectLFDag sig dag (CJCoHas g co t1 t2) eq of
    VCCoHas ch -> ch

-- | Reflection corollary returning a direct 'RCoHas' derivation.
reflectLFDagRCoHas ::
    foreach (sig :: Sig) (dag :: LFDag) (g :: List Entry) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    checkLFDag (coreSig sig) dag (encodeJudgment (CJRCoHas g rco t1 t2)) :~: True ->
    RCoHas sig g rco t1 t2
reflectLFDagRCoHas sig dag g rco t1 t2 eq = case reflectLFDag sig dag (CJRCoHas g rco t1 t2) eq of
    VCRCoHas rch -> rch

--------------------------------------------------------------------------------
-- Part 3: Concrete kernel-checked flat DAG example (id :: Bool -> Bool)
--------------------------------------------------------------------------------

-- | Single-datatype signature containing @data Bool = False | True@.
coreDagIdSig :: Sig
coreDagIdSig = [MkDecl [] [MkCon [], MkCon []]]

-- | Closed Dependent Core typing judgment @[] |- (\x:Bool. x) : Bool -> Bool@.
coreDagIdJudgment :: CoreJudgment
coreDagIdJudgment =
    CJHasType
        []
        (ELam ModeP TMultMany (TCon Zero) (EVar Zero))
        (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon Zero) (TCon Zero))

addNat2 :: Nat -> Nat -> Nat
addNat2 a b = plus a b

mulNat10 :: Nat -> Nat
mulNat10 x =
    let x2 = addNat2 x x
        x4 = addNat2 x2 x2
        x8 = addNat2 x4 x4
     in addNat2 x8 x2

natDec :: Nat -> Nat -> Nat -> Nat
natDec h t o = addNat2 (mulNat10 (addNat2 (mulNat10 h) t)) o

-- | Concrete 35-node flat DAG LF certificate for 'coreDagIdJudgment' in 'coreDagIdSig'.
coreDagIdExample :: LFDag
coreDagIdExample =
    let d0 = Zero
        d1 = Succ d0
        d2 = Succ d1
        d3 = Succ d2
        d4 = Succ d3
        d5 = Succ d4
        d6 = Succ d5
        d7 = Succ d6
        d8 = Succ d7
        d9 = Succ d8
        d10 = Succ d9
        d11 = Succ d10
        d12 = Succ d11
        d13 = Succ d12
        d14 = Succ d13
        d15 = Succ d14
        d16 = Succ d15
        d17 = Succ d16
        d18 = Succ d17
        d19 = Succ d18
        d20 = Succ d19
        d21 = Succ d20
        d22 = Succ d21
        d23 = Succ d22
        d24 = Succ d23
        d25 = Succ d24
        d26 = Succ d25
        d27 = Succ d26
        d28 = Succ d27
        d29 = Succ d28
        d30 = Succ d29
        d31 = Succ d30
        d32 = Succ d31
        d33 = Succ d32
     in [ DagApp (natDec d0 d0 d0) []
        , DagApp (natDec d0 d9 d7) []
        , DagApp (natDec d0 d3 d2) [d0]
        , DagApp (natDec d0 d6 d3) [d0]
        , DagApp (natDec d0 d9 d2) [d2]
        , DagApp (natDec d0 d9 d8) [d4, d1]
        , DagApp (natDec d0 d2 d3) []
        , DagApp (natDec d1 d0 d3) []
        , DagApp (natDec d1 d0 d5) [d7]
        , DagApp (natDec d1 d0 d6) []
        , DagApp (natDec d1 d0 d7) [d8, d9]
        , DagApp (natDec d1 d0 d7) [d8, d10]
        , DagApp (natDec d0 d2 d0) []
        , DagApp (natDec d0 d8 d9) []
        , DagApp (natDec d0 d0 d7) []
        , DagApp (natDec d0 d6 d4) [d14]
        , DagApp (natDec d0 d3 d5) [d15]
        , DagApp (natDec d0 d2 d5) [d0]
        , DagApp (natDec d0 d2 d7) [d16, d17, d17]
        , DagApp (natDec d0 d2 d8) [d16, d12, d18]
        , DagApp (natDec d0 d3 d9) [d19]
        , DagApp (natDec d0 d5 d8) [d20]
        , DagApp (natDec d0 d8 d2) [d19]
        , DagApp (natDec d0 d8 d6) [d19, d21, d22]
        , DagApp (natDec d4 d6 d9) []
        , DagApp (natDec d3 d5 d4) []
        , DagApp (natDec d2 d4 d4) [d0, d13]
        , DagApp (natDec d4 d0 d8) [d1, d0, d6, d11, d12, d12, d24, d25, d26]
        , DagApp (natDec d1 d2 d8) [d0, d0]
        , DagApp (natDec d1 d7 d3) [d0, d2, d2, d28]
        , DagApp (natDec d3 d7 d8) [d4, d1, d4, d29]
        , DagApp (natDec d4 d4 d6) [d5, d0, d2, d30]
        , DagApp (natDec d2 d8 d4) [d0, d0]
        , DagApp (natDec d1 d9 d0) [d0, d23, d0]
        , DagApp (natDec d4 d5 d0) [d1, d2, d3, d2, d2, d27, d31, d32, d33]
        ]
