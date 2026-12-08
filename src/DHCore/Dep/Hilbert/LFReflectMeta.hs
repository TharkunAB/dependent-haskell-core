{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Reflection of all 110 syntax constructor rules ('reflectSynRule') and all
relational meta-operation rules ('reflectMetaRule') in 'coreSig'.
-}
module DHCore.Dep.Hilbert.LFReflectMeta (
    reflectSynRule,
    reflectMetaRule,
) where

import DHCore.Dep.Hilbert.LFDagSyntax (DagFam, DagObj (..), DagSlot, unfoldObj (..))
import DHCore.Dep.Hilbert.LFReflectBase
import DHCore.Dep.Hilbert.LFReflectInj (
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
import DHCore.Dep.Hilbert.LFReflectSig (MetaRule (..), metaRuleFam (..))
import DHCore.Dep.Hilbert.LFReflectSyntax (CoreFam (..), SynRule (..), synRuleFam (..), synRuleNat (..))
import DHCore.Dep.Hilbert.LFSyntax (LFObj (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Sig, Slot (..))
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
 )
import DHCore.Dep.Typing (Entry (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)

revealBool :: foreach (b :: Bool) -> Inspect b
revealBool b = Reveal b Refl

--------------------------------------------------------------------------------
-- Part 1: Reflection of all 110 syntax constructor rules
--------------------------------------------------------------------------------

-- | Reflect any of the 110 syntax constructor rules in 'coreSig'.
reflectSynRule ::
    foreach (sig :: Sig) (n :: Nat) (tape :: List DagSlot) (c :: Nat) (r :: SynRule) (finalSpine :: DagObj) (outFam :: DagFam) ->
    synRuleNat r :~: c ->
    unfoldObj n tape (DCon c) :~: LOCon c ->
    CheckCursor sig n tape (synRuleFam r) [] (DCon c) finalSpine outFam ->
    ReflectedEntryRes sig n tape finalSpine outFam
reflectSynRule _ _ _ _ SZero _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FNat (RVNat Zero Refl))
reflectSynRule _ _ _ _ SSucc _ _ eqIdx eqCon cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FNat (RVNat (Succ x0) Refl))
reflectSynRule _ _ _ _ SMayNatNothing _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FMayNat (RVMayNat Nothing Refl))
reflectSynRule _ _ _ _ SMayNatJust _ _ eqIdx eqCon cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FMayNat (RVMayNat (Just x0) Refl))
reflectSynRule _ _ _ _ SBoolFalse _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FBool (RVBool False Refl))
reflectSynRule _ _ _ _ SBoolTrue _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FBool (RVBool True Refl))
reflectSynRule _ _ _ _ SMatchable _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FMatchFlag (RVMatchFlag Matchable Refl))
reflectSynRule _ _ _ _ SUnmatchable _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FMatchFlag (RVMatchFlag Unmatchable Refl))
reflectSynRule _ _ _ _ SRequired _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FRetVis (RVRetVis Required Refl))
reflectSynRule _ _ _ _ SSpecified _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FRetVis (RVRetVis Specified Refl))
reflectSynRule _ _ _ _ SInferred _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FRetVis (RVRetVis Inferred Refl))
reflectSynRule _ _ _ _ SDictionary _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FRetVis (RVRetVis Dictionary Refl))
reflectSynRule _ _ _ _ STagTy _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FSlotTag (RVSlotTag TagTy Refl))
reflectSynRule _ _ _ _ STagTyK _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FSlotTag (RVSlotTag TagTyK Refl))
reflectSynRule _ _ _ _ STagTyArr _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FSlotTag (RVSlotTag TagTyArr Refl))
reflectSynRule _ _ _ _ STagCo _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FSlotTag (RVSlotTag TagCo Refl))
reflectSynRule _ _ _ _ STagTm _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FSlotTag (RVSlotTag TagTm Refl))
reflectSynRule _ _ _ _ STagPrim _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FSlotTag (RVSlotTag TagPrim Refl))
reflectSynRule _ _ _ _ SSlotTagsNil _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FSlotTags (RVSlotTags [] Refl))
reflectSynRule _ _ _ _ SSlotTagsCons _ _ eqIdx eqCon cur0 =
    case popSlotTag cur0 of
        PopSlotTagPi res -> res
        PopSlotTagOk x0 _ eqSp0 cur1 ->
            case popSlotTags cur1 of
                PopSlotTagsPi res -> res
                PopSlotTagsOk x1 _ eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FSlotTags (RVSlotTags (x0 : x1) Refl))
reflectSynRule _ _ _ _ SKType _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FKind (RVKind KType supKType Refl))
reflectSynRule _ _ _ _ SKTy _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FKind (RVKind (KTy x0) (supKTy s0) Refl))
reflectSynRule _ _ _ _ SKFun _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popKind cur1 of
                PopKindPi res -> res
                PopKindOk x1 _ s1 eqSp1 cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FKind (RVKind (KFun x0 x1 x2) (supKFun s0 s1 s2) Refl))
reflectSynRule _ _ _ _ SKindsNil _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FKinds (RVKinds [] supKindsNil Refl))
reflectSynRule _ _ _ _ SKindsCons _ _ eqIdx eqCon cur0 =
    case popKind cur0 of
        PopKindPi res -> res
        PopKindOk x0 _ s0 eqSp0 cur1 ->
            case popKinds cur1 of
                PopKindsPi res -> res
                PopKindsOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FKinds (RVKinds (x0 : x1) (supKindsCons s0 s1) Refl))
reflectSynRule _ _ _ _ STVar _ _ eqIdx eqCon cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FTy (RVTy (TVar x0) (supTVar x0) Refl))
reflectSynRule _ _ _ _ STMatchability _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FTy (RVTy TMatchability supTMatchability Refl))
reflectSynRule _ _ _ _ STArr _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FTy (RVTy (TArr ModeP x0 TMultMany x1 x2) (supTArr s0 s1 s2) Refl))
reflectSynRule _ _ _ _ STAll _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popKind cur1 of
                PopKindPi res -> res
                PopKindOk x1 _ s1 eqSp1 cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FTy (RVTy (TAll ModeP x0 x1 x2) (supTAll s0 s1 s2) Refl))
reflectSynRule _ _ _ _ STPi _ _ eqIdx eqCon cur0 =
    case popRetVis cur0 of
        PopRetVisPi res -> res
        PopRetVisOk x0 _ eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FTy (RVTy (TPi ModeP x0 TMultMany x1 x2) (supTPi x0 s1 s2) Refl))
reflectSynRule _ _ _ _ STCoArr _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FTy (RVTy (TCoArr x0 x1 x2) (supTCoArr s0 s1 s2) Refl))
reflectSynRule _ _ _ _ STCoArrR _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FTy (RVTy (TCoArrR x0 x1 x2) (supTCoArrR s0 s1 s2) Refl))
reflectSynRule _ _ _ _ STCon _ _ eqIdx eqCon cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FTy (RVTy (TCon x0) (supTCon x0) Refl))
reflectSynRule _ _ _ _ STApp _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FTy (RVTy (TApp x0 x1) (supTApp s0 s1) Refl))
reflectSynRule _ _ _ _ STPro _ _ eqIdx eqCon cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ eqSp0 cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ eqSp1 cur2 ->
                    case popTys cur2 of
                        PopTysPi res -> res
                        PopTysOk x2 _ s2 eqSp2 cur3 ->
                            case popTys cur3 of
                                PopTysPi res -> res
                                PopTysOk x3 _ s3 eqSp3 cur4 ->
                                    case eqIdx of
                                        Refl -> case eqCon of
                                            Refl -> case eqSp0 of
                                                Refl -> case eqSp1 of
                                                    Refl -> case eqSp2 of
                                                        Refl -> case eqSp3 of
                                                            Refl -> finishCursor NPCon Refl cur4 (RV0 FTy (RVTy (TPro x0 x1 x2 x3) (supTPro x0 x1 s2 s3) Refl))
reflectSynRule _ _ _ _ STTm _ _ eqIdx eqCon cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FTy (RVTy (TTm x0) (supTTm s0) Refl))
reflectSynRule _ _ _ _ STysNil _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FTys (RVTys [] supTysNil Refl))
reflectSynRule _ _ _ _ STysCons _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popTys cur1 of
                PopTysPi res -> res
                PopTysOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FTys (RVTys (x0 : x1) (supTysCons s0 s1) Refl))
reflectSynRule _ _ _ _ SCoVar _ _ eqIdx eqCon cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FCo (RVCo (CoVar x0) (supCoVar x0) Refl))
reflectSynRule _ _ _ _ SCoRefl _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FCo (RVCo (CoRefl x0) (supCoRefl s0) Refl))
reflectSynRule _ _ _ _ SCoSym _ _ eqIdx eqCon cur0 =
    case popCo cur0 of
        PopCoPi res -> res
        PopCoOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FCo (RVCo (CoSym x0) (supCoSym s0) Refl))
reflectSynRule _ _ _ _ SCoTrans _ _ eqIdx eqCon cur0 =
    case popCo cur0 of
        PopCoPi res -> res
        PopCoOk x0 _ s0 eqSp0 cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FCo (RVCo (CoTrans x0 x1) (supCoTrans s0 s1) Refl))
reflectSynRule _ _ _ _ SCoCon _ _ eqIdx eqCon cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ eqSp0 cur1 ->
            case popCos cur1 of
                PopCosPi res -> res
                PopCosOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FCo (RVCo (CoCon x0 x1) (supCoCon x0 s1) Refl))
reflectSynRule _ _ _ _ SCoApp _ _ eqIdx eqCon cur0 =
    case popCo cur0 of
        PopCoPi res -> res
        PopCoOk x0 _ s0 eqSp0 cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FCo (RVCo (CoApp x0 x1) (supCoApp s0 s1) Refl))
reflectSynRule _ _ _ _ SCoPro _ _ eqIdx eqCon cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ eqSp0 cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ eqSp1 cur2 ->
                    case popTys cur2 of
                        PopTysPi res -> res
                        PopTysOk x2 _ s2 eqSp2 cur3 ->
                            case popCos cur3 of
                                PopCosPi res -> res
                                PopCosOk x3 _ s3 eqSp3 cur4 ->
                                    case eqIdx of
                                        Refl -> case eqCon of
                                            Refl -> case eqSp0 of
                                                Refl -> case eqSp1 of
                                                    Refl -> case eqSp2 of
                                                        Refl -> case eqSp3 of
                                                            Refl -> finishCursor NPCon Refl cur4 (RV0 FCo (RVCo (CoPro x0 x1 x2 x3) (supCoPro x0 x1 s2 s3) Refl))
reflectSynRule _ _ _ _ SCoNth _ _ eqIdx eqCon cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ eqSp0 cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FCo (RVCo (CoNth x0 x1) (supCoNth x0 s1) Refl))
reflectSynRule _ _ _ _ SCoArr _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 eqSp1 cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FCo (RVCo (CoArr ModeP x0 (CoRefl TMultMany) x1 x2) (supCoArr s0 s1 s2) Refl))
reflectSynRule _ _ _ _ SCoAll _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popKind cur1 of
                PopKindPi res -> res
                PopKindOk x1 _ s1 eqSp1 cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FCo (RVCo (CoAll ModeP x0 x1 x2) (supCoAll s0 s1 s2) Refl))
reflectSynRule _ _ _ _ SCosNil _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FCos (RVCos [] supCosNil Refl))
reflectSynRule _ _ _ _ SCosCons _ _ eqIdx eqCon cur0 =
    case popCo cur0 of
        PopCoPi res -> res
        PopCoOk x0 _ s0 eqSp0 cur1 ->
            case popCos cur1 of
                PopCosPi res -> res
                PopCosOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FCos (RVCos (x0 : x1) (supCosCons s0 s1) Refl))
reflectSynRule _ _ _ _ SRCoVar _ _ eqIdx eqCon cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FRCo (RVRCo (RCoVar x0) (supRCoVar x0) Refl))
reflectSynRule _ _ _ _ SRCoRefl _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FRCo (RVRCo (RCoRefl x0) (supRCoRefl s0) Refl))
reflectSynRule _ _ _ _ SRCoSym _ _ eqIdx eqCon cur0 =
    case popRCo cur0 of
        PopRCoPi res -> res
        PopRCoOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FRCo (RVRCo (RCoSym x0) (supRCoSym s0) Refl))
reflectSynRule _ _ _ _ SRCoTrans _ _ eqIdx eqCon cur0 =
    case popRCo cur0 of
        PopRCoPi res -> res
        PopRCoOk x0 _ s0 eqSp0 cur1 ->
            case popRCo cur1 of
                PopRCoPi res -> res
                PopRCoOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FRCo (RVRCo (RCoTrans x0 x1) (supRCoTrans s0 s1) Refl))
reflectSynRule _ _ _ _ SRCoSub _ _ eqIdx eqCon cur0 =
    case popCo cur0 of
        PopCoPi res -> res
        PopCoOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FRCo (RVRCo (RCoSub x0) (supRCoSub s0) Refl))
reflectSynRule _ _ _ _ SRCoNew _ _ eqIdx eqCon cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ eqSp0 cur1 ->
            case popTys cur1 of
                PopTysPi res -> res
                PopTysOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FRCo (RVRCo (RCoNew x0 x1) (supRCoNew x0 s1) Refl))
reflectSynRule _ _ _ _ SRCoArr _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popRCo cur1 of
                PopRCoPi res -> res
                PopRCoOk x1 _ s1 eqSp1 cur2 ->
                    case popRCo cur2 of
                        PopRCoPi res -> res
                        PopRCoOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FRCo (RVRCo (RCoArr ModeP x0 (CoRefl TMultMany) x1 x2) (supRCoArr s0 s1 s2) Refl))
reflectSynRule _ _ _ _ SRCoAll _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popKind cur1 of
                PopKindPi res -> res
                PopKindOk x1 _ s1 eqSp1 cur2 ->
                    case popRCo cur2 of
                        PopRCoPi res -> res
                        PopRCoOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FRCo (RVRCo (RCoAll ModeP x0 x1 x2) (supRCoAll s0 s1 s2) Refl))
reflectSynRule _ _ _ _ SRANom _ _ eqIdx eqCon cur0 =
    case popCo cur0 of
        PopCoPi res -> res
        PopCoOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FRArg (RVRArg (RANom x0) (supRANom s0) Refl))
reflectSynRule _ _ _ _ SRARep _ _ eqIdx eqCon cur0 =
    case popRCo cur0 of
        PopRCoPi res -> res
        PopRCoOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FRArg (RVRArg (RARep x0) (supRARep s0) Refl))
reflectSynRule _ _ _ _ SRAPhant _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FRArg (RVRArg (RAPhant x0 x1) (supRAPhant s0 s1) Refl))
reflectSynRule _ _ _ _ SRArgsNil _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FRArgs (RVRArgs [] supRArgsNil Refl))
reflectSynRule _ _ _ _ SRArgsCons _ _ eqIdx eqCon cur0 =
    case popRArg cur0 of
        PopRArgPi res -> res
        PopRArgOk x0 _ s0 eqSp0 cur1 ->
            case popRArgs cur1 of
                PopRArgsPi res -> res
                PopRArgsOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FRArgs (RVRArgs (x0 : x1) (supRArgsCons s0 s1) Refl))
reflectSynRule _ _ _ _ SEVar _ _ eqIdx eqCon cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FExpr (RVExpr (EVar x0) (supEVar x0) Refl))
reflectSynRule _ _ _ _ SEMatch _ _ eqIdx eqCon cur0 =
    case popMatchFlag cur0 of
        PopMatchFlagPi res -> res
        PopMatchFlagOk x0 _ eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FExpr (RVExpr (EMatch x0) (supEMatch x0) Refl))
reflectSynRule _ _ _ _ SELam _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FExpr (RVExpr (ELam ModeP TMultMany x0 x1) (supELam s0 s1) Refl))
reflectSynRule _ _ _ _ SELamR _ _ eqIdx eqCon cur0 =
    case popRetVis cur0 of
        PopRetVisPi res -> res
        PopRetVisOk x0 _ eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FExpr (RVExpr (ELamR ModeP x0 TMultMany x1 x2) (supELamR x0 s1 s2) Refl))
reflectSynRule _ _ _ _ SEApp _ _ eqIdx eqCon cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 eqSp0 cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FExpr (RVExpr (EApp x0 x1) (supEApp s0 s1) Refl))
reflectSynRule _ _ _ _ SETLam _ _ eqIdx eqCon cur0 =
    case popKind cur0 of
        PopKindPi res -> res
        PopKindOk x0 _ s0 eqSp0 cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FExpr (RVExpr (ETLam ModeP x0 x1) (supETLam s0 s1) Refl))
reflectSynRule _ _ _ _ SETApp _ _ eqIdx eqCon cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FExpr (RVExpr (ETApp x0 x1) (supETApp s0 s1) Refl))
reflectSynRule _ _ _ _ SECoLam _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FExpr (RVExpr (ECoLam x0 x1 x2) (supECoLam s0 s1 s2) Refl))
reflectSynRule _ _ _ _ SECoLamR _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FExpr (RVExpr (ECoLamR x0 x1 x2) (supECoLamR s0 s1 s2) Refl))
reflectSynRule _ _ _ _ SECoApp _ _ eqIdx eqCon cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 eqSp0 cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FExpr (RVExpr (ECoApp x0 x1) (supECoApp s0 s1) Refl))
reflectSynRule _ _ _ _ SECoAppR _ _ eqIdx eqCon cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 eqSp0 cur1 ->
            case popRCo cur1 of
                PopRCoPi res -> res
                PopRCoOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FExpr (RVExpr (ECoAppR x0 x1) (supECoAppR s0 s1) Refl))
reflectSynRule _ _ _ _ SECast _ _ eqIdx eqCon cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 eqSp0 cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FExpr (RVExpr (ECast x0 x1) (supECast s0 s1) Refl))
reflectSynRule _ _ _ _ SECastR _ _ eqIdx eqCon cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 eqSp0 cur1 ->
            case popRCo cur1 of
                PopRCoPi res -> res
                PopRCoOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FExpr (RVExpr (ECastR x0 x1) (supECastR s0 s1) Refl))
reflectSynRule _ _ _ _ SECon _ _ eqIdx eqCon cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ eqSp0 cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ eqSp1 cur2 ->
                    case popTys cur2 of
                        PopTysPi res -> res
                        PopTysOk x2 _ s2 eqSp2 cur3 ->
                            case popSlotTags cur3 of
                                PopSlotTagsPi res -> res
                                PopSlotTagsOk x3 _ eqSp3 cur4 ->
                                    case popTys cur4 of
                                        PopTysPi res -> res
                                        PopTysOk x4 _ s4 eqSp4 cur5 ->
                                            case popRArgs cur5 of
                                                PopRArgsPi res -> res
                                                PopRArgsOk x5 _ s5 eqSp5 cur6 ->
                                                    case popExprs cur6 of
                                                        PopExprsPi res -> res
                                                        PopExprsOk x6 _ s6 eqSp6 cur7 ->
                                                            case eqIdx of
                                                                Refl -> case eqCon of
                                                                    Refl -> case eqSp0 of
                                                                        Refl -> case eqSp1 of
                                                                            Refl -> case eqSp2 of
                                                                                Refl -> case eqSp3 of
                                                                                    Refl -> case eqSp4 of
                                                                                        Refl -> case eqSp5 of
                                                                                            Refl -> case eqSp6 of
                                                                                                Refl -> finishCursor NPCon Refl cur7 (RV0 FExpr (RVExpr (ECon x0 x1 x2 x3 x4 x5 x6) (supECon x0 x1 x3 s2 s4 s5 s6) Refl))
reflectSynRule _ _ _ _ SECase _ _ eqIdx eqCon cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case popExprs cur2 of
                        PopExprsPi res -> res
                        PopExprsOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FExpr (RVExpr (ECase TMultMany x0 x1 x2) (supECase s0 s1 s2) Refl))
reflectSynRule _ _ _ _ SECaseMatch _ _ eqIdx eqCon cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 eqSp2 cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 eqSp3 cur4 ->
                                    case eqIdx of
                                        Refl -> case eqCon of
                                            Refl -> case eqSp0 of
                                                Refl -> case eqSp1 of
                                                    Refl -> case eqSp2 of
                                                        Refl -> case eqSp3 of
                                                            Refl -> finishCursor NPCon Refl cur4 (RV0 FExpr (RVExpr (ECaseMatch x0 x1 x2 x3) (supECaseMatch s0 s1 s2 s3) Refl))
reflectSynRule _ _ _ _ SECaseR _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 eqSp1 cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 eqSp2 cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 eqSp3 cur4 ->
                                    case popExprs cur4 of
                                        PopExprsPi res -> res
                                        PopExprsOk x4 _ s4 eqSp4 cur5 ->
                                            case eqIdx of
                                                Refl -> case eqCon of
                                                    Refl -> case eqSp0 of
                                                        Refl -> case eqSp1 of
                                                            Refl -> case eqSp2 of
                                                                Refl -> case eqSp3 of
                                                                    Refl -> case eqSp4 of
                                                                        Refl -> finishCursor NPCon Refl cur5 (RV0 FExpr (RVExpr (ECaseR TMultMany x0 x1 x2 x3 x4) (supECaseR s0 s1 s2 s3 s4) Refl))
reflectSynRule _ _ _ _ SELet _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 eqSp1 cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FExpr (RVExpr (ELet TMultMany x0 x1 x2) (supELet s0 s1 s2) Refl))
reflectSynRule _ _ _ _ SEFix _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FExpr (RVExpr (EFix x0 x1) (supEFix s0 s1) Refl))
reflectSynRule _ _ _ _ SETy _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FExpr (RVExpr (ETy x0) (supETy s0) Refl))
reflectSynRule _ _ _ _ SEAbsurd _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FExpr (RVExpr (EAbsurd x0 x1) (supEAbsurd s0 s1) Refl))
reflectSynRule _ _ _ _ SExprsNil _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FExprs (RVExprs [] supExprsNil Refl))
reflectSynRule _ _ _ _ SExprsCons _ _ eqIdx eqCon cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 eqSp0 cur1 ->
            case popExprs cur1 of
                PopExprsPi res -> res
                PopExprsOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FExprs (RVExprs (x0 : x1) (supExprsCons s0 s1) Refl))
reflectSynRule _ _ _ _ SRepl _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popRArg cur1 of
                PopRArgPi res -> res
                PopRArgOk x1 _ s1 eqSp1 cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 eqSp2 cur3 ->
                            case eqIdx of
                                Refl -> case eqCon of
                                    Refl -> case eqSp0 of
                                        Refl -> case eqSp1 of
                                            Refl -> case eqSp2 of
                                                Refl -> finishCursor NPCon Refl cur3 (RV0 FRepl (RVRepl (Repl x0 x1 x2) (supRepl s0 s1 s2) Refl))
reflectSynRule _ _ _ _ SArgTy _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FArg (RVArg (ArgTy x0) (supArgTy s0) Refl))
reflectSynRule _ _ _ _ SArgCo _ _ eqIdx eqCon cur0 =
    case popCo cur0 of
        PopCoPi res -> res
        PopCoOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FArg (RVArg (ArgCo x0) (supArgCo s0) Refl))
reflectSynRule _ _ _ _ SArgsNil _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FArgs (RVArgs [] supArgsNil Refl))
reflectSynRule _ _ _ _ SArgsCons _ _ eqIdx eqCon cur0 =
    case popArg cur0 of
        PopArgPi res -> res
        PopArgOk x0 _ s0 eqSp0 cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FArgs (RVArgs (x0 : x1) (supArgsCons s0 s1) Refl))
reflectSynRule _ _ _ _ SEType _ _ eqIdx eqCon cur0 =
    case popKind cur0 of
        PopKindPi res -> res
        PopKindOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FEntry (RVEntry (EType x0) (supEType s0) Refl))
reflectSynRule _ _ _ _ SETerm _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FEntry (RVEntry (ETerm x0) (supETerm s0) Refl))
reflectSynRule _ _ _ _ SERet _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FEntry (RVEntry (ERet x0) (supERet s0) Refl))
reflectSynRule _ _ _ _ SECoer _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FEntry (RVEntry (ECoer x0 x1) (supECoer s0 s1) Refl))
reflectSynRule _ _ _ _ SECoerR _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FEntry (RVEntry (ECoerR x0 x1) (supECoerR s0 s1) Refl))
reflectSynRule _ _ _ _ SETypeR _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FEntry (RVEntry (ETypeR x0) (supETypeR s0) Refl))
reflectSynRule _ _ _ _ SCtxNil _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FCtx (RVCtx [] supCtxNil Refl))
reflectSynRule _ _ _ _ SCtxCons _ _ eqIdx eqCon cur0 =
    case popEntry cur0 of
        PopEntryPi res -> res
        PopEntryOk x0 _ s0 eqSp0 cur1 ->
            case popCtx cur1 of
                PopCtxPi res -> res
                PopCtxOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FCtx (RVCtx (x0 : x1) (supCtxCons s0 s1) Refl))
reflectSynRule _ _ _ _ SSEx _ _ eqIdx eqCon cur0 =
    case popKind cur0 of
        PopKindPi res -> res
        PopKindOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FSlot (RVSlot (SEx x0) (supSEx s0) Refl))
reflectSynRule _ _ _ _ SSEq _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FSlot (RVSlot (SEq (MkEqn x0 x1)) (supSEq s0 s1) Refl))
reflectSynRule _ _ _ _ SSEqR _ _ eqIdx eqCon cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FSlot (RVSlot (SEqR (MkEqn x0 x1)) (supSEqR s0 s1) Refl))
reflectSynRule _ _ _ _ SSField _ _ eqIdx eqCon cur0 =
    case popBool cur0 of
        PopBoolPi res -> res
        PopBoolOk m _ eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x0 _ s0 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> case revealBool m of
                                        Reveal False Refl -> finishCursor NPCon Refl cur2 (RV0 FSlot (RVSlot (SField TMultMany x0) (supSField False s0) Refl))
                                        Reveal True Refl -> finishCursor NPCon Refl cur2 (RV0 FSlot (RVSlot (SField TMultOne x0) (supSField True s0) Refl))
reflectSynRule _ _ _ _ SSlotsNil _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FSlots (RVSlots [] supSlotsNil Refl))
reflectSynRule _ _ _ _ SSlotsCons _ _ eqIdx eqCon cur0 =
    case popSlot cur0 of
        PopSlotPi res -> res
        PopSlotOk x0 _ s0 eqSp0 cur1 ->
            case popSlots cur1 of
                PopSlotsPi res -> res
                PopSlotsOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FSlots (RVSlots (x0 : x1) (supSlotsCons s0 s1) Refl))
reflectSynRule _ _ _ _ SMkCon _ _ eqIdx eqCon cur0 =
    case popSlots cur0 of
        PopSlotsPi res -> res
        PopSlotsOk x0 _ s0 eqSp0 cur1 ->
            case eqIdx of
                Refl -> case eqCon of
                    Refl -> case eqSp0 of
                        Refl -> finishCursor NPCon Refl cur1 (RV0 FCon (RVCon (MkCon x0) (supMkCon s0) Refl))
reflectSynRule _ _ _ _ SConsNil _ _ eqIdx eqCon cur0 =
    case eqIdx of
        Refl -> case eqCon of
            Refl -> finishCursor NPCon Refl cur0 (RV0 FCons (RVCons [] supConsNil Refl))
reflectSynRule _ _ _ _ SConsCons _ _ eqIdx eqCon cur0 =
    case popCon cur0 of
        PopConPi res -> res
        PopConOk x0 _ s0 eqSp0 cur1 ->
            case popCons cur1 of
                PopConsPi res -> res
                PopConsOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FCons (RVCons (x0 : x1) (supConsCons s0 s1) Refl))
reflectSynRule _ _ _ _ SMkDecl _ _ eqIdx eqCon cur0 =
    case popKinds cur0 of
        PopKindsPi res -> res
        PopKindsOk x0 _ s0 eqSp0 cur1 ->
            case popCons cur1 of
                PopConsPi res -> res
                PopConsOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FDecl (RVDecl (MkDecl x0 x1) (supMkDecl s0 s1) Refl))
reflectSynRule _ _ _ _ SMkNewDecl _ _ eqIdx eqCon cur0 =
    case popKinds cur0 of
        PopKindsPi res -> res
        PopKindsOk x0 _ s0 eqSp0 cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 eqSp1 cur2 ->
                    case eqIdx of
                        Refl -> case eqCon of
                            Refl -> case eqSp0 of
                                Refl -> case eqSp1 of
                                    Refl -> finishCursor NPCon Refl cur2 (RV0 FDecl (RVDecl (MkNewDecl x0 x1) (supMkNewDecl s0 s1) Refl))

--------------------------------------------------------------------------------
-- Part 2: Reflection of all relational meta-operation rules
--------------------------------------------------------------------------------

-- | Reflect any relational meta-operation rule in 'coreSig' to an exact '(:~:)' proof.
reflectMetaRule ::
    foreach (sig :: Sig) (n :: Nat) (tape :: List DagSlot) (r :: MetaRule) (spine :: DagObj) (finalSpine :: DagObj) (outFam :: DagFam) ->
    CheckCursor sig n tape (metaRuleFam r) [] spine finalSpine outFam ->
    ReflectedEntryRes sig n tape finalSpine outFam
reflectMetaRule _ _ _ MShiftVarZero _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FShiftVar (RVShiftVar Zero x0 (Succ x0) Refl))
reflectMetaRule _ _ _ MShiftVarSuccZero _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FShiftVar (RVShiftVar (Succ x0) Zero Zero Refl))
reflectMetaRule _ _ _ MShiftVarSuccSucc _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popShiftVar x0 x1 x2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftVar (RVShiftVar (Succ x0) (Succ x1) (Succ x2) Refl))
reflectMetaRule _ _ _ MThickZeroZero _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV3 FThick (RVThick Zero Zero Nothing Refl))
reflectMetaRule _ _ _ MThickZeroSucc _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FThick (RVThick Zero (Succ x0) (Just x0) Refl))
reflectMetaRule _ _ _ MThickSuccZero _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FThick (RVThick (Succ x0) Zero (Just Zero) Refl))
reflectMetaRule _ _ _ MThickSuccSuccJust _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popThick x0 x1 (Just x2) Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FThick (RVThick (Succ x0) (Succ x1) (Just (Succ x2)) Refl))
reflectMetaRule _ _ _ MThickSuccSuccNothing _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popThick x0 x1 Nothing Refl cur2 of
                        PopPremPi res -> res
                        PopPremOk _ _ peq0 cur3 ->
                            case peq0 of
                                Refl ->
                                    finishCursor NPApp Refl cur3 (RV3 FThick (RVThick (Succ x0) (Succ x1) Nothing Refl))
reflectMetaRule _ _ _ MShiftKindType _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FShiftKind (RVShiftKind x0 KType KType Refl))
reflectMetaRule _ _ _ MShiftKindTy _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popShiftTy x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftKind (RVShiftKind x0 (KTy x1) (KTy x2) Refl))
reflectMetaRule _ _ _ MShiftKindFun _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            case popKind cur3 of
                                PopKindPi res -> res
                                PopKindOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popKind cur5 of
                                                PopKindPi res -> res
                                                PopKindOk x5 _ s5 _ cur6 ->
                                                    case popKind cur6 of
                                                        PopKindPi res -> res
                                                        PopKindOk x6 _ s6 _ cur7 ->
                                                            case popShiftTy x0 x1 x4 s1 s4 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq0 cur8 ->
                                                                    case popShiftKind x0 x2 x5 s2 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq1 cur9 ->
                                                                            case popShiftKind (Succ x0) x3 x6 s3 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq2 cur10 ->
                                                                                    case peq0 of
                                                                                        Refl ->
                                                                                            case peq1 of
                                                                                                Refl ->
                                                                                                    case peq2 of
                                                                                                        Refl ->
                                                                                                            finishCursor NPApp Refl cur10 (RV3 FShiftKind (RVShiftKind x0 (KFun x1 x2 x3) (KFun x4 x5 x6) Refl))
reflectMetaRule _ _ _ MShiftTyMatchability _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FShiftTy (RVShiftTy x0 TMatchability TMatchability Refl))
reflectMetaRule _ _ _ MShiftTyVar _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popShiftVar x0 x1 x2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftTy (RVShiftTy x0 (TVar x1) (TVar x2) Refl))
reflectMetaRule _ _ _ MShiftTyArr _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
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
                                                            case popShiftTy x0 x1 x4 s1 s4 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq0 cur8 ->
                                                                    case popShiftTy x0 x2 x5 s2 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq1 cur9 ->
                                                                            case popShiftTy x0 x3 x6 s3 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq2 cur10 ->
                                                                                    case peq0 of
                                                                                        Refl ->
                                                                                            case peq1 of
                                                                                                Refl ->
                                                                                                    case peq2 of
                                                                                                        Refl ->
                                                                                                            finishCursor NPApp Refl cur10 (RV3 FShiftTy (RVShiftTy x0 (TArr ModeP x1 TMultMany x2 x3) (TArr ModeP x4 TMultMany x5 x6) Refl))
reflectMetaRule _ _ _ MShiftTyAll _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popKind cur5 of
                                                PopKindPi res -> res
                                                PopKindOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popShiftTy x0 x1 x4 s1 s4 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq0 cur8 ->
                                                                    case popShiftKind x0 x2 x5 s2 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq1 cur9 ->
                                                                            case popShiftTy (Succ x0) x3 x6 s3 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq2 cur10 ->
                                                                                    case peq0 of
                                                                                        Refl ->
                                                                                            case peq1 of
                                                                                                Refl ->
                                                                                                    case peq2 of
                                                                                                        Refl ->
                                                                                                            finishCursor NPApp Refl cur10 (RV3 FShiftTy (RVShiftTy x0 (TAll ModeP x1 x2 x3) (TAll ModeP x4 x5 x6) Refl))
reflectMetaRule _ _ _ MShiftTyPi _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRetVis cur1 of
                PopRetVisPi res -> res
                PopRetVisOk x1 _ _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popShiftTy x0 x2 x4 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popShiftTy (Succ x0) x3 x5 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV3 FShiftTy (RVShiftTy x0 (TPi ModeP x1 TMultMany x2 x3) (TPi ModeP x1 TMultMany x4 x5) Refl))
reflectMetaRule _ _ _ MShiftTyCoArr _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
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
                                                            case popShiftTy x0 x1 x4 s1 s4 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq0 cur8 ->
                                                                    case popShiftTy x0 x2 x5 s2 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq1 cur9 ->
                                                                            case popShiftTy (Succ x0) x3 x6 s3 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq2 cur10 ->
                                                                                    case peq0 of
                                                                                        Refl ->
                                                                                            case peq1 of
                                                                                                Refl ->
                                                                                                    case peq2 of
                                                                                                        Refl ->
                                                                                                            finishCursor NPApp Refl cur10 (RV3 FShiftTy (RVShiftTy x0 (TCoArr x1 x2 x3) (TCoArr x4 x5 x6) Refl))
reflectMetaRule _ _ _ MShiftTyCoArrR _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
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
                                                            case popShiftTy x0 x1 x4 s1 s4 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq0 cur8 ->
                                                                    case popShiftTy x0 x2 x5 s2 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq1 cur9 ->
                                                                            case popShiftTy (Succ x0) x3 x6 s3 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq2 cur10 ->
                                                                                    case peq0 of
                                                                                        Refl ->
                                                                                            case peq1 of
                                                                                                Refl ->
                                                                                                    case peq2 of
                                                                                                        Refl ->
                                                                                                            finishCursor NPApp Refl cur10 (RV3 FShiftTy (RVShiftTy x0 (TCoArrR x1 x2 x3) (TCoArrR x4 x5 x6) Refl))
reflectMetaRule _ _ _ MShiftTyCon _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV3 FShiftTy (RVShiftTy x0 (TCon x1) (TCon x1) Refl))
reflectMetaRule _ _ _ MShiftTyApp _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popShiftTy x0 x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popShiftTy x0 x2 x4 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV3 FShiftTy (RVShiftTy x0 (TApp x1 x2) (TApp x3 x4) Refl))
reflectMetaRule _ _ _ MShiftTyPro _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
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
                                            case popTys cur5 of
                                                PopTysPi res -> res
                                                PopTysOk x5 _ s5 _ cur6 ->
                                                    case popTys cur6 of
                                                        PopTysPi res -> res
                                                        PopTysOk x6 _ s6 _ cur7 ->
                                                            case popShiftTys x0 x3 x5 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq0 cur8 ->
                                                                    case popShiftTys x0 x4 x6 s4 s6 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq1 cur9 ->
                                                                            case peq0 of
                                                                                Refl ->
                                                                                    case peq1 of
                                                                                        Refl ->
                                                                                            finishCursor NPApp Refl cur9 (RV3 FShiftTy (RVShiftTy x0 (TPro x1 x2 x3 x4) (TPro x1 x2 x5 x6) Refl))
reflectMetaRule _ _ _ MShiftTyTm _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popShiftE x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftTy (RVShiftTy x0 (TTm x1) (TTm x2) Refl))
reflectMetaRule _ _ _ MShiftTysNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FShiftTys (RVShiftTys x0 [] [] Refl))
reflectMetaRule _ _ _ MShiftTysCons _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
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
                                            case popShiftTy x0 x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popShiftTys x0 x2 x4 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV3 FShiftTys (RVShiftTys x0 (x1 : x2) (x3 : x4) Refl))
reflectMetaRule _ _ _ MShiftCoVar _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popShiftVar x0 x1 x2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftCo (RVShiftCo x0 (CoVar x1) (CoVar x2) Refl))
reflectMetaRule _ _ _ MShiftCoRefl _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popShiftTy x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftCo (RVShiftCo x0 (CoRefl x1) (CoRefl x2) Refl))
reflectMetaRule _ _ _ MShiftCoSym _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popShiftCo x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftCo (RVShiftCo x0 (CoSym x1) (CoSym x2) Refl))
reflectMetaRule _ _ _ MShiftCoTrans _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popCo cur3 of
                                PopCoPi res -> res
                                PopCoOk x3 _ s3 _ cur4 ->
                                    case popCo cur4 of
                                        PopCoPi res -> res
                                        PopCoOk x4 _ s4 _ cur5 ->
                                            case popShiftCo x0 x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popShiftCo x0 x2 x4 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV3 FShiftCo (RVShiftCo x0 (CoTrans x1 x2) (CoTrans x3 x4) Refl))
reflectMetaRule _ _ _ MShiftCoCon _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popCos cur2 of
                        PopCosPi res -> res
                        PopCosOk x2 _ s2 _ cur3 ->
                            case popCos cur3 of
                                PopCosPi res -> res
                                PopCosOk x3 _ s3 _ cur4 ->
                                    case popShiftCos x0 x2 x3 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV3 FShiftCo (RVShiftCo x0 (CoCon x1 x2) (CoCon x1 x3) Refl))
reflectMetaRule _ _ _ MShiftCoApp _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popCo cur3 of
                                PopCoPi res -> res
                                PopCoOk x3 _ s3 _ cur4 ->
                                    case popCo cur4 of
                                        PopCoPi res -> res
                                        PopCoOk x4 _ s4 _ cur5 ->
                                            case popShiftCo x0 x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popShiftCo x0 x2 x4 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV3 FShiftCo (RVShiftCo x0 (CoApp x1 x2) (CoApp x3 x4) Refl))
reflectMetaRule _ _ _ MShiftCoPro _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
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
                                                    case popCos cur6 of
                                                        PopCosPi res -> res
                                                        PopCosOk x6 _ s6 _ cur7 ->
                                                            case popShiftTys x0 x3 x5 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq0 cur8 ->
                                                                    case popShiftCos x0 x4 x6 s4 s6 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq1 cur9 ->
                                                                            case peq0 of
                                                                                Refl ->
                                                                                    case peq1 of
                                                                                        Refl ->
                                                                                            finishCursor NPApp Refl cur9 (RV3 FShiftCo (RVShiftCo x0 (CoPro x1 x2 x3 x4) (CoPro x1 x2 x5 x6) Refl))
reflectMetaRule _ _ _ MShiftCoNth _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popCo cur3 of
                                PopCoPi res -> res
                                PopCoOk x3 _ s3 _ cur4 ->
                                    case popShiftCo x0 x2 x3 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV3 FShiftCo (RVShiftCo x0 (CoNth x1 x2) (CoNth x1 x3) Refl))
reflectMetaRule _ _ _ MShiftCoArr _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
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
                                            case popCo cur5 of
                                                PopCoPi res -> res
                                                PopCoOk x5 _ s5 _ cur6 ->
                                                    case popCo cur6 of
                                                        PopCoPi res -> res
                                                        PopCoOk x6 _ s6 _ cur7 ->
                                                            case popShiftTy x0 x1 x4 s1 s4 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq0 cur8 ->
                                                                    case popShiftCo x0 x2 x5 s2 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq1 cur9 ->
                                                                            case popShiftCo x0 x3 x6 s3 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq2 cur10 ->
                                                                                    case peq0 of
                                                                                        Refl ->
                                                                                            case peq1 of
                                                                                                Refl ->
                                                                                                    case peq2 of
                                                                                                        Refl ->
                                                                                                            finishCursor NPApp Refl cur10 (RV3 FShiftCo (RVShiftCo x0 (CoArr ModeP x1 (CoRefl TMultMany) x2 x3) (CoArr ModeP x4 (CoRefl TMultMany) x5 x6) Refl))
reflectMetaRule _ _ _ MShiftCoAll _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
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
                                            case popKind cur5 of
                                                PopKindPi res -> res
                                                PopKindOk x5 _ s5 _ cur6 ->
                                                    case popCo cur6 of
                                                        PopCoPi res -> res
                                                        PopCoOk x6 _ s6 _ cur7 ->
                                                            case popShiftTy x0 x1 x4 s1 s4 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq0 cur8 ->
                                                                    case popShiftKind x0 x2 x5 s2 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq1 cur9 ->
                                                                            case popShiftCo (Succ x0) x3 x6 s3 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq2 cur10 ->
                                                                                    case peq0 of
                                                                                        Refl ->
                                                                                            case peq1 of
                                                                                                Refl ->
                                                                                                    case peq2 of
                                                                                                        Refl ->
                                                                                                            finishCursor NPApp Refl cur10 (RV3 FShiftCo (RVShiftCo x0 (CoAll ModeP x1 x2 x3) (CoAll ModeP x4 x5 x6) Refl))
reflectMetaRule _ _ _ MShiftCosNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FShiftCos (RVShiftCos x0 [] [] Refl))
reflectMetaRule _ _ _ MShiftCosCons _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    case popCos cur2 of
                        PopCosPi res -> res
                        PopCosOk x2 _ s2 _ cur3 ->
                            case popCo cur3 of
                                PopCoPi res -> res
                                PopCoOk x3 _ s3 _ cur4 ->
                                    case popCos cur4 of
                                        PopCosPi res -> res
                                        PopCosOk x4 _ s4 _ cur5 ->
                                            case popShiftCo x0 x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popShiftCos x0 x2 x4 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV3 FShiftCos (RVShiftCos x0 (x1 : x2) (x3 : x4) Refl))
reflectMetaRule _ _ _ MShiftRCoVar _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popShiftVar x0 x1 x2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftRCo (RVShiftRCo x0 (RCoVar x1) (RCoVar x2) Refl))
reflectMetaRule _ _ _ MShiftRCoRefl _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popShiftTy x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftRCo (RVShiftRCo x0 (RCoRefl x1) (RCoRefl x2) Refl))
reflectMetaRule _ _ _ MShiftRCoSym _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRCo cur1 of
                PopRCoPi res -> res
                PopRCoOk x1 _ s1 _ cur2 ->
                    case popRCo cur2 of
                        PopRCoPi res -> res
                        PopRCoOk x2 _ s2 _ cur3 ->
                            case popShiftRCo x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftRCo (RVShiftRCo x0 (RCoSym x1) (RCoSym x2) Refl))
reflectMetaRule _ _ _ MShiftRCoTrans _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRCo cur1 of
                PopRCoPi res -> res
                PopRCoOk x1 _ s1 _ cur2 ->
                    case popRCo cur2 of
                        PopRCoPi res -> res
                        PopRCoOk x2 _ s2 _ cur3 ->
                            case popRCo cur3 of
                                PopRCoPi res -> res
                                PopRCoOk x3 _ s3 _ cur4 ->
                                    case popRCo cur4 of
                                        PopRCoPi res -> res
                                        PopRCoOk x4 _ s4 _ cur5 ->
                                            case popShiftRCo x0 x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popShiftRCo x0 x2 x4 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV3 FShiftRCo (RVShiftRCo x0 (RCoTrans x1 x2) (RCoTrans x3 x4) Refl))
reflectMetaRule _ _ _ MShiftRCoSub _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popShiftCo x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftRCo (RVShiftRCo x0 (RCoSub x1) (RCoSub x2) Refl))
reflectMetaRule _ _ _ MShiftRCoNew _ _ _ cur0 =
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
                                    case popShiftTys x0 x2 x3 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV3 FShiftRCo (RVShiftRCo x0 (RCoNew x1 x2) (RCoNew x1 x3) Refl))
reflectMetaRule _ _ _ MShiftRCoArr _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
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
                                            case popRCo cur5 of
                                                PopRCoPi res -> res
                                                PopRCoOk x5 _ s5 _ cur6 ->
                                                    case popRCo cur6 of
                                                        PopRCoPi res -> res
                                                        PopRCoOk x6 _ s6 _ cur7 ->
                                                            case popShiftTy x0 x1 x4 s1 s4 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq0 cur8 ->
                                                                    case popShiftRCo x0 x2 x5 s2 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq1 cur9 ->
                                                                            case popShiftRCo x0 x3 x6 s3 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq2 cur10 ->
                                                                                    case peq0 of
                                                                                        Refl ->
                                                                                            case peq1 of
                                                                                                Refl ->
                                                                                                    case peq2 of
                                                                                                        Refl ->
                                                                                                            finishCursor NPApp Refl cur10 (RV3 FShiftRCo (RVShiftRCo x0 (RCoArr ModeP x1 (CoRefl TMultMany) x2 x3) (RCoArr ModeP x4 (CoRefl TMultMany) x5 x6) Refl))
reflectMetaRule _ _ _ MShiftRCoAll _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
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
                                            case popKind cur5 of
                                                PopKindPi res -> res
                                                PopKindOk x5 _ s5 _ cur6 ->
                                                    case popRCo cur6 of
                                                        PopRCoPi res -> res
                                                        PopRCoOk x6 _ s6 _ cur7 ->
                                                            case popShiftTy x0 x1 x4 s1 s4 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq0 cur8 ->
                                                                    case popShiftKind x0 x2 x5 s2 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq1 cur9 ->
                                                                            case popShiftRCo (Succ x0) x3 x6 s3 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq2 cur10 ->
                                                                                    case peq0 of
                                                                                        Refl ->
                                                                                            case peq1 of
                                                                                                Refl ->
                                                                                                    case peq2 of
                                                                                                        Refl ->
                                                                                                            finishCursor NPApp Refl cur10 (RV3 FShiftRCo (RVShiftRCo x0 (RCoAll ModeP x1 x2 x3) (RCoAll ModeP x4 x5 x6) Refl))
reflectMetaRule _ _ _ MShiftRArgNom _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popShiftCo x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftRArg (RVShiftRArg x0 (RANom x1) (RANom x2) Refl))
reflectMetaRule _ _ _ MShiftRArgRep _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRCo cur1 of
                PopRCoPi res -> res
                PopRCoOk x1 _ s1 _ cur2 ->
                    case popRCo cur2 of
                        PopRCoPi res -> res
                        PopRCoOk x2 _ s2 _ cur3 ->
                            case popShiftRCo x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftRArg (RVShiftRArg x0 (RARep x1) (RARep x2) Refl))
reflectMetaRule _ _ _ MShiftRArgPhant _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popShiftTy x0 x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popShiftTy x0 x2 x4 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV3 FShiftRArg (RVShiftRArg x0 (RAPhant x1 x2) (RAPhant x3 x4) Refl))
reflectMetaRule _ _ _ MShiftRArgsNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FShiftRArgs (RVShiftRArgs x0 [] [] Refl))
reflectMetaRule _ _ _ MShiftRArgsCons _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRArg cur1 of
                PopRArgPi res -> res
                PopRArgOk x1 _ s1 _ cur2 ->
                    case popRArgs cur2 of
                        PopRArgsPi res -> res
                        PopRArgsOk x2 _ s2 _ cur3 ->
                            case popRArg cur3 of
                                PopRArgPi res -> res
                                PopRArgOk x3 _ s3 _ cur4 ->
                                    case popRArgs cur4 of
                                        PopRArgsPi res -> res
                                        PopRArgsOk x4 _ s4 _ cur5 ->
                                            case popShiftRArg x0 x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popShiftRArgs x0 x2 x4 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV3 FShiftRArgs (RVShiftRArgs x0 (x1 : x2) (x3 : x4) Refl))
reflectMetaRule _ _ _ MShiftEMatch _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popMatchFlag cur1 of
                PopMatchFlagPi res -> res
                PopMatchFlagOk x1 _ _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV3 FShiftE (RVShiftE x0 (EMatch x1) (EMatch x1) Refl))
reflectMetaRule _ _ _ MShiftEVar _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popShiftVar x0 x1 x2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftE (RVShiftE x0 (EVar x1) (EVar x2) Refl))
reflectMetaRule _ _ _ MShiftEApp _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    case popExpr cur4 of
                                        PopExprPi res -> res
                                        PopExprOk x4 _ s4 _ cur5 ->
                                            case popShiftE x0 x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popShiftE x0 x2 x4 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV3 FShiftE (RVShiftE x0 (EApp x1 x2) (EApp x3 x4) Refl))
reflectMetaRule _ _ _ MShiftETApp _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popShiftE x0 x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popShiftTy x0 x2 x4 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV3 FShiftE (RVShiftE x0 (ETApp x1 x2) (ETApp x3 x4) Refl))
reflectMetaRule _ _ _ MShiftECon _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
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
                                                                    case popTys cur8 of
                                                                        PopTysPi res -> res
                                                                        PopTysOk x8 _ s8 _ cur9 ->
                                                                            case popTys cur9 of
                                                                                PopTysPi res -> res
                                                                                PopTysOk x9 _ s9 _ cur10 ->
                                                                                    case popRArgs cur10 of
                                                                                        PopRArgsPi res -> res
                                                                                        PopRArgsOk x10 _ s10 _ cur11 ->
                                                                                            case popExprs cur11 of
                                                                                                PopExprsPi res -> res
                                                                                                PopExprsOk x11 _ s11 _ cur12 ->
                                                                                                    case popShiftTys x0 x3 x8 s3 s8 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq0 cur13 ->
                                                                                                            case popShiftTys x0 x5 x9 s5 s9 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ peq1 cur14 ->
                                                                                                                    case popShiftRArgs x0 x6 x10 s6 s10 Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ peq2 cur15 ->
                                                                                                                            case popShiftEs x0 x7 x11 s7 s11 Refl cur15 of
                                                                                                                                PopPremPi res -> res
                                                                                                                                PopPremOk _ _ peq3 cur16 ->
                                                                                                                                    case peq0 of
                                                                                                                                        Refl ->
                                                                                                                                            case peq1 of
                                                                                                                                                Refl ->
                                                                                                                                                    case peq2 of
                                                                                                                                                        Refl ->
                                                                                                                                                            case peq3 of
                                                                                                                                                                Refl ->
                                                                                                                                                                    finishCursor NPApp Refl cur16 (RV3 FShiftE (RVShiftE x0 (ECon x1 x2 x3 x4 x5 x6 x7) (ECon x1 x2 x8 x4 x9 x10 x11) Refl))
reflectMetaRule _ _ _ MShiftETy _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popShiftTy x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftE (RVShiftE x0 (ETy x1) (ETy x2) Refl))
reflectMetaRule _ _ _ MShiftEsNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FShiftEs (RVShiftEs x0 [] [] Refl))
reflectMetaRule _ _ _ MShiftEsCons _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popExprs cur2 of
                        PopExprsPi res -> res
                        PopExprsOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    case popExprs cur4 of
                                        PopExprsPi res -> res
                                        PopExprsOk x4 _ s4 _ cur5 ->
                                            case popShiftE x0 x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popShiftEs x0 x2 x4 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV3 FShiftEs (RVShiftEs x0 (x1 : x2) (x3 : x4) Refl))
reflectMetaRule _ _ _ MShiftRepl _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popRArg cur2 of
                        PopRArgPi res -> res
                        PopRArgOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popRArg cur5 of
                                                PopRArgPi res -> res
                                                PopRArgOk x5 _ s5 _ cur6 ->
                                                    case popExpr cur6 of
                                                        PopExprPi res -> res
                                                        PopExprOk x6 _ s6 _ cur7 ->
                                                            case popShiftTy x0 x1 x4 s1 s4 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq0 cur8 ->
                                                                    case popShiftRArg x0 x2 x5 s2 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq1 cur9 ->
                                                                            case popShiftE x0 x3 x6 s3 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq2 cur10 ->
                                                                                    case peq0 of
                                                                                        Refl ->
                                                                                            case peq1 of
                                                                                                Refl ->
                                                                                                    case peq2 of
                                                                                                        Refl ->
                                                                                                            finishCursor NPApp Refl cur10 (RV3 FShiftRepl (RVShiftRepl x0 (Repl x1 x2 x3) (Repl x4 x5 x6) Refl))
reflectMetaRule _ _ _ MShiftArgTy _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popShiftTy x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftArg (RVShiftArg x0 (ArgTy x1) (ArgTy x2) Refl))
reflectMetaRule _ _ _ MShiftArgCo _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popShiftCo x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftArg (RVShiftArg x0 (ArgCo x1) (ArgCo x2) Refl))
reflectMetaRule _ _ _ MShiftArgsNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FShiftArgs (RVShiftArgs x0 [] [] Refl))
reflectMetaRule _ _ _ MShiftArgsCons _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArg cur1 of
                PopArgPi res -> res
                PopArgOk x1 _ s1 _ cur2 ->
                    case popArgs cur2 of
                        PopArgsPi res -> res
                        PopArgsOk x2 _ s2 _ cur3 ->
                            case popArg cur3 of
                                PopArgPi res -> res
                                PopArgOk x3 _ s3 _ cur4 ->
                                    case popArgs cur4 of
                                        PopArgsPi res -> res
                                        PopArgsOk x4 _ s4 _ cur5 ->
                                            case popShiftArg x0 x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popShiftArgs x0 x2 x4 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV3 FShiftArgs (RVShiftArgs x0 (x1 : x2) (x3 : x4) Refl))
reflectMetaRule _ _ _ MShiftEntryType _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popKind cur1 of
                PopKindPi res -> res
                PopKindOk x1 _ s1 _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            case popShiftKind x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftEntry (RVShiftEntry x0 (EType x1) (EType x2) Refl))
reflectMetaRule _ _ _ MShiftEntryTerm _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popShiftTy x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftEntry (RVShiftEntry x0 (ETerm x1) (ETerm x2) Refl))
reflectMetaRule _ _ _ MShiftEntryRet _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popShiftTy x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftEntry (RVShiftEntry x0 (ERet x1) (ERet x2) Refl))
reflectMetaRule _ _ _ MShiftEntryCoer _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popShiftTy x0 x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popShiftTy x0 x2 x4 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV3 FShiftEntry (RVShiftEntry x0 (ECoer x1 x2) (ECoer x3 x4) Refl))
reflectMetaRule _ _ _ MShiftEntryCoerR _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popShiftTy x0 x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popShiftTy x0 x2 x4 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV3 FShiftEntry (RVShiftEntry x0 (ECoerR x1 x2) (ECoerR x3 x4) Refl))
reflectMetaRule _ _ _ MShiftEntryTypeR _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popShiftTy x0 x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FShiftEntry (RVShiftEntry x0 (ETypeR x1) (ETypeR x2) Refl))
reflectMetaRule _ _ _ MSubstVarJust _ _ _ cur0 =
    case popRepl cur0 of
        PopReplPi res -> res
        PopReplOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV3 FSubstVar (RVSubstVar x0 (Just x1) (TVar x1) Refl))
reflectMetaRule _ _ _ MSubstVarNothing _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popRArg cur1 of
                PopRArgPi res -> res
                PopRArgOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV3 FSubstVar (RVSubstVar (Repl x0 x1 x2) Nothing x0 Refl))
reflectMetaRule _ _ _ MSubstKindType _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FSubstKind (RVSubstKind x0 x1 KType KType Refl))
reflectMetaRule _ _ _ MSubstKindTy _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popSubstTy x0 x1 x2 x3 s1 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV4 FSubstKind (RVSubstKind x0 x1 (KTy x2) (KTy x3) Refl))
reflectMetaRule _ _ _ MSubstKindFun _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popRepl cur2 of
                        PopReplPi res -> res
                        PopReplOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popKind cur4 of
                                        PopKindPi res -> res
                                        PopKindOk x4 _ s4 _ cur5 ->
                                            case popKind cur5 of
                                                PopKindPi res -> res
                                                PopKindOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popKind cur7 of
                                                                PopKindPi res -> res
                                                                PopKindOk x7 _ s7 _ cur8 ->
                                                                    case popKind cur8 of
                                                                        PopKindPi res -> res
                                                                        PopKindOk x8 _ s8 _ cur9 ->
                                                                            case popShiftRepl Zero x1 x2 s1 s2 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popSubstTy x0 x1 x3 x6 s1 s3 s6 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case popSubstKind x0 x1 x4 x7 s1 s4 s7 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq2 cur12 ->
                                                                                                    case popSubstKind (Succ x0) x2 x5 x8 s2 s5 s8 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq3 cur13 ->
                                                                                                            case peq0 of
                                                                                                                Refl ->
                                                                                                                    case peq1 of
                                                                                                                        Refl ->
                                                                                                                            case peq2 of
                                                                                                                                Refl ->
                                                                                                                                    case peq3 of
                                                                                                                                        Refl ->
                                                                                                                                            finishCursor NPApp Refl cur13 (RV4 FSubstKind (RVSubstKind x0 x1 (KFun x3 x4 x5) (KFun x6 x7 x8) Refl))
reflectMetaRule _ _ _ MSubstTyMatchability _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FSubstTy (RVSubstTy x0 x1 TMatchability TMatchability Refl))
reflectMetaRule _ _ _ MSubstTyVar _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popMayNat cur3 of
                                PopMayNatPi res -> res
                                PopMayNatOk x3 _ _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popThick x0 x2 x3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popSubstVar x1 x3 x4 s1 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV4 FSubstTy (RVSubstTy x0 x1 (TVar x2) x4 Refl))
reflectMetaRule _ _ _ MSubstTyArr _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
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
                                                            case popTy cur7 of
                                                                PopTyPi res -> res
                                                                PopTyOk x7 _ s7 _ cur8 ->
                                                                    case popSubstTy x0 x1 x2 x5 s1 s2 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq0 cur9 ->
                                                                            case popSubstTy x0 x1 x3 x6 s1 s3 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq1 cur10 ->
                                                                                    case popSubstTy x0 x1 x4 x7 s1 s4 s7 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq2 cur11 ->
                                                                                            case peq0 of
                                                                                                Refl ->
                                                                                                    case peq1 of
                                                                                                        Refl ->
                                                                                                            case peq2 of
                                                                                                                Refl ->
                                                                                                                    finishCursor NPApp Refl cur11 (RV4 FSubstTy (RVSubstTy x0 x1 (TArr ModeP x2 TMultMany x3 x4) (TArr ModeP x5 TMultMany x6 x7) Refl))
reflectMetaRule _ _ _ MSubstTyAll _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popRepl cur2 of
                        PopReplPi res -> res
                        PopReplOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popKind cur4 of
                                        PopKindPi res -> res
                                        PopKindOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popKind cur7 of
                                                                PopKindPi res -> res
                                                                PopKindOk x7 _ s7 _ cur8 ->
                                                                    case popTy cur8 of
                                                                        PopTyPi res -> res
                                                                        PopTyOk x8 _ s8 _ cur9 ->
                                                                            case popShiftRepl Zero x1 x2 s1 s2 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popSubstTy x0 x1 x3 x6 s1 s3 s6 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case popSubstKind x0 x1 x4 x7 s1 s4 s7 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq2 cur12 ->
                                                                                                    case popSubstTy (Succ x0) x2 x5 x8 s2 s5 s8 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq3 cur13 ->
                                                                                                            case peq0 of
                                                                                                                Refl ->
                                                                                                                    case peq1 of
                                                                                                                        Refl ->
                                                                                                                            case peq2 of
                                                                                                                                Refl ->
                                                                                                                                    case peq3 of
                                                                                                                                        Refl ->
                                                                                                                                            finishCursor NPApp Refl cur13 (RV4 FSubstTy (RVSubstTy x0 x1 (TAll ModeP x3 x4 x5) (TAll ModeP x6 x7 x8) Refl))
reflectMetaRule _ _ _ MSubstTyPi _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popRepl cur2 of
                        PopReplPi res -> res
                        PopReplOk x2 _ s2 _ cur3 ->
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
                                                                    case popShiftRepl Zero x1 x2 s1 s2 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq0 cur9 ->
                                                                            case popSubstTy x0 x1 x4 x6 s1 s4 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq1 cur10 ->
                                                                                    case popSubstTy (Succ x0) x2 x5 x7 s2 s5 s7 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq2 cur11 ->
                                                                                            case peq0 of
                                                                                                Refl ->
                                                                                                    case peq1 of
                                                                                                        Refl ->
                                                                                                            case peq2 of
                                                                                                                Refl ->
                                                                                                                    finishCursor NPApp Refl cur11 (RV4 FSubstTy (RVSubstTy x0 x1 (TPi ModeP x3 TMultMany x4 x5) (TPi ModeP x3 TMultMany x6 x7) Refl))
reflectMetaRule _ _ _ MSubstTyCoArr _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popRepl cur2 of
                        PopReplPi res -> res
                        PopReplOk x2 _ s2 _ cur3 ->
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
                                                            case popTy cur7 of
                                                                PopTyPi res -> res
                                                                PopTyOk x7 _ s7 _ cur8 ->
                                                                    case popTy cur8 of
                                                                        PopTyPi res -> res
                                                                        PopTyOk x8 _ s8 _ cur9 ->
                                                                            case popShiftRepl Zero x1 x2 s1 s2 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popSubstTy x0 x1 x3 x6 s1 s3 s6 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case popSubstTy x0 x1 x4 x7 s1 s4 s7 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq2 cur12 ->
                                                                                                    case popSubstTy (Succ x0) x2 x5 x8 s2 s5 s8 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq3 cur13 ->
                                                                                                            case peq0 of
                                                                                                                Refl ->
                                                                                                                    case peq1 of
                                                                                                                        Refl ->
                                                                                                                            case peq2 of
                                                                                                                                Refl ->
                                                                                                                                    case peq3 of
                                                                                                                                        Refl ->
                                                                                                                                            finishCursor NPApp Refl cur13 (RV4 FSubstTy (RVSubstTy x0 x1 (TCoArr x3 x4 x5) (TCoArr x6 x7 x8) Refl))
reflectMetaRule _ _ _ MSubstTyCoArrR _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popRepl cur2 of
                        PopReplPi res -> res
                        PopReplOk x2 _ s2 _ cur3 ->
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
                                                            case popTy cur7 of
                                                                PopTyPi res -> res
                                                                PopTyOk x7 _ s7 _ cur8 ->
                                                                    case popTy cur8 of
                                                                        PopTyPi res -> res
                                                                        PopTyOk x8 _ s8 _ cur9 ->
                                                                            case popShiftRepl Zero x1 x2 s1 s2 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popSubstTy x0 x1 x3 x6 s1 s3 s6 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case popSubstTy x0 x1 x4 x7 s1 s4 s7 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq2 cur12 ->
                                                                                                    case popSubstTy (Succ x0) x2 x5 x8 s2 s5 s8 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq3 cur13 ->
                                                                                                            case peq0 of
                                                                                                                Refl ->
                                                                                                                    case peq1 of
                                                                                                                        Refl ->
                                                                                                                            case peq2 of
                                                                                                                                Refl ->
                                                                                                                                    case peq3 of
                                                                                                                                        Refl ->
                                                                                                                                            finishCursor NPApp Refl cur13 (RV4 FSubstTy (RVSubstTy x0 x1 (TCoArrR x3 x4 x5) (TCoArrR x6 x7 x8) Refl))
reflectMetaRule _ _ _ MSubstTyCon _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV4 FSubstTy (RVSubstTy x0 x1 (TCon x2) (TCon x2) Refl))
reflectMetaRule _ _ _ MSubstTyApp _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popSubstTy x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstTy x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstTy (RVSubstTy x0 x1 (TApp x2 x3) (TApp x4 x5) Refl))
reflectMetaRule _ _ _ MSubstTyPro _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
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
                                                    case popTys cur6 of
                                                        PopTysPi res -> res
                                                        PopTysOk x6 _ s6 _ cur7 ->
                                                            case popTys cur7 of
                                                                PopTysPi res -> res
                                                                PopTysOk x7 _ s7 _ cur8 ->
                                                                    case popSubstTys x0 x1 x4 x6 s1 s4 s6 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq0 cur9 ->
                                                                            case popSubstTys x0 x1 x5 x7 s1 s5 s7 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq1 cur10 ->
                                                                                    case peq0 of
                                                                                        Refl ->
                                                                                            case peq1 of
                                                                                                Refl ->
                                                                                                    finishCursor NPApp Refl cur10 (RV4 FSubstTy (RVSubstTy x0 x1 (TPro x2 x3 x4 x5) (TPro x2 x3 x6 x7) Refl))
reflectMetaRule _ _ _ MSubstTyTm _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    case popSubstE x0 x1 x2 x3 s1 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV4 FSubstTy (RVSubstTy x0 x1 (TTm x2) (TTm x3) Refl))
reflectMetaRule _ _ _ MSubstTysNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FSubstTys (RVSubstTys x0 x1 [] [] Refl))
reflectMetaRule _ _ _ MSubstTysCons _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTys cur3 of
                                PopTysPi res -> res
                                PopTysOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTys cur5 of
                                                PopTysPi res -> res
                                                PopTysOk x5 _ s5 _ cur6 ->
                                                    case popSubstTy x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstTys x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstTys (RVSubstTys x0 x1 (x2 : x3) (x4 : x5) Refl))
reflectMetaRule _ _ _ MSubstEVarJust _ _ _ cur0 =
    case popRepl cur0 of
        PopReplPi res -> res
        PopReplOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV3 FSubstEVar (RVSubstEVar x0 (Just x1) (EVar x1) Refl))
reflectMetaRule _ _ _ MSubstEVarNothing _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popRArg cur1 of
                PopRArgPi res -> res
                PopRArgOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV3 FSubstEVar (RVSubstEVar (Repl x0 x1 x2) Nothing x2 Refl))
reflectMetaRule _ _ _ MSubstEMatch _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popMatchFlag cur2 of
                        PopMatchFlagPi res -> res
                        PopMatchFlagOk x2 _ _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV4 FSubstE (RVSubstE x0 x1 (EMatch x2) (EMatch x2) Refl))
reflectMetaRule _ _ _ MSubstEVar _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popMayNat cur3 of
                                PopMayNatPi res -> res
                                PopMayNatOk x3 _ _ cur4 ->
                                    case popExpr cur4 of
                                        PopExprPi res -> res
                                        PopExprOk x4 _ s4 _ cur5 ->
                                            case popThick x0 x2 x3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popSubstEVar x1 x3 x4 s1 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV4 FSubstE (RVSubstE x0 x1 (EVar x2) x4 Refl))
reflectMetaRule _ _ _ MSubstEApp _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    case popExpr cur4 of
                                        PopExprPi res -> res
                                        PopExprOk x4 _ s4 _ cur5 ->
                                            case popExpr cur5 of
                                                PopExprPi res -> res
                                                PopExprOk x5 _ s5 _ cur6 ->
                                                    case popSubstE x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstE x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstE (RVSubstE x0 x1 (EApp x2 x3) (EApp x4 x5) Refl))
reflectMetaRule _ _ _ MSubstETApp _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popExpr cur4 of
                                        PopExprPi res -> res
                                        PopExprOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popSubstE x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstTy x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstE (RVSubstE x0 x1 (ETApp x2 x3) (ETApp x4 x5) Refl))
reflectMetaRule _ _ _ MSubstECon _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popNat cur3 of
                                PopNatPi res -> res
                                PopNatOk x3 _ _ cur4 ->
                                    case popTys cur4 of
                                        PopTysPi res -> res
                                        PopTysOk x4 _ s4 _ cur5 ->
                                            case popSlotTags cur5 of
                                                PopSlotTagsPi res -> res
                                                PopSlotTagsOk x5 _ _ cur6 ->
                                                    case popTys cur6 of
                                                        PopTysPi res -> res
                                                        PopTysOk x6 _ s6 _ cur7 ->
                                                            case popRArgs cur7 of
                                                                PopRArgsPi res -> res
                                                                PopRArgsOk x7 _ s7 _ cur8 ->
                                                                    case popExprs cur8 of
                                                                        PopExprsPi res -> res
                                                                        PopExprsOk x8 _ s8 _ cur9 ->
                                                                            case popTys cur9 of
                                                                                PopTysPi res -> res
                                                                                PopTysOk x9 _ s9 _ cur10 ->
                                                                                    case popTys cur10 of
                                                                                        PopTysPi res -> res
                                                                                        PopTysOk x10 _ s10 _ cur11 ->
                                                                                            case popRArgs cur11 of
                                                                                                PopRArgsPi res -> res
                                                                                                PopRArgsOk x11 _ s11 _ cur12 ->
                                                                                                    case popExprs cur12 of
                                                                                                        PopExprsPi res -> res
                                                                                                        PopExprsOk x12 _ s12 _ cur13 ->
                                                                                                            case popSubstTys x0 x1 x4 x9 s1 s4 s9 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ peq0 cur14 ->
                                                                                                                    case popSubstTys x0 x1 x6 x10 s1 s6 s10 Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ peq1 cur15 ->
                                                                                                                            case popSubstRArgs x0 x1 x7 x11 s1 s7 s11 Refl cur15 of
                                                                                                                                PopPremPi res -> res
                                                                                                                                PopPremOk _ _ peq2 cur16 ->
                                                                                                                                    case popSubstEs x0 x1 x8 x12 s1 s8 s12 Refl cur16 of
                                                                                                                                        PopPremPi res -> res
                                                                                                                                        PopPremOk _ _ peq3 cur17 ->
                                                                                                                                            case peq0 of
                                                                                                                                                Refl ->
                                                                                                                                                    case peq1 of
                                                                                                                                                        Refl ->
                                                                                                                                                            case peq2 of
                                                                                                                                                                Refl ->
                                                                                                                                                                    case peq3 of
                                                                                                                                                                        Refl ->
                                                                                                                                                                            finishCursor NPApp Refl cur17 (RV4 FSubstE (RVSubstE x0 x1 (ECon x2 x3 x4 x5 x6 x7 x8) (ECon x2 x3 x9 x5 x10 x11 x12) Refl))
reflectMetaRule _ _ _ MSubstETy _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popSubstTy x0 x1 x2 x3 s1 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV4 FSubstE (RVSubstE x0 x1 (ETy x2) (ETy x3) Refl))
reflectMetaRule _ _ _ MSubstEsNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FSubstEs (RVSubstEs x0 x1 [] [] Refl))
reflectMetaRule _ _ _ MSubstEsCons _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popExprs cur3 of
                                PopExprsPi res -> res
                                PopExprsOk x3 _ s3 _ cur4 ->
                                    case popExpr cur4 of
                                        PopExprPi res -> res
                                        PopExprOk x4 _ s4 _ cur5 ->
                                            case popExprs cur5 of
                                                PopExprsPi res -> res
                                                PopExprsOk x5 _ s5 _ cur6 ->
                                                    case popSubstE x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstEs x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstEs (RVSubstEs x0 x1 (x2 : x3) (x4 : x5) Refl))
reflectMetaRule _ _ _ MSubstCoVarJust _ _ _ cur0 =
    case popRepl cur0 of
        PopReplPi res -> res
        PopReplOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV3 FSubstCoVar (RVSubstCoVar x0 (Just x1) (CoVar x1) Refl))
reflectMetaRule _ _ _ MSubstCoVarNom _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV3 FSubstCoVar (RVSubstCoVar (Repl x0 (RANom x1) x2) Nothing x1 Refl))
reflectMetaRule _ _ _ MSubstCoVarRep _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popRCo cur1 of
                PopRCoPi res -> res
                PopRCoOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV3 FSubstCoVar (RVSubstCoVar (Repl x0 (RARep x1) x2) Nothing (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) Refl))
reflectMetaRule _ _ _ MSubstCoVarPhant _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    finishCursor NPApp Refl cur4 (RV3 FSubstCoVar (RVSubstCoVar (Repl x0 (RAPhant x1 x2) x3) Nothing (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) Refl))
reflectMetaRule _ _ _ MSubstCoVar _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popMayNat cur3 of
                                PopMayNatPi res -> res
                                PopMayNatOk x3 _ _ cur4 ->
                                    case popCo cur4 of
                                        PopCoPi res -> res
                                        PopCoOk x4 _ s4 _ cur5 ->
                                            case popThick x0 x2 x3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popSubstCoVar x1 x3 x4 s1 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV4 FSubstCo (RVSubstCo x0 x1 (CoVar x2) x4 Refl))
reflectMetaRule _ _ _ MSubstCoRefl _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popSubstTy x0 x1 x2 x3 s1 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV4 FSubstCo (RVSubstCo x0 x1 (CoRefl x2) (CoRefl x3) Refl))
reflectMetaRule _ _ _ MSubstCoSym _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popCo cur3 of
                                PopCoPi res -> res
                                PopCoOk x3 _ s3 _ cur4 ->
                                    case popSubstCo x0 x1 x2 x3 s1 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV4 FSubstCo (RVSubstCo x0 x1 (CoSym x2) (CoSym x3) Refl))
reflectMetaRule _ _ _ MSubstCoTrans _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popCo cur3 of
                                PopCoPi res -> res
                                PopCoOk x3 _ s3 _ cur4 ->
                                    case popCo cur4 of
                                        PopCoPi res -> res
                                        PopCoOk x4 _ s4 _ cur5 ->
                                            case popCo cur5 of
                                                PopCoPi res -> res
                                                PopCoOk x5 _ s5 _ cur6 ->
                                                    case popSubstCo x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstCo x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstCo (RVSubstCo x0 x1 (CoTrans x2 x3) (CoTrans x4 x5) Refl))
reflectMetaRule _ _ _ MSubstCoCon _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popCos cur3 of
                                PopCosPi res -> res
                                PopCosOk x3 _ s3 _ cur4 ->
                                    case popCos cur4 of
                                        PopCosPi res -> res
                                        PopCosOk x4 _ s4 _ cur5 ->
                                            case popSubstCos x0 x1 x3 x4 s1 s3 s4 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case peq0 of
                                                        Refl ->
                                                            finishCursor NPApp Refl cur6 (RV4 FSubstCo (RVSubstCo x0 x1 (CoCon x2 x3) (CoCon x2 x4) Refl))
reflectMetaRule _ _ _ MSubstCoApp _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popCo cur3 of
                                PopCoPi res -> res
                                PopCoOk x3 _ s3 _ cur4 ->
                                    case popCo cur4 of
                                        PopCoPi res -> res
                                        PopCoOk x4 _ s4 _ cur5 ->
                                            case popCo cur5 of
                                                PopCoPi res -> res
                                                PopCoOk x5 _ s5 _ cur6 ->
                                                    case popSubstCo x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstCo x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstCo (RVSubstCo x0 x1 (CoApp x2 x3) (CoApp x4 x5) Refl))
reflectMetaRule _ _ _ MSubstCoPro _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popNat cur3 of
                                PopNatPi res -> res
                                PopNatOk x3 _ _ cur4 ->
                                    case popTys cur4 of
                                        PopTysPi res -> res
                                        PopTysOk x4 _ s4 _ cur5 ->
                                            case popCos cur5 of
                                                PopCosPi res -> res
                                                PopCosOk x5 _ s5 _ cur6 ->
                                                    case popTys cur6 of
                                                        PopTysPi res -> res
                                                        PopTysOk x6 _ s6 _ cur7 ->
                                                            case popCos cur7 of
                                                                PopCosPi res -> res
                                                                PopCosOk x7 _ s7 _ cur8 ->
                                                                    case popSubstTys x0 x1 x4 x6 s1 s4 s6 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq0 cur9 ->
                                                                            case popSubstCos x0 x1 x5 x7 s1 s5 s7 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq1 cur10 ->
                                                                                    case peq0 of
                                                                                        Refl ->
                                                                                            case peq1 of
                                                                                                Refl ->
                                                                                                    finishCursor NPApp Refl cur10 (RV4 FSubstCo (RVSubstCo x0 x1 (CoPro x2 x3 x4 x5) (CoPro x2 x3 x6 x7) Refl))
reflectMetaRule _ _ _ MSubstCoNth _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popCo cur3 of
                                PopCoPi res -> res
                                PopCoOk x3 _ s3 _ cur4 ->
                                    case popCo cur4 of
                                        PopCoPi res -> res
                                        PopCoOk x4 _ s4 _ cur5 ->
                                            case popSubstCo x0 x1 x3 x4 s1 s3 s4 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case peq0 of
                                                        Refl ->
                                                            finishCursor NPApp Refl cur6 (RV4 FSubstCo (RVSubstCo x0 x1 (CoNth x2 x3) (CoNth x2 x4) Refl))
reflectMetaRule _ _ _ MSubstCoArr _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popCo cur3 of
                                PopCoPi res -> res
                                PopCoOk x3 _ s3 _ cur4 ->
                                    case popCo cur4 of
                                        PopCoPi res -> res
                                        PopCoOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popCo cur6 of
                                                        PopCoPi res -> res
                                                        PopCoOk x6 _ s6 _ cur7 ->
                                                            case popCo cur7 of
                                                                PopCoPi res -> res
                                                                PopCoOk x7 _ s7 _ cur8 ->
                                                                    case popSubstTy x0 x1 x2 x5 s1 s2 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq0 cur9 ->
                                                                            case popSubstCo x0 x1 x3 x6 s1 s3 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq1 cur10 ->
                                                                                    case popSubstCo x0 x1 x4 x7 s1 s4 s7 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq2 cur11 ->
                                                                                            case peq0 of
                                                                                                Refl ->
                                                                                                    case peq1 of
                                                                                                        Refl ->
                                                                                                            case peq2 of
                                                                                                                Refl ->
                                                                                                                    finishCursor NPApp Refl cur11 (RV4 FSubstCo (RVSubstCo x0 x1 (CoArr ModeP x2 (CoRefl TMultMany) x3 x4) (CoArr ModeP x5 (CoRefl TMultMany) x6 x7) Refl))
reflectMetaRule _ _ _ MSubstCoAll _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popRepl cur2 of
                        PopReplPi res -> res
                        PopReplOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popKind cur4 of
                                        PopKindPi res -> res
                                        PopKindOk x4 _ s4 _ cur5 ->
                                            case popCo cur5 of
                                                PopCoPi res -> res
                                                PopCoOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popKind cur7 of
                                                                PopKindPi res -> res
                                                                PopKindOk x7 _ s7 _ cur8 ->
                                                                    case popCo cur8 of
                                                                        PopCoPi res -> res
                                                                        PopCoOk x8 _ s8 _ cur9 ->
                                                                            case popShiftRepl Zero x1 x2 s1 s2 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popSubstTy x0 x1 x3 x6 s1 s3 s6 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case popSubstKind x0 x1 x4 x7 s1 s4 s7 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq2 cur12 ->
                                                                                                    case popSubstCo (Succ x0) x2 x5 x8 s2 s5 s8 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq3 cur13 ->
                                                                                                            case peq0 of
                                                                                                                Refl ->
                                                                                                                    case peq1 of
                                                                                                                        Refl ->
                                                                                                                            case peq2 of
                                                                                                                                Refl ->
                                                                                                                                    case peq3 of
                                                                                                                                        Refl ->
                                                                                                                                            finishCursor NPApp Refl cur13 (RV4 FSubstCo (RVSubstCo x0 x1 (CoAll ModeP x3 x4 x5) (CoAll ModeP x6 x7 x8) Refl))
reflectMetaRule _ _ _ MSubstCosNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FSubstCos (RVSubstCos x0 x1 [] [] Refl))
reflectMetaRule _ _ _ MSubstCosCons _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popCos cur3 of
                                PopCosPi res -> res
                                PopCosOk x3 _ s3 _ cur4 ->
                                    case popCo cur4 of
                                        PopCoPi res -> res
                                        PopCoOk x4 _ s4 _ cur5 ->
                                            case popCos cur5 of
                                                PopCosPi res -> res
                                                PopCosOk x5 _ s5 _ cur6 ->
                                                    case popSubstCo x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstCos x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstCos (RVSubstCos x0 x1 (x2 : x3) (x4 : x5) Refl))
reflectMetaRule _ _ _ MSubstRCoVarJust _ _ _ cur0 =
    case popRepl cur0 of
        PopReplPi res -> res
        PopReplOk x0 _ s0 _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV3 FSubstRCoVar (RVSubstRCoVar x0 (Just x1) (RCoVar x1) Refl))
reflectMetaRule _ _ _ MSubstRCoVarNom _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV3 FSubstRCoVar (RVSubstRCoVar (Repl x0 (RANom x1) x2) Nothing (RCoSub x1) Refl))
reflectMetaRule _ _ _ MSubstRCoVarRep _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popRCo cur1 of
                PopRCoPi res -> res
                PopRCoOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV3 FSubstRCoVar (RVSubstRCoVar (Repl x0 (RARep x1) x2) Nothing x1 Refl))
reflectMetaRule _ _ _ MSubstRCoVarPhant _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    finishCursor NPApp Refl cur4 (RV3 FSubstRCoVar (RVSubstRCoVar (Repl x0 (RAPhant x1 x2) x3) Nothing (RCoSub (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) Refl))
reflectMetaRule _ _ _ MSubstRCoVar _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popMayNat cur3 of
                                PopMayNatPi res -> res
                                PopMayNatOk x3 _ _ cur4 ->
                                    case popRCo cur4 of
                                        PopRCoPi res -> res
                                        PopRCoOk x4 _ s4 _ cur5 ->
                                            case popThick x0 x2 x3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popSubstRCoVar x1 x3 x4 s1 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV4 FSubstRCo (RVSubstRCo x0 x1 (RCoVar x2) x4 Refl))
reflectMetaRule _ _ _ MSubstRCoRefl _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popSubstTy x0 x1 x2 x3 s1 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV4 FSubstRCo (RVSubstRCo x0 x1 (RCoRefl x2) (RCoRefl x3) Refl))
reflectMetaRule _ _ _ MSubstRCoSym _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popRCo cur2 of
                        PopRCoPi res -> res
                        PopRCoOk x2 _ s2 _ cur3 ->
                            case popRCo cur3 of
                                PopRCoPi res -> res
                                PopRCoOk x3 _ s3 _ cur4 ->
                                    case popSubstRCo x0 x1 x2 x3 s1 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV4 FSubstRCo (RVSubstRCo x0 x1 (RCoSym x2) (RCoSym x3) Refl))
reflectMetaRule _ _ _ MSubstRCoTrans _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popRCo cur2 of
                        PopRCoPi res -> res
                        PopRCoOk x2 _ s2 _ cur3 ->
                            case popRCo cur3 of
                                PopRCoPi res -> res
                                PopRCoOk x3 _ s3 _ cur4 ->
                                    case popRCo cur4 of
                                        PopRCoPi res -> res
                                        PopRCoOk x4 _ s4 _ cur5 ->
                                            case popRCo cur5 of
                                                PopRCoPi res -> res
                                                PopRCoOk x5 _ s5 _ cur6 ->
                                                    case popSubstRCo x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstRCo x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstRCo (RVSubstRCo x0 x1 (RCoTrans x2 x3) (RCoTrans x4 x5) Refl))
reflectMetaRule _ _ _ MSubstRCoSub _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popCo cur3 of
                                PopCoPi res -> res
                                PopCoOk x3 _ s3 _ cur4 ->
                                    case popSubstCo x0 x1 x2 x3 s1 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV4 FSubstRCo (RVSubstRCo x0 x1 (RCoSub x2) (RCoSub x3) Refl))
reflectMetaRule _ _ _ MSubstRCoNew _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popTys cur3 of
                                PopTysPi res -> res
                                PopTysOk x3 _ s3 _ cur4 ->
                                    case popTys cur4 of
                                        PopTysPi res -> res
                                        PopTysOk x4 _ s4 _ cur5 ->
                                            case popSubstTys x0 x1 x3 x4 s1 s3 s4 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case peq0 of
                                                        Refl ->
                                                            finishCursor NPApp Refl cur6 (RV4 FSubstRCo (RVSubstRCo x0 x1 (RCoNew x2 x3) (RCoNew x2 x4) Refl))
reflectMetaRule _ _ _ MSubstRCoArr _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popRCo cur3 of
                                PopRCoPi res -> res
                                PopRCoOk x3 _ s3 _ cur4 ->
                                    case popRCo cur4 of
                                        PopRCoPi res -> res
                                        PopRCoOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popRCo cur6 of
                                                        PopRCoPi res -> res
                                                        PopRCoOk x6 _ s6 _ cur7 ->
                                                            case popRCo cur7 of
                                                                PopRCoPi res -> res
                                                                PopRCoOk x7 _ s7 _ cur8 ->
                                                                    case popSubstTy x0 x1 x2 x5 s1 s2 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq0 cur9 ->
                                                                            case popSubstRCo x0 x1 x3 x6 s1 s3 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq1 cur10 ->
                                                                                    case popSubstRCo x0 x1 x4 x7 s1 s4 s7 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq2 cur11 ->
                                                                                            case peq0 of
                                                                                                Refl ->
                                                                                                    case peq1 of
                                                                                                        Refl ->
                                                                                                            case peq2 of
                                                                                                                Refl ->
                                                                                                                    finishCursor NPApp Refl cur11 (RV4 FSubstRCo (RVSubstRCo x0 x1 (RCoArr ModeP x2 (CoRefl TMultMany) x3 x4) (RCoArr ModeP x5 (CoRefl TMultMany) x6 x7) Refl))
reflectMetaRule _ _ _ MSubstRCoAll _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popRepl cur2 of
                        PopReplPi res -> res
                        PopReplOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popKind cur4 of
                                        PopKindPi res -> res
                                        PopKindOk x4 _ s4 _ cur5 ->
                                            case popRCo cur5 of
                                                PopRCoPi res -> res
                                                PopRCoOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popKind cur7 of
                                                                PopKindPi res -> res
                                                                PopKindOk x7 _ s7 _ cur8 ->
                                                                    case popRCo cur8 of
                                                                        PopRCoPi res -> res
                                                                        PopRCoOk x8 _ s8 _ cur9 ->
                                                                            case popShiftRepl Zero x1 x2 s1 s2 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popSubstTy x0 x1 x3 x6 s1 s3 s6 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case popSubstKind x0 x1 x4 x7 s1 s4 s7 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq2 cur12 ->
                                                                                                    case popSubstRCo (Succ x0) x2 x5 x8 s2 s5 s8 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq3 cur13 ->
                                                                                                            case peq0 of
                                                                                                                Refl ->
                                                                                                                    case peq1 of
                                                                                                                        Refl ->
                                                                                                                            case peq2 of
                                                                                                                                Refl ->
                                                                                                                                    case peq3 of
                                                                                                                                        Refl ->
                                                                                                                                            finishCursor NPApp Refl cur13 (RV4 FSubstRCo (RVSubstRCo x0 x1 (RCoAll ModeP x3 x4 x5) (RCoAll ModeP x6 x7 x8) Refl))
reflectMetaRule _ _ _ MSubstRArgNom _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popCo cur3 of
                                PopCoPi res -> res
                                PopCoOk x3 _ s3 _ cur4 ->
                                    case popSubstCo x0 x1 x2 x3 s1 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV4 FSubstRArg (RVSubstRArg x0 x1 (RANom x2) (RANom x3) Refl))
reflectMetaRule _ _ _ MSubstRArgRep _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popRCo cur2 of
                        PopRCoPi res -> res
                        PopRCoOk x2 _ s2 _ cur3 ->
                            case popRCo cur3 of
                                PopRCoPi res -> res
                                PopRCoOk x3 _ s3 _ cur4 ->
                                    case popSubstRCo x0 x1 x2 x3 s1 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV4 FSubstRArg (RVSubstRArg x0 x1 (RARep x2) (RARep x3) Refl))
reflectMetaRule _ _ _ MSubstRArgPhant _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popSubstTy x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstTy x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstRArg (RVSubstRArg x0 x1 (RAPhant x2 x3) (RAPhant x4 x5) Refl))
reflectMetaRule _ _ _ MSubstRArgsNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FSubstRArgs (RVSubstRArgs x0 x1 [] [] Refl))
reflectMetaRule _ _ _ MSubstRArgsCons _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRepl cur1 of
                PopReplPi res -> res
                PopReplOk x1 _ s1 _ cur2 ->
                    case popRArg cur2 of
                        PopRArgPi res -> res
                        PopRArgOk x2 _ s2 _ cur3 ->
                            case popRArgs cur3 of
                                PopRArgsPi res -> res
                                PopRArgsOk x3 _ s3 _ cur4 ->
                                    case popRArg cur4 of
                                        PopRArgPi res -> res
                                        PopRArgOk x4 _ s4 _ cur5 ->
                                            case popRArgs cur5 of
                                                PopRArgsPi res -> res
                                                PopRArgsOk x5 _ s5 _ cur6 ->
                                                    case popSubstRArg x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstRArgs x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstRArgs (RVSubstRArgs x0 x1 (x2 : x3) (x4 : x5) Refl))
reflectMetaRule _ _ _ MArgAtNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FArgAt (RVArgAt [] x0 (ArgTy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) Refl))
reflectMetaRule _ _ _ MArgAtZero _ _ _ cur0 =
    case popArg cur0 of
        PopArgPi res -> res
        PopArgOk x0 _ s0 _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV3 FArgAt (RVArgAt (x0 : x1) Zero x0 Refl))
reflectMetaRule _ _ _ MArgAtSucc _ _ _ cur0 =
    case popArg cur0 of
        PopArgPi res -> res
        PopArgOk x0 _ s0 _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popArg cur3 of
                                PopArgPi res -> res
                                PopArgOk x3 _ s3 _ cur4 ->
                                    case popArgAt x1 x2 x3 s1 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV3 FArgAt (RVArgAt (x0 : x1) (Succ x2) x3 Refl))
reflectMetaRule _ _ _ MArgTyTy _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            finishCursor NPApp Refl cur1 (RV2 FArgTy (RVArgTy (ArgTy x0) x0 Refl))
reflectMetaRule _ _ _ MArgTyCo _ _ _ cur0 =
    case popCo cur0 of
        PopCoPi res -> res
        PopCoOk x0 _ s0 _ cur1 ->
            finishCursor NPApp Refl cur1 (RV2 FArgTy (RVArgTy (ArgCo x0) (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) Refl))
reflectMetaRule _ _ _ MSubstParamsKindType _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FSubstParamsKindD (RVSubstParamsKindD x0 x1 KType KType Refl))
reflectMetaRule _ _ _ MSubstParamsKindTy _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popSubstParamsD x0 x1 x2 x3 s1 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV4 FSubstParamsKindD (RVSubstParamsKindD x0 x1 (KTy x2) (KTy x3) Refl))
reflectMetaRule _ _ _ MSubstParamsKindFun _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popArgs cur2 of
                        PopArgsPi res -> res
                        PopArgsOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popKind cur4 of
                                        PopKindPi res -> res
                                        PopKindOk x4 _ s4 _ cur5 ->
                                            case popKind cur5 of
                                                PopKindPi res -> res
                                                PopKindOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popKind cur7 of
                                                                PopKindPi res -> res
                                                                PopKindOk x7 _ s7 _ cur8 ->
                                                                    case popKind cur8 of
                                                                        PopKindPi res -> res
                                                                        PopKindOk x8 _ s8 _ cur9 ->
                                                                            case popShiftArgs Zero x1 x2 s1 s2 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popSubstParamsD x0 x1 x3 x6 s1 s3 s6 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case popSubstParamsKindD x0 x1 x4 x7 s1 s4 s7 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq2 cur12 ->
                                                                                                    case popSubstParamsKindD (Succ x0) ((ArgTy (TVar Zero)) : x2) x5 x8 (supArgsCons (supArgTy (supTVar Zero)) s2) s5 s8 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq3 cur13 ->
                                                                                                            case peq0 of
                                                                                                                Refl ->
                                                                                                                    case peq1 of
                                                                                                                        Refl ->
                                                                                                                            case peq2 of
                                                                                                                                Refl ->
                                                                                                                                    case peq3 of
                                                                                                                                        Refl ->
                                                                                                                                            finishCursor NPApp Refl cur13 (RV4 FSubstParamsKindD (RVSubstParamsKindD x0 x1 (KFun x3 x4 x5) (KFun x6 x7 x8) Refl))
reflectMetaRule _ _ _ MSubstParamsMatchability _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FSubstParamsD (RVSubstParamsD x0 x1 TMatchability TMatchability Refl))
reflectMetaRule _ _ _ MSubstParamsVar _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popArg cur3 of
                                PopArgPi res -> res
                                PopArgOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popArgAt x1 x2 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case popArgTy x3 x4 s3 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq1 cur7 ->
                                                            case peq0 of
                                                                Refl ->
                                                                    case peq1 of
                                                                        Refl ->
                                                                            finishCursor NPApp Refl cur7 (RV4 FSubstParamsD (RVSubstParamsD x0 x1 (TVar x2) x4 Refl))
reflectMetaRule _ _ _ MSubstParamsArr _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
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
                                                            case popTy cur7 of
                                                                PopTyPi res -> res
                                                                PopTyOk x7 _ s7 _ cur8 ->
                                                                    case popSubstParamsD x0 x1 x2 x5 s1 s2 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq0 cur9 ->
                                                                            case popSubstParamsD x0 x1 x3 x6 s1 s3 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq1 cur10 ->
                                                                                    case popSubstParamsD x0 x1 x4 x7 s1 s4 s7 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq2 cur11 ->
                                                                                            case peq0 of
                                                                                                Refl ->
                                                                                                    case peq1 of
                                                                                                        Refl ->
                                                                                                            case peq2 of
                                                                                                                Refl ->
                                                                                                                    finishCursor NPApp Refl cur11 (RV4 FSubstParamsD (RVSubstParamsD x0 x1 (TArr ModeP x2 TMultMany x3 x4) (TArr ModeP x5 TMultMany x6 x7) Refl))
reflectMetaRule _ _ _ MSubstParamsAll _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popArgs cur2 of
                        PopArgsPi res -> res
                        PopArgsOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popKind cur4 of
                                        PopKindPi res -> res
                                        PopKindOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popKind cur7 of
                                                                PopKindPi res -> res
                                                                PopKindOk x7 _ s7 _ cur8 ->
                                                                    case popTy cur8 of
                                                                        PopTyPi res -> res
                                                                        PopTyOk x8 _ s8 _ cur9 ->
                                                                            case popShiftArgs Zero x1 x2 s1 s2 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popSubstParamsD x0 x1 x3 x6 s1 s3 s6 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case popSubstParamsKindD x0 x1 x4 x7 s1 s4 s7 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq2 cur12 ->
                                                                                                    case popSubstParamsD (Succ x0) ((ArgTy (TVar Zero)) : x2) x5 x8 (supArgsCons (supArgTy (supTVar Zero)) s2) s5 s8 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq3 cur13 ->
                                                                                                            case peq0 of
                                                                                                                Refl ->
                                                                                                                    case peq1 of
                                                                                                                        Refl ->
                                                                                                                            case peq2 of
                                                                                                                                Refl ->
                                                                                                                                    case peq3 of
                                                                                                                                        Refl ->
                                                                                                                                            finishCursor NPApp Refl cur13 (RV4 FSubstParamsD (RVSubstParamsD x0 x1 (TAll ModeP x3 x4 x5) (TAll ModeP x6 x7 x8) Refl))
reflectMetaRule _ _ _ MSubstParamsPi _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popArgs cur2 of
                        PopArgsPi res -> res
                        PopArgsOk x2 _ s2 _ cur3 ->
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
                                                                    case popShiftArgs Zero x1 x2 s1 s2 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq0 cur9 ->
                                                                            case popSubstParamsD x0 x1 x4 x6 s1 s4 s6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq1 cur10 ->
                                                                                    case popSubstParamsD (Succ x0) ((ArgTy (TVar Zero)) : x2) x5 x7 (supArgsCons (supArgTy (supTVar Zero)) s2) s5 s7 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq2 cur11 ->
                                                                                            case peq0 of
                                                                                                Refl ->
                                                                                                    case peq1 of
                                                                                                        Refl ->
                                                                                                            case peq2 of
                                                                                                                Refl ->
                                                                                                                    finishCursor NPApp Refl cur11 (RV4 FSubstParamsD (RVSubstParamsD x0 x1 (TPi ModeP x3 TMultMany x4 x5) (TPi ModeP x3 TMultMany x6 x7) Refl))
reflectMetaRule _ _ _ MSubstParamsCoArr _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popArgs cur2 of
                        PopArgsPi res -> res
                        PopArgsOk x2 _ s2 _ cur3 ->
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
                                                            case popTy cur7 of
                                                                PopTyPi res -> res
                                                                PopTyOk x7 _ s7 _ cur8 ->
                                                                    case popTy cur8 of
                                                                        PopTyPi res -> res
                                                                        PopTyOk x8 _ s8 _ cur9 ->
                                                                            case popShiftArgs Zero x1 x2 s1 s2 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popSubstParamsD x0 x1 x3 x6 s1 s3 s6 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case popSubstParamsD x0 x1 x4 x7 s1 s4 s7 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq2 cur12 ->
                                                                                                    case popSubstParamsD (Succ x0) ((ArgTy (TVar Zero)) : x2) x5 x8 (supArgsCons (supArgTy (supTVar Zero)) s2) s5 s8 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq3 cur13 ->
                                                                                                            case peq0 of
                                                                                                                Refl ->
                                                                                                                    case peq1 of
                                                                                                                        Refl ->
                                                                                                                            case peq2 of
                                                                                                                                Refl ->
                                                                                                                                    case peq3 of
                                                                                                                                        Refl ->
                                                                                                                                            finishCursor NPApp Refl cur13 (RV4 FSubstParamsD (RVSubstParamsD x0 x1 (TCoArr x3 x4 x5) (TCoArr x6 x7 x8) Refl))
reflectMetaRule _ _ _ MSubstParamsCoArrR _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popArgs cur2 of
                        PopArgsPi res -> res
                        PopArgsOk x2 _ s2 _ cur3 ->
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
                                                            case popTy cur7 of
                                                                PopTyPi res -> res
                                                                PopTyOk x7 _ s7 _ cur8 ->
                                                                    case popTy cur8 of
                                                                        PopTyPi res -> res
                                                                        PopTyOk x8 _ s8 _ cur9 ->
                                                                            case popShiftArgs Zero x1 x2 s1 s2 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popSubstParamsD x0 x1 x3 x6 s1 s3 s6 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case popSubstParamsD x0 x1 x4 x7 s1 s4 s7 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq2 cur12 ->
                                                                                                    case popSubstParamsD (Succ x0) ((ArgTy (TVar Zero)) : x2) x5 x8 (supArgsCons (supArgTy (supTVar Zero)) s2) s5 s8 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq3 cur13 ->
                                                                                                            case peq0 of
                                                                                                                Refl ->
                                                                                                                    case peq1 of
                                                                                                                        Refl ->
                                                                                                                            case peq2 of
                                                                                                                                Refl ->
                                                                                                                                    case peq3 of
                                                                                                                                        Refl ->
                                                                                                                                            finishCursor NPApp Refl cur13 (RV4 FSubstParamsD (RVSubstParamsD x0 x1 (TCoArrR x3 x4 x5) (TCoArrR x6 x7 x8) Refl))
reflectMetaRule _ _ _ MSubstParamsCon _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV4 FSubstParamsD (RVSubstParamsD x0 x1 (TCon x2) (TCon x2) Refl))
reflectMetaRule _ _ _ MSubstParamsApp _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popSubstParamsD x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstParamsD x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstParamsD (RVSubstParamsD x0 x1 (TApp x2 x3) (TApp x4 x5) Refl))
reflectMetaRule _ _ _ MSubstParamsPro _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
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
                                                    case popTys cur6 of
                                                        PopTysPi res -> res
                                                        PopTysOk x6 _ s6 _ cur7 ->
                                                            case popTys cur7 of
                                                                PopTysPi res -> res
                                                                PopTysOk x7 _ s7 _ cur8 ->
                                                                    case popSubstParamsListD x0 x1 x4 x6 s1 s4 s6 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq0 cur9 ->
                                                                            case popSubstParamsListD x0 x1 x5 x7 s1 s5 s7 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq1 cur10 ->
                                                                                    case peq0 of
                                                                                        Refl ->
                                                                                            case peq1 of
                                                                                                Refl ->
                                                                                                    finishCursor NPApp Refl cur10 (RV4 FSubstParamsD (RVSubstParamsD x0 x1 (TPro x2 x3 x4 x5) (TPro x2 x3 x6 x7) Refl))
reflectMetaRule _ _ _ MSubstParamsTm _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    case popSubstParamsED x0 x1 x2 x3 s1 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV4 FSubstParamsD (RVSubstParamsD x0 x1 (TTm x2) (TTm x3) Refl))
reflectMetaRule _ _ _ MSubstParamsListNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FSubstParamsListD (RVSubstParamsListD x0 x1 [] [] Refl))
reflectMetaRule _ _ _ MSubstParamsListCons _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTys cur3 of
                                PopTysPi res -> res
                                PopTysOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTys cur5 of
                                                PopTysPi res -> res
                                                PopTysOk x5 _ s5 _ cur6 ->
                                                    case popSubstParamsD x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstParamsListD x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstParamsListD (RVSubstParamsListD x0 x1 (x2 : x3) (x4 : x5) Refl))
reflectMetaRule _ _ _ MSubstParamsEMatch _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popMatchFlag cur2 of
                        PopMatchFlagPi res -> res
                        PopMatchFlagOk x2 _ _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV4 FSubstParamsED (RVSubstParamsED x0 x1 (EMatch x2) (EMatch x2) Refl))
reflectMetaRule _ _ _ MSubstParamsEVar _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popArg cur3 of
                                PopArgPi res -> res
                                PopArgOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popExpr cur5 of
                                                PopExprPi res -> res
                                                PopExprOk x5 _ s5 _ cur6 ->
                                                    case popArgAt x1 x2 x3 s1 s3 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popArgTy x3 x4 s3 s4 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case popUnreflect x4 x5 s4 s5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq2 cur9 ->
                                                                            case peq0 of
                                                                                Refl ->
                                                                                    case peq1 of
                                                                                        Refl ->
                                                                                            case peq2 of
                                                                                                Refl ->
                                                                                                    finishCursor NPApp Refl cur9 (RV4 FSubstParamsED (RVSubstParamsED x0 x1 (EVar x2) x5 Refl))
reflectMetaRule _ _ _ MSubstParamsEApp _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    case popExpr cur4 of
                                        PopExprPi res -> res
                                        PopExprOk x4 _ s4 _ cur5 ->
                                            case popExpr cur5 of
                                                PopExprPi res -> res
                                                PopExprOk x5 _ s5 _ cur6 ->
                                                    case popSubstParamsED x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstParamsED x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstParamsED (RVSubstParamsED x0 x1 (EApp x2 x3) (EApp x4 x5) Refl))
reflectMetaRule _ _ _ MSubstParamsETApp _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popExpr cur4 of
                                        PopExprPi res -> res
                                        PopExprOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popSubstParamsED x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstParamsD x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstParamsED (RVSubstParamsED x0 x1 (ETApp x2 x3) (ETApp x4 x5) Refl))
reflectMetaRule _ _ _ MSubstParamsEConNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popNat cur3 of
                                PopNatPi res -> res
                                PopNatOk x3 _ _ cur4 ->
                                    case popTys cur4 of
                                        PopTysPi res -> res
                                        PopTysOk x4 _ s4 _ cur5 ->
                                            case popSlotTags cur5 of
                                                PopSlotTagsPi res -> res
                                                PopSlotTagsOk x5 _ _ cur6 ->
                                                    case popTys cur6 of
                                                        PopTysPi res -> res
                                                        PopTysOk x6 _ s6 _ cur7 ->
                                                            case popExprs cur7 of
                                                                PopExprsPi res -> res
                                                                PopExprsOk x7 _ s7 _ cur8 ->
                                                                    case popTys cur8 of
                                                                        PopTysPi res -> res
                                                                        PopTysOk x8 _ s8 _ cur9 ->
                                                                            case popTys cur9 of
                                                                                PopTysPi res -> res
                                                                                PopTysOk x9 _ s9 _ cur10 ->
                                                                                    case popExprs cur10 of
                                                                                        PopExprsPi res -> res
                                                                                        PopExprsOk x10 _ s10 _ cur11 ->
                                                                                            case popSubstParamsListD x0 x1 x4 x8 s1 s4 s8 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq0 cur12 ->
                                                                                                    case popSubstParamsListD x0 x1 x6 x9 s1 s6 s9 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq1 cur13 ->
                                                                                                            case popSubstParamsEsD x0 x1 x7 x10 s1 s7 s10 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ peq2 cur14 ->
                                                                                                                    case peq0 of
                                                                                                                        Refl ->
                                                                                                                            case peq1 of
                                                                                                                                Refl ->
                                                                                                                                    case peq2 of
                                                                                                                                        Refl ->
                                                                                                                                            finishCursor NPApp Refl cur14 (RV4 FSubstParamsED (RVSubstParamsED x0 x1 (ECon x2 x3 x4 x5 x6 [] x7) (ECon x2 x3 x8 x5 x9 [] x10) Refl))
reflectMetaRule _ _ _ MSubstParamsETy _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popSubstParamsD x0 x1 x2 x3 s1 s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV4 FSubstParamsED (RVSubstParamsED x0 x1 (ETy x2) (ETy x3) Refl))
reflectMetaRule _ _ _ MSubstParamsEsNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FSubstParamsEsD (RVSubstParamsEsD x0 x1 [] [] Refl))
reflectMetaRule _ _ _ MSubstParamsEsCons _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popArgs cur1 of
                PopArgsPi res -> res
                PopArgsOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popExprs cur3 of
                                PopExprsPi res -> res
                                PopExprsOk x3 _ s3 _ cur4 ->
                                    case popExpr cur4 of
                                        PopExprPi res -> res
                                        PopExprOk x4 _ s4 _ cur5 ->
                                            case popExprs cur5 of
                                                PopExprsPi res -> res
                                                PopExprsOk x5 _ s5 _ cur6 ->
                                                    case popSubstParamsED x0 x1 x2 x4 s1 s2 s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popSubstParamsEsD x0 x1 x3 x5 s1 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV4 FSubstParamsEsD (RVSubstParamsEsD x0 x1 (x2 : x3) (x4 : x5) Refl))
reflectMetaRule _ _ _ MFreshIndexZZ _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV3 FFreshIndex (RVFreshIndex Zero Zero False Refl))
reflectMetaRule _ _ _ MFreshIndexZS _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FFreshIndex (RVFreshIndex Zero (Succ x0) True Refl))
reflectMetaRule _ _ _ MFreshIndexSZ _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FFreshIndex (RVFreshIndex (Succ x0) Zero True Refl))
reflectMetaRule _ _ _ MFreshIndexSS _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popBool cur2 of
                        PopBoolPi res -> res
                        PopBoolOk x2 _ _ cur3 ->
                            case popFreshIndex x0 x1 x2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FFreshIndex (RVFreshIndex (Succ x0) (Succ x1) x2 Refl))
reflectMetaRule _ _ _ MFreshBothFalse _ _ _ cur0 =
    case popBool cur0 of
        PopBoolPi res -> res
        PopBoolOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FFreshBoth (RVFreshBoth False x0 False Refl))
reflectMetaRule _ _ _ MFreshBothTrue _ _ _ cur0 =
    case popBool cur0 of
        PopBoolPi res -> res
        PopBoolOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FFreshBoth (RVFreshBoth True x0 x0 Refl))
reflectMetaRule _ _ _ MFreshFlagKType _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FFreshFlagK (RVFreshFlagK x0 KType True Refl))
reflectMetaRule _ _ _ MFreshFlagKTy _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popBool cur2 of
                        PopBoolPi res -> res
                        PopBoolOk x2 _ _ cur3 ->
                            case popFreshFlagTy x0 x1 x2 s1 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FFreshFlagK (RVFreshFlagK x0 (KTy x1) x2 Refl))
reflectMetaRule _ _ _ MFreshFlagKFun _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            case popKind cur3 of
                                PopKindPi res -> res
                                PopKindOk x3 _ s3 _ cur4 ->
                                    case popBool cur4 of
                                        PopBoolPi res -> res
                                        PopBoolOk x4 _ _ cur5 ->
                                            case popBool cur5 of
                                                PopBoolPi res -> res
                                                PopBoolOk x5 _ _ cur6 ->
                                                    case popBool cur6 of
                                                        PopBoolPi res -> res
                                                        PopBoolOk x6 _ _ cur7 ->
                                                            case popBool cur7 of
                                                                PopBoolPi res -> res
                                                                PopBoolOk x7 _ _ cur8 ->
                                                                    case popBool cur8 of
                                                                        PopBoolPi res -> res
                                                                        PopBoolOk x8 _ _ cur9 ->
                                                                            case popFreshFlagTy x0 x1 x4 s1 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popFreshFlagK x0 x2 x5 s2 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case popFreshFlagK (Succ x0) x3 x6 s3 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq2 cur12 ->
                                                                                                    case popFreshBoth x5 x6 x7 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq3 cur13 ->
                                                                                                            case popFreshBoth x4 x7 x8 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ peq4 cur14 ->
                                                                                                                    case peq0 of
                                                                                                                        Refl ->
                                                                                                                            case peq1 of
                                                                                                                                Refl ->
                                                                                                                                    case peq2 of
                                                                                                                                        Refl ->
                                                                                                                                            case peq3 of
                                                                                                                                                Refl ->
                                                                                                                                                    case peq4 of
                                                                                                                                                        Refl ->
                                                                                                                                                            finishCursor NPApp Refl cur14 (RV3 FFreshFlagK (RVFreshFlagK x0 (KFun x1 x2 x3) x8 Refl))
reflectMetaRule _ _ _ MFreshFlagTyVar _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popBool cur2 of
                        PopBoolPi res -> res
                        PopBoolOk x2 _ _ cur3 ->
                            case popFreshIndex x0 x1 x2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FFreshFlagTy (RVFreshFlagTy x0 (TVar x1) x2 Refl))
reflectMetaRule _ _ _ MFreshFlagTyMatchability _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FFreshFlagTy (RVFreshFlagTy x0 TMatchability True Refl))
reflectMetaRule _ _ _ MFreshFlagTyArr _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popBool cur4 of
                                        PopBoolPi res -> res
                                        PopBoolOk x4 _ _ cur5 ->
                                            case popBool cur5 of
                                                PopBoolPi res -> res
                                                PopBoolOk x5 _ _ cur6 ->
                                                    case popBool cur6 of
                                                        PopBoolPi res -> res
                                                        PopBoolOk x6 _ _ cur7 ->
                                                            case popBool cur7 of
                                                                PopBoolPi res -> res
                                                                PopBoolOk x7 _ _ cur8 ->
                                                                    case popBool cur8 of
                                                                        PopBoolPi res -> res
                                                                        PopBoolOk x8 _ _ cur9 ->
                                                                            case popFreshFlagTy x0 x1 x4 s1 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popFreshFlagTy x0 x2 x5 s2 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case popFreshFlagTy x0 x3 x6 s3 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq2 cur12 ->
                                                                                                    case popFreshBoth x5 x6 x7 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq3 cur13 ->
                                                                                                            case popFreshBoth x4 x7 x8 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ peq4 cur14 ->
                                                                                                                    case peq0 of
                                                                                                                        Refl ->
                                                                                                                            case peq1 of
                                                                                                                                Refl ->
                                                                                                                                    case peq2 of
                                                                                                                                        Refl ->
                                                                                                                                            case peq3 of
                                                                                                                                                Refl ->
                                                                                                                                                    case peq4 of
                                                                                                                                                        Refl ->
                                                                                                                                                            finishCursor NPApp Refl cur14 (RV3 FFreshFlagTy (RVFreshFlagTy x0 (TArr ModeP x1 TMultMany x2 x3) x8 Refl))
reflectMetaRule _ _ _ MFreshFlagTyAll _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popBool cur4 of
                                        PopBoolPi res -> res
                                        PopBoolOk x4 _ _ cur5 ->
                                            case popBool cur5 of
                                                PopBoolPi res -> res
                                                PopBoolOk x5 _ _ cur6 ->
                                                    case popBool cur6 of
                                                        PopBoolPi res -> res
                                                        PopBoolOk x6 _ _ cur7 ->
                                                            case popBool cur7 of
                                                                PopBoolPi res -> res
                                                                PopBoolOk x7 _ _ cur8 ->
                                                                    case popBool cur8 of
                                                                        PopBoolPi res -> res
                                                                        PopBoolOk x8 _ _ cur9 ->
                                                                            case popFreshFlagTy x0 x1 x4 s1 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popFreshFlagK x0 x2 x5 s2 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case popFreshFlagTy (Succ x0) x3 x6 s3 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq2 cur12 ->
                                                                                                    case popFreshBoth x5 x6 x7 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq3 cur13 ->
                                                                                                            case popFreshBoth x4 x7 x8 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ peq4 cur14 ->
                                                                                                                    case peq0 of
                                                                                                                        Refl ->
                                                                                                                            case peq1 of
                                                                                                                                Refl ->
                                                                                                                                    case peq2 of
                                                                                                                                        Refl ->
                                                                                                                                            case peq3 of
                                                                                                                                                Refl ->
                                                                                                                                                    case peq4 of
                                                                                                                                                        Refl ->
                                                                                                                                                            finishCursor NPApp Refl cur14 (RV3 FFreshFlagTy (RVFreshFlagTy x0 (TAll ModeP x1 x2 x3) x8 Refl))
reflectMetaRule _ _ _ MFreshFlagTyPi _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popRetVis cur1 of
                PopRetVisPi res -> res
                PopRetVisOk x1 _ _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popBool cur4 of
                                        PopBoolPi res -> res
                                        PopBoolOk x4 _ _ cur5 ->
                                            case popBool cur5 of
                                                PopBoolPi res -> res
                                                PopBoolOk x5 _ _ cur6 ->
                                                    case popBool cur6 of
                                                        PopBoolPi res -> res
                                                        PopBoolOk x6 _ _ cur7 ->
                                                            case popFreshFlagTy x0 x2 x4 s2 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq0 cur8 ->
                                                                    case popFreshFlagTy (Succ x0) x3 x5 s3 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq1 cur9 ->
                                                                            case popFreshBoth x4 x5 x6 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq2 cur10 ->
                                                                                    case peq0 of
                                                                                        Refl ->
                                                                                            case peq1 of
                                                                                                Refl ->
                                                                                                    case peq2 of
                                                                                                        Refl ->
                                                                                                            finishCursor NPApp Refl cur10 (RV3 FFreshFlagTy (RVFreshFlagTy x0 (TPi ModeP x1 TMultMany x2 x3) x6 Refl))
reflectMetaRule _ _ _ MFreshFlagTyCoArr _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popBool cur4 of
                                        PopBoolPi res -> res
                                        PopBoolOk x4 _ _ cur5 ->
                                            case popBool cur5 of
                                                PopBoolPi res -> res
                                                PopBoolOk x5 _ _ cur6 ->
                                                    case popBool cur6 of
                                                        PopBoolPi res -> res
                                                        PopBoolOk x6 _ _ cur7 ->
                                                            case popBool cur7 of
                                                                PopBoolPi res -> res
                                                                PopBoolOk x7 _ _ cur8 ->
                                                                    case popBool cur8 of
                                                                        PopBoolPi res -> res
                                                                        PopBoolOk x8 _ _ cur9 ->
                                                                            case popFreshFlagTy x0 x1 x4 s1 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popFreshFlagTy x0 x2 x5 s2 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case popFreshFlagTy (Succ x0) x3 x6 s3 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq2 cur12 ->
                                                                                                    case popFreshBoth x5 x6 x7 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq3 cur13 ->
                                                                                                            case popFreshBoth x4 x7 x8 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ peq4 cur14 ->
                                                                                                                    case peq0 of
                                                                                                                        Refl ->
                                                                                                                            case peq1 of
                                                                                                                                Refl ->
                                                                                                                                    case peq2 of
                                                                                                                                        Refl ->
                                                                                                                                            case peq3 of
                                                                                                                                                Refl ->
                                                                                                                                                    case peq4 of
                                                                                                                                                        Refl ->
                                                                                                                                                            finishCursor NPApp Refl cur14 (RV3 FFreshFlagTy (RVFreshFlagTy x0 (TCoArr x1 x2 x3) x8 Refl))
reflectMetaRule _ _ _ MFreshFlagTyCoArrR _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popBool cur4 of
                                        PopBoolPi res -> res
                                        PopBoolOk x4 _ _ cur5 ->
                                            case popBool cur5 of
                                                PopBoolPi res -> res
                                                PopBoolOk x5 _ _ cur6 ->
                                                    case popBool cur6 of
                                                        PopBoolPi res -> res
                                                        PopBoolOk x6 _ _ cur7 ->
                                                            case popBool cur7 of
                                                                PopBoolPi res -> res
                                                                PopBoolOk x7 _ _ cur8 ->
                                                                    case popBool cur8 of
                                                                        PopBoolPi res -> res
                                                                        PopBoolOk x8 _ _ cur9 ->
                                                                            case popFreshFlagTy x0 x1 x4 s1 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popFreshFlagTy x0 x2 x5 s2 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case popFreshFlagTy (Succ x0) x3 x6 s3 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq2 cur12 ->
                                                                                                    case popFreshBoth x5 x6 x7 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq3 cur13 ->
                                                                                                            case popFreshBoth x4 x7 x8 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ peq4 cur14 ->
                                                                                                                    case peq0 of
                                                                                                                        Refl ->
                                                                                                                            case peq1 of
                                                                                                                                Refl ->
                                                                                                                                    case peq2 of
                                                                                                                                        Refl ->
                                                                                                                                            case peq3 of
                                                                                                                                                Refl ->
                                                                                                                                                    case peq4 of
                                                                                                                                                        Refl ->
                                                                                                                                                            finishCursor NPApp Refl cur14 (RV3 FFreshFlagTy (RVFreshFlagTy x0 (TCoArrR x1 x2 x3) x8 Refl))
reflectMetaRule _ _ _ MFreshFlagTyCon _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV3 FFreshFlagTy (RVFreshFlagTy x0 (TCon x1) True Refl))
reflectMetaRule _ _ _ MFreshFlagTyApp _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popBool cur3 of
                                PopBoolPi res -> res
                                PopBoolOk x3 _ _ cur4 ->
                                    case popBool cur4 of
                                        PopBoolPi res -> res
                                        PopBoolOk x4 _ _ cur5 ->
                                            case popBool cur5 of
                                                PopBoolPi res -> res
                                                PopBoolOk x5 _ _ cur6 ->
                                                    case popFreshFlagTy x0 x1 x3 s1 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popFreshFlagTy x0 x2 x4 s2 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case popFreshBoth x3 x4 x5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq2 cur9 ->
                                                                            case peq0 of
                                                                                Refl ->
                                                                                    case peq1 of
                                                                                        Refl ->
                                                                                            case peq2 of
                                                                                                Refl ->
                                                                                                    finishCursor NPApp Refl cur9 (RV3 FFreshFlagTy (RVFreshFlagTy x0 (TApp x1 x2) x5 Refl))
reflectMetaRule _ _ _ MFreshFlagTyPro _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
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
                                            case popBool cur5 of
                                                PopBoolPi res -> res
                                                PopBoolOk x5 _ _ cur6 ->
                                                    case popBool cur6 of
                                                        PopBoolPi res -> res
                                                        PopBoolOk x6 _ _ cur7 ->
                                                            case popBool cur7 of
                                                                PopBoolPi res -> res
                                                                PopBoolOk x7 _ _ cur8 ->
                                                                    case popFreshFlagTys x0 x3 x5 s3 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq0 cur9 ->
                                                                            case popFreshFlagTys x0 x4 x6 s4 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq1 cur10 ->
                                                                                    case popFreshBoth x5 x6 x7 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq2 cur11 ->
                                                                                            case peq0 of
                                                                                                Refl ->
                                                                                                    case peq1 of
                                                                                                        Refl ->
                                                                                                            case peq2 of
                                                                                                                Refl ->
                                                                                                                    finishCursor NPApp Refl cur11 (RV3 FFreshFlagTy (RVFreshFlagTy x0 (TPro x1 x2 x3 x4) x7 Refl))
reflectMetaRule _ _ _ MFreshFlagTyTm _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popBool cur2 of
                        PopBoolPi res -> res
                        PopBoolOk x2 _ _ cur3 ->
                            case popFreshFlagE x0 x1 x2 s1 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FFreshFlagTy (RVFreshFlagTy x0 (TTm x1) x2 Refl))
reflectMetaRule _ _ _ MFreshFlagTysNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FFreshFlagTys (RVFreshFlagTys x0 [] True Refl))
reflectMetaRule _ _ _ MFreshFlagTysCons _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTys cur2 of
                        PopTysPi res -> res
                        PopTysOk x2 _ s2 _ cur3 ->
                            case popBool cur3 of
                                PopBoolPi res -> res
                                PopBoolOk x3 _ _ cur4 ->
                                    case popBool cur4 of
                                        PopBoolPi res -> res
                                        PopBoolOk x4 _ _ cur5 ->
                                            case popBool cur5 of
                                                PopBoolPi res -> res
                                                PopBoolOk x5 _ _ cur6 ->
                                                    case popFreshFlagTy x0 x1 x3 s1 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popFreshFlagTys x0 x2 x4 s2 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case popFreshBoth x3 x4 x5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq2 cur9 ->
                                                                            case peq0 of
                                                                                Refl ->
                                                                                    case peq1 of
                                                                                        Refl ->
                                                                                            case peq2 of
                                                                                                Refl ->
                                                                                                    finishCursor NPApp Refl cur9 (RV3 FFreshFlagTys (RVFreshFlagTys x0 (x1 : x2) x5 Refl))
reflectMetaRule _ _ _ MFreshFlagEMatch _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popMatchFlag cur1 of
                PopMatchFlagPi res -> res
                PopMatchFlagOk x1 _ _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV3 FFreshFlagE (RVFreshFlagE x0 (EMatch x1) True Refl))
reflectMetaRule _ _ _ MFreshFlagEVar _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popBool cur2 of
                        PopBoolPi res -> res
                        PopBoolOk x2 _ _ cur3 ->
                            case popFreshIndex x0 x1 x2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FFreshFlagE (RVFreshFlagE x0 (EVar x1) x2 Refl))
reflectMetaRule _ _ _ MFreshFlagEApp _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popBool cur3 of
                                PopBoolPi res -> res
                                PopBoolOk x3 _ _ cur4 ->
                                    case popBool cur4 of
                                        PopBoolPi res -> res
                                        PopBoolOk x4 _ _ cur5 ->
                                            case popBool cur5 of
                                                PopBoolPi res -> res
                                                PopBoolOk x5 _ _ cur6 ->
                                                    case popFreshFlagE x0 x1 x3 s1 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popFreshFlagE x0 x2 x4 s2 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case popFreshBoth x3 x4 x5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq2 cur9 ->
                                                                            case peq0 of
                                                                                Refl ->
                                                                                    case peq1 of
                                                                                        Refl ->
                                                                                            case peq2 of
                                                                                                Refl ->
                                                                                                    finishCursor NPApp Refl cur9 (RV3 FFreshFlagE (RVFreshFlagE x0 (EApp x1 x2) x5 Refl))
reflectMetaRule _ _ _ MFreshFlagETApp _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popBool cur3 of
                                PopBoolPi res -> res
                                PopBoolOk x3 _ _ cur4 ->
                                    case popBool cur4 of
                                        PopBoolPi res -> res
                                        PopBoolOk x4 _ _ cur5 ->
                                            case popBool cur5 of
                                                PopBoolPi res -> res
                                                PopBoolOk x5 _ _ cur6 ->
                                                    case popFreshFlagE x0 x1 x3 s1 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popFreshFlagTy x0 x2 x4 s2 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case popFreshBoth x3 x4 x5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq2 cur9 ->
                                                                            case peq0 of
                                                                                Refl ->
                                                                                    case peq1 of
                                                                                        Refl ->
                                                                                            case peq2 of
                                                                                                Refl ->
                                                                                                    finishCursor NPApp Refl cur9 (RV3 FFreshFlagE (RVFreshFlagE x0 (ETApp x1 x2) x5 Refl))
reflectMetaRule _ _ _ MFreshFlagEConNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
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
                                                    case popExprs cur6 of
                                                        PopExprsPi res -> res
                                                        PopExprsOk x6 _ s6 _ cur7 ->
                                                            case popBool cur7 of
                                                                PopBoolPi res -> res
                                                                PopBoolOk x7 _ _ cur8 ->
                                                                    case popBool cur8 of
                                                                        PopBoolPi res -> res
                                                                        PopBoolOk x8 _ _ cur9 ->
                                                                            case popBool cur9 of
                                                                                PopBoolPi res -> res
                                                                                PopBoolOk x9 _ _ cur10 ->
                                                                                    case popBool cur10 of
                                                                                        PopBoolPi res -> res
                                                                                        PopBoolOk x10 _ _ cur11 ->
                                                                                            case popBool cur11 of
                                                                                                PopBoolPi res -> res
                                                                                                PopBoolOk x11 _ _ cur12 ->
                                                                                                    case popFreshFlagTys x0 x3 x7 s3 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq0 cur13 ->
                                                                                                            case popFreshFlagTys x0 x5 x8 s5 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ peq1 cur14 ->
                                                                                                                    case popFreshFlagEs x0 x6 x9 s6 Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ peq2 cur15 ->
                                                                                                                            case popFreshBoth x8 x9 x10 Refl cur15 of
                                                                                                                                PopPremPi res -> res
                                                                                                                                PopPremOk _ _ peq3 cur16 ->
                                                                                                                                    case popFreshBoth x7 x10 x11 Refl cur16 of
                                                                                                                                        PopPremPi res -> res
                                                                                                                                        PopPremOk _ _ peq4 cur17 ->
                                                                                                                                            case peq0 of
                                                                                                                                                Refl ->
                                                                                                                                                    case peq1 of
                                                                                                                                                        Refl ->
                                                                                                                                                            case peq2 of
                                                                                                                                                                Refl ->
                                                                                                                                                                    case peq3 of
                                                                                                                                                                        Refl ->
                                                                                                                                                                            case peq4 of
                                                                                                                                                                                Refl ->
                                                                                                                                                                                    finishCursor NPApp Refl cur17 (RV3 FFreshFlagE (RVFreshFlagE x0 (ECon x1 x2 x3 x4 x5 [] x6) x11 Refl))
reflectMetaRule _ _ _ MFreshFlagETy _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popBool cur2 of
                        PopBoolPi res -> res
                        PopBoolOk x2 _ _ cur3 ->
                            case popFreshFlagTy x0 x1 x2 s1 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV3 FFreshFlagE (RVFreshFlagE x0 (ETy x1) x2 Refl))
reflectMetaRule _ _ _ MFreshFlagEsNil _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FFreshFlagEs (RVFreshFlagEs x0 [] True Refl))
reflectMetaRule _ _ _ MFreshFlagEsCons _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popExprs cur2 of
                        PopExprsPi res -> res
                        PopExprsOk x2 _ s2 _ cur3 ->
                            case popBool cur3 of
                                PopBoolPi res -> res
                                PopBoolOk x3 _ _ cur4 ->
                                    case popBool cur4 of
                                        PopBoolPi res -> res
                                        PopBoolOk x4 _ _ cur5 ->
                                            case popBool cur5 of
                                                PopBoolPi res -> res
                                                PopBoolOk x5 _ _ cur6 ->
                                                    case popFreshFlagE x0 x1 x3 s1 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popFreshFlagEs x0 x2 x4 s2 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case popFreshBoth x3 x4 x5 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq2 cur9 ->
                                                                            case peq0 of
                                                                                Refl ->
                                                                                    case peq1 of
                                                                                        Refl ->
                                                                                            case peq2 of
                                                                                                Refl ->
                                                                                                    finishCursor NPApp Refl cur9 (RV3 FFreshFlagEs (RVFreshFlagEs x0 (x1 : x2) x5 Refl))
reflectMetaRule _ _ _ MAllTagTmLenNil _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV3 FAllTagTmLen (RVAllTagTmLen [] [] True Refl))
reflectMetaRule _ _ _ MAllTagTmLenCons _ _ _ cur0 =
    case popSlotTags cur0 of
        PopSlotTagsPi res -> res
        PopSlotTagsOk x0 _ _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popExprs cur2 of
                        PopExprsPi res -> res
                        PopExprsOk x2 _ s2 _ cur3 ->
                            case popBool cur3 of
                                PopBoolPi res -> res
                                PopBoolOk x3 _ _ cur4 ->
                                    case popAllTagTmLen x0 x2 x3 s2 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV3 FAllTagTmLen (RVAllTagTmLen (TagTm : x0) (x1 : x2) x3 Refl))
reflectMetaRule _ _ _ MReflectMatch _ _ _ cur0 =
    case popMatchFlag cur0 of
        PopMatchFlagPi res -> res
        PopMatchFlagOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV2 FReflect (RVReflect (EMatch x0) (TTm (EMatch x0)) Refl))
reflectMetaRule _ _ _ MReflectVar _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV2 FReflect (RVReflect (EVar x0) (TVar x0) Refl))
reflectMetaRule _ _ _ MReflectConPro _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popTys cur2 of
                        PopTysPi res -> res
                        PopTysOk x2 _ s2 _ cur3 ->
                            case popSlotTags cur3 of
                                PopSlotTagsPi res -> res
                                PopSlotTagsOk x3 _ _ cur4 ->
                                    case popExprs cur4 of
                                        PopExprsPi res -> res
                                        PopExprsOk x4 _ s4 _ cur5 ->
                                            case popTys cur5 of
                                                PopTysPi res -> res
                                                PopTysOk x5 _ s5 _ cur6 ->
                                                    case popAllTagTmLen x3 x4 True s4 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popReflects x4 x5 s4 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV2 FReflect (RVReflect (ECon x0 x1 x2 x3 [] [] x4) (TPro x0 x1 x2 x5) Refl))
reflectMetaRule _ _ _ MReflectConNonVanillaEx _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popTys cur2 of
                        PopTysPi res -> res
                        PopTysOk x2 _ s2 _ cur3 ->
                            case popSlotTags cur3 of
                                PopSlotTagsPi res -> res
                                PopSlotTagsOk x3 _ _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTys cur5 of
                                                PopTysPi res -> res
                                                PopTysOk x5 _ s5 _ cur6 ->
                                                    case popRArgs cur6 of
                                                        PopRArgsPi res -> res
                                                        PopRArgsOk x6 _ s6 _ cur7 ->
                                                            case popExprs cur7 of
                                                                PopExprsPi res -> res
                                                                PopExprsOk x7 _ s7 _ cur8 ->
                                                                    finishCursor NPApp Refl cur8 (RV2 FReflect (RVReflect (ECon x0 x1 x2 x3 (x4 : x5) x6 x7) (TTm (ECon x0 x1 x2 x3 (x4 : x5) x6 x7)) Refl))
reflectMetaRule _ _ _ MReflectConNonVanillaEq _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popTys cur2 of
                        PopTysPi res -> res
                        PopTysOk x2 _ s2 _ cur3 ->
                            case popSlotTags cur3 of
                                PopSlotTagsPi res -> res
                                PopSlotTagsOk x3 _ _ cur4 ->
                                    case popRArg cur4 of
                                        PopRArgPi res -> res
                                        PopRArgOk x4 _ s4 _ cur5 ->
                                            case popRArgs cur5 of
                                                PopRArgsPi res -> res
                                                PopRArgsOk x5 _ s5 _ cur6 ->
                                                    case popExprs cur6 of
                                                        PopExprsPi res -> res
                                                        PopExprsOk x6 _ s6 _ cur7 ->
                                                            finishCursor NPApp Refl cur7 (RV2 FReflect (RVReflect (ECon x0 x1 x2 x3 [] (x4 : x5) x6) (TTm (ECon x0 x1 x2 x3 [] (x4 : x5) x6)) Refl))
reflectMetaRule _ _ _ MReflectConNonTm _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            case popNat cur1 of
                PopNatPi res -> res
                PopNatOk x1 _ _ cur2 ->
                    case popTys cur2 of
                        PopTysPi res -> res
                        PopTysOk x2 _ s2 _ cur3 ->
                            case popSlotTags cur3 of
                                PopSlotTagsPi res -> res
                                PopSlotTagsOk x3 _ _ cur4 ->
                                    case popExprs cur4 of
                                        PopExprsPi res -> res
                                        PopExprsOk x4 _ s4 _ cur5 ->
                                            case popAllTagTmLen x3 x4 False s4 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case peq0 of
                                                        Refl ->
                                                            finishCursor NPApp Refl cur6 (RV2 FReflect (RVReflect (ECon x0 x1 x2 x3 [] [] x4) (TTm (ECon x0 x1 x2 x3 [] [] x4)) Refl))
reflectMetaRule _ _ _ MReflectLam _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV2 FReflect (RVReflect (ELam ModeP TMultMany x0 x1) (TTm (ELam ModeP TMultMany x0 x1)) Refl))
reflectMetaRule _ _ _ MReflectLamR _ _ _ cur0 =
    case popRetVis cur0 of
        PopRetVisPi res -> res
        PopRetVisOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV2 FReflect (RVReflect (ELamR ModeP x0 TMultMany x1 x2) (TTm (ELamR ModeP x0 TMultMany x1 x2)) Refl))
reflectMetaRule _ _ _ MReflectApp _ _ _ cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV2 FReflect (RVReflect (EApp x0 x1) (TTm (EApp x0 x1)) Refl))
reflectMetaRule _ _ _ MReflectTLam _ _ _ cur0 =
    case popKind cur0 of
        PopKindPi res -> res
        PopKindOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV2 FReflect (RVReflect (ETLam ModeP x0 x1) (TTm (ETLam ModeP x0 x1)) Refl))
reflectMetaRule _ _ _ MReflectTApp _ _ _ cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV2 FReflect (RVReflect (ETApp x0 x1) (TTm (ETApp x0 x1)) Refl))
reflectMetaRule _ _ _ MReflectCoLam _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV2 FReflect (RVReflect (ECoLam x0 x1 x2) (TTm (ECoLam x0 x1 x2)) Refl))
reflectMetaRule _ _ _ MReflectCoLamR _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV2 FReflect (RVReflect (ECoLamR x0 x1 x2) (TTm (ECoLamR x0 x1 x2)) Refl))
reflectMetaRule _ _ _ MReflectCoApp _ _ _ cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV2 FReflect (RVReflect (ECoApp x0 x1) (TTm (ECoApp x0 x1)) Refl))
reflectMetaRule _ _ _ MReflectCoAppR _ _ _ cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 _ cur1 ->
            case popRCo cur1 of
                PopRCoPi res -> res
                PopRCoOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV2 FReflect (RVReflect (ECoAppR x0 x1) (TTm (ECoAppR x0 x1)) Refl))
reflectMetaRule _ _ _ MReflectCast _ _ _ cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV2 FReflect (RVReflect (ECast x0 x1) (TTm (ECast x0 x1)) Refl))
reflectMetaRule _ _ _ MReflectCastR _ _ _ cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 _ cur1 ->
            case popRCo cur1 of
                PopRCoPi res -> res
                PopRCoOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV2 FReflect (RVReflect (ECastR x0 x1) (TTm (ECastR x0 x1)) Refl))
reflectMetaRule _ _ _ MReflectCase _ _ _ cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popExprs cur2 of
                        PopExprsPi res -> res
                        PopExprsOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV2 FReflect (RVReflect (ECase TMultMany x0 x1 x2) (TTm (ECase TMultMany x0 x1 x2)) Refl))
reflectMetaRule _ _ _ MReflectCaseMatch _ _ _ cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popExpr cur3 of
                                PopExprPi res -> res
                                PopExprOk x3 _ s3 _ cur4 ->
                                    finishCursor NPApp Refl cur4 (RV2 FReflect (RVReflect (ECaseMatch x0 x1 x2 x3) (TTm (ECaseMatch x0 x1 x2 x3)) Refl))
reflectMetaRule _ _ _ MReflectCaseR _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popCo cur2 of
                        PopCoPi res -> res
                        PopCoOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popExprs cur4 of
                                        PopExprsPi res -> res
                                        PopExprsOk x4 _ s4 _ cur5 ->
                                            finishCursor NPApp Refl cur5 (RV2 FReflect (RVReflect (ECaseR TMultMany x0 x1 x2 x3 x4) (TTm (ECaseR TMultMany x0 x1 x2 x3 x4)) Refl))
reflectMetaRule _ _ _ MReflectLet _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV2 FReflect (RVReflect (ELet TMultMany x0 x1 x2) (TTm (ELet TMultMany x0 x1 x2)) Refl))
reflectMetaRule _ _ _ MReflectFix _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popExpr cur1 of
                PopExprPi res -> res
                PopExprOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV2 FReflect (RVReflect (EFix x0 x1) (TTm (EFix x0 x1)) Refl))
reflectMetaRule _ _ _ MReflectTy _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            finishCursor NPApp Refl cur1 (RV2 FReflect (RVReflect (ETy x0) x0 Refl))
reflectMetaRule _ _ _ MReflectAbsurd _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popCo cur1 of
                PopCoPi res -> res
                PopCoOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV2 FReflect (RVReflect (EAbsurd x0 x1) (TTm (EAbsurd x0 x1)) Refl))
reflectMetaRule _ _ _ MReflectsNil _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV2 FReflects (RVReflects [] [] Refl))
reflectMetaRule _ _ _ MReflectsCons _ _ _ cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 _ cur1 ->
            case popExprs cur1 of
                PopExprsPi res -> res
                PopExprsOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popTys cur3 of
                                PopTysPi res -> res
                                PopTysOk x3 _ s3 _ cur4 ->
                                    case popReflect x0 x2 s0 s2 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case popReflects x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq1 cur6 ->
                                                    case peq0 of
                                                        Refl ->
                                                            case peq1 of
                                                                Refl ->
                                                                    finishCursor NPApp Refl cur6 (RV2 FReflects (RVReflects (x0 : x1) (x2 : x3) Refl))
reflectMetaRule _ _ _ MTagsTmTysNil _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV2 FTagsTmTys (RVTagsTmTys [] [] Refl))
reflectMetaRule _ _ _ MTagsTmTysCons _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTys cur1 of
                PopTysPi res -> res
                PopTysOk x1 _ s1 _ cur2 ->
                    case popSlotTags cur2 of
                        PopSlotTagsPi res -> res
                        PopSlotTagsOk x2 _ _ cur3 ->
                            case popTagsTmTys x1 x2 s1 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV2 FTagsTmTys (RVTagsTmTys (x0 : x1) (TagTm : x2) Refl))
reflectMetaRule _ _ _ MUnreflectMatchability _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV2 FUnreflect (RVUnreflect TMatchability (ETy TMatchability) Refl))
reflectMetaRule _ _ _ MUnreflectVar _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV2 FUnreflect (RVUnreflect (TVar x0) (EVar x0) Refl))
reflectMetaRule _ _ _ MUnreflectPro _ _ _ cur0 =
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
                                    case popSlotTags cur4 of
                                        PopSlotTagsPi res -> res
                                        PopSlotTagsOk x4 _ _ cur5 ->
                                            case popExprs cur5 of
                                                PopExprsPi res -> res
                                                PopExprsOk x5 _ s5 _ cur6 ->
                                                    case popTagsTmTys x3 x4 s3 Refl cur6 of
                                                        PopPremPi res -> res
                                                        PopPremOk _ _ peq0 cur7 ->
                                                            case popUnreflects x3 x5 s3 s5 Refl cur7 of
                                                                PopPremPi res -> res
                                                                PopPremOk _ _ peq1 cur8 ->
                                                                    case peq0 of
                                                                        Refl ->
                                                                            case peq1 of
                                                                                Refl ->
                                                                                    finishCursor NPApp Refl cur8 (RV2 FUnreflect (RVUnreflect (TPro x0 x1 x2 x3) (ECon x0 x1 x2 x4 [] [] x5) Refl))
reflectMetaRule _ _ _ MUnreflectTm _ _ _ cur0 =
    case popExpr cur0 of
        PopExprPi res -> res
        PopExprOk x0 _ s0 _ cur1 ->
            finishCursor NPApp Refl cur1 (RV2 FUnreflect (RVUnreflect (TTm x0) x0 Refl))
reflectMetaRule _ _ _ MUnreflectArr _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV2 FUnreflect (RVUnreflect (TArr ModeP x0 TMultMany x1 x2) (ETy (TArr ModeP x0 TMultMany x1 x2)) Refl))
reflectMetaRule _ _ _ MUnreflectAll _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popKind cur1 of
                PopKindPi res -> res
                PopKindOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV2 FUnreflect (RVUnreflect (TAll ModeP x0 x1 x2) (ETy (TAll ModeP x0 x1 x2)) Refl))
reflectMetaRule _ _ _ MUnreflectPi _ _ _ cur0 =
    case popRetVis cur0 of
        PopRetVisPi res -> res
        PopRetVisOk x0 _ _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV2 FUnreflect (RVUnreflect (TPi ModeP x0 TMultMany x1 x2) (ETy (TPi ModeP x0 TMultMany x1 x2)) Refl))
reflectMetaRule _ _ _ MUnreflectCoArr _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV2 FUnreflect (RVUnreflect (TCoArr x0 x1 x2) (ETy (TCoArr x0 x1 x2)) Refl))
reflectMetaRule _ _ _ MUnreflectCoArrR _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV2 FUnreflect (RVUnreflect (TCoArrR x0 x1 x2) (ETy (TCoArrR x0 x1 x2)) Refl))
reflectMetaRule _ _ _ MUnreflectCon _ _ _ cur0 =
    case popNat cur0 of
        PopNatPi res -> res
        PopNatOk x0 _ _ cur1 ->
            finishCursor NPApp Refl cur1 (RV2 FUnreflect (RVUnreflect (TCon x0) (ETy (TCon x0)) Refl))
reflectMetaRule _ _ _ MUnreflectApp _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV2 FUnreflect (RVUnreflect (TApp x0 x1) (ETy (TApp x0 x1)) Refl))
reflectMetaRule _ _ _ MUnreflectsNil _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV2 FUnreflects (RVUnreflects [] [] Refl))
reflectMetaRule _ _ _ MUnreflectsCons _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTys cur1 of
                PopTysPi res -> res
                PopTysOk x1 _ s1 _ cur2 ->
                    case popExpr cur2 of
                        PopExprPi res -> res
                        PopExprOk x2 _ s2 _ cur3 ->
                            case popExprs cur3 of
                                PopExprsPi res -> res
                                PopExprsOk x3 _ s3 _ cur4 ->
                                    case popUnreflect x0 x2 s0 s2 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case popUnreflects x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq1 cur6 ->
                                                    case peq0 of
                                                        Refl ->
                                                            case peq1 of
                                                                Refl ->
                                                                    finishCursor NPApp Refl cur6 (RV2 FUnreflects (RVUnreflects (x0 : x1) (x2 : x3) Refl))
reflectMetaRule _ _ _ MApplyTyArgsNil _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FApplyTyArgs (RVApplyTyArgs x0 [] x0 Refl))
reflectMetaRule _ _ _ MApplyTyArgsCons _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTys cur2 of
                        PopTysPi res -> res
                        PopTysOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popApplyTyArgs (TApp x0 x1) x2 x3 (supTApp s0 s1) s2 s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV3 FApplyTyArgs (RVApplyTyArgs x0 (x1 : x2) x3 Refl))
reflectMetaRule _ _ _ MRevAppendTysNil _ _ _ cur0 =
    case popTys cur0 of
        PopTysPi res -> res
        PopTysOk x0 _ s0 _ cur1 ->
            finishCursor NPApp Refl cur1 (RV3 FRevAppendTys (RVRevAppendTys [] x0 x0 Refl))
reflectMetaRule _ _ _ MRevAppendTysCons _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTys cur1 of
                PopTysPi res -> res
                PopTysOk x1 _ s1 _ cur2 ->
                    case popTys cur2 of
                        PopTysPi res -> res
                        PopTysOk x2 _ s2 _ cur3 ->
                            case popTys cur3 of
                                PopTysPi res -> res
                                PopTysOk x3 _ s3 _ cur4 ->
                                    case popRevAppendTys x1 (x0 : x2) x3 s1 (supTysCons s0 s2) s3 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV3 FRevAppendTys (RVRevAppendTys (x0 : x1) x2 x3 Refl))
reflectMetaRule _ _ _ MTyArgsNil _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV2 FTyArgs (RVTyArgs [] [] Refl))
reflectMetaRule _ _ _ MTyArgsCons _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTys cur1 of
                PopTysPi res -> res
                PopTysOk x1 _ s1 _ cur2 ->
                    case popArgs cur2 of
                        PopArgsPi res -> res
                        PopArgsOk x2 _ s2 _ cur3 ->
                            case popTyArgs x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV2 FTyArgs (RVTyArgs (x0 : x1) ((ArgTy x0) : x2) Refl))
reflectMetaRule _ _ _ MSlotOrderNil _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV2 FSlotOrder (RVSlotOrder [] [] Refl))
reflectMetaRule _ _ _ MSlotOrderExType _ _ _ cur0 =
    case popSlots cur0 of
        PopSlotsPi res -> res
        PopSlotsOk x0 _ s0 _ cur1 ->
            case popSlotTags cur1 of
                PopSlotTagsPi res -> res
                PopSlotTagsOk x1 _ _ cur2 ->
                    case popSlotOrder x0 x1 s0 Refl cur2 of
                        PopPremPi res -> res
                        PopPremOk _ _ peq0 cur3 ->
                            case peq0 of
                                Refl ->
                                    finishCursor NPApp Refl cur3 (RV2 FSlotOrder (RVSlotOrder ((SEx KType) : x0) (TagTy : x1) Refl))
reflectMetaRule _ _ _ MSlotOrderExTy _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popSlots cur1 of
                PopSlotsPi res -> res
                PopSlotsOk x1 _ s1 _ cur2 ->
                    case popSlotTags cur2 of
                        PopSlotTagsPi res -> res
                        PopSlotTagsOk x2 _ _ cur3 ->
                            case popSlotOrder x1 x2 s1 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV2 FSlotOrder (RVSlotOrder ((SEx (KTy x0)) : x1) (TagTyK : x2) Refl))
reflectMetaRule _ _ _ MSlotOrderExFun _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popKind cur1 of
                PopKindPi res -> res
                PopKindOk x1 _ s1 _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            case popSlots cur3 of
                                PopSlotsPi res -> res
                                PopSlotsOk x3 _ s3 _ cur4 ->
                                    case popSlotTags cur4 of
                                        PopSlotTagsPi res -> res
                                        PopSlotTagsOk x4 _ _ cur5 ->
                                            case popSlotOrder x3 x4 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq0 cur6 ->
                                                    case peq0 of
                                                        Refl ->
                                                            finishCursor NPApp Refl cur6 (RV2 FSlotOrder (RVSlotOrder ((SEx (KFun x0 x1 x2)) : x3) (TagTyArr : x4) Refl))
reflectMetaRule _ _ _ MSlotOrderEq _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popSlots cur2 of
                        PopSlotsPi res -> res
                        PopSlotsOk x2 _ s2 _ cur3 ->
                            case popSlotTags cur3 of
                                PopSlotTagsPi res -> res
                                PopSlotTagsOk x3 _ _ cur4 ->
                                    case popSlotOrder x2 x3 s2 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV2 FSlotOrder (RVSlotOrder ((SEq (MkEqn x0 x1)) : x2) (TagCo : x3) Refl))
reflectMetaRule _ _ _ MSlotOrderEqR _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popSlots cur2 of
                        PopSlotsPi res -> res
                        PopSlotsOk x2 _ s2 _ cur3 ->
                            case popSlotTags cur3 of
                                PopSlotTagsPi res -> res
                                PopSlotTagsOk x3 _ _ cur4 ->
                                    case popSlotOrder x2 x3 s2 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    finishCursor NPApp Refl cur5 (RV2 FSlotOrder (RVSlotOrder ((SEqR (MkEqn x0 x1)) : x2) (TagCo : x3) Refl))
reflectMetaRule _ _ _ MSlotOrderField _ _ _ cur0 =
    case popBool cur0 of
        PopBoolPi res -> res
        PopBoolOk m _ _ cur0b ->
            case popTy cur0b of
                PopTyPi res -> res
                PopTyOk x0 _ s0 _ cur1 ->
                    case popSlots cur1 of
                        PopSlotsPi res -> res
                        PopSlotsOk x1 _ s1 _ cur2 ->
                            case popSlotTags cur2 of
                                PopSlotTagsPi res -> res
                                PopSlotTagsOk x2 _ _ cur3 ->
                                    case popSlotOrder x1 x2 s1 Refl cur3 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur4 ->
                                            case peq0 of
                                                Refl -> case revealBool m of
                                                    Reveal False Refl -> finishCursor NPApp Refl cur4 (RV2 FSlotOrder (RVSlotOrder ((SField TMultMany x0) : x1) (TagTm : x2) Refl))
                                                    Reveal True Refl -> finishCursor NPApp Refl cur4 (RV2 FSlotOrder (RVSlotOrder ((SField TMultOne x0) : x1) (TagTm : x2) Refl))
reflectMetaRule _ _ _ MDeclKindNil _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV2 FDeclKind (RVDeclKind [] KType Refl))
reflectMetaRule _ _ _ MDeclKindCons _ _ _ cur0 =
    case popKind cur0 of
        PopKindPi res -> res
        PopKindOk x0 _ s0 _ cur1 ->
            case popKinds cur1 of
                PopKindsPi res -> res
                PopKindsOk x1 _ s1 _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            case popDeclKind x1 x2 s1 s2 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case peq0 of
                                        Refl ->
                                            finishCursor NPApp Refl cur4 (RV2 FDeclKind (RVDeclKind (x0 : x1) (KFun (TTm (EMatch Matchable)) x0 x2) Refl))
reflectMetaRule _ _ _ MRelEntryTypeKType _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV2 FRelEntry (RVRelEntry (EType KType) (EType KType) Refl))
reflectMetaRule _ _ _ MRelEntryTypeKTy _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            finishCursor NPApp Refl cur1 (RV2 FRelEntry (RVRelEntry (EType (KTy x0)) (ETypeR x0) Refl))
reflectMetaRule _ _ _ MRelEntryTypeKFun _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popKind cur1 of
                PopKindPi res -> res
                PopKindOk x1 _ s1 _ cur2 ->
                    case popKind cur2 of
                        PopKindPi res -> res
                        PopKindOk x2 _ s2 _ cur3 ->
                            finishCursor NPApp Refl cur3 (RV2 FRelEntry (RVRelEntry (EType (KFun x0 x1 x2)) (EType (KFun x0 x1 x2)) Refl))
reflectMetaRule _ _ _ MRelEntryTerm _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            finishCursor NPApp Refl cur1 (RV2 FRelEntry (RVRelEntry (ETerm x0) (ETerm x0) Refl))
reflectMetaRule _ _ _ MRelEntryRet _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            finishCursor NPApp Refl cur1 (RV2 FRelEntry (RVRelEntry (ERet x0) (ERet x0) Refl))
reflectMetaRule _ _ _ MRelEntryCoer _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV2 FRelEntry (RVRelEntry (ECoer x0 x1) (ECoer x0 x1) Refl))
reflectMetaRule _ _ _ MRelEntryCoerR _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV2 FRelEntry (RVRelEntry (ECoerR x0 x1) (ECoerR x0 x1) Refl))
reflectMetaRule _ _ _ MRelEntryTypeR _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            finishCursor NPApp Refl cur1 (RV2 FRelEntry (RVRelEntry (ETypeR x0) (ETypeR x0) Refl))
reflectMetaRule _ _ _ MRelCtxNil _ _ _ cur0 =
    finishCursor NPApp Refl cur0 (RV2 FRelCtx (RVRelCtx [] [] Refl))
reflectMetaRule _ _ _ MRelCtxCons _ _ _ cur0 =
    case popEntry cur0 of
        PopEntryPi res -> res
        PopEntryOk x0 _ s0 _ cur1 ->
            case popCtx cur1 of
                PopCtxPi res -> res
                PopCtxOk x1 _ s1 _ cur2 ->
                    case popEntry cur2 of
                        PopEntryPi res -> res
                        PopEntryOk x2 _ s2 _ cur3 ->
                            case popCtx cur3 of
                                PopCtxPi res -> res
                                PopCtxOk x3 _ s3 _ cur4 ->
                                    case popRelEntry x0 x2 s0 s2 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq0 cur5 ->
                                            case popRelCtx x1 x3 s1 s3 Refl cur5 of
                                                PopPremPi res -> res
                                                PopPremOk _ _ peq1 cur6 ->
                                                    case peq0 of
                                                        Refl ->
                                                            case peq1 of
                                                                Refl ->
                                                                    finishCursor NPApp Refl cur6 (RV2 FRelCtx (RVRelCtx (x0 : x1) (x2 : x3) Refl))
reflectMetaRule _ _ _ MMkRetFunReqTrue _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popTy cur2 of
                        PopTyPi res -> res
                        PopTyOk x2 _ s2 _ cur3 ->
                            case popFreshFlagTy Zero x1 True s1 Refl cur3 of
                                PopPremPi res -> res
                                PopPremOk _ _ peq0 cur4 ->
                                    case popSubstTy Zero (Repl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) x1 x2 supLowerRepl s1 s2 Refl cur4 of
                                        PopPremPi res -> res
                                        PopPremOk _ _ peq1 cur5 ->
                                            case peq0 of
                                                Refl ->
                                                    case peq1 of
                                                        Refl ->
                                                            finishCursor NPApp Refl cur5 (RV4 FMkRetFun (RVMkRetFun Required x0 x1 (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany x0 x2) Refl))
reflectMetaRule _ _ _ MMkRetFunReqFalse _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popFreshFlagTy Zero x1 False s1 Refl cur2 of
                        PopPremPi res -> res
                        PopPremOk _ _ peq0 cur3 ->
                            case peq0 of
                                Refl ->
                                    finishCursor NPApp Refl cur3 (RV4 FMkRetFun (RVMkRetFun Required x0 x1 (TPi ModeP Required TMultMany x0 x1) Refl))
reflectMetaRule _ _ _ MMkRetFunSpec _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FMkRetFun (RVMkRetFun Specified x0 x1 (TPi ModeP Specified TMultMany x0 x1) Refl))
reflectMetaRule _ _ _ MMkRetFunInf _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FMkRetFun (RVMkRetFun Inferred x0 x1 (TPi ModeP Inferred TMultMany x0 x1) Refl))
reflectMetaRule _ _ _ MMkRetFunDict _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FMkRetFun (RVMkRetFun Dictionary x0 x1 (TPi ModeP Dictionary TMultMany x0 x1) Refl))
reflectMetaRule _ _ _ MGaltTyNil _ _ _ cur0 =
    case popArgs cur0 of
        PopArgsPi res -> res
        PopArgsOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    finishCursor NPApp Refl cur2 (RV4 FGaltTy (RVGaltTy [] x0 x1 x1 Refl))
reflectMetaRule _ _ _ MGaltTyEx _ _ _ cur0 =
    case popKind cur0 of
        PopKindPi res -> res
        PopKindOk x0 _ s0 _ cur1 ->
            case popSlots cur1 of
                PopSlotsPi res -> res
                PopSlotsOk x1 _ s1 _ cur2 ->
                    case popArgs cur2 of
                        PopArgsPi res -> res
                        PopArgsOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popKind cur4 of
                                        PopKindPi res -> res
                                        PopKindOk x4 _ s4 _ cur5 ->
                                            case popArgs cur5 of
                                                PopArgsPi res -> res
                                                PopArgsOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popTy cur7 of
                                                                PopTyPi res -> res
                                                                PopTyOk x7 _ s7 _ cur8 ->
                                                                    case popSubstParamsKindD Zero x2 x0 x4 s2 s0 s4 Refl cur8 of
                                                                        PopPremPi res -> res
                                                                        PopPremOk _ _ peq0 cur9 ->
                                                                            case popShiftArgs Zero x2 x5 s2 s5 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq1 cur10 ->
                                                                                    case popShiftTy Zero x3 x6 s3 s6 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq2 cur11 ->
                                                                                            case popGaltTy x1 ((ArgTy (TVar Zero)) : x5) x6 x7 s1 (supArgsCons (supArgTy (supTVar Zero)) s5) s6 s7 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq3 cur12 ->
                                                                                                    case peq0 of
                                                                                                        Refl ->
                                                                                                            case peq1 of
                                                                                                                Refl ->
                                                                                                                    case peq2 of
                                                                                                                        Refl ->
                                                                                                                            case peq3 of
                                                                                                                                Refl ->
                                                                                                                                    finishCursor NPApp Refl cur12 (RV4 FGaltTy (RVGaltTy ((SEx x0) : x1) x2 x3 (TAll ModeP (TTm (EMatch Unmatchable)) x4 x7) Refl))
reflectMetaRule _ _ _ MGaltTyEq _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popSlots cur2 of
                        PopSlotsPi res -> res
                        PopSlotsOk x2 _ s2 _ cur3 ->
                            case popArgs cur3 of
                                PopArgsPi res -> res
                                PopArgsOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popArgs cur7 of
                                                                PopArgsPi res -> res
                                                                PopArgsOk x7 _ s7 _ cur8 ->
                                                                    case popTy cur8 of
                                                                        PopTyPi res -> res
                                                                        PopTyOk x8 _ s8 _ cur9 ->
                                                                            case popTy cur9 of
                                                                                PopTyPi res -> res
                                                                                PopTyOk x9 _ s9 _ cur10 ->
                                                                                    case popSubstParamsD Zero x3 x0 x5 s3 s0 s5 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq0 cur11 ->
                                                                                            case popSubstParamsD Zero x3 x1 x6 s3 s1 s6 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq1 cur12 ->
                                                                                                    case popShiftArgs Zero x3 x7 s3 s7 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq2 cur13 ->
                                                                                                            case popShiftTy Zero x4 x8 s4 s8 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ peq3 cur14 ->
                                                                                                                    case popGaltTy x2 ((ArgCo (CoVar Zero)) : x7) x8 x9 s2 (supArgsCons (supArgCo (supCoVar Zero)) s7) s8 s9 Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ peq4 cur15 ->
                                                                                                                            case peq0 of
                                                                                                                                Refl ->
                                                                                                                                    case peq1 of
                                                                                                                                        Refl ->
                                                                                                                                            case peq2 of
                                                                                                                                                Refl ->
                                                                                                                                                    case peq3 of
                                                                                                                                                        Refl ->
                                                                                                                                                            case peq4 of
                                                                                                                                                                Refl ->
                                                                                                                                                                    finishCursor NPApp Refl cur15 (RV4 FGaltTy (RVGaltTy ((SEq (MkEqn x0 x1)) : x2) x3 x4 (TCoArr x5 x6 x9) Refl))
reflectMetaRule _ _ _ MGaltTyEqR _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popSlots cur2 of
                        PopSlotsPi res -> res
                        PopSlotsOk x2 _ s2 _ cur3 ->
                            case popArgs cur3 of
                                PopArgsPi res -> res
                                PopArgsOk x3 _ s3 _ cur4 ->
                                    case popTy cur4 of
                                        PopTyPi res -> res
                                        PopTyOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popTy cur6 of
                                                        PopTyPi res -> res
                                                        PopTyOk x6 _ s6 _ cur7 ->
                                                            case popArgs cur7 of
                                                                PopArgsPi res -> res
                                                                PopArgsOk x7 _ s7 _ cur8 ->
                                                                    case popTy cur8 of
                                                                        PopTyPi res -> res
                                                                        PopTyOk x8 _ s8 _ cur9 ->
                                                                            case popTy cur9 of
                                                                                PopTyPi res -> res
                                                                                PopTyOk x9 _ s9 _ cur10 ->
                                                                                    case popSubstParamsD Zero x3 x0 x5 s3 s0 s5 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq0 cur11 ->
                                                                                            case popSubstParamsD Zero x3 x1 x6 s3 s1 s6 Refl cur11 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq1 cur12 ->
                                                                                                    case popShiftArgs Zero x3 x7 s3 s7 Refl cur12 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq2 cur13 ->
                                                                                                            case popShiftTy Zero x4 x8 s4 s8 Refl cur13 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ peq3 cur14 ->
                                                                                                                    case popGaltTy x2 x7 x8 x9 s2 s7 s8 s9 Refl cur14 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ peq4 cur15 ->
                                                                                                                            case peq0 of
                                                                                                                                Refl ->
                                                                                                                                    case peq1 of
                                                                                                                                        Refl ->
                                                                                                                                            case peq2 of
                                                                                                                                                Refl ->
                                                                                                                                                    case peq3 of
                                                                                                                                                        Refl ->
                                                                                                                                                            case peq4 of
                                                                                                                                                                Refl ->
                                                                                                                                                                    finishCursor NPApp Refl cur15 (RV4 FGaltTy (RVGaltTy ((SEqR (MkEqn x0 x1)) : x2) x3 x4 (TCoArrR x5 x6 x9) Refl))
reflectMetaRule _ _ _ MGaltTyField _ _ _ cur0 =
    case popBool cur0 of
        PopBoolPi res -> res
        PopBoolOk m _ _ cur0b ->
            case popTy cur0b of
                PopTyPi res -> res
                PopTyOk x0 _ s0 _ cur1 ->
                    case popSlots cur1 of
                        PopSlotsPi res -> res
                        PopSlotsOk x1 _ s1 _ cur2 ->
                            case popArgs cur2 of
                                PopArgsPi res -> res
                                PopArgsOk x2 _ s2 _ cur3 ->
                                    case popTy cur3 of
                                        PopTyPi res -> res
                                        PopTyOk x3 _ s3 _ cur4 ->
                                            case popTy cur4 of
                                                PopTyPi res -> res
                                                PopTyOk x4 _ s4 _ cur5 ->
                                                    case popArgs cur5 of
                                                        PopArgsPi res -> res
                                                        PopArgsOk x5 _ s5 _ cur6 ->
                                                            case popTy cur6 of
                                                                PopTyPi res -> res
                                                                PopTyOk x6 _ s6 _ cur7 ->
                                                                    case popTy cur7 of
                                                                        PopTyPi res -> res
                                                                        PopTyOk x7 _ s7 _ cur8 ->
                                                                            case popTy cur8 of
                                                                                PopTyPi res -> res
                                                                                PopTyOk x8 _ s8 _ cur9 ->
                                                                                    case popSubstParamsD Zero x2 x0 x4 s2 s0 s4 Refl cur9 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq0 cur10 ->
                                                                                            case popShiftArgs Zero x2 x5 s2 s5 Refl cur10 of
                                                                                                PopPremPi res -> res
                                                                                                PopPremOk _ _ peq1 cur11 ->
                                                                                                    case popShiftTy Zero x3 x6 s3 s6 Refl cur11 of
                                                                                                        PopPremPi res -> res
                                                                                                        PopPremOk _ _ peq2 cur12 ->
                                                                                                            case popGaltTy x1 ((ArgTy (TVar Zero)) : x5) x6 x7 s1 (supArgsCons (supArgTy (supTVar Zero)) s5) s6 s7 Refl cur12 of
                                                                                                                PopPremPi res -> res
                                                                                                                PopPremOk _ _ peq3 cur13 ->
                                                                                                                    case popMkRetFun Required x4 x7 x8 s4 s7 s8 Refl cur13 of
                                                                                                                        PopPremPi res -> res
                                                                                                                        PopPremOk _ _ peq4 cur14 ->
                                                                                                                            case peq0 of
                                                                                                                                Refl ->
                                                                                                                                    case peq1 of
                                                                                                                                        Refl ->
                                                                                                                                            case peq2 of
                                                                                                                                                Refl ->
                                                                                                                                                    case peq3 of
                                                                                                                                                        Refl ->
                                                                                                                                                            case peq4 of
                                                                                                                                                                Refl -> case revealBool m of
                                                                                                                                                                    Reveal False Refl -> finishCursor NPApp Refl cur14 (RV4 FGaltTy (RVGaltTy ((SField TMultMany x0) : x1) x2 x3 x8 Refl))
                                                                                                                                                                    Reveal True Refl -> finishCursor NPApp Refl cur14 (RV4 FGaltTy (RVGaltTy ((SField TMultOne x0) : x1) x2 x3 x8 Refl))
reflectMetaRule _ _ _ MAltTyNil _ _ _ cur0 =
    case popArgs cur0 of
        PopArgsPi res -> res
        PopArgsOk x0 _ s0 _ cur1 ->
            case popTy cur1 of
                PopTyPi res -> res
                PopTyOk x1 _ s1 _ cur2 ->
                    case popNat cur2 of
                        PopNatPi res -> res
                        PopNatOk x2 _ _ cur3 ->
                            case popNat cur3 of
                                PopNatPi res -> res
                                PopNatOk x3 _ _ cur4 ->
                                    case popTys cur4 of
                                        PopTysPi res -> res
                                        PopTysOk x4 _ s4 _ cur5 ->
                                            case popTy cur5 of
                                                PopTyPi res -> res
                                                PopTyOk x5 _ s5 _ cur6 ->
                                                    case popTys cur6 of
                                                        PopTysPi res -> res
                                                        PopTysOk x6 _ s6 _ cur7 ->
                                                            case popTys cur7 of
                                                                PopTysPi res -> res
                                                                PopTysOk x7 _ s7 _ cur8 ->
                                                                    case popTy cur8 of
                                                                        PopTyPi res -> res
                                                                        PopTyOk x8 _ s8 _ cur9 ->
                                                                            case popRevAppendTys x6 [] x7 s6 supTysNil s7 Refl cur9 of
                                                                                PopPremPi res -> res
                                                                                PopPremOk _ _ peq0 cur10 ->
                                                                                    case popShiftTy Zero x5 x8 s5 s8 Refl cur10 of
                                                                                        PopPremPi res -> res
                                                                                        PopPremOk _ _ peq1 cur11 ->
                                                                                            case peq0 of
                                                                                                Refl ->
                                                                                                    case peq1 of
                                                                                                        Refl ->
                                                                                                            finishCursor NPApp Refl cur11 (RV9 FAltTy (RVAltTy [] x0 x1 x2 x3 x4 x5 x6 (TCoArr x1 (TPro x2 x3 x4 x7) x8) Refl))
reflectMetaRule _ _ _ MAltTyCons _ _ _ cur0 =
    case popTy cur0 of
        PopTyPi res -> res
        PopTyOk x0 _ s0 _ cur1 ->
            case popTys cur1 of
                PopTysPi res -> res
                PopTysOk x1 _ s1 _ cur2 ->
                    case popArgs cur2 of
                        PopArgsPi res -> res
                        PopArgsOk x2 _ s2 _ cur3 ->
                            case popTy cur3 of
                                PopTyPi res -> res
                                PopTyOk x3 _ s3 _ cur4 ->
                                    case popNat cur4 of
                                        PopNatPi res -> res
                                        PopNatOk x4 _ _ cur5 ->
                                            case popNat cur5 of
                                                PopNatPi res -> res
                                                PopNatOk x5 _ _ cur6 ->
                                                    case popTys cur6 of
                                                        PopTysPi res -> res
                                                        PopTysOk x6 _ s6 _ cur7 ->
                                                            case popTy cur7 of
                                                                PopTyPi res -> res
                                                                PopTyOk x7 _ s7 _ cur8 ->
                                                                    case popTys cur8 of
                                                                        PopTysPi res -> res
                                                                        PopTysOk x8 _ s8 _ cur9 ->
                                                                            case popTy cur9 of
                                                                                PopTyPi res -> res
                                                                                PopTyOk x9 _ s9 _ cur10 ->
                                                                                    case popArgs cur10 of
                                                                                        PopArgsPi res -> res
                                                                                        PopArgsOk x10 _ s10 _ cur11 ->
                                                                                            case popTy cur11 of
                                                                                                PopTyPi res -> res
                                                                                                PopTyOk x11 _ s11 _ cur12 ->
                                                                                                    case popTys cur12 of
                                                                                                        PopTysPi res -> res
                                                                                                        PopTysOk x12 _ s12 _ cur13 ->
                                                                                                            case popTy cur13 of
                                                                                                                PopTyPi res -> res
                                                                                                                PopTyOk x13 _ s13 _ cur14 ->
                                                                                                                    case popTys cur14 of
                                                                                                                        PopTysPi res -> res
                                                                                                                        PopTysOk x14 _ s14 _ cur15 ->
                                                                                                                            case popTy cur15 of
                                                                                                                                PopTyPi res -> res
                                                                                                                                PopTyOk x15 _ s15 _ cur16 ->
                                                                                                                                    case popSubstParamsD Zero x2 x0 x9 s2 s0 s9 Refl cur16 of
                                                                                                                                        PopPremPi res -> res
                                                                                                                                        PopPremOk _ _ peq0 cur17 ->
                                                                                                                                            case popShiftArgs Zero x2 x10 s2 s10 Refl cur17 of
                                                                                                                                                PopPremPi res -> res
                                                                                                                                                PopPremOk _ _ peq1 cur18 ->
                                                                                                                                                    case popShiftTy Zero x3 x11 s3 s11 Refl cur18 of
                                                                                                                                                        PopPremPi res -> res
                                                                                                                                                        PopPremOk _ _ peq2 cur19 ->
                                                                                                                                                            case popShiftTys Zero x6 x12 s6 s12 Refl cur19 of
                                                                                                                                                                PopPremPi res -> res
                                                                                                                                                                PopPremOk _ _ peq3 cur20 ->
                                                                                                                                                                    case popShiftTy Zero x7 x13 s7 s13 Refl cur20 of
                                                                                                                                                                        PopPremPi res -> res
                                                                                                                                                                        PopPremOk _ _ peq4 cur21 ->
                                                                                                                                                                            case popShiftTys Zero x8 x14 s8 s14 Refl cur21 of
                                                                                                                                                                                PopPremPi res -> res
                                                                                                                                                                                PopPremOk _ _ peq5 cur22 ->
                                                                                                                                                                                    case popAltTy x1 ((ArgTy (TVar Zero)) : x10) x11 x4 x5 x12 x13 ((TVar Zero) : x14) x15 s1 (supArgsCons (supArgTy (supTVar Zero)) s10) s11 s12 s13 (supTysCons (supTVar Zero) s14) s15 Refl cur22 of
                                                                                                                                                                                        PopPremPi res -> res
                                                                                                                                                                                        PopPremOk _ _ peq6 cur23 ->
                                                                                                                                                                                            case peq0 of
                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                    case peq1 of
                                                                                                                                                                                                        Refl ->
                                                                                                                                                                                                            case peq2 of
                                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                                    case peq3 of
                                                                                                                                                                                                                        Refl ->
                                                                                                                                                                                                                            case peq4 of
                                                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                                                    case peq5 of
                                                                                                                                                                                                                                        Refl ->
                                                                                                                                                                                                                                            case peq6 of
                                                                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                                                                    finishCursor NPApp Refl cur23 (RV9 FAltTy (RVAltTy (x0 : x1) x2 x3 x4 x5 x6 x7 x8 (TPi ModeP Required TMultMany x9 x15) Refl))
