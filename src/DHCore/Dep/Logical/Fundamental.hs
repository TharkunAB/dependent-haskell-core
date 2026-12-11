{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The closed fundamental theorem of the logical relation of
"DHCore.Dep.Logical.NbE", and its corollaries: normalization, canonical
forms and reification.

This module is above "DHCore.Dep.Logical.NbE", so that the fundamental
theorem can use the proofs of "DHCore.Dep.Logical.FixNat" (PLAN Slice 15
D1), which import "DHCore.Dep.Logical.NbE".
-}
module DHCore.Dep.Logical.Fundamental (
    logicalFundamentalClosed (..),
    logicalNormalize (..),
    logicalNormalizeRuntime (..),
    logicalNormalizeNeed (..),
    logicalCanonicalData (..),
    logicalCanonicalMatch (..),
    logicalCanonicalPrim (..),
    reifyClosed (..),
) where

import DHCore.Dep.Complete (absurdClosedWith)
import DHCore.Dep.Context (
    Is (..),
    Is2 (..),
    applyArgsSplit,
    lookupVal,
    typeOfD,
 )
import DHCore.Dep.Erase (
    eraseTy (..),
    eraseTys (..),
 )
import DHCore.Dep.EraseThm (eraseSteps, eraseTerm (..))
import DHCore.Dep.EraseThm.CallByNeed.Adequacy (needCompleteDirect)
import DHCore.Dep.EraseThm.Step (eraseValue)
import DHCore.Dep.Lemmas (
    substShiftTy,
 )
import DHCore.Dep.Logical.FixDataFundClosed (BranchClosedIH (..), fixDataFundClosed)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt (..), DataPremises (..), ihContext (..), positionCount (..))
import DHCore.Dep.Logical.FixNat (arrDomKind, arrsTy (..), lamsLen (..), telCtx (..), telLift (..))
import DHCore.Dep.Logical.FixNatFund (fixNatFund)
import DHCore.Dep.Logical.FixNatRFund (fixNatFundR)
import DHCore.Dep.Logical.FixNatSyntax (retSuccCtx (..), retZeroCtx (..))
import DHCore.Dep.Logical.NbE
import DHCore.Dep.Logical.Open.FundTerm (arrCodRuntime)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (
    CompiledSlotsRes (..),
    DeclBoundSkel (..),
    DeclBoundSkels (..),
    NoTypeVarCtx (..),
    PosCode (..),
    SkelTy (..),
    SlotsCodeMatch (..),
    ValidU (..),
    coPreservesSkel,
    declBases (..),
    evalCompiledSlots,
    instOpenSkels (..),
    keepParamList (..),
    lenSig (..),
    logicalKindToValidU,
    primFromTagTag,
    rcoPreservesSkel,
    skel0 (..),
    skelSubstCo,
    skelSubstIdxTy,
    skelSubstIndex,
    skelSubstRCo,
    skelUEnvIndep,
    skelUWith (..),
    skelUWithDropShift,
    skelUsWith (..),
 )
import DHCore.Dep.Logical.Typing (
    FieldKinds,
    Level (..),
    LogicalAltsOk (..),
    LogicalAltsROk (..),
    LogicalBranch (..),
    LogicalHasType (..),
    LogicalKind (..),
    LogicalLitBranches (..),
    LogicalRuntimeType (..),
    LogicalSlotsOk (..),
    LogicalWfSig (..),
    logicalKArgsToKArgs,
    logicalToHasKind,
    logicalToHasType,
 )
import DHCore.Dep.Meta (
    kindedCanon,
    lookupUnique,
 )
import DHCore.Dep.Prim (PrimLit, PrimTy (..), litType (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Retained (RetFunView (..), lowerFresh, retFunView)
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Sig (
    AlgEq (..),
    Con (..),
    Decl (..),
    FieldsOf (..),
    Lookup (..),
    RoleTable,
    Sig,
    Slot (..),
    galtTy (..),
    lookupAlgInd,
    lookupAlgUnique,
    rolesOf (..),
    slotOrder (..),
 )
import DHCore.Dep.Step (
    CastRValue (..),
    Star (..),
    Step (..),
    Value (..),
    applyOrd (..),
 )
import DHCore.Dep.StrictFields (
    ErasedSlot (..),
    FieldsReady (..),
    LazySlot (..),
 )
import DHCore.Dep.Subst (
    Hit (..),
    SubstAt (..),
 )
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RetVis (..),
    TermMode (..),
    Ty (..),
    altTy (..),
    applyArgs (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    lowerTy (..),
    reflect (..),
    revTys (..),
    shiftTy (..),
    shiftTyN (..),
    substParamsD (..),
    tConApp (..),
    termRepl (..),
    tyArgs (..),
    unreflect (..),
 )
import DHCore.Dep.Typing (
    Entry (..),
    HasType (..),
    WfSig,
 )
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Result of evaluating all fields of a constructor in 'LTyCon'.
data EvalSlotsRes (sig :: Sig) (rt :: RoleTable) (d :: Nat) (keptArgs :: List SkelTy) (slots :: List Slot) (es :: List Expr) (conCodes :: List PosCode) where
    EvalSlotsRes ::
        foreach (esFinal :: List Expr) ->
        FieldSteps sig (slotOrder slots) es esFinal ->
        FieldsReady ELit (slotOrder slots) esFinal ->
        InterpFields sig (Red0List sig rt (instOpenSkels keptArgs (declBases sig rt d))) (Red0 sig rt (SKCon d keptArgs)) conCodes esFinal ->
        EvalSlotsRes sig rt d keptArgs slots es conCodes

-- | Result of selecting and evaluating the @j@-th alternative in 'LTyCase'.
data EvalAltRes (sig :: Sig) (rt :: RoleTable) (alts :: List Expr) (j :: Nat) (slots :: List Slot) (ts :: List Ty) (r :: Ty) where
    EvalAltRes ::
        foreach (pis :: List Ty) (alt :: Expr) ->
        Lookup alts j alt ->
        HasType sig [] alt (galtTy slots pis (tyArgs (revTys ts)) r) ->
        ValidU sig rt (eraseTy (galtTy slots pis (tyArgs (revTys ts)) r)) ->
        Red0 sig rt (skel0 sig rt (galtTy slots pis (tyArgs (revTys ts)) r)) alt ->
        EvalAltRes sig rt alts j slots ts r

-- | Result of selecting and evaluating the @j@-th alternative in 'LTyCaseR'.
data EvalAltRRes (sig :: Sig) (rt :: RoleTable) (alts :: List Expr) (j :: Nat) (slots :: List Slot) (ts :: List Ty) (i :: Ty) (d :: Nat) (k :: Nat) (r :: Ty) where
    EvalAltRRes ::
        foreach (mpis :: List Ty) (fs :: List Ty) (pis :: List Ty) (alt :: Expr) ->
        SameLenTy pis fs ->
        FieldsOf slots mpis fs ->
        Lookup alts j alt ->
        HasType sig [] alt (altTy pis fs (tyArgs (revTys ts)) i d (plus j k) ts r []) ->
        ValidU sig rt (eraseTy (altTy pis fs (tyArgs (revTys ts)) i d (plus j k) ts r [])) ->
        Red0 sig rt (skel0 sig rt (altTy pis fs (tyArgs (revTys ts)) i d (plus j k) ts r [])) alt ->
        EvalAltRRes sig rt alts j slots ts i d k r

-- | Evaluate all constructor fields in 'LTyCon' (mutually structural with 'fundamental').
evalLogicalSlots ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (d :: Nat) (keptArgs :: List SkelTy) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) (conCodes :: List PosCode) ->
    CloseSub sig rt g sl ->
    LogicalSlotsOk sig g slots xs kos es env ->
    SlotsCodeMatch sig rt d keptArgs slots (closeTs sl xs) (closeRArgs sl kos) (closeEs sl es) (closeArgs sl env) conCodes ->
    EvalSlotsRes sig rt d keptArgs slots (closeEs sl es) conCodes
evalLogicalSlots _ _ _ _ _ _ sl _ _ [] [] [] [] _ _ _ LSlotsNil scm =
    case closeEsAtNil Zero sl of
        Refl -> case scm of
            SCMNil -> EvalSlotsRes [] FSRefl ReadyEnd IFNil
evalLogicalSlots sig rt ws ls lr g sl d keptArgs (SEx (KTy _) : slots) (x : xs) kos es env conCodes cs (LSlotsExIdx _ lrest) scm =
    case closeTsAtCons Zero sl x xs of
        Refl -> case scm of
            SCMEx screst ->
                case closeArgsAtConsTy Zero sl x env of
                    Refl -> case evalLogicalSlots sig rt ws ls lr g sl d keptArgs slots xs kos es (ArgTy x : env) conCodes cs lrest screst of
                        EvalSlotsRes esFinal fs rdy ifields ->
                            EvalSlotsRes esFinal (fieldStepsErased EraseTyK fs) (ReadyErased EraseTyK rdy) ifields
evalLogicalSlots sig rt ws ls lr g sl d keptArgs (SEq _ : slots) xs (RANom co : kos) es env conCodes cs (LSlotsEq _ lrest) scm =
    case closeRArgsAtConsNom Zero sl co kos of
        Refl -> case scm of
            SCMEq screst ->
                case closeArgsAtConsCo Zero sl co env of
                    Refl -> case evalLogicalSlots sig rt ws ls lr g sl d keptArgs slots xs kos es (ArgCo co : env) conCodes cs lrest screst of
                        EvalSlotsRes esFinal fs rdy ifields ->
                            EvalSlotsRes esFinal (fieldStepsErased EraseCo fs) (ReadyErased EraseCo rdy) ifields
evalLogicalSlots sig rt ws ls lr g sl d keptArgs (SEqR _ : slots) xs (RARep rco : kos) es env conCodes cs (LSlotsEqR _ lrest) scm =
    case closeRArgsAtConsRep Zero sl rco kos of
        Refl -> case scm of
            SCMEqR screst ->
                case evalLogicalSlots sig rt ws ls lr g sl d keptArgs slots xs kos es env conCodes cs lrest screst of
                    EvalSlotsRes esFinal fs rdy ifields ->
                        EvalSlotsRes esFinal (fieldStepsErased EraseCo fs) (ReadyErased EraseCo rdy) ifields
evalLogicalSlots sig rt ws ls lr g sl d keptArgs (SPrimField p : slots) xs kos (e : es) env conCodes cs (LSlotsPrim de lrest) scm =
    case closeEsAtCons Zero sl e es of
        Refl -> case conCodes of
            [] -> case scm of {}
            _ : conCodes' -> case scm of
                SCMPrim dbpc eqCode screst ->
                    let re0 = fundamental sig rt ws ls lr g sl L0 e (TPrim p) cs de
                     in case closeTAtPrim Zero sl p of
                            Refl -> case primFromTagTag p of
                                Refl -> case evalLogicalSlots sig rt ws ls lr g sl d keptArgs slots xs kos es env conCodes' cs lrest screst of
                                    EvalSlotsRes esFinal fsRest rdyRest ifRest ->
                                        case re0 of
                                            PVBare (Is l) eqL st ->
                                                let ipHead = toInterpPos sig rt d keptArgs dbpc (case eqCode of Refl -> PVBare (Is l) eqL StarRefl)
                                                 in EvalSlotsRes
                                                        (ELit l : esFinal)
                                                        (fieldStepsTrans (fieldStepsHere st) (fieldStepsPrim fsRest))
                                                        (ReadyPrim rdyRest)
                                                        (IFCons ipHead ifRest)
                                            PVCast (Is l) (Is r0) eqL st ->
                                                let de' = closeHasType sig rt g sl e (TPrim p) cs (logicalToHasType sig de)
                                                    hrco = case preserveSteps sig ws (closeE sl e) (ECastR (ELit l) r0) de' st of
                                                        TyCastR TyLit h _ -> case eqL of Refl -> h
                                                        TyCastRPrim TyLit h -> case eqL of Refl -> h
                                                    ipHead = toInterpPos sig rt d keptArgs dbpc (case eqCode of Refl -> PVBare (Is l) eqL StarRefl)
                                                 in EvalSlotsRes
                                                        (ELit l : esFinal)
                                                        (fieldStepsTrans (fieldStepsTrans (fieldStepsHere st) (fieldStepsDropCast hrco)) (fieldStepsPrim fsRest))
                                                        (ReadyPrim rdyRest)
                                                        (IFCons ipHead ifRest)
evalLogicalSlots sig rt ws ls lr g sl d keptArgs (SField _ f : slots) xs kos (e : es) env conCodes cs (LSlotsField de lrest) scm =
    case closeEsAtCons Zero sl e es of
        Refl -> case conCodes of
            [] -> case scm of {}
            _ : conCodes' -> case scm of
                SCMField dbpc eqCode screst ->
                    let re0 = fundamental sig rt ws ls lr g sl L0 e (substParamsD Zero env f) cs de
                     in case closeTAtSubstParamsD sig rt g Zero sl env f cs of
                            Refl -> case closeArgsAtConsTy Zero sl (reflect e) env of
                                Refl -> case closeTAtReflect Zero sl e of
                                    Refl ->
                                        let ipHead = toInterpPos sig rt d keptArgs dbpc (case eqCode of Refl -> re0)
                                         in case evalLogicalSlots sig rt ws ls lr g sl d keptArgs slots xs kos es (ArgTy (reflect e) : env) conCodes' cs lrest screst of
                                                EvalSlotsRes esFinal fsRest rdyRest ifRest ->
                                                    EvalSlotsRes
                                                        (closeE sl e : esFinal)
                                                        (fieldStepsLazy LazyTm fsRest)
                                                        (ReadyLazy LazyTm rdyRest)
                                                        (IFCons ipHead ifRest)

-- | Select and evaluate the matching branch of 'LTyCaseLit' (mutually structural with 'fundamental').
evalLitBranchAt ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (lvl :: Level) (idx :: Maybe Nat) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) (r :: Ty) ->
    CloseSub sig rt g sl ->
    LogicalLitBranches sig g lvl ks arms r ->
    LogicalHasType sig g lvl def r ->
    RedAt sig rt lvl (closeT sl r) (closeE sl (branchAt idx arms def))
evalLitBranchAt sig rt ws ls lr g sl lvl Nothing _ _ def r cs _ ddef =
    fundamental sig rt ws ls lr g sl lvl def r cs ddef
evalLitBranchAt sig rt ws ls lr g sl lvl (Just _) [] [] def r cs LLBNil ddef =
    fundamental sig rt ws ls lr g sl lvl def r cs ddef
evalLitBranchAt sig rt ws ls lr g sl lvl (Just Zero) (_ : _) (a : _) _ r cs (LLBCons da _) _ =
    fundamental sig rt ws ls lr g sl lvl a r cs da
evalLitBranchAt sig rt ws ls lr g sl lvl (Just (Succ n)) (_ : ks) (_ : arms) def r cs (LLBCons _ rest) ddef =
    evalLitBranchAt sig rt ws ls lr g sl lvl (Just n) ks arms def r cs rest ddef

-- | Select and evaluate the @j@-th alternative of 'LTyCase' (mutually structural with 'fundamental').
evalLogicalAlt ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (q :: Ty) (j :: Nat) (alts :: List Expr) (csCons :: List Con) (slots :: List Slot) (ts :: List Ty) (r :: Ty) ->
    CloseSub sig rt g sl ->
    Lookup csCons j (MkCon slots) ->
    LogicalAltsOk sig g q alts csCons ts r ->
    EvalAltRes sig rt (closeEs sl alts) j slots (closeTs sl ts) (closeT sl r)
evalLogicalAlt sig rt ws ls lr@(MkLeastRoles rsig _) g sl q Zero (alt : alts) (MkCon slots : _) _ ts r cs LHere (LAltsCons sm dalt _) =
    case slotMultsPis q slots (tyArgs (revTys ts)) sm of
        Is pis -> case closeEsAtCons Zero sl alt alts of
            Refl -> case closeTAtGAltTy sig rt g Zero sl slots pis ts r cs of
                Refl ->
                    let dalt' = closeHasType sig rt g sl alt (galtTy slots pis (tyArgs (revTys ts)) r) cs (logicalToHasType sig dalt)
                        lrtAlt = closeLogicalRuntime sig rt g sl (galtTy slots pis (tyArgs (revTys ts)) r) cs (logicalRegularity0 sig g alt (galtTy slots pis (tyArgs (revTys ts)) r) dalt)
                        vAlt = logicalRuntimeToValidU sig rt rsig (galtTy slots (closeSlotPisAt Zero sl slots pis) (tyArgs (revTys (closeTs sl ts))) (closeT sl r)) NTVNil lrtAlt
                        rAlt = fundamental sig rt ws ls lr g sl L0 alt (galtTy slots pis (tyArgs (revTys ts)) r) cs dalt
                     in EvalAltRes (closeSlotPisAt Zero sl slots pis) (closeE sl alt) LHere dalt' vAlt rAlt
evalLogicalAlt sig rt ws ls lr g sl q (Succ j) (alt : alts) (_ : csCons) slots ts r cs (LThere lcon) (LAltsCons _ _ rest) =
    case closeEsAtCons Zero sl alt alts of
        Refl -> case evalLogicalAlt sig rt ws ls lr g sl q j alts csCons slots ts r cs lcon rest of
            EvalAltRes pis alt' lalt dalt' vAlt rAlt -> EvalAltRes pis alt' (LThere lalt) dalt' vAlt rAlt

-- | Select and evaluate the @j@-th alternative of 'LTyCaseR' (mutually structural with 'fundamental').
evalLogicalAltR ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (q :: Ty) (j :: Nat) (alts :: List Expr) (csCons :: List Con) (slots :: List Slot) (ts :: List Ty) (i :: Ty) (d :: Nat) (k :: Nat) (r :: Ty) ->
    CloseSub sig rt g sl ->
    Lookup csCons j (MkCon slots) ->
    LogicalAltsROk sig g q alts csCons ts i d k r ->
    EvalAltRRes sig rt (closeEs sl alts) j slots (closeTs sl ts) (closeT sl i) d k (closeT sl r)
evalLogicalAltR sig rt ws ls lr@(MkLeastRoles rsig _) g sl q Zero (alt : alts) (MkCon slots : _) _ ts i d k r cs LHere (LAltsRCons fo fm dalt _) =
    case closeEsAtCons Zero sl alt alts of
        Refl -> case fieldsOfVal slots fo of
            Is2 mpis fs -> case fieldMultsPis q mpis (tyArgs (revTys ts)) fm of
                Is pis -> case closeTAtAltTy @d @k sig rt g Zero sl pis fs (tyArgs (revTys ts)) i ts r [] cs of
                    Refl -> case closeArgsAtTyArgs Zero sl (revTys ts) of
                        Refl -> case closeTsAtRevTys Zero sl ts of
                            Refl -> case closeTsAtNil Zero sl of
                                Refl ->
                                    let dalt' = closeHasType sig rt g sl alt (altTy pis fs (tyArgs (revTys ts)) i d k ts r []) cs (logicalToHasType sig dalt)
                                        lrtAlt = closeLogicalRuntime sig rt g sl (altTy pis fs (tyArgs (revTys ts)) i d k ts r []) cs (logicalRegularity0 sig g alt (altTy pis fs (tyArgs (revTys ts)) i d k ts r []) dalt)
                                        vAlt = logicalRuntimeToValidU sig rt rsig (altTy (closeFieldPisAt Zero sl pis) fs (tyArgs (revTys (closeTs sl ts))) (closeT sl i) d k (closeTs sl ts) (closeT sl r) []) NTVNil lrtAlt
                                        rAlt = fundamental sig rt ws ls lr g sl L0 alt (altTy pis fs (tyArgs (revTys ts)) i d k ts r []) cs dalt
                                     in EvalAltRRes mpis fs (closeFieldPisAt Zero sl pis) (closeE sl alt) (sameLenCloseFieldPis Zero sl pis fs (sameLenFieldMults fo fm)) fo LHere dalt' vAlt rAlt
evalLogicalAltR sig rt ws ls lr g sl q (Succ j) (alt : alts) (_ : csCons) slots ts i d k r cs (LThere lcon) (LAltsRCons _ _ _ rest) =
    case closeEsAtCons Zero sl alt alts of
        Refl -> case evalLogicalAltR sig rt ws ls lr g sl q j alts csCons slots ts i d (Succ k) r cs lcon rest of
            EvalAltRRes mpis fs pis alt' slen fo lalt dalt' vAlt rAlt ->
                case plusSuccR' j k of
                    Refl -> EvalAltRRes mpis fs pis alt' slen fo (LThere lalt) dalt' vAlt rAlt

-- | Fundamental theorem of logical relations for the standalone Slice 10a-1 fragment (Levels 'L0' and 'L1').
fundamental ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (lvl :: Level) (e :: Expr) (a :: Ty) ->
    CloseSub sig rt g sl ->
    LogicalHasType sig g lvl e a ->
    RedAt sig rt lvl (closeT sl a) (closeE sl e)
fundamental sig rt _ _ (MkLeastRoles rsig _) g sl lvl (EVar x) a cs (LTyVar l lrt) =
    case closeVar sig rt g sl x cs l of
        CloseVarRes _ hit -> case closeEntryAtTerm Zero sl a of
            Refl -> case hit of
                SHTerm _ _ r1 -> case lvl of
                    L1 -> r1
                    L0 ->
                        red1ToRed0
                            sig
                            rt
                            rsig
                            (closeT sl a)
                            (skel0 sig rt (closeT sl a))
                            (closeE sl (EVar x))
                            Refl
                            (closeLogicalRuntime sig rt g sl a cs lrt)
                            r1
fundamental sig rt _ _ _ g sl L0 (EVar x) a cs (LTyVarR l _) =
    case closeVar sig rt g sl x cs l of
        CloseVarRes _ hit -> case closeEntryAtRet Zero sl a of
            Refl -> case hit of
                SHRet _ _ r0 -> r0
fundamental sig rt _ _ _ g sl L0 (EVar x) a cs (LTyVarTR l _) =
    case closeVar sig rt g sl x cs l of
        CloseVarRes _ hit -> case closeEntryAtTypeR Zero sl a of
            Refl -> case hit of
                SHTypeR _ _ _ r0 -> r0
fundamental _ _ _ _ _ _ sl L0 (EMatch m) TMatchability _ LTyMatch =
    case closeEAtMatch Zero sl m of
        Refl -> case closeTAtMatch Zero sl of
            Refl -> MVBare (Is m) StarRefl
fundamental _ _ _ _ _ _ sl L0 EMultOne TMultiplicity _ LTyMultOne =
    case closeEAtMultOne Zero sl of
        Refl -> case closeTAtMultiplicity Zero sl of
            Refl -> MLVOneBare StarRefl
fundamental _ _ _ _ _ _ sl L0 EMultMany TMultiplicity _ LTyMultMany =
    case closeEAtMultMany Zero sl of
        Refl -> case closeTAtMultiplicity Zero sl of
            Refl -> MLVManyBare StarRefl
fundamental _ _ _ _ _ _ sl L0 (EMultMul p q) TMultiplicity _ (LTyMultMul _ _) =
    case closeEAtMultMul Zero sl p q of
        Refl -> case closeTAtMultiplicity Zero sl of
            Refl -> MLVMulBare (Is (closeE sl p)) (Is (closeE sl q)) StarRefl
fundamental _ _ _ _ _ _ sl L0 (ELit l) (TPrim p) _ LTyLit =
    case closeEAtLit Zero sl l of
        Refl -> case closeTAtPrim Zero sl p of
            Refl -> case primFromTagTag p of
                Refl -> PVBare (Is l) Refl StarRefl
fundamental sig rt ws ls lr g sl lvl (ELam tm mp a body) _ cs (LTyLam _ ka de fr) =
    case typeOfD sig (ETerm a : g) body (logicalToHasType sig de) of
        Is b ->
            case closeEAtLam Zero sl tm mp a body of
                Refl -> case closeTAtArr Zero sl tm (TTm (EMatch Unmatchable)) mp a (lowerTy b) of
                    Refl -> case closeTAtLower Zero sl b of
                        Refl -> case closeKAtType Zero sl of
                            Refl ->
                                let ka' = closeLogicalKind sig rt g sl a KType cs ka
                                    fr' = closeFreshTyZero Zero sl b fr
                                 in case lvl of
                                        L0 ->
                                            case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (closeTAt (Succ Zero) sl b))) of
                                                Refl ->
                                                    RedArr
                                                        (Is (ELam tm (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                        (AVBareLam (Is tm) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                        ( \(Is u) dApp ru -> case dApp of
                                                            TyAppR dLam _ -> case dLam of {}
                                                            TyApp (TyLam _ _ _ _) du ->
                                                                case closeEntryAtTerm Zero sl a of
                                                                    Refl ->
                                                                        let cs' =
                                                                                CSCons
                                                                                    cs
                                                                                    (SHTerm (Is u) du (R1Base (LLiftedResult ka') ru))
                                                                            rBody = fundamental sig rt ws ls lr (ETerm a : g) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl) L0 body b cs' de
                                                                         in case lowerFresh (closeTAt (Succ Zero) sl b) fr' of
                                                                                Refl -> case substShiftTy Zero (termRepl u) (lowerTy (closeTAt (Succ Zero) sl b)) of
                                                                                    Refl -> red0Expand sig rt (skel0 sig rt (lowerTy (closeTAt (Succ Zero) sl b))) (ncsSingle Refl SBeta) rBody
                                                        )
                                        L1 ->
                                            R1Arr
                                                (Is (ELam tm (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                (BAVLam (Is tm) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                ka'
                                                ( \(Is u) dApp ru -> case dApp of
                                                    TyAppR dLam _ -> case dLam of {}
                                                    TyApp (TyLam _ _ _ _) du ->
                                                        case closeEntryAtTerm Zero sl a of
                                                            Refl ->
                                                                let cs' =
                                                                        CSCons
                                                                            cs
                                                                            (SHTerm (Is u) du (R1Base (LLiftedResult ka') ru))
                                                                    rBody = fundamental sig rt ws ls lr (ETerm a : g) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl) L1 body b cs' de
                                                                 in case lowerFresh (closeTAt (Succ Zero) sl b) fr' of
                                                                        Refl -> case substShiftTy Zero (termRepl u) (lowerTy (closeTAt (Succ Zero) sl b)) of
                                                                            Refl -> red1Expand sig rt (lowerTy (closeTAt (Succ Zero) sl b)) (ncsSingle Refl SBeta) rBody
                                                )
fundamental sig rt ws ls lr@(MkLeastRoles rsig _) g sl lvl (ELamR tm vis mp a body) _ cs (LTyLamR _ ka kb de) =
    case typeOfD sig (ERet a : g) body (logicalToHasType sig de) of
        Is b ->
            case closeEAtLamR Zero sl tm vis mp a body of
                Refl -> case closeTAtRetFun Zero sl tm vis mp a b of
                    Refl -> case closeKAtType Zero sl of
                        Refl ->
                            let ka' = closeLogicalKind sig rt g sl a KType cs ka
                             in case retFunView tm vis (closeT sl mp) (closeT sl a) (closeTAt (Succ Zero) sl b) of
                                    RequiredUnused fr' -> case lvl of
                                        L0 ->
                                            case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (closeTAt (Succ Zero) sl b))) of
                                                Refl ->
                                                    RedArr
                                                        (Is (ELamR tm Required (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                        (AVBareLamR (Is tm) (Is Required) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                        ( \(Is u) dApp ru ->
                                                            let du = appLamRArg sig tm Required (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body) dApp
                                                             in case closeEntryAtRet Zero sl a of
                                                                    Refl ->
                                                                        let cs' =
                                                                                CSCons
                                                                                    cs
                                                                                    (SHRet (Is u) du ru)
                                                                            rBody = fundamental sig rt ws ls lr (ERet a : g) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl) L0 body b cs' de
                                                                         in case lowerFresh (closeTAt (Succ Zero) sl b) fr' of
                                                                                Refl -> case substShiftTy Zero (termRepl u) (lowerTy (closeTAt (Succ Zero) sl b)) of
                                                                                    Refl -> red0Expand sig rt (skel0 sig rt (lowerTy (closeTAt (Succ Zero) sl b))) (ncsSingle Refl SBetaR) rBody
                                                        )
                                        L1 ->
                                            R1Arr
                                                (Is (ELamR tm Required (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                (BAVLamR (Is tm) (Is Required) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                ka'
                                                ( \(Is u) dApp ru ->
                                                    let du = appLamRArg sig tm Required (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body) dApp
                                                     in case closeEntryAtRet Zero sl a of
                                                            Refl ->
                                                                let cs' =
                                                                        CSCons
                                                                            cs
                                                                            (SHRet (Is u) du ru)
                                                                    rBody = fundamental sig rt ws ls lr (ERet a : g) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl) L1 body b cs' de
                                                                 in case lowerFresh (closeTAt (Succ Zero) sl b) fr' of
                                                                        Refl -> case substShiftTy Zero (termRepl u) (lowerTy (closeTAt (Succ Zero) sl b)) of
                                                                            Refl -> red1Expand sig rt (lowerTy (closeTAt (Succ Zero) sl b)) (ncsSingle Refl SBetaR) rBody
                                                )
                                    KeptRetained -> case lvl of
                                        L0 ->
                                            case closeEntryAtRet Zero sl a of
                                                Refl -> case closeKAtType (Succ Zero) sl of
                                                    Refl ->
                                                        let kb' = closeLogicalKindPre sig rt g sl [ERet a] b KType cs kb
                                                            vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb'
                                                         in RedArr
                                                                (Is (ELamR tm vis (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                                (AVBareLamR (Is tm) (Is vis) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                                ( \(Is u) dApp ru ->
                                                                    let du = appLamRArg sig tm vis (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body) dApp
                                                                        cs' =
                                                                            CSCons
                                                                                cs
                                                                                (SHRet (Is u) du ru)
                                                                        rBody = fundamental sig rt ws ls lr (ERet a : g) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl) L0 body b cs' de
                                                                     in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                            Refl -> case skelSubstIndex sig rt rsig u (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb' of
                                                                                Refl -> red0Expand sig rt (skel0 sig rt (instTm (closeTAt (Succ Zero) sl b) u)) (ncsSingle Refl SBetaR) rBody
                                                                )
                                        L1 ->
                                            R1Pi
                                                (Is tm)
                                                (Is (closeEAt (Succ Zero) sl body))
                                                StarRefl
                                                ka'
                                                ( \(Is u) dApp ru ->
                                                    let du = appLamRArg sig tm vis (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body) dApp
                                                     in case closeEntryAtRet Zero sl a of
                                                            Refl ->
                                                                let cs' =
                                                                        CSCons
                                                                            cs
                                                                            (SHRet (Is u) du ru)
                                                                    rBody = fundamental sig rt ws ls lr (ERet a : g) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl) L1 body b cs' de
                                                                 in red1Expand sig rt (instTm (closeTAt (Succ Zero) sl b) u) (ncsSingle Refl SBetaR) rBody
                                                )
fundamental sig rt ws ls lr g sl lvl (EApp f u) b cs der@(LTyApp df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TArr tm mf mp a _) ->
            case closeEAtApp Zero sl f u of
                Refl -> case closeTAtArr Zero sl tm mf mp a b of
                    Refl ->
                        let ru = fundamental sig rt ws ls lr g sl L0 u a cs de
                            rf = fundamental sig rt ws ls lr g sl lvl f (TArr tm mf mp a b) cs df
                            dApp = closeHasType sig rt g sl (EApp f u) b cs (logicalToHasType sig der)
                         in case lvl of
                                L0 ->
                                    case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (closeT sl b)) of
                                        Refl ->
                                            elimRedArr
                                                sig
                                                rt
                                                ws
                                                ls
                                                (skel0 sig rt (closeT sl a))
                                                (skel0 sig rt (closeT sl b))
                                                (closeE sl f)
                                                (closeE sl u)
                                                (skel0BoundedAny sig rt (closeT sl a))
                                                (skel0BoundedAny sig rt (closeT sl b))
                                                dApp
                                                rf
                                                ru
                                L1 -> case rf of
                                    R1Base lrtFun r0Fun ->
                                        let lrtB :: LogicalRuntimeType sig [] L0 (closeT sl b)
                                            lrtB = case lrtFun of
                                                LLiftedResult kFun -> case kFun of
                                                    LKArr _ _ _ kb -> LLiftedResult kb
                                                    LKArrPrim _ _ _ -> LPrimitiveResult
                                                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                         in case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (closeT sl b)) of
                                                Refl ->
                                                    R1Base
                                                        lrtB
                                                        ( elimRedArr
                                                            sig
                                                            rt
                                                            ws
                                                            ls
                                                            (skel0 sig rt (closeT sl a))
                                                            (skel0 sig rt (closeT sl b))
                                                            (closeE sl f)
                                                            (closeE sl u)
                                                            (skel0BoundedAny sig rt (closeT sl a))
                                                            (skel0BoundedAny sig rt (closeT sl b))
                                                            dApp
                                                            r0Fun
                                                            ru
                                                        )
                                    R1Arr (Is lam) bav _ fn ->
                                        let stepsL = case bav of
                                                BAVLam _ _ _ _ st -> stepsAppL st
                                                BAVLamR _ _ _ _ _ st -> stepsAppL st
                                            dLamApp = preserveNcs sig ws (EApp (closeE sl f) (closeE sl u)) (EApp lam (closeE sl u)) dApp stepsL
                                         in red1Expand sig rt (closeT sl b) stepsL (fn (Is (closeE sl u)) dLamApp ru)
fundamental sig rt ws ls lr@(MkLeastRoles rsig _) g sl lvl (EApp f u) _ cs der@(LTyAppR df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TPi tm vis mp a b) ->
            case closeEAtApp Zero sl f u of
                Refl -> case closeTAtPi Zero sl tm vis mp a b of
                    Refl -> case closeTAtInstTm Zero sl b u of
                        Refl ->
                            let ru = fundamental sig rt ws ls lr g sl L0 u a cs de
                                rf = fundamental sig rt ws ls lr g sl lvl f (TPi tm vis mp a b) cs df
                                dApp = closeHasType sig rt g sl (EApp f u) (instTm b u) cs (logicalToHasType sig der)
                             in case lvl of
                                    L0 ->
                                        case closeLogicalRuntime sig rt g sl (TPi tm vis mp a b) cs (logicalRegularity0 sig g f (TPi tm vis mp a b) df) of
                                            LLiftedResult kFun -> case kFun of
                                                LKPi _ _ _ kb' ->
                                                    let vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb'
                                                        rRes =
                                                            elimRedArr
                                                                sig
                                                                rt
                                                                ws
                                                                ls
                                                                (skel0 sig rt (closeT sl a))
                                                                (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                (closeE sl f)
                                                                (closeE sl u)
                                                                (skel0BoundedAny sig rt (closeT sl a))
                                                                (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                dApp
                                                                rf
                                                                ru
                                                     in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                            Refl -> case skelSubstIndex sig rt rsig (closeE sl u) (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb' of
                                                                Refl -> rRes
                                                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                    L1 -> case rf of
                                        R1Base lrtFun r0Fun ->
                                            case lrtFun of
                                                LLiftedResult kFun -> case kFun of
                                                    LKPi _ _ _ kb' ->
                                                        let du = closeHasType sig rt g sl u a cs (logicalToHasType sig de)
                                                            vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb'
                                                            kbInst =
                                                                logicalKindSubst
                                                                    sig
                                                                    Zero
                                                                    [ERet (closeT sl a)]
                                                                    []
                                                                    (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                                                                    (closeE sl u)
                                                                    (closeTAt (Succ Zero) sl b)
                                                                    (SZ (Is (ERet (closeT sl a))) (HitRet (Is (closeE sl u)) du))
                                                                    LTHRet
                                                                    kb'
                                                            rRes =
                                                                elimRedArr
                                                                    sig
                                                                    rt
                                                                    ws
                                                                    ls
                                                                    (skel0 sig rt (closeT sl a))
                                                                    (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                    (closeE sl f)
                                                                    (closeE sl u)
                                                                    (skel0BoundedAny sig rt (closeT sl a))
                                                                    (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                    dApp
                                                                    r0Fun
                                                                    ru
                                                         in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                Refl -> case skelSubstIndex sig rt rsig (closeE sl u) (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb' of
                                                                    Refl -> R1Base (LLiftedResult kbInst) rRes
                                                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                        R1Pi (Is _) (Is body) st _ fn ->
                                            let stepsL = stepsAppL st
                                                dLamApp = preserveNcs sig ws (EApp (closeE sl f) (closeE sl u)) (EApp (ELamR tm vis (closeT sl mp) (closeT sl a) body) (closeE sl u)) dApp stepsL
                                             in red1Expand sig rt (instTm (closeTAt (Succ Zero) sl b) (closeE sl u)) stepsL (fn (Is (closeE sl u)) dLamApp ru)
fundamental sig rt ws ls lr@(MkLeastRoles rsig _) g sl lvl (ETLam tm k body) _ cs (LTyTLamIdx lwik kb de) = case k of
    KType -> case lwik of {}
    KUnboxed _ -> case lwik of {}
    KFun _ _ _ -> case lwik of {}
    KCoFun _ _ _ -> case lwik of {}
    KTy a ->
        case typeOfD sig (EType (KTy a) : g) body (logicalToHasType sig de) of
            Is b ->
                case closeEAtTLam Zero sl tm (KTy a) body of
                    Refl -> case closeKAtTy Zero sl a of
                        Refl -> case closeTAtAll Zero sl tm (TTm (EMatch Unmatchable)) (KTy a) b of
                            Refl -> case closeEntryAtType Zero sl (KTy a) of
                                Refl -> case lvl of
                                    L0 ->
                                        case closeKAtType (Succ Zero) sl of
                                            Refl ->
                                                let kb' = closeLogicalKindPre sig rt g sl [EType (KTy a)] b KType cs kb
                                                    vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb'
                                                 in RedBox
                                                        (Is (ETLam tm (KTy (closeT sl a)) (closeEAt (Succ Zero) sl body)))
                                                        (BVBare (Is tm) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                        ( \(Is t) dTApp -> case dTApp of
                                                            TyTApp (TyTLam _ _ _) kt ->
                                                                let cs' =
                                                                        CSCons
                                                                            cs
                                                                            (SHIdx (Is t) kt)
                                                                    rBody = fundamental sig rt ws ls lr (EType (KTy a) : g) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect t) sl) L0 body b cs' de
                                                                 in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                        Refl -> case skelSubstIdxTy sig rt rsig t (closeTAt (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb' of
                                                                            Refl -> red0Expand sig rt (skel0 sig rt (instTy (closeTAt (Succ Zero) sl b) t)) (ncsSingle Refl STBeta) rBody
                                                        )
                                    L1 ->
                                        R1AllIdx
                                            (Is tm)
                                            (Is (closeEAt (Succ Zero) sl body))
                                            StarRefl
                                            ( \(Is t) kt _ ->
                                                let cs' =
                                                        CSCons
                                                            cs
                                                            (SHIdx (Is t) kt)
                                                    rBody = fundamental sig rt ws ls lr (EType (KTy a) : g) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect t) sl) L1 body b cs' de
                                                 in red1Expand sig rt (instTy (closeTAt (Succ Zero) sl b) t) (ncsSingle Refl STBeta) rBody
                                            )
fundamental sig rt ws ls lr@(MkLeastRoles rsig _) g sl lvl (ETApp f t) _ cs der@(LTyTAppIdx df kt) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TAll tm mf (KTy a) b) ->
            case closeEAtTApp Zero sl f t of
                Refl -> case closeTAtAll Zero sl tm mf (KTy a) b of
                    Refl -> case closeKAtTy Zero sl a of
                        Refl -> case closeTAtInstTy sig rt g Zero sl b t cs of
                            Refl ->
                                let rf = fundamental sig rt ws ls lr g sl lvl f (TAll tm mf (KTy a) b) cs df
                                    dTApp = closeHasType sig rt g sl (ETApp f t) (instTy b t) cs (logicalToHasType sig der)
                                    kt' = closeHasKind sig rt g sl t (KTy a) cs kt
                                 in case lvl of
                                        L0 ->
                                            case closeLogicalRuntime sig rt g sl (TAll tm mf (KTy a) b) cs (logicalRegularity0 sig g f (TAll tm mf (KTy a) b) df) of
                                                LLiftedResult kFun -> case kFun of
                                                    LKAllIdx _ _ kb' ->
                                                        let vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb'
                                                            rRes =
                                                                elimRedBox
                                                                    sig
                                                                    rt
                                                                    ws
                                                                    ls
                                                                    (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                    (closeE sl f)
                                                                    (closeT sl t)
                                                                    (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                    dTApp
                                                                    rf
                                                         in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                Refl -> case skelSubstIdxTy sig rt rsig (closeT sl t) (closeTAt (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb' of
                                                                    Refl -> rRes
                                                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                        L1 -> case rf of
                                            R1Base lrtFun r0Fun ->
                                                case lrtFun of
                                                    LLiftedResult kFun -> case kFun of
                                                        LKAllIdx _ _ kb' ->
                                                            let vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb'
                                                                kbInst :: LogicalKind sig [] L0 (instTy (closeTAt (Succ Zero) sl b) (closeT sl t)) KType
                                                                kbInst = case kindedCanon (closeT sl t) kt' of
                                                                    Refl ->
                                                                        logicalKindSubst
                                                                            sig
                                                                            Zero
                                                                            [EType (KTy (closeT sl a))]
                                                                            []
                                                                            (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                                                                            (unreflect (closeT sl t))
                                                                            (closeTAt (Succ Zero) sl b)
                                                                            (SZ (Is (EType (KTy (closeT sl a)))) (HitType (Is (closeT sl t)) kt'))
                                                                            LTHIdx
                                                                            kb'
                                                                rRes =
                                                                    elimRedBox
                                                                        sig
                                                                        rt
                                                                        ws
                                                                        ls
                                                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                        (closeE sl f)
                                                                        (closeT sl t)
                                                                        (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                        dTApp
                                                                        r0Fun
                                                             in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                    Refl -> case skelSubstIdxTy sig rt rsig (closeT sl t) (closeTAt (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb' of
                                                                        Refl -> R1Base (LLiftedResult kbInst) rRes
                                                        LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                            R1AllIdx (Is _) (Is body) st fn ->
                                                let stepsL = stepsTAppL st
                                                    dLam = preserveNcs sig ws (ETApp (closeE sl f) (closeT sl t)) (ETApp (ETLam tm (KTy (closeT sl a)) body) (closeT sl t)) dTApp stepsL
                                                 in red1Expand sig rt (instTy (closeTAt (Succ Zero) sl b) (closeT sl t)) stepsL (fn (Is (closeT sl t)) kt' dLam)
fundamental sig rt ws ls lr g sl L1 (ETLam tm KType body) _ cs (LTyTLamType _ de) =
    case typeOfD sig (EType KType : g) body (logicalToHasType sig de) of
        Is b ->
            case closeEAtTLam Zero sl tm KType body of
                Refl -> case closeKAtType Zero sl of
                    Refl -> case closeTAtAll Zero sl tm (TTm (EMatch Unmatchable)) KType b of
                        Refl -> case closeEntryAtType Zero sl KType of
                            Refl ->
                                R1AllType
                                    (Is tm)
                                    (Is (closeEAt (Succ Zero) sl body))
                                    StarRefl
                                    ( \(Is u) ku _ ->
                                        let cs' =
                                                CSCons
                                                    cs
                                                    (SHType (Is u) ku)
                                            rBody = fundamental sig rt ws ls lr (EType KType : g) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect u) sl) L1 body b cs' de
                                         in red1Expand sig rt (instTy (closeTAt (Succ Zero) sl b) u) (ncsSingle Refl STBeta) rBody
                                    )
fundamental sig rt ws ls lr g sl L1 (ETApp f t) _ cs der@(LTyTAppType df kt) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TAll tm mf KType b) ->
            case closeEAtTApp Zero sl f t of
                Refl -> case closeTAtAll Zero sl tm mf KType b of
                    Refl -> case closeKAtType Zero sl of
                        Refl -> case closeTAtInstTy sig rt g Zero sl b t cs of
                            Refl ->
                                let rf = fundamental sig rt ws ls lr g sl L1 f (TAll tm mf KType b) cs df
                                    kt' = closeLogicalKind sig rt g sl t KType cs kt
                                    dTApp = closeHasType sig rt g sl (ETApp f t) (instTy b t) cs (logicalToHasType sig der)
                                 in case rf of
                                        R1Base lrtFun _ -> case lrtFun of
                                            LLiftedResult kFun -> case kFun of
                                                LKAllIdx _ wk _ -> case wk of {}
                                                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                        R1AllType (Is _) (Is body) st fn ->
                                            let stepsL = stepsTAppL st
                                                dLam = preserveNcs sig ws (ETApp (closeE sl f) (closeT sl t)) (ETApp (ETLam tm KType body) (closeT sl t)) dTApp stepsL
                                             in red1Expand sig rt (instTy (closeTAt (Succ Zero) sl b) (closeT sl t)) stepsL (fn (Is (closeT sl t)) kt' dLam)
fundamental sig rt ws ls lr@(MkLeastRoles rsig _) g sl lvl (ECoLam t1 t2 body) _ cs (LTyCoLam _ _ kb de) =
    case typeOfD sig (ECoer t1 t2 : g) body (logicalToHasType sig de) of
        Is b ->
            case closeEAtCoLam Zero sl t1 t2 body of
                Refl -> case closeTAtCoArr Zero sl t1 t2 b of
                    Refl -> case closeEntryAtCoer Zero sl t1 t2 of
                        Refl -> case lvl of
                            L0 ->
                                case closeKAtType (Succ Zero) sl of
                                    Refl ->
                                        let kb' = closeLogicalKindPre sig rt g sl [ECoer t1 t2] b KType cs kb
                                            vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb'
                                         in RedCoArr
                                                (Is (ECoLam (closeT sl t1) (closeT sl t2) (closeEAt (Succ Zero) sl body)))
                                                (CAVBare (Is (closeT sl t1)) (Is (closeT sl t2)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                ( \(Is co) dCoApp -> case dCoApp of
                                                    TyCoApp (TyCoLam _ _ _ _) hco ->
                                                        let cs' =
                                                                CSCons
                                                                    cs
                                                                    (SHCoer (Is co) hco)
                                                            rBody = fundamental sig rt ws ls lr (ECoer t1 t2 : g) (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl) L0 body b cs' de
                                                         in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                Refl -> case skelSubstCo sig rt rsig co (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb' of
                                                                    Refl -> red0Expand sig rt (skel0 sig rt (instCo (closeTAt (Succ Zero) sl b) co)) (ncsSingle Refl SCoBeta) rBody
                                                )
                            L1 ->
                                R1CoArr
                                    (Is (closeEAt (Succ Zero) sl body))
                                    StarRefl
                                    ( \(Is co) hco _ ->
                                        let cs' =
                                                CSCons
                                                    cs
                                                    (SHCoer (Is co) hco)
                                            rBody = fundamental sig rt ws ls lr (ECoer t1 t2 : g) (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl) L1 body b cs' de
                                         in red1Expand sig rt (instCo (closeTAt (Succ Zero) sl b) co) (ncsSingle Refl SCoBeta) rBody
                                    )
fundamental sig rt ws ls lr@(MkLeastRoles rsig _) g sl lvl (ECoLamR t1 t2 body) _ cs (LTyCoLamR _ _ kb de) =
    case typeOfD sig (ECoerR t1 t2 : g) body (logicalToHasType sig de) of
        Is b ->
            case closeEAtCoLamR Zero sl t1 t2 body of
                Refl -> case closeTAtCoArrR Zero sl t1 t2 b of
                    Refl -> case closeEntryAtCoerR Zero sl t1 t2 of
                        Refl -> case lvl of
                            L0 ->
                                case closeKAtType (Succ Zero) sl of
                                    Refl ->
                                        let kb' = closeLogicalKindPre sig rt g sl [ECoerR t1 t2] b KType cs kb
                                            vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVCoerR NTVNil) kb'
                                         in RedCoArrR
                                                (Is (ECoLamR (closeT sl t1) (closeT sl t2) (closeEAt (Succ Zero) sl body)))
                                                (CARBare (Is (closeT sl t1)) (Is (closeT sl t2)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                ( \(Is rco) dCoAppR -> case dCoAppR of
                                                    TyCoAppR (TyCoLamR _ _ _ _) hrco ->
                                                        let cs' =
                                                                CSCons
                                                                    cs
                                                                    (SHCoerR (Is rco) hrco)
                                                            rBody = fundamental sig rt ws ls lr (ECoerR t1 t2 : g) (SLCons (RARep rco) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl) L0 body b cs' de
                                                         in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                Refl -> case skelSubstRCo sig rt rsig rco (closeTAt (Succ Zero) sl b) (NTVCoerR NTVNil) kb' of
                                                                    Refl -> red0Expand sig rt (skel0 sig rt (instRCo (closeTAt (Succ Zero) sl b) rco)) (ncsSingle Refl SCoBetaR) rBody
                                                )
                            L1 ->
                                R1CoArrR
                                    (Is (closeEAt (Succ Zero) sl body))
                                    StarRefl
                                    ( \(Is rco) hrco _ ->
                                        let cs' =
                                                CSCons
                                                    cs
                                                    (SHCoerR (Is rco) hrco)
                                            rBody = fundamental sig rt ws ls lr (ECoerR t1 t2 : g) (SLCons (RARep rco) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl) L1 body b cs' de
                                         in red1Expand sig rt (instRCo (closeTAt (Succ Zero) sl b) rco) (ncsSingle Refl SCoBetaR) rBody
                                    )
fundamental sig rt ws ls lr@(MkLeastRoles rsig _) g sl lvl (ECoApp f co) _ cs der@(LTyCoApp df hco) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArr t1 t2 b) ->
            case closeEAtCoApp Zero sl f co of
                Refl -> case closeTAtCoArr Zero sl t1 t2 b of
                    Refl -> case closeTAtInstCo Zero sl b co of
                        Refl ->
                            let rf = fundamental sig rt ws ls lr g sl lvl f (TCoArr t1 t2 b) cs df
                                dCoApp = closeHasType sig rt g sl (ECoApp f co) (instCo b co) cs (logicalToHasType sig der)
                                hco' = closeCoHas sig rt g sl co t1 t2 cs hco
                             in case lvl of
                                    L0 ->
                                        case closeLogicalRuntime sig rt g sl (TCoArr t1 t2 b) cs (logicalRegularity0 sig g f (TCoArr t1 t2 b) df) of
                                            LLiftedResult kFun -> case kFun of
                                                LKCoArr _ _ kb' ->
                                                    let vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb'
                                                        rRes =
                                                            elimRedCoArr
                                                                sig
                                                                rt
                                                                ws
                                                                ls
                                                                (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                (closeE sl f)
                                                                (closeCo sl co)
                                                                (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                dCoApp
                                                                rf
                                                     in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                            Refl -> case skelSubstCo sig rt rsig (closeCo sl co) (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb' of
                                                                Refl -> rRes
                                                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                    L1 -> case rf of
                                        R1Base lrtFun r0Fun ->
                                            case lrtFun of
                                                LLiftedResult kFun -> case kFun of
                                                    LKCoArr _ _ kb' ->
                                                        let vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb'
                                                            kbInst =
                                                                logicalKindSubst
                                                                    sig
                                                                    Zero
                                                                    [ECoer (closeT sl t1) (closeT sl t2)]
                                                                    []
                                                                    (RANom (closeCo sl co))
                                                                    (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                                                                    (closeTAt (Succ Zero) sl b)
                                                                    (SZ (Is (ECoer (closeT sl t1) (closeT sl t2))) (HitCoer (Is (closeCo sl co)) hco'))
                                                                    LTHCoer
                                                                    kb'
                                                            rRes =
                                                                elimRedCoArr
                                                                    sig
                                                                    rt
                                                                    ws
                                                                    ls
                                                                    (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                    (closeE sl f)
                                                                    (closeCo sl co)
                                                                    (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                    dCoApp
                                                                    r0Fun
                                                         in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                Refl -> case skelSubstCo sig rt rsig (closeCo sl co) (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb' of
                                                                    Refl -> R1Base (LLiftedResult kbInst) rRes
                                                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                        R1CoArr (Is body) st fn ->
                                            let stepsL = stepsCoAppL st
                                                dLam = preserveNcs sig ws (ECoApp (closeE sl f) (closeCo sl co)) (ECoApp (ECoLam (closeT sl t1) (closeT sl t2) body) (closeCo sl co)) dCoApp stepsL
                                             in red1Expand sig rt (instCo (closeTAt (Succ Zero) sl b) (closeCo sl co)) stepsL (fn (Is (closeCo sl co)) hco' dLam)
fundamental sig rt ws ls lr@(MkLeastRoles rsig _) g sl lvl (ECoAppR f rco) _ cs der@(LTyCoAppR df hrco) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArrR t1 t2 b) ->
            case closeEAtCoAppR Zero sl f rco of
                Refl -> case closeTAtCoArrR Zero sl t1 t2 b of
                    Refl -> case closeTAtInstRCo Zero sl b rco of
                        Refl ->
                            let rf = fundamental sig rt ws ls lr g sl lvl f (TCoArrR t1 t2 b) cs df
                                dCoAppR = closeHasType sig rt g sl (ECoAppR f rco) (instRCo b rco) cs (logicalToHasType sig der)
                                hrco' = closeRCoHas sig rt g sl rco t1 t2 cs hrco
                             in case lvl of
                                    L0 ->
                                        case closeLogicalRuntime sig rt g sl (TCoArrR t1 t2 b) cs (logicalRegularity0 sig g f (TCoArrR t1 t2 b) df) of
                                            LLiftedResult kFun -> case kFun of
                                                LKCoArrR _ _ kb' ->
                                                    let vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVCoerR NTVNil) kb'
                                                        rRes =
                                                            elimRedCoArrR
                                                                sig
                                                                rt
                                                                ws
                                                                ls
                                                                (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                (closeE sl f)
                                                                (closeRCo sl rco)
                                                                (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                dCoAppR
                                                                rf
                                                     in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                            Refl -> case skelSubstRCo sig rt rsig (closeRCo sl rco) (closeTAt (Succ Zero) sl b) (NTVCoerR NTVNil) kb' of
                                                                Refl -> rRes
                                                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                    L1 -> case rf of
                                        R1Base lrtFun r0Fun ->
                                            case lrtFun of
                                                LLiftedResult kFun -> case kFun of
                                                    LKCoArrR _ _ kb' ->
                                                        let vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVCoerR NTVNil) kb'
                                                            kbInst =
                                                                logicalKindSubst
                                                                    sig
                                                                    Zero
                                                                    [ECoerR (closeT sl t1) (closeT sl t2)]
                                                                    []
                                                                    (RARep (closeRCo sl rco))
                                                                    (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                                                                    (closeTAt (Succ Zero) sl b)
                                                                    (SZ (Is (ECoerR (closeT sl t1) (closeT sl t2))) (HitRep (Is (closeRCo sl rco)) hrco'))
                                                                    LTHCoerR
                                                                    kb'
                                                            rRes =
                                                                elimRedCoArrR
                                                                    sig
                                                                    rt
                                                                    ws
                                                                    ls
                                                                    (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                    (closeE sl f)
                                                                    (closeRCo sl rco)
                                                                    (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                    dCoAppR
                                                                    r0Fun
                                                         in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                Refl -> case skelSubstRCo sig rt rsig (closeRCo sl rco) (closeTAt (Succ Zero) sl b) (NTVCoerR NTVNil) kb' of
                                                                    Refl -> R1Base (LLiftedResult kbInst) rRes
                                                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                        R1CoArrR (Is body) st fn ->
                                            let stepsL = stepsCoAppRL st
                                                dLam = preserveNcs sig ws (ECoAppR (closeE sl f) (closeRCo sl rco)) (ECoAppR (ECoLamR (closeT sl t1) (closeT sl t2) body) (closeRCo sl rco)) dCoAppR stepsL
                                             in red1Expand sig rt (instRCo (closeTAt (Succ Zero) sl b) (closeRCo sl rco)) stepsL (fn (Is (closeRCo sl rco)) hrco' dLam)
fundamental sig rt ws ls lr g sl L0 (ECast e co) (TPrim p) cs (LTyCastPrim de hco) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is t1 ->
            case closeEAtCast Zero sl e co of
                Refl -> case closeTAtPrim Zero sl p of
                    Refl ->
                        let re = fundamental sig rt ws ls lr g sl L0 e t1 cs de
                            de' = closeHasType sig rt g sl e t1 cs (logicalToHasType sig de)
                            hco' = closeCoHas sig rt g sl co t1 (TPrim p) cs hco
                            rCast = applyCastNom (castClosedRed0 sig rt ws ls (skel0 sig rt (closeT sl t1)) (skel0BoundedAny sig rt (closeT sl t1))) (closeE sl e) (closeCo sl co) de' hco' (TyCastPrim de' hco') re
                         in case closeLogicalRuntime sig rt g sl t1 cs (logicalRegularity0 sig g e t1 de) of
                                LLiftedResult kt1 -> case coPreservesSkel sig rt (closeCo sl co) (closeT sl t1) (TPrim p) ws ls lr kt1 LKPrim hco' of
                                    Refl -> rCast
                                LPrimitiveResult -> case coPreservesSkel sig rt (closeCo sl co) (closeT sl t1) (TPrim p) ws ls lr LKPrim LKPrim hco' of
                                    Refl -> rCast
fundamental sig rt ws ls lr g sl L0 (ECast e co) t2 cs (LTyCast de hco kt2) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is t1 ->
            case closeEAtCast Zero sl e co of
                Refl -> case closeKAtType Zero sl of
                    Refl ->
                        let re = fundamental sig rt ws ls lr g sl L0 e t1 cs de
                            de' = closeHasType sig rt g sl e t1 cs (logicalToHasType sig de)
                            hco' = closeCoHas sig rt g sl co t1 t2 cs hco
                            kt2' = closeLogicalKind sig rt g sl t2 KType cs kt2
                            rCast = applyCastNom (castClosedRed0 sig rt ws ls (skel0 sig rt (closeT sl t1)) (skel0BoundedAny sig rt (closeT sl t1))) (closeE sl e) (closeCo sl co) de' hco' (TyCast de' hco' (logicalToHasKind sig kt2')) re
                         in case closeLogicalRuntime sig rt g sl t1 cs (logicalRegularity0 sig g e t1 de) of
                                LLiftedResult kt1 -> case coPreservesSkel sig rt (closeCo sl co) (closeT sl t1) (closeT sl t2) ws ls lr kt1 kt2' hco' of
                                    Refl -> rCast
                                LPrimitiveResult -> case coPreservesSkel sig rt (closeCo sl co) (closeT sl t1) (closeT sl t2) ws ls lr LKPrim kt2' hco' of
                                    Refl -> rCast
fundamental sig rt ws ls lr g sl L0 (ECastR e rco) (TPrim p) cs (LTyCastRPrim de hrco) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is t1 ->
            case closeEAtCastR Zero sl e rco of
                Refl -> case closeTAtPrim Zero sl p of
                    Refl ->
                        let re = fundamental sig rt ws ls lr g sl L0 e t1 cs de
                            de' = closeHasType sig rt g sl e t1 cs (logicalToHasType sig de)
                            hrco' = closeRCoHas sig rt g sl rco t1 (TPrim p) cs hrco
                            rCast = applyCastRep (castClosedRed0 sig rt ws ls (skel0 sig rt (closeT sl t1)) (skel0BoundedAny sig rt (closeT sl t1))) (closeE sl e) (closeRCo sl rco) de' hrco' (TyCastRPrim de' hrco') re
                         in case closeLogicalRuntime sig rt g sl t1 cs (logicalRegularity0 sig g e t1 de) of
                                LLiftedResult kt1 -> case rcoPreservesSkel sig rt (closeRCo sl rco) (closeT sl t1) (TPrim p) ws ls lr kt1 LKPrim hrco' of
                                    Refl -> rCast
                                LPrimitiveResult -> case rcoPreservesSkel sig rt (closeRCo sl rco) (closeT sl t1) (TPrim p) ws ls lr LKPrim LKPrim hrco' of
                                    Refl -> rCast
fundamental sig rt ws ls lr g sl L0 (ECastR e rco) t2 cs (LTyCastR de hrco kt2) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is t1 ->
            case closeEAtCastR Zero sl e rco of
                Refl -> case closeKAtType Zero sl of
                    Refl ->
                        let re = fundamental sig rt ws ls lr g sl L0 e t1 cs de
                            de' = closeHasType sig rt g sl e t1 cs (logicalToHasType sig de)
                            hrco' = closeRCoHas sig rt g sl rco t1 t2 cs hrco
                            kt2' = closeLogicalKind sig rt g sl t2 KType cs kt2
                            rCast = applyCastRep (castClosedRed0 sig rt ws ls (skel0 sig rt (closeT sl t1)) (skel0BoundedAny sig rt (closeT sl t1))) (closeE sl e) (closeRCo sl rco) de' hrco' (TyCastR de' hrco' (logicalToHasKind sig kt2')) re
                         in case closeLogicalRuntime sig rt g sl t1 cs (logicalRegularity0 sig g e t1 de) of
                                LLiftedResult kt1 -> case rcoPreservesSkel sig rt (closeRCo sl rco) (closeT sl t1) (closeT sl t2) ws ls lr kt1 kt2' hrco' of
                                    Refl -> rCast
                                LPrimitiveResult -> case rcoPreservesSkel sig rt (closeRCo sl rco) (closeT sl t1) (closeT sl t2) ws ls lr LKPrim kt2' hrco' of
                                    Refl -> rCast
fundamental sig rt ws ls lr@(MkLeastRoles rsig _) g sl L0 (ECon d j ts ord xs kos es) _ cs der@(LTyCon ld lcon lka lsok) =
    case lookupVal sig ld of
        Is (MkDecl ks csCons) -> case lookupVal csCons lcon of
            Is (MkCon slots) ->
                case closeEAtCon Zero sl d j ts ord xs kos es of
                    Refl -> case closeTAtConApp Zero sl d ts of
                        Refl -> case closeTsAtNil Zero sl of
                            Refl ->
                                let lka' = closeLogicalKArgs sig rt g sl ts ks [] cs lka
                                    dCon' = closeHasType sig rt g sl (ECon d j ts ord xs kos es) (tConApp d ts) cs (logicalToHasType sig der)
                                 in case dCon' of
                                        TyCon ld' lcon' _ ok' -> case lookupAlgUnique (lookupAlgInd ld) ld' of
                                            AlgEq Refl Refl -> case lookupUnique lcon lcon' of
                                                Refl ->
                                                    case evalCompiledSlots sig rt d j ks (closeTs sl ts) slots (closeTs sl xs) (closeRArgs sl kos) (closeEs sl es) ws ls rsig ld lcon lka' ok' of
                                                        CompiledSlotsRes conCodes lcode scm ->
                                                            case closeArgsAtTyArgs Zero sl (revTys ts) of
                                                                Refl -> case closeTsAtRevTys Zero sl ts of
                                                                    Refl ->
                                                                        case evalLogicalSlots
                                                                            sig
                                                                            rt
                                                                            ws
                                                                            ls
                                                                            lr
                                                                            g
                                                                            sl
                                                                            d
                                                                            (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys (closeTs sl ts))))
                                                                            slots
                                                                            xs
                                                                            kos
                                                                            es
                                                                            (tyArgs (revTys ts))
                                                                            conCodes
                                                                            cs
                                                                            lsok
                                                                            scm of
                                                                            EvalSlotsRes esFinal fs rdy ifields ->
                                                                                case skel0ConAppEq sig rt d (closeTs sl ts) ld of
                                                                                    Refl ->
                                                                                        MkMuData
                                                                                            j
                                                                                            (closeTs sl ts)
                                                                                            (slotOrder slots)
                                                                                            (closeTs sl xs)
                                                                                            (closeRArgs sl kos)
                                                                                            esFinal
                                                                                            conCodes
                                                                                            lcode
                                                                                            (CVBare (fieldStepsToCon fs) rdy)
                                                                                            ifields
fundamental sig rt ws ls lr g sl lvl (ECaseMatch e r m u) _ cs (LTyCaseMatch de _ dm du) =
    case closeEAtCaseMatch Zero sl e r m u of
        Refl ->
            let re = fundamental sig rt ws ls lr g sl L0 e TMatchability cs de
             in case closeTAtMatch Zero sl of
                    Refl -> case re of
                        MVBare (Is mFlag) st -> case mFlag of
                            Matchable ->
                                redAtExpand sig rt lvl (closeT sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchM)) (fundamental sig rt ws ls lr g sl lvl m r cs dm)
                            Unmatchable ->
                                redAtExpand sig rt lvl (closeT sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchU)) (fundamental sig rt ws ls lr g sl lvl u r cs du)
                        MVCast (Is mFlag) _ st -> case mFlag of
                            Matchable ->
                                redAtExpand sig rt lvl (closeT sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchCastM)) (fundamental sig rt ws ls lr g sl lvl m r cs dm)
                            Unmatchable ->
                                redAtExpand sig rt lvl (closeT sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchCastU)) (fundamental sig rt ws ls lr g sl lvl u r cs du)
fundamental sig rt ws ls lr g sl lvl (ECaseLit e r ks arms def) _ cs (LTyCaseLit de _ _ lbs ddef) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is (TPrim p) ->
            case closeEAtCaseLit Zero sl e r ks arms def of
                Refl ->
                    let re = fundamental sig rt ws ls lr g sl L0 e (TPrim p) cs de
                        de' = closeHasType sig rt g sl e (TPrim p) cs (logicalToHasType sig de)
                     in case closeTAtPrim Zero sl p of
                            Refl -> case primFromTagTag p of
                                Refl ->
                                    case (litScrutStep sig ws (closeE sl e) de' re :: LitScrutStep sig p (closeE sl e) (closeT sl r) ks (closeEsAt (Succ Zero) sl arms) (closeEAt (Succ Zero) sl def)) of
                                        LitScrutStep l eqL stepsCase -> case eqL of
                                            Refl ->
                                                let r1Lit :: Red1 sig rt (TPrim (litType l)) (ELit l)
                                                    r1Lit = R1Base LPrimitiveResult (case primFromTagTag (litType l) of Refl -> PVBare (Is l) Refl StarRefl)
                                                 in case closeEntryAtTerm Zero sl (TPrim (litType l)) of
                                                        Refl -> case closeTAtPrim Zero sl (litType l) of
                                                            Refl ->
                                                                let cs' =
                                                                        CSCons
                                                                            cs
                                                                            (SHTerm (Is (ELit l)) TyLit r1Lit)
                                                                    rBr = evalLitBranchAt sig rt ws ls lr (ETerm (TPrim (litType l)) : g) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (ELit l) sl) lvl (findLit l ks) ks arms def (shiftTy Zero r) cs' lbs ddef
                                                                 in case closeTAtShift Zero sl r of
                                                                        Refl -> case substShiftTy Zero (termRepl (ELit l)) (closeT sl r) of
                                                                            Refl -> case closeBranchAt (Succ Zero) sl (findLit l ks) arms def of
                                                                                Refl -> redAtExpand sig rt lvl (closeT sl r) stepsCase rBr
fundamental sig rt ws ls lr@(MkLeastRoles rsig _) g sl L0 (ECase q e r alts) _ cs (LTyCase _ de ld lka _ lalts) =
    case applyArgsSplit (typeOfD sig g e (logicalToHasType sig de)) (logicalKArgsToKArgs sig lka) of
        Is2 (TCon d) ts -> case lookupVal sig ld of
            Is (MkDecl ks _) ->
                case closeEAtCase Zero sl q e r alts of
                    Refl -> case closeTAtConApp Zero sl d ts of
                        Refl -> case closeTsAtNil Zero sl of
                            Refl ->
                                let re = fundamental sig rt ws ls lr g sl L0 e (tConApp d ts) cs de
                                    de' = closeHasType sig rt g sl e (tConApp d ts) cs (logicalToHasType sig de)
                                    lka' = closeLogicalKArgs sig rt g sl ts ks [] cs lka
                                 in case skel0ConAppEq sig rt d (closeTs sl ts) ld of
                                        Refl -> case muDataBareAtConApp sig rt d (closeTs sl ts) (closeE sl e) ws (allCastClosedRed0 sig rt (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys (closeTs sl ts)))) (declBases sig rt d))) de' re of
                                            BareMuData j ts2 ord xs kos es conCodes lcode st rdy ifields ->
                                                let dCon = preserveSteps sig ws (closeE sl e) (ECon d j ts2 ord xs kos es) de' st
                                                 in case dCon of
                                                        TyCon ld' lcon _ okCon -> case lookupAlgUnique (lookupAlgInd ld) ld' of
                                                            AlgEq Refl Refl -> case tConAppInj d ts2 (closeTs sl ts) Refl of
                                                                Refl -> case lookupVal sig ld of
                                                                    Is (MkDecl _ csCons) -> case lookupVal csCons lcon of
                                                                        Is (MkCon slots) ->
                                                                            case evalCompiledSlots sig rt d j ks (closeTs sl ts) slots xs kos es ws ls rsig ld lcon lka' okCon of
                                                                                CompiledSlotsRes _ lcode' scm ->
                                                                                    case lookupUnique lcode lcode' of
                                                                                        Refl ->
                                                                                            case evalLogicalAlt sig rt ws ls lr g sl q j alts csCons slots ts r cs lcon lalts of
                                                                                                EvalAltRes pis alt' lalt dalt' vAlt rAlt ->
                                                                                                    let rApplied =
                                                                                                            applyRedGAlt
                                                                                                                sig
                                                                                                                rt
                                                                                                                ws
                                                                                                                ls
                                                                                                                d
                                                                                                                (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys (closeTs sl ts))))
                                                                                                                slots
                                                                                                                pis
                                                                                                                alt'
                                                                                                                xs
                                                                                                                kos
                                                                                                                es
                                                                                                                (tyArgs (revTys (closeTs sl ts)))
                                                                                                                (closeT sl r)
                                                                                                                conCodes
                                                                                                                dalt'
                                                                                                                vAlt
                                                                                                                okCon
                                                                                                                rdy
                                                                                                                scm
                                                                                                                ifields
                                                                                                                rAlt
                                                                                                     in case applyOrdSlotOrder slots alt' xs kos es of
                                                                                                            Refl ->
                                                                                                                red0Expand
                                                                                                                    sig
                                                                                                                    rt
                                                                                                                    (skel0 sig rt (closeT sl r))
                                                                                                                    (ncsTrans (stepsCaseScrut st) (ncsSingle Refl (SCase rdy lalt)))
                                                                                                                    rApplied
fundamental sig rt ws ls lr@(MkLeastRoles rsig _) g sl L0 (ECaseR q i e co r alts) _ cs der@(LTyCaseR _ de _ hco ld lka _ lalts) =
    case applyArgsSplit (typeOfD sig g e (logicalToHasType sig de)) (logicalKArgsToKArgs sig lka) of
        Is2 (TCon d) ts -> case lookupVal sig ld of
            Is (MkDecl ks _) ->
                case closeEAtCaseR Zero sl q i e co r alts of
                    Refl -> case closeTAtConApp Zero sl d ts of
                        Refl -> case closeTsAtNil Zero sl of
                            Refl -> case closeTAtReflect Zero sl e of
                                Refl ->
                                    let re = fundamental sig rt ws ls lr g sl L0 e (tConApp d ts) cs de
                                        de' = closeHasType sig rt g sl e (tConApp d ts) cs (logicalToHasType sig de)
                                        hco' = closeCoHas sig rt g sl co i (reflect e) cs hco
                                        dCase' = closeHasType sig rt g sl (ECaseR q i e co r alts) r cs (logicalToHasType sig der)
                                        lka' = closeLogicalKArgs sig rt g sl ts ks [] cs lka
                                     in case skel0ConAppEq sig rt d (closeTs sl ts) ld of
                                            Refl -> case muDataBareAtConApp sig rt d (closeTs sl ts) (closeE sl e) ws (allCastClosedRed0 sig rt (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys (closeTs sl ts)))) (declBases sig rt d))) de' re of
                                                BareMuData j ts2 ord xs kos es conCodes lcode st rdy ifields ->
                                                    let dCon = preserveSteps sig ws (closeE sl e) (ECon d j ts2 ord xs kos es) de' st
                                                     in case dCon of
                                                            TyCon ld' lcon _ okCon -> case lookupAlgUnique (lookupAlgInd ld) ld' of
                                                                AlgEq Refl Refl -> case tConAppInj d ts2 (closeTs sl ts) Refl of
                                                                    Refl -> case lookupVal sig ld of
                                                                        Is (MkDecl _ csCons) -> case lookupVal csCons lcon of
                                                                            Is (MkCon slots) ->
                                                                                case evalLogicalAltR sig rt ws ls lr g sl q j alts csCons slots ts i d Zero r cs lcon lalts of
                                                                                    EvalAltRRes _ fs pis alt' slen fo lalt dalt' vAlt rAlt ->
                                                                                        case plusZeroR' j of
                                                                                            Refl -> case fieldsOfZeroExCo fo okCon of
                                                                                                FieldsOfEmpty Refl Refl ->
                                                                                                    case evalCompiledSlots sig rt d j ks (closeTs sl ts) slots [] [] es ws ls rsig ld lcon lka' okCon of
                                                                                                        CompiledSlotsRes _ lcode' scm ->
                                                                                                            case lookupUnique lcode lcode' of
                                                                                                                Refl ->
                                                                                                                    case stepsCaseRScrut sig (closeT sl q) (closeT sl i) (closeE sl e) (ECon d j (closeTs sl ts) (slotOrder slots) [] [] es) (closeCo sl co) (closeT sl r) (closeEs sl alts) ws de' hco' st of
                                                                                                                        CaseRScrutSteps coFinal _ stepsScrut ->
                                                                                                                            let stepsFull = ncsTrans stepsScrut (ncsSingle Refl (SCaseR rdy lalt))
                                                                                                                                dFinal = preserveNcs sig ws (ECaseR (closeT sl q) (closeT sl i) (closeE sl e) (closeCo sl co) (closeT sl r) (closeEs sl alts)) (ECoApp (applyOrd (slotOrder slots) alt' [] [] es) coFinal) dCase' stepsFull
                                                                                                                                rApplied =
                                                                                                                                    applyRedAlt
                                                                                                                                        sig
                                                                                                                                        rt
                                                                                                                                        ws
                                                                                                                                        ls
                                                                                                                                        d
                                                                                                                                        j
                                                                                                                                        (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys (closeTs sl ts))))
                                                                                                                                        slots
                                                                                                                                        pis
                                                                                                                                        fs
                                                                                                                                        (tyArgs (revTys (closeTs sl ts)))
                                                                                                                                        alt'
                                                                                                                                        (closeT sl i)
                                                                                                                                        (closeTs sl ts)
                                                                                                                                        (closeT sl r)
                                                                                                                                        []
                                                                                                                                        es
                                                                                                                                        conCodes
                                                                                                                                        slen
                                                                                                                                        fo
                                                                                                                                        dalt'
                                                                                                                                        vAlt
                                                                                                                                        okCon
                                                                                                                                        scm
                                                                                                                                        ifields
                                                                                                                                        rAlt
                                                                                                                             in case applyOrdFieldsOf slots alt' es fo okCon of
                                                                                                                                    Refl ->
                                                                                                                                        red0Expand
                                                                                                                                            sig
                                                                                                                                            rt
                                                                                                                                            (skel0 sig rt (closeT sl r))
                                                                                                                                            stepsFull
                                                                                                                                            ( elimRedCoArr
                                                                                                                                                sig
                                                                                                                                                rt
                                                                                                                                                ws
                                                                                                                                                ls
                                                                                                                                                (skel0 sig rt (closeT sl r))
                                                                                                                                                (applyArgs alt' es)
                                                                                                                                                coFinal
                                                                                                                                                (skel0BoundedAny sig rt (closeT sl r))
                                                                                                                                                dFinal
                                                                                                                                                rApplied
                                                                                                                                            )
fundamental sig rt ws ls lr g sl lvl2 (ELet mp a e body) _ cs (LTyLet _ (ka :: LogicalKind sig g lvl1 a KType) de db fr _) =
    case typeOfD sig (ETerm a : g) body (logicalToHasType sig db) of
        Is r ->
            case closeEAtLet Zero sl mp a e body of
                Refl -> case closeTAtLower Zero sl r of
                    Refl -> case closeKAtType Zero sl of
                        Refl -> case closeEntryAtTerm Zero sl a of
                            Refl ->
                                let de' = closeHasType sig rt g sl e a cs (logicalToHasType sig de)
                                    r1e = case isLevel ka of
                                        Is L0 -> R1Base (LLiftedResult (closeLogicalKind sig rt g sl a KType cs ka)) (fundamental sig rt ws ls lr g sl L0 e a cs de)
                                        Is L1 -> fundamental sig rt ws ls lr g sl L1 e a cs de
                                    cs' =
                                        CSCons
                                            cs
                                            (SHTerm (Is (closeE sl e)) de' r1e)
                                    rBody = fundamental sig rt ws ls lr (ETerm a : g) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (closeE sl e) sl) lvl2 body r cs' db
                                    fr' = closeFreshTyZero Zero sl r fr
                                 in case lowerFresh (closeTAt (Succ Zero) sl r) fr' of
                                        Refl -> case substShiftTy Zero (termRepl (closeE sl e)) (lowerTy (closeTAt (Succ Zero) sl r)) of
                                            Refl -> redAtExpand sig rt lvl2 (lowerTy (closeTAt (Succ Zero) sl r)) (ncsSingle Refl SLet) rBody
fundamental sig rt ws _ lr g sl _ (EAbsurd r co) _ cs der@(LTyAbsurd _ _ _) =
    case closeEAtAbsurd Zero sl r co of
        Refl -> case closeHasType sig rt g sl (EAbsurd r co) r cs (logicalToHasType sig der) of
            TyAbsurd hco' ap' _ -> absurdClosedWith sig rt ws lr (closeCo sl co) hco' ap'
fundamental sig rt ws ls lr@(MkLeastRoles rsig _) g sl L0 (EFix _ _) _ cs (LTyFixData (Is d) (Is ks) (Is ts) (Is cbs) (Is b) (Is a) (Is dom) (Is tm) (Is mp) (Is q) (Is r) (Is alts) (Is tmA) (Is mfA) (Is mpA) ld df kf lka shape branches) =
    fixDataFundClosed
        sig
        rt
        d
        ks
        ts
        cbs
        b
        g
        sl
        a
        dom
        tm
        mp
        q
        r
        alts
        tmA
        mfA
        mpA
        ws
        ls
        rsig
        ld
        lka
        (LLiftedResult (arrDomKind (LLiftedResult kf)))
        (arrCodRuntime (LLiftedResult kf))
        cs
        shape
        df
        (closedStructuralPremises sig rt ws ls lr (telCtx (telLift (Succ Zero) cbs) (ETerm (tConApp d ts) : g)) (lamsLen (Succ Zero) cbs) (arrsTy cbs b) b alts branches)
fundamental sig rt ws ls lr@(MkLeastRoles rsig _) g sl L0 (EFix _ _) _ cs (LTyFixNatR (Is d) (Is m) (Is a) (Is tm) (Is vis) (Is mp) (Is cbs) (Is rB) (Is q) (Is i) (Is co) (Is r) (Is z) (Is tm2) (Is vis2) (Is mp2) (Is a2) (Is s) (Is tmA) (Is visA) (Is mpA) lNat dF kF dz ds) =
    fixNatFundR
        sig
        rt
        ws
        rsig
        d
        m
        lNat
        g
        sl
        a
        tm
        vis
        mp
        cbs
        rB
        q
        i
        co
        r
        z
        tm2
        vis2
        mp2
        a2
        s
        tmA
        visA
        mpA
        cs
        dF
        kF
        (\(Is sl') cs' -> fundamental sig rt ws ls lr (retZeroCtx d cbs i g) sl' L0 z (shiftTyN (Succ (lamsLen Zero cbs)) rB) cs' dz)
        (\(Is sl') cs' -> fundamental sig rt ws ls lr (retSuccCtx d cbs i rB g) sl' L0 s (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) cs' ds)
fundamental sig rt ws ls lr g sl L0 (EFix _ _) _ cs (LTyFixNat (Is d) (Is m) (Is a) (Is tm) (Is mp) (Is cbs) (Is rB) (Is q) (Is res) (Is z) (Is tm2) (Is mp2) (Is a2) (Is s) (Is tmA) (Is mfA) (Is mpA) lNat dF kF dz ds) =
    fixNatFund
        sig
        rt
        ws
        d
        m
        lNat
        g
        sl
        a
        tm
        mp
        cbs
        rB
        q
        res
        z
        tm2
        mp2
        a2
        s
        tmA
        mfA
        mpA
        cs
        dF
        kF
        (\(Is sl') cs' -> fundamental sig rt ws ls lr (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) sl' L0 z (shiftTyN (Succ (lamsLen Zero cbs)) rB) cs' dz)
        ( \(Is sl') cs' ->
            fundamental
                sig
                rt
                ws
                ls
                lr
                (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g))
                sl'
                L0
                s
                (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB)
                cs'
                ds
        )
fundamental sig rt ws ls lr g sl L1 e a cs (LTy0To1 d0) =
    R1Base
        (closeLogicalRuntime sig rt g sl a cs (logicalRegularity0 sig g e a d0))
        (fundamental sig rt ws ls lr g sl L0 e a cs d0)

-- | Fundamental theorem specialized to the empty closed context.
logicalFundamentalClosed ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (lvl :: Level) (e :: Expr) (a :: Ty) ->
    LogicalHasType sig [] lvl e a ->
    RedAt sig rt lvl a e
logicalFundamentalClosed sig rt ws ls lr lvl e a d =
    fundamental sig rt ws ls lr [] SLNil lvl e a CSNil d

-- | Weak-head normalization for every closed logical expression (Levels 'L0' and 'L1').
logicalNormalize ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) (a :: Ty) ->
    LogicalWfSig sig ->
    LogicalHasType sig [] lvl e a ->
    NormalizesTo sig e
logicalNormalize sig e a (MkLogicalWfSig rt ws ls lr) d =
    case isLevelHT d of
        Is L0 -> red0Norm sig rt ws (skel0 sig rt a) e (logicalToHasType sig d) (logicalFundamentalClosed sig rt ws ls lr L0 e a d)
        Is L1 -> red1Norm sig rt ws a e (logicalToHasType sig d) (logicalFundamentalClosed sig rt ws ls lr L1 e a d)

-- | Call-by-name runtime normalization after full type and coercion erasure.
logicalNormalizeRuntime ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) (a :: Ty) ->
    LogicalWfSig sig ->
    LogicalHasType sig [] lvl e a ->
    RNormalizes (eraseTerm e)
logicalNormalizeRuntime sig e a lws@(MkLogicalWfSig _ ws _ _) d =
    case logicalNormalize sig e a lws d of
        NormalizesTo v st val ->
            RNormalizes (eraseTerm v) (eraseSteps sig ws e (logicalToHasType sig d) st) (eraseValue val)

-- | Call-by-need runtime normalization transferring termination to a head-matching 'Answer'.
logicalNormalizeNeed ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) (a :: Ty) ->
    LogicalWfSig sig ->
    LogicalHasType sig [] lvl e a ->
    NeedNormalizes (eraseTerm e)
logicalNormalizeNeed sig e a lws d =
    case logicalNormalizeRuntime sig e a lws d of
        RNormalizes rv rsteps rval ->
            NeedNormalizes rv rsteps rval (needCompleteDirect (eraseTerm e) rv rsteps rval)

-- | Canonical constructor value form for every closed logical expression of algebraic datatype @tConApp d ts@.
logicalCanonicalData ::
    forall lvl.
    foreach (sig :: Sig) (d :: Nat) (ks :: List Kind) (cs :: List Con) (ts :: List Ty) (e :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalHasType sig [] lvl e (tConApp d ts) ->
    CanonicalData sig d cs ts e
logicalCanonicalData sig d ks _ ts e (MkLogicalWfSig rt ws ls lr) ld de =
    let r0 :: Red0 sig rt (skel0 sig rt (tConApp d ts)) e
        r0 = case isLevelHT de of
            Is L0 -> logicalFundamentalClosed sig rt ws ls lr L0 e (tConApp d ts) de
            Is L1 -> case logicalFundamentalClosed sig rt ws ls lr L1 e (tConApp d ts) de of
                R1Base _ r -> r
                R1AllType _ _ _ _ -> tConAppAbsurd d ts Refl
                R1AllIdx _ _ _ _ -> tConAppAbsurd d ts Refl
                R1Arr _ _ _ _ -> tConAppAbsurd d ts Refl
                R1Pi _ _ _ _ _ -> tConAppAbsurd d ts Refl
                R1CoArr _ _ _ -> tConAppAbsurd d ts Refl
                R1CoArrR _ _ _ -> tConAppAbsurd d ts Refl
     in case skel0ConAppEq sig rt d ts ld of
            Refl -> case muDataBareAtConApp sig rt d ts e ws (allCastClosedRed0 sig rt (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts))) (declBases sig rt d))) (logicalToHasType sig de) r0 of
                BareMuData j ts2 ord xs kos es _ _ st rdy _ ->
                    case preserveSteps sig ws e (ECon d j ts2 ord xs kos es) (logicalToHasType sig de) st of
                        TyCon ld' lcon _ _ -> case lookupAlgUnique (lookupAlgInd ld) ld' of
                            AlgEq Refl Refl -> case tConAppInj d ts2 ts Refl of
                                Refl -> CanonicalData j xs kos es lcon st rdy

-- | Canonical matchability value form for every closed logical expression of type 'TMatchability'.
logicalCanonicalMatch ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) ->
    LogicalWfSig sig ->
    LogicalHasType sig [] lvl e TMatchability ->
    CanonicalMatch sig e
logicalCanonicalMatch sig e (MkLogicalWfSig rt ws ls lr) de =
    let r0 :: RedMatch sig e
        r0 = case isLevelHT de of
            Is L0 -> logicalFundamentalClosed sig rt ws ls lr L0 e TMatchability de
            Is L1 -> case logicalFundamentalClosed sig rt ws ls lr L1 e TMatchability de of
                R1Base _ r -> r
     in case r0 of
            MVBare (Is m) st -> CanonicalMatch m (NormalizesTo (EMatch m) st VMatch)
            MVCast (Is m) (Is r0c) st -> CanonicalMatch m (NormalizesTo (ECastR (EMatch m) r0c) st (VCastR CRVMatch))

-- | Canonical primitive literal value form for every closed logical expression of type @TPrim p@.
logicalCanonicalPrim ::
    forall lvl.
    foreach (sig :: Sig) (p :: PrimTy) (e :: Expr) ->
    LogicalWfSig sig ->
    LogicalHasType sig [] lvl e (TPrim p) ->
    CanonicalPrim sig p e
logicalCanonicalPrim sig p e (MkLogicalWfSig rt ws ls lr) de =
    let r0 :: Red0 sig rt (skel0 sig rt (TPrim p)) e
        r0 = case isLevelHT de of
            Is L0 -> logicalFundamentalClosed sig rt ws ls lr L0 e (TPrim p) de
            Is L1 -> case logicalFundamentalClosed sig rt ws ls lr L1 e (TPrim p) de of
                R1Base _ r -> r
     in case primFromTagTag p of
            Refl -> case r0 of
                PVBare (Is l) eq st -> CanonicalPrim l eq (NormalizesTo (ELit l) st VLit)
                PVCast (Is l) (Is r0c) eq st -> CanonicalPrim l eq (NormalizesTo (ECastR (ELit l) r0c) st (VCastR CRVLit))

-- | Reify a closed logical expression to its typed weak-head normal form.
reifyClosed ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) (a :: Ty) ->
    LogicalWfSig sig ->
    LogicalHasType sig [] lvl e a ->
    LogicalNF sig e
reifyClosed sig e a lws@(MkLogicalWfSig _ ws _ _) de =
    case logicalNormalize sig e a lws de of
        NormalizesTo v st val ->
            NFValue v st val (preserveSteps sig ws e v (logicalToHasType sig de) st)

-- | The closed induction hypotheses of the original structural alternatives.
closedStructuralPremises ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (base :: Nat) (rec :: Ty) (b :: Ty) (alts :: List DataFixAlt) ->
    DataPremises (FieldKinds sig) (LogicalBranch sig) base rec b g alts ->
    DataPremises (FieldKinds sig) (BranchClosedIH sig rt) base rec b g alts
closedStructuralPremises _ _ _ _ _ _ _ _ _ [] PremisesEnd = PremisesEnd
closedStructuralPremises sig rt ws ls lr g base rec b (MkDataFixAlt bs ps e : alts) (PremiseCons kinds (LogicalBranch de) rest) =
    PremiseCons
        kinds
        ( BranchClosedIH
            ( \(Is sl) cs ->
                fundamental
                    sig
                    rt
                    ws
                    ls
                    lr
                    (ihContext (lamsLen base bs) rec (positionCount ps) (telCtx bs g))
                    sl
                    L0
                    e
                    (shiftTyN (plus (positionCount ps) (lamsLen base bs)) b)
                    cs
                    de
            )
        )
        (closedStructuralPremises sig rt ws ls lr g base rec b alts rest)
