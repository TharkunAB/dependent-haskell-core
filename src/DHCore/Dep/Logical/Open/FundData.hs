{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The data cases of the open fundamental theorem (step 13b-3e): the
constructor rule 'LTyCon' and the case rules 'LTyCase' and 'LTyCaseR'.
See Note [Open constructors], Note [Open case alternatives] and Note [The
open fundamental theorem] in "DHCore.Dep.Logical.Open.FundBase".
-}
module DHCore.Dep.Logical.Open.FundData (
    logicalKArgsSubstList,
    EvalSlotsO (..),
    castLitSteps,
    evalSlotsO,
    conSlotsOkAt,
    fundConO,
    litThunkO,
    BareMuDataO (..),
    muDataBareAtConAppO,
    EvalAltO (..),
    selectAltO,
    EvalAltRO (..),
    selectAltRO,
    applyRedGAltO,
    applyRedGAltFieldO,
    applyRedAltO,
    fundCaseO,
    fundCaseRO,
) where

import DHCore.Dep.Context
import DHCore.Dep.Erase (eraseInstCo, eraseInstRCo, eraseInstTm, eraseInstTy, eraseShiftTy, eraseTy (..), eraseTys (..))
import DHCore.Dep.Fresh (fTyTPrim, neqIrrefl)
import DHCore.Dep.Lemmas (substShiftTy (..), substShiftTys (..))
import DHCore.Dep.Logical.NbE (
    FieldsOfEmpty (..),
    SameLenTy (..),
    SubList (..),
    applyOrdFieldsOf,
    applyOrdSlotOrder,
    fieldsOfVal,
    fieldsOfZeroExCo,
    lenEntries (..),
    logicalRegularity0 (..),
    logicalRuntimeToValidU,
    plusSuccR',
    plusZeroR',
    sameLenFieldMults,
    sameLenSubstFieldPis,
    skel0ConAppEq,
    substGAltTyEnv',
    tConAppAbsurd (..),
    tConAppInj,
    validUNotConApp,
 )
import DHCore.Dep.Logical.Neutral (FieldsStuck (..), Ne (..), NeReach (..), NeVal (..), forceNeVal (..))
import DHCore.Dep.Logical.Open.Elim (AllCastClosedO, ForcedConValO (..), ForcedMuDataO (..), allCastClosedRed0, elimRedArr, elimRedBox, elimRedCoArr, elimRedCoArrR, forceMuData, reflect0)
import DHCore.Dep.Logical.Open.FundBase (AltsIH (..), AltsRIH (..), FundRes, SlotsIH (..), logicalRuntimeSubstList)
import DHCore.Dep.Logical.Open.Relation
import DHCore.Dep.Logical.Open.SemSub (SemSub (..), semSubToSubOk)
import DHCore.Dep.Logical.Open.Steps (CaseRScrutSteps (..), CastStack (..), FieldSteps (..), fieldStepsDropCast, fieldStepsErased, fieldStepsHere, fieldStepsLazy, fieldStepsPrim, fieldStepsToCon, fieldStepsTrans, ncsSingle, ncsTrans, preserveNcs, preserveSteps, stepsCaseRScrut, stepsCaseScrut)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (
    CompiledSlotsRes (..),
    DeclBoundPosCode (..),
    NoTypeVarCtx (..),
    PosCode (..),
    SkelTy (..),
    SlotsCodeMatch (..),
    ValidU (..),
    declBases (..),
    declCodes (..),
    evalCompiledSlotsOpen,
    evalPosCode (..),
    instOpenSkels (..),
    keepParamList (..),
    lenSig (..),
    primFromTagTag (..),
    skel0 (..),
    skelUEnvIndep,
    skelUSubst,
    skelUWith (..),
    skelUWithDropShift,
    skelUsWith (..),
    validUSubst,
 )
import DHCore.Dep.Logical.SubAction (actArgsAt (..), actCoAt (..), actEAt (..), actEsAt (..), actRArgsAt (..), actTyAt (..), actTysAt (..))
import DHCore.Dep.Logical.SubActionAlt (actArgsAtConsCo, actArgsAtConsTy, actArgsAtTyArgs, actFieldPisAt (..), actSlotPisAt (..), actTyAtAltTy, actTyAtGAltTy, actTyAtSubstParamsD, actTysAtRevTys, sameLenActFieldPis)
import DHCore.Dep.Logical.SubActionCon (actEAtCase, actEAtCaseR, actEAtCon, actEsAtCons, actEsAtNil, actKindAtTy, actKindAtType, actRArgsAtConsNom, actRArgsAtConsRep, actTyAtPrim, actTysAtCons, actTysAtNil)
import DHCore.Dep.Logical.SubActionHelp (actTyAtConApp)
import DHCore.Dep.Logical.Subst (SubOk (..))
import DHCore.Dep.Logical.SubstCompose (actTyReflect, coHasSubstList, hasKindSubstList, hasTypeSubstList, logicalKindSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalKArgs (..), logicalKArgsToKArgs, logicalToHasType)
import DHCore.Dep.Logical.Wk (Wk (..))
import DHCore.Dep.Logical.WkCommute (wkEAtLam, wkEAtLit)
import DHCore.Dep.Meta (applyFunction, kindedCanon, substAltTy, typedCanon)
import DHCore.Dep.Params (substShiftArgs)
import DHCore.Dep.Prim (PrimLit, litType (..))
import DHCore.Dep.Retained (RetFunView (..), lowerFresh, mkRetFun (..), retFunView, retFunction)
import DHCore.Dep.Sig
import DHCore.Dep.Step (Eq2 (..), applySlots (..), rcoUnique)
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import DHCore.Dep.Untyped (substShiftU)
import DHCore.Dep.Weaken (tyWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Open constructors]
~~~~~~~~~~~~~~~~~~~~~~~~~~~
The closed rule 'LTyCon' reduces each primitive field to a literal. In a
context with variables, a primitive field can reduce to a neutral term
('PVNe'). Then the constructor does not step any more, because
'SConField' needs a step of the field. So the constructor is neutral
('NeConField' with 'FieldsStuck'), and its result is 'MuNe'.

'evalSlotsO' walks the fields from left to right. It gives 'SlotsReadyO'
when each primitive field reduces to a literal, as the closed walk
'evalLogicalSlots' does. It gives 'SlotsStuckO' at the first primitive
field that reduces to a neutral term. The fields before that field are
lazy, erased or literals, as 'FieldsStuck' requires. The walk does not
look at the fields after it.

The compiled field codes come from 'evalCompiledSlotsOpen', which is
'evalCompiledSlots' at a context without type variables.
-}

-- | 'LogicalKArgs' under a list substitution.
logicalKArgsSubstList ::
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    SubOk sig gt sl g ->
    LogicalKArgs sig g ts ks env ->
    LogicalKArgs sig gt (actTysAt (lenEntries gt) Zero sl ts) ks (actTysAt (lenEntries gt) Zero sl env)
logicalKArgsSubstList _ gt _ sl [] [] _ _ LKArgsNil = case actTysAtNil (lenEntries gt) Zero sl of Refl -> LKArgsNil
logicalKArgsSubstList sig gt g sl (t : ts) (KType : ks) env so (LKArgsType kt rest) =
    case actTysAtCons (lenEntries gt) Zero sl t ts of
        Refl -> case actTysAtCons (lenEntries gt) Zero sl t env of
            Refl -> case actKindAtType (lenEntries gt) Zero sl of
                Refl -> LKArgsType (logicalKindSubstList sig gt g sl [] t so kt) (logicalKArgsSubstList sig gt g sl ts ks (t : env) so rest)
logicalKArgsSubstList sig gt g sl (t : ts) (KTy a : ks) env so (LKArgsIdx ki rest) =
    case actTysAtCons (lenEntries gt) Zero sl t ts of
        Refl -> case actTysAtCons (lenEntries gt) Zero sl t env of
            Refl -> case actKindAtTy (lenEntries gt) Zero sl (substParamsD Zero (tyArgs env) a) of
                Refl -> case actTyAtSubstParamsD sig gt g Zero sl (tyArgs env) a so of
                    Refl -> case actArgsAtTyArgs (lenEntries gt) Zero sl env of
                        Refl -> LKArgsIdx (hasKindSubstList sig gt g sl [] t so ki) (logicalKArgsSubstList sig gt g sl ts ks (t : env) so rest)

-- | The fields of a constructor after evaluation. See Note [Open constructors].
type EvalSlotsO :: Sig -> RoleTable -> List Entry -> Nat -> List SkelTy -> List Slot -> List Expr -> List PosCode -> Type
data EvalSlotsO sig rt g d keptArgs slots es conCodes where
    SlotsReadyO ::
        foreach (esFinal :: List Expr) ->
        FieldSteps sig g (slotOrder slots) es esFinal ->
        FieldsReady ELit (slotOrder slots) esFinal ->
        InterpFieldsO sig (Red0ListO sig rt (instOpenSkels keptArgs (declBases sig rt d))) (Red0O sig rt (SKCon d keptArgs)) conCodes g esFinal ->
        EvalSlotsO sig rt g d keptArgs slots es conCodes
    SlotsStuckO ::
        foreach (esStuck :: List Expr) ->
        FieldSteps sig g (slotOrder slots) es esStuck ->
        FieldsStuck sig g (slotOrder slots) esStuck ->
        EvalSlotsO sig rt g d keptArgs slots es conCodes

-- | The steps of a primitive field that reduces to a literal behind a cast.
castLitSteps ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (e :: Expr) (l :: PrimLit) (r0 :: RCo) ->
    HasType sig g e (TPrim (litType l)) ->
    StepsTo sig g e (ECastR (ELit l) r0) ->
    FieldSteps sig g (TagPrim : ord) (e : es) (ELit l : es)
castLitSteps sig g ws e l r0 de st =
    case preserveSteps sig g ws e (ECastR (ELit l) r0) de st of
        TyCastR TyLit h _ -> fieldStepsTrans (fieldStepsHere st) (fieldStepsDropCast h)
        TyCastRPrim TyLit h -> fieldStepsTrans (fieldStepsHere st) (fieldStepsDropCast h)

-- | Evaluate the fields of 'LTyCon' from their results. See Note [Open constructors].
evalSlotsO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (d :: Nat) (keptArgs :: List SkelTy) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) (conCodes :: List PosCode) ->
    SubOk sig gt sl g ->
    SlotsIH sig rt gt sl g slots xs kos es env ->
    SlotsCodeMatch sig rt d keptArgs slots (actTysAt (lenEntries gt) Zero sl xs) (actRArgsAt (lenEntries gt) Zero sl kos) (actEsAt (lenEntries gt) Zero sl es) (actArgsAt (lenEntries gt) Zero sl env) conCodes ->
    EvalSlotsO sig rt gt d keptArgs slots (actEsAt (lenEntries gt) Zero sl es) conCodes
evalSlotsO _ _ _ gt _ sl _ _ [] [] [] [] _ _ _ SIHNil scm =
    case actEsAtNil (lenEntries gt) Zero sl of
        Refl -> case scm of
            SCMNil -> SlotsReadyO [] FSRefl ReadyEnd IFNil
evalSlotsO sig rt ws gt g sl d keptArgs (SEx (KTy _) : slots) (x : xs) kos es env conCodes so (SIHExIdx _ rest) scm =
    case actTysAtCons (lenEntries gt) Zero sl x xs of
        Refl -> case scm of
            SCMEx screst -> case actArgsAtConsTy (lenEntries gt) Zero sl x env of
                Refl -> case evalSlotsO sig rt ws gt g sl d keptArgs slots xs kos es (ArgTy x : env) conCodes so rest screst of
                    SlotsReadyO esFinal fs rdy ifields -> SlotsReadyO esFinal (fieldStepsErased EraseTyK fs) (ReadyErased EraseTyK rdy) ifields
                    SlotsStuckO esStuck fs stk -> SlotsStuckO esStuck (fieldStepsErased EraseTyK fs) (StuckPastErased EraseTyK stk)
evalSlotsO sig rt ws gt g sl d keptArgs (SEq _ : slots) xs (RANom co : kos) es env conCodes so (SIHEq _ rest) scm =
    case actRArgsAtConsNom (lenEntries gt) Zero sl co kos of
        Refl -> case scm of
            SCMEq screst -> case actArgsAtConsCo (lenEntries gt) Zero sl co env of
                Refl -> case evalSlotsO sig rt ws gt g sl d keptArgs slots xs kos es (ArgCo co : env) conCodes so rest screst of
                    SlotsReadyO esFinal fs rdy ifields -> SlotsReadyO esFinal (fieldStepsErased EraseCo fs) (ReadyErased EraseCo rdy) ifields
                    SlotsStuckO esStuck fs stk -> SlotsStuckO esStuck (fieldStepsErased EraseCo fs) (StuckPastErased EraseCo stk)
evalSlotsO sig rt ws gt g sl d keptArgs (SEqR _ : slots) xs (RARep rco : kos) es env conCodes so (SIHEqR _ rest) scm =
    case actRArgsAtConsRep (lenEntries gt) Zero sl rco kos of
        Refl -> case scm of
            SCMEqR screst -> case evalSlotsO sig rt ws gt g sl d keptArgs slots xs kos es env conCodes so rest screst of
                SlotsReadyO esFinal fs rdy ifields -> SlotsReadyO esFinal (fieldStepsErased EraseCo fs) (ReadyErased EraseCo rdy) ifields
                SlotsStuckO esStuck fs stk -> SlotsStuckO esStuck (fieldStepsErased EraseCo fs) (StuckPastErased EraseCo stk)
evalSlotsO sig rt ws gt g sl d keptArgs (SPrimField p : slots) xs kos (e : es) env conCodes so (SIHPrim de re rest) scm =
    case actEsAtCons (lenEntries gt) Zero sl e es of
        Refl -> case conCodes of
            [] -> case scm of {}
            _ : conCodes' -> case scm of
                SCMPrim dbpc eqCode screst -> case actTyAtPrim (lenEntries gt) Zero sl p of
                    Refl -> case primFromTagTag p of
                        Refl -> case re of
                            PVNe nv -> case forceNeVal CSNone nv of
                                NeReach n st ne -> SlotsStuckO (n : actEsAt (lenEntries gt) Zero sl es) (fieldStepsHere st) (StuckHere ne)
                            PVBare (Is l) eqL st -> case evalSlotsO sig rt ws gt g sl d keptArgs slots xs kos es env conCodes' so rest screst of
                                SlotsReadyO esFinal fs rdy ifields ->
                                    SlotsReadyO
                                        (ELit l : esFinal)
                                        (fieldStepsTrans (fieldStepsHere st) (fieldStepsPrim fs))
                                        (ReadyPrim rdy)
                                        (IFCons (toInterpPos sig rt d keptArgs dbpc (case eqCode of Refl -> PVBare (Is l) eqL StarRefl)) ifields)
                                SlotsStuckO esStuck fs stk -> SlotsStuckO (ELit l : esStuck) (fieldStepsTrans (fieldStepsHere st) (fieldStepsPrim fs)) (StuckPastPrim stk)
                            PVCast (Is l) (Is r0) eqL st -> case eqL of
                                Refl -> case evalSlotsO sig rt ws gt g sl d keptArgs slots xs kos es env conCodes' so rest screst of
                                    SlotsReadyO esFinal fs rdy ifields ->
                                        SlotsReadyO
                                            (ELit l : esFinal)
                                            (fieldStepsTrans (castLitSteps sig gt ws (actEAt (lenEntries gt) Zero sl e) l r0 (hasTypeSubstList sig gt g sl [] e so (logicalToHasType sig de)) st) (fieldStepsPrim fs))
                                            (ReadyPrim rdy)
                                            (IFCons (toInterpPos sig rt d keptArgs dbpc (case eqCode of Refl -> PVBare (Is l) Refl StarRefl)) ifields)
                                    SlotsStuckO esStuck fs stk ->
                                        SlotsStuckO
                                            (ELit l : esStuck)
                                            (fieldStepsTrans (castLitSteps sig gt ws (actEAt (lenEntries gt) Zero sl e) l r0 (hasTypeSubstList sig gt g sl [] e so (logicalToHasType sig de)) st) (fieldStepsPrim fs))
                                            (StuckPastPrim stk)
evalSlotsO sig rt ws gt g sl d keptArgs (SField _ f : slots) xs kos (e : es) env conCodes so (SIHField _ re rest) scm =
    case actEsAtCons (lenEntries gt) Zero sl e es of
        Refl -> case conCodes of
            [] -> case scm of {}
            _ : conCodes' -> case scm of
                SCMField dbpc eqCode screst -> case actTyAtSubstParamsD sig gt g Zero sl env f so of
                    Refl -> case actArgsAtConsTy (lenEntries gt) Zero sl (reflect e) env of
                        Refl -> case actTyReflect (lenEntries gt) Zero sl e of
                            Refl -> case evalSlotsO sig rt ws gt g sl d keptArgs slots xs kos es (ArgTy (reflect e) : env) conCodes' so rest screst of
                                SlotsReadyO esFinal fs rdy ifields ->
                                    SlotsReadyO
                                        (actEAt (lenEntries gt) Zero sl e : esFinal)
                                        (fieldStepsLazy LazyTm fs)
                                        (ReadyLazy LazyTm rdy)
                                        (IFCons (toInterpPos sig rt d keptArgs dbpc (case eqCode of Refl -> re)) ifields)
                                SlotsStuckO esStuck fs stk -> SlotsStuckO (actEAt (lenEntries gt) Zero sl e : esStuck) (fieldStepsLazy LazyTm fs) (StuckPastLazy LazyTm stk)

-- | The constructor evidence of a typed constructor.
conSlotsOkAt ::
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    HasType sig g (ECon d j ts (slotOrder slots) xs kos es) (tConApp d ts) ->
    SlotsOk sig g slots xs kos es (tyArgs (revTys ts))
conSlotsOkAt ld lcon (TyCon ld' lcon' _ ok) = case lookupAlgUnique (lookupAlgInd ld) ld' of
    AlgEq Refl Refl -> case lookupUnique lcon lcon' of
        Refl -> ok

-- | 'LTyCon'. See Note [Open constructors].
fundConO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (d :: Nat) (j :: Nat) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    LogicalKArgs sig g ts ks [] ->
    LogicalHasType sig g L0 (ECon d j ts (slotOrder slots) xs kos es) (tConApp d ts) ->
    SlotsIH sig rt gt sl g slots xs kos es (tyArgs (revTys ts)) ->
    FundRes sig rt gt sl L0 (ECon d j ts (slotOrder slots) xs kos es) (tConApp d ts)
fundConO sig rt ws ls rsig gt g sl d j ts xs kos es wd ss ld lcon lka der sih =
    case lookupVal sig ld of
        Is (MkDecl ks csCons) -> case lookupVal csCons lcon of
            Is (MkCon slots) ->
                case actEAtCon (lenEntries gt) Zero sl d j ts (slotOrder slots) xs kos es of
                    Refl -> case actTyAtConApp (lenEntries gt) Zero sl d ts of
                        Refl -> case actTysAtNil (lenEntries gt) Zero sl of
                            Refl ->
                                case evalCompiledSlotsOpen
                                    sig
                                    rt
                                    d
                                    j
                                    ks
                                    (actTysAt (lenEntries gt) Zero sl ts)
                                    slots
                                    (actTysAt (lenEntries gt) Zero sl xs)
                                    (actRArgsAt (lenEntries gt) Zero sl kos)
                                    (actEsAt (lenEntries gt) Zero sl es)
                                    ws
                                    ls
                                    rsig
                                    (worldNoTypeVar wd)
                                    ld
                                    lcon
                                    (logicalKArgsSubstList sig gt g sl ts ks [] (semSubToSubOk ss) lka)
                                    (conSlotsOkAt ld lcon (hasTypeSubstList sig gt g sl [] (ECon d j ts (slotOrder slots) xs kos es) (semSubToSubOk ss) (logicalToHasType sig der))) of
                                    CompiledSlotsRes conCodes lcode scm -> case actArgsAtTyArgs (lenEntries gt) Zero sl (revTys ts) of
                                        Refl -> case actTysAtRevTys (lenEntries gt) Zero sl ts of
                                            Refl -> case skel0ConAppEq sig rt d (actTysAt (lenEntries gt) Zero sl ts) ld of
                                                Refl ->
                                                    case evalSlotsO
                                                        sig
                                                        rt
                                                        ws
                                                        gt
                                                        g
                                                        sl
                                                        d
                                                        (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys (actTysAt (lenEntries gt) Zero sl ts))))
                                                        slots
                                                        xs
                                                        kos
                                                        es
                                                        (tyArgs (revTys ts))
                                                        conCodes
                                                        (semSubToSubOk ss)
                                                        sih
                                                        scm of
                                                        SlotsReadyO esFinal fs rdy ifields ->
                                                            MkMuData
                                                                j
                                                                (actTysAt (lenEntries gt) Zero sl ts)
                                                                (slotOrder slots)
                                                                (actTysAt (lenEntries gt) Zero sl xs)
                                                                (actRArgsAt (lenEntries gt) Zero sl kos)
                                                                esFinal
                                                                conCodes
                                                                lcode
                                                                (CVBare (fieldStepsToCon fs) rdy)
                                                                ifields
                                                        SlotsStuckO esStuck fs stk ->
                                                            MuNe
                                                                ( NVBase
                                                                    (ECon d j (actTysAt (lenEntries gt) Zero sl ts) (slotOrder slots) (actTysAt (lenEntries gt) Zero sl xs) (actRArgsAt (lenEntries gt) Zero sl kos) esStuck)
                                                                    (NeConField stk)
                                                                    (fieldStepsToCon fs)
                                                                )

{- Note [Open case alternatives]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The open rules 'LTyCase' and 'LTyCaseR' follow the closed rules in
"DHCore.Dep.Logical.NbE". There are three differences.

* The scrutinee can reduce to a neutral term. 'muDataBareAtConAppO' then
  gives 'BareMuNe', and the case is neutral ('NeCase' or 'NeCaseR').
* The alternative takes its result from the induction hypotheses in
  'AltsIH' or 'AltsRIH' ('selectAltO', 'selectAltRO'), not from a
  recursive call.
* The eliminators are the open eliminators of
  "DHCore.Dep.Logical.Open.Elim". They take the identity world at the
  target context. A literal field goes to the alternative as a thunk
  ('litThunkO'), whose Kripke field weakens the literal.

'applyRedGAltO', 'applyRedGAltFieldO' and 'applyRedAltO' are the closed
'applyRedGAlt', 'applyRedGAltField' and 'applyRedAlt' at a context @g@.
Their proofs are the same.
-}

-- | The thunk of a literal field. See Note [Open case alternatives].
litThunkO ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (l :: PrimLit) ->
    Red0O sig rt (skel0 sig rt (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability (TPrim (litType l)))) g (ELam ModeP TMultMany TMatchability (shiftE Zero (ELit l)))
litThunkO sig rt _ l =
    case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (TPrim (litType l))) of
        Refl -> case primFromTagTag (litType l) of
            Refl ->
                RedArrO
                    (Is (ELam ModeP TMultMany TMatchability (shiftE Zero (ELit l))))
                    (AVBareLam (Is ModeP) (Is TMultMany) (Is TMatchability) (Is (shiftE Zero (ELit l))) StarRefl)
                    ( \wd1 (Is _) _ _ -> case worldWk wd1 of
                        Is w -> case wkEAtLam @Zero @ModeP @TMultMany @TMatchability @(ELit l) w of
                            Refl -> case wkEAtLit @(Succ Zero) @l w of
                                Refl -> red0Expand sig rt (SKPrim (litType l)) (ncsSingle Refl SBeta) (PVBare (Is l) Refl StarRefl)
                    )

-- | A 'MuDataO' at a constructor type after the cast stack is forced, or a neutral reduct.
type BareMuDataO :: Sig -> RoleTable -> Nat -> List (List Entry -> Expr -> Type) -> List (List PosCode) -> List Entry -> Expr -> Type
data BareMuDataO sig rt d env codes g e where
    BareMuDataO ::
        foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (conCodes :: List PosCode) ->
        Lookup codes j conCodes ->
        StepsTo sig g e (ECon d j ts ord xs kos es) ->
        FieldsReady ELit ord es ->
        InterpFieldsO sig env (MuDataO sig rt d env codes) conCodes g es ->
        BareMuDataO sig rt d env codes g e
    BareMuNe :: NeReach sig g e -> BareMuDataO sig rt d env codes g e

-- | A 'MuDataO' value at @tConApp d ts@ does not end in a representational cast.
muDataBareAtConAppO ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (d :: Nat) (ts :: List Ty) (e :: Expr) ->
    WfSig sig ->
    NoCoer g ->
    AllCastClosedO sig g env ->
    HasType sig g e (tConApp d ts) ->
    MuDataO sig rt d env codes g e ->
    BareMuDataO sig rt d env codes g e
muDataBareAtConAppO sig _ g d ts e ws nc acc de md =
    case forceMuData sig g d ws nc acc CSNone e de md of
        FMNe nr -> BareMuNe nr
        MkForcedMuData j ts2 ord xs kos es conCodes lcode fcv ifields -> case fcv of
            FCVBare st ready -> BareMuDataO j ts2 ord xs kos es conCodes lcode st ready ifields
            FCVCast r0 st crv _ ->
                case preserveSteps sig g ws e (ECastR (ECon d j ts2 ord xs kos es) r0) de st of
                    TyCastR _ hrco _ -> case crv of
                        CRVLam lv -> case lv of {}
                        CRVNew _ neq hrco' eqSp -> case rcoUnique hrco hrco' of
                            Eq2 Refl Refl -> case tConSpineConApp d ts of
                                Refl -> case eqSp of
                                    Refl -> neqIrrefl neq
                        CRVCast _ hrco' eqSp -> case rcoUnique hrco hrco' of
                            Eq2 Refl Refl -> case tConSpineConApp d ts of
                                Refl -> case eqSp of {}
                    TyCastRPrim _ _ -> tConAppAbsurd d ts Refl
                    TyCastRSolo _ _ _ -> tConAppAbsurd d ts Refl

-- | The alternative of 'LTyCase' for constructor @j@.
type EvalAltO :: Sig -> RoleTable -> List Entry -> List Expr -> Nat -> List Slot -> List Ty -> Ty -> Type
data EvalAltO sig rt g alts j slots ts r where
    EvalAltO ::
        foreach (pis :: List Ty) (alt :: Expr) ->
        Lookup alts j alt ->
        HasType sig g alt (galtTy slots pis (tyArgs (revTys ts)) r) ->
        ValidU sig rt (eraseTy (galtTy slots pis (tyArgs (revTys ts)) r)) ->
        Red0O sig rt (skel0 sig rt (galtTy slots pis (tyArgs (revTys ts)) r)) g alt ->
        EvalAltO sig rt g alts j slots ts r

-- | Select the alternative of 'LTyCase' for constructor @j@ and its result.
selectAltO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (q :: Ty) (j :: Nat) (alts :: List Expr) (cs :: List Con) (slots :: List Slot) (ts :: List Ty) (r :: Ty) ->
    NoTypeVarCtx gt ->
    SubOk sig gt sl g ->
    Lookup cs j (MkCon slots) ->
    AltsIH sig rt gt sl g q alts cs ts r ->
    EvalAltO sig rt gt (actEsAt (lenEntries gt) Zero sl alts) j slots (actTysAt (lenEntries gt) Zero sl ts) (actTyAt (lenEntries gt) Zero sl r)
selectAltO sig rt rsig gt g sl q Zero (alt : alts) (MkCon slots : _) _ ts r ntv so LHere (AIHCons sm dalt ralt _) =
    case slotMultsPis q slots (tyArgs (revTys ts)) sm of
        Is pis -> case actEsAtCons (lenEntries gt) Zero sl alt alts of
            Refl -> case actTyAtGAltTy sig gt g Zero sl slots pis ts r so of
                Refl ->
                    EvalAltO
                        (actSlotPisAt (lenEntries gt) Zero sl slots pis)
                        (actEAt (lenEntries gt) Zero sl alt)
                        LHere
                        (hasTypeSubstList sig gt g sl [] alt so (logicalToHasType sig dalt))
                        ( logicalRuntimeToValidU
                            sig
                            rt
                            rsig
                            (galtTy slots (actSlotPisAt (lenEntries gt) Zero sl slots pis) (tyArgs (revTys (actTysAt (lenEntries gt) Zero sl ts))) (actTyAt (lenEntries gt) Zero sl r))
                            ntv
                            (logicalRuntimeSubstList sig gt g sl [] (galtTy slots pis (tyArgs (revTys ts)) r) so (logicalRegularity0 sig g alt (galtTy slots pis (tyArgs (revTys ts)) r) dalt))
                        )
                        ralt
selectAltO sig rt rsig gt g sl q (Succ j) (alt : alts) (_ : cs) slots ts r ntv so (LThere lcon) (AIHCons _ _ _ rest) =
    case actEsAtCons (lenEntries gt) Zero sl alt alts of
        Refl -> case selectAltO sig rt rsig gt g sl q j alts cs slots ts r ntv so lcon rest of
            EvalAltO pis alt' lalt dalt' vAlt rAlt -> EvalAltO pis alt' (LThere lalt) dalt' vAlt rAlt

-- | The alternative of 'LTyCaseR' for constructor @j@.
type EvalAltRO :: Sig -> RoleTable -> List Entry -> List Expr -> Nat -> List Slot -> List Ty -> Ty -> Nat -> Nat -> Ty -> Type
data EvalAltRO sig rt g alts j slots ts i d k r where
    EvalAltRO ::
        foreach (mpis :: List Ty) (fs :: List Ty) (pis :: List Ty) (alt :: Expr) ->
        SameLenTy pis fs ->
        FieldsOf slots mpis fs ->
        Lookup alts j alt ->
        HasType sig g alt (altTy pis fs (tyArgs (revTys ts)) i d (plus j k) ts r []) ->
        ValidU sig rt (eraseTy (altTy pis fs (tyArgs (revTys ts)) i d (plus j k) ts r [])) ->
        Red0O sig rt (skel0 sig rt (altTy pis fs (tyArgs (revTys ts)) i d (plus j k) ts r [])) g alt ->
        EvalAltRO sig rt g alts j slots ts i d k r

-- | Select the alternative of 'LTyCaseR' for constructor @j@ and its result.
selectAltRO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (q :: Ty) (j :: Nat) (alts :: List Expr) (cs :: List Con) (slots :: List Slot) (ts :: List Ty) (i :: Ty) (d :: Nat) (k :: Nat) (r :: Ty) ->
    NoTypeVarCtx gt ->
    SubOk sig gt sl g ->
    Lookup cs j (MkCon slots) ->
    AltsRIH sig rt gt sl g q alts cs ts i d k r ->
    EvalAltRO sig rt gt (actEsAt (lenEntries gt) Zero sl alts) j slots (actTysAt (lenEntries gt) Zero sl ts) (actTyAt (lenEntries gt) Zero sl i) d k (actTyAt (lenEntries gt) Zero sl r)
selectAltRO sig rt rsig gt g sl q Zero (alt : alts) (MkCon slots : _) _ ts i d k r ntv so LHere (ARIHCons fo fm dalt ralt _) =
    case actEsAtCons (lenEntries gt) Zero sl alt alts of
        Refl -> case fieldsOfVal slots fo of
            Is2 mpis fs -> case fieldMultsPis q mpis (tyArgs (revTys ts)) fm of
                Is pis -> case actTyAtAltTy @d @k sig gt g Zero sl pis fs (tyArgs (revTys ts)) i ts r [] so of
                    Refl -> case actArgsAtTyArgs (lenEntries gt) Zero sl (revTys ts) of
                        Refl -> case actTysAtRevTys (lenEntries gt) Zero sl ts of
                            Refl -> case actTysAtNil (lenEntries gt) Zero sl of
                                Refl ->
                                    EvalAltRO
                                        mpis
                                        fs
                                        (actFieldPisAt (lenEntries gt) Zero sl pis)
                                        (actEAt (lenEntries gt) Zero sl alt)
                                        (sameLenActFieldPis (lenEntries gt) Zero sl pis fs (sameLenFieldMults fo fm))
                                        fo
                                        LHere
                                        (hasTypeSubstList sig gt g sl [] alt so (logicalToHasType sig dalt))
                                        ( logicalRuntimeToValidU
                                            sig
                                            rt
                                            rsig
                                            (altTy (actFieldPisAt (lenEntries gt) Zero sl pis) fs (tyArgs (revTys (actTysAt (lenEntries gt) Zero sl ts))) (actTyAt (lenEntries gt) Zero sl i) d k (actTysAt (lenEntries gt) Zero sl ts) (actTyAt (lenEntries gt) Zero sl r) [])
                                            ntv
                                            (logicalRuntimeSubstList sig gt g sl [] (altTy pis fs (tyArgs (revTys ts)) i d k ts r []) so (logicalRegularity0 sig g alt (altTy pis fs (tyArgs (revTys ts)) i d k ts r []) dalt))
                                        )
                                        ralt
selectAltRO sig rt rsig gt g sl q (Succ j) (alt : alts) (_ : cs) slots ts i d k r ntv so (LThere lcon) (ARIHCons _ _ _ _ rest) =
    case actEsAtCons (lenEntries gt) Zero sl alt alts of
        Refl -> case selectAltRO sig rt rsig gt g sl q j alts cs slots ts i d (Succ k) r ntv so lcon rest of
            EvalAltRO mpis fs pis alt' slen fo lalt dalt' vAlt rAlt -> case plusSuccR' j k of
                Refl -> EvalAltRO mpis fs pis alt' slen fo (LThere lalt) dalt' vAlt rAlt

-- | Eliminate a 'Red0O' witness of an ordinary case alternative @galtTy slots pis env r@ across all constructor arguments.
applyRedGAltO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (g :: List Entry) ->
    World sig WkId g g ->
    foreach (d :: Nat) (keptArgs :: List SkelTy) (slots :: List Slot) (pis :: List Ty) (acc :: Expr) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) (r :: Ty) (conCodes :: List PosCode) ->
    HasType sig g acc (galtTy slots pis env r) ->
    ValidU sig rt (eraseTy (galtTy slots pis env r)) ->
    SlotsOk sig g slots xs kos es env ->
    FieldsReady ELit (slotOrder slots) es ->
    SlotsCodeMatch sig rt d keptArgs slots xs kos es env conCodes ->
    InterpFieldsO sig (Red0ListO sig rt (instOpenSkels keptArgs (declBases sig rt d))) (Red0O sig rt (SKCon d keptArgs)) conCodes g es ->
    Red0O sig rt (skel0 sig rt (galtTy slots pis env r)) g acc ->
    Red0O sig rt (skel0 sig rt r) g (applySlots slots acc xs kos es)
applyRedGAltO _ _ _ _ _ _ _ [] _ _ [] [] [] _ _ [] _ _ SlotsNil ReadyEnd SCMNil IFNil rAcc = rAcc
applyRedGAltO sig rt ws g wd d keptArgs (SEx _ : slots) pis acc (x : xs) kos es env r conCodes dAcc vAcc (SlotsEx kx restOk) rdy (SCMEx restScm) ifields rAcc =
    case rdy of
        ReadyLazy lz _ -> case lz of {}
        ReadyErased _ rdy' -> case vAcc of
            VUDecl (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
            VUNew (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
            VUBox _ vBody ->
                let rStep =
                        elimRedBox
                            sig
                            rt
                            g
                            ws
                            wd
                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))))
                            acc
                            x
                            (TyTApp dAcc kx)
                            rAcc
                 in case kindedCanon x kx of
                        Refl ->
                            case substGAltTyEnv'
                                Zero
                                (RANom (CoRefl unitBody))
                                (unreflect x)
                                Refl
                                slots
                                pis
                                (ArgTy (TVar Zero) : shiftArgs Zero env)
                                (shiftTy Zero r) of
                                Refl -> case substShiftArgs Zero (typeRepl x) env of
                                    Refl -> case substShiftTy Zero (typeRepl x) r of
                                        Refl -> case eraseInstTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) x of
                                            Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vBody of
                                                Refl -> case skelUSubst sig rt (lenSig sig) Zero (eraseTy x) [] vBody of
                                                    Refl ->
                                                        applyRedGAltO
                                                            sig
                                                            rt
                                                            ws
                                                            g
                                                            wd
                                                            d
                                                            keptArgs
                                                            slots
                                                            (substSlotPis Zero (typeRepl x) slots pis)
                                                            (ETApp acc x)
                                                            xs
                                                            kos
                                                            es
                                                            (ArgTy x : env)
                                                            r
                                                            conCodes
                                                            (TyTApp dAcc kx)
                                                            (validUSubst Zero (eraseTy x) vBody)
                                                            restOk
                                                            rdy'
                                                            restScm
                                                            ifields
                                                            rStep
applyRedGAltO sig rt ws g wd d keptArgs (SEq _ : slots) pis acc xs (RANom k : kos) es env r conCodes dAcc vAcc (SlotsEq dk restOk) rdy (SCMEq restScm) ifields rAcc =
    case rdy of
        ReadyLazy lz _ -> case lz of {}
        ReadyErased _ rdy' -> case vAcc of
            VUDecl (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
            VUNew (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
            VUCoArr _ vBody ->
                let rStep =
                        elimRedCoArr
                            sig
                            rt
                            g
                            ws
                            wd
                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r))))
                            acc
                            k
                            (TyCoApp dAcc dk)
                            rAcc
                 in case substGAltTyEnv'
                        Zero
                        (RANom k)
                        (ETy unitBody)
                        Refl
                        slots
                        pis
                        (ArgCo (CoVar Zero) : shiftArgs Zero env)
                        (shiftTy Zero r) of
                        Refl -> case substShiftArgs Zero (coerRepl k) env of
                            Refl -> case substShiftTy Zero (coerRepl k) r of
                                Refl -> case eraseInstCo (galtTy slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) k of
                                    Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vBody of
                                        Refl -> case skelUSubst sig rt (lenSig sig) Zero (eraseTy unitBody) [] vBody of
                                            Refl ->
                                                applyRedGAltO
                                                    sig
                                                    rt
                                                    ws
                                                    g
                                                    wd
                                                    d
                                                    keptArgs
                                                    slots
                                                    (substSlotPis Zero (coerRepl k) slots pis)
                                                    (ECoApp acc k)
                                                    xs
                                                    kos
                                                    es
                                                    (ArgCo k : env)
                                                    r
                                                    conCodes
                                                    (TyCoApp dAcc dk)
                                                    (validUSubst Zero (eraseTy unitBody) vBody)
                                                    restOk
                                                    rdy'
                                                    restScm
                                                    ifields
                                                    rStep
applyRedGAltO sig rt ws g wd d keptArgs (SEqR _ : slots) pis acc xs (RARep k : kos) es env r conCodes dAcc vAcc (SlotsEqR dk restOk) rdy (SCMEqR restScm) ifields rAcc =
    case rdy of
        ReadyLazy lz _ -> case lz of {}
        ReadyErased _ rdy' -> case vAcc of
            VUDecl (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
            VUNew (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
            VUCoArrR _ vBody ->
                let rStep =
                        elimRedCoArrR
                            sig
                            rt
                            g
                            ws
                            wd
                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (shiftArgs Zero env) (shiftTy Zero r))))
                            acc
                            k
                            (TyCoAppR dAcc dk)
                            rAcc
                 in case substGAltTyEnv'
                        Zero
                        (RARep k)
                        (ETy unitBody)
                        Refl
                        slots
                        pis
                        (shiftArgs Zero env)
                        (shiftTy Zero r) of
                        Refl -> case substShiftArgs Zero (repRepl k) env of
                            Refl -> case substShiftTy Zero (repRepl k) r of
                                Refl -> case eraseInstRCo (galtTy slots pis (shiftArgs Zero env) (shiftTy Zero r)) k of
                                    Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vBody of
                                        Refl -> case skelUSubst sig rt (lenSig sig) Zero (eraseTy unitBody) [] vBody of
                                            Refl ->
                                                applyRedGAltO
                                                    sig
                                                    rt
                                                    ws
                                                    g
                                                    wd
                                                    d
                                                    keptArgs
                                                    slots
                                                    (substSlotPis Zero (repRepl k) slots pis)
                                                    (ECoAppR acc k)
                                                    xs
                                                    kos
                                                    es
                                                    env
                                                    r
                                                    conCodes
                                                    (TyCoAppR dAcc dk)
                                                    (validUSubst Zero (eraseTy unitBody) vBody)
                                                    restOk
                                                    rdy'
                                                    restScm
                                                    ifields
                                                    rStep
applyRedGAltO sig rt ws g wd d keptArgs (SPrimField p : slots) pis acc xs kos (e : es) env r (_ : conCodes) dAcc vAcc (SlotsPrim de restOk) rdy (SCMPrim _ _ restScm) (IFCons _ irest) rAcc =
    case rdy of
        ReadyErased er _ -> case er of {}
        ReadyLazy lz _ -> case lz of {}
        ReadyPrim rdy' -> case e of
            ELit l -> case de of
                TyLit -> case vAcc of
                    VUDecl (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                    VUNew (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                    VUArr _ _ _ vBodyShift ->
                        let dThunk = TyLam KMultMany KMatchability (tyWk sig Zero g (ELit l) InsZ de) (fTyTPrim p)
                         in case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (galtTy slots pis env r)) of
                                Refl -> case substShiftU Zero (eraseTy TMatchability) (eraseTy (galtTy slots pis env r)) of
                                    Refl ->
                                        applyRedGAltO
                                            sig
                                            rt
                                            ws
                                            g
                                            wd
                                            d
                                            keptArgs
                                            slots
                                            pis
                                            (EApp acc (ELam ModeP TMultMany TMatchability (shiftE Zero (ELit l))))
                                            xs
                                            kos
                                            es
                                            env
                                            r
                                            conCodes
                                            (TyApp dAcc dThunk)
                                            (validUSubst Zero (eraseTy TMatchability) vBodyShift)
                                            restOk
                                            rdy'
                                            restScm
                                            irest
                                            ( elimRedArr
                                                sig
                                                rt
                                                g
                                                ws
                                                wd
                                                (skel0 sig rt (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability (TPrim p)))
                                                (skel0 sig rt (galtTy slots pis env r))
                                                acc
                                                (ELam ModeP TMultMany TMatchability (shiftE Zero (ELit l)))
                                                (TyApp dAcc dThunk)
                                                rAcc
                                                (litThunkO sig rt g l)
                                            )
applyRedGAltO sig rt ws g wd d keptArgs (SField _ f : slots) (altPi : pis) acc xs kos (e : es) env r (_ : conCodes) dAcc vAcc (SlotsField de restOk) rdy (SCMField dbpc eqCode restScm) (IFCons ip irest) rAcc =
    applyRedGAltFieldO sig rt ws g wd d keptArgs f slots altPi pis acc xs kos e es env r conCodes dAcc vAcc de restOk rdy dbpc eqCode restScm ip irest rAcc
applyRedGAltO sig rt ws g wd d keptArgs (SField _ f : slots) [] acc xs kos (e : es) env r (_ : conCodes) dAcc vAcc (SlotsField de restOk) rdy (SCMField dbpc eqCode restScm) (IFCons ip irest) rAcc =
    applyRedGAltFieldO sig rt ws g wd d keptArgs f slots TMultMany [] acc xs kos e es env r conCodes dAcc vAcc de restOk rdy dbpc eqCode restScm ip irest rAcc

-- | Shared field step for 'applyRedGAlt' handling both non-empty and empty multiplicity lists.
applyRedGAltFieldO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (g :: List Entry) ->
    World sig WkId g g ->
    foreach (d :: Nat) (keptArgs :: List SkelTy) (f :: Ty) (slots :: List Slot) (altPi :: Ty) (pis :: List Ty) (acc :: Expr) (xs :: List Ty) (kos :: List RArg) (e :: Expr) (es :: List Expr) (env :: List Arg) (r :: Ty) (conCodes :: List PosCode) ->
    HasType sig g acc (mkRetFun ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) ->
    ValidU sig rt (eraseTy (mkRetFun ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)))) ->
    HasType sig g e (substParamsD Zero env f) ->
    SlotsOk sig g slots xs kos es (ArgTy (reflect e) : env) ->
    FieldsReady ELit (TagTm : slotOrder slots) (e : es) ->
    DeclBoundPosCode (declBases sig rt d) code ->
    skel0 sig rt (substParamsD Zero env f) :~: evalPosCode (instOpenSkels keptArgs (declBases sig rt d)) (SKCon d keptArgs) code ->
    SlotsCodeMatch sig rt d keptArgs slots xs kos es (ArgTy (reflect e) : env) conCodes ->
    InterpPosO sig (Red0ListO sig rt (instOpenSkels keptArgs (declBases sig rt d))) (Red0O sig rt (SKCon d keptArgs)) code g e ->
    InterpFieldsO sig (Red0ListO sig rt (instOpenSkels keptArgs (declBases sig rt d))) (Red0O sig rt (SKCon d keptArgs)) conCodes g es ->
    Red0O sig rt (skel0 sig rt (mkRetFun ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)))) g acc ->
    Red0O sig rt (skel0 sig rt r) g (applySlots slots (EApp acc e) xs kos es)
applyRedGAltFieldO sig rt ws g wd d keptArgs f slots altPi pis acc xs kos e es env r conCodes dAcc vAcc de restOk rdy dbpc eqCode restScm ip irest rAcc =
    case rdy of
        ReadyErased er _ -> case er of {}
        ReadyLazy _ rdy' ->
            let re :: Red0O sig rt (skel0 sig rt (substParamsD Zero env f)) g e
                re = case eqCode of
                    Refl -> fromInterpPos sig rt d keptArgs dbpc ip
                dApp = applyFunction (mkRetFun ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) e (retFunction ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) dAcc de
             in case substGAltTyEnv'
                    Zero
                    (RANom (CoRefl unitBody))
                    e
                    (typedCanon sig e de)
                    slots
                    pis
                    (ArgTy (TVar Zero) : shiftArgs Zero env)
                    (shiftTy Zero r) of
                    Refl -> case substShiftArgs Zero (termRepl e) env of
                        Refl -> case substShiftTy Zero (termRepl e) r of
                            Refl -> case retFunView ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) of
                                RequiredUnused fr ->
                                    case vAcc of
                                        VUDecl (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                                        VUNew (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                                        VUArr _ _ _ vLowerShift ->
                                            case lowerFresh (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) fr of
                                                Refl -> case substShiftTy Zero (termRepl e) (lowerTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) of
                                                    Refl -> case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)))) of
                                                        Refl -> case substShiftU Zero (eraseTy TMatchability) (eraseTy (lowerTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)))) of
                                                            Refl ->
                                                                applyRedGAltO
                                                                    sig
                                                                    rt
                                                                    ws
                                                                    g
                                                                    wd
                                                                    d
                                                                    keptArgs
                                                                    slots
                                                                    (substSlotPis Zero (termRepl e) slots pis)
                                                                    (EApp acc e)
                                                                    xs
                                                                    kos
                                                                    es
                                                                    (ArgTy (reflect e) : env)
                                                                    r
                                                                    conCodes
                                                                    dApp
                                                                    (validUSubst Zero (eraseTy TMatchability) vLowerShift)
                                                                    restOk
                                                                    rdy'
                                                                    restScm
                                                                    irest
                                                                    ( elimRedArr
                                                                        sig
                                                                        rt
                                                                        g
                                                                        ws
                                                                        wd
                                                                        (skel0 sig rt (substParamsD Zero env f))
                                                                        (skel0 sig rt (lowerTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))))
                                                                        acc
                                                                        e
                                                                        dApp
                                                                        rAcc
                                                                        re
                                                                    )
                                KeptRetained ->
                                    case vAcc of
                                        VUDecl (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                                        VUNew (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                                        VUArr _ _ _ vBody ->
                                            let rStep =
                                                    elimRedArr
                                                        sig
                                                        rt
                                                        g
                                                        ws
                                                        wd
                                                        (skel0 sig rt (substParamsD Zero env f))
                                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))))
                                                        acc
                                                        e
                                                        dApp
                                                        rAcc
                                                        re
                                             in case eraseInstTm (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) e of
                                                    Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vBody of
                                                        Refl -> case skelUSubst sig rt (lenSig sig) Zero (eraseTy (TTm e)) [] vBody of
                                                            Refl ->
                                                                applyRedGAltO
                                                                    sig
                                                                    rt
                                                                    ws
                                                                    g
                                                                    wd
                                                                    d
                                                                    keptArgs
                                                                    slots
                                                                    (substSlotPis Zero (termRepl e) slots pis)
                                                                    (EApp acc e)
                                                                    xs
                                                                    kos
                                                                    es
                                                                    (ArgTy (reflect e) : env)
                                                                    r
                                                                    conCodes
                                                                    dApp
                                                                    (validUSubst Zero (eraseTy (TTm e)) vBody)
                                                                    restOk
                                                                    rdy'
                                                                    restScm
                                                                    irest
                                                                    rStep

-- | Eliminate a 'Red0O' witness of a retained case alternative @altTy pis fs env i d j ts r accTys@ across all fields.
applyRedAltO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (g :: List Entry) ->
    World sig WkId g g ->
    foreach (d :: Nat) (j :: Nat) (keptArgs :: List SkelTy) (slots :: List Slot) (pis :: List Ty) (fs :: List Ty) (env :: List Arg) (acc :: Expr) (i :: Ty) (ts :: List Ty) (r :: Ty) (accTys :: List Ty) (es :: List Expr) (conCodes :: List PosCode) ->
    SameLenTy pis fs ->
    FieldsOf slots mpis fs ->
    HasType sig g acc (altTy pis fs env i d j ts r accTys) ->
    ValidU sig rt (eraseTy (altTy pis fs env i d j ts r accTys)) ->
    SlotsOk sig g slots [] [] es env ->
    SlotsCodeMatch sig rt d keptArgs slots [] [] es env conCodes ->
    InterpFieldsO sig (Red0ListO sig rt (instOpenSkels keptArgs (declBases sig rt d))) (Red0O sig rt (SKCon d keptArgs)) conCodes g es ->
    Red0O sig rt (skel0 sig rt (altTy pis fs env i d j ts r accTys)) g acc ->
    Red0O sig rt (SKCoArr (skel0 sig rt r)) g (applyArgs acc es)
applyRedAltO sig rt _ _ _ _ _ _ [] [] [] _ _ _ _ r _ [] [] SLTyNil FieldsOfNil _ _ SlotsNil SCMNil IFNil rAcc =
    case eraseShiftTy Zero r of
        Refl -> case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy r) of
            Refl -> rAcc
applyRedAltO sig rt ws g wd d j keptArgs (SField _ f : slots) (_ : pis) (_ : fs) env acc i ts r accTys (e : es) (_ : conCodes) (SLTyCons slen) (FieldsOfCons fo) dAcc vAcc (SlotsField de restOk) (SCMField dbpc eqCode restScm) (IFCons ip irest) rAcc =
    case vAcc of
        VUDecl (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
        VUNew (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
        VUArr _ _ _ vBody ->
            let re = case eqCode of
                    Refl -> fromInterpPos sig rt d keptArgs dbpc ip
                rStep =
                    elimRedArr
                        sig
                        rt
                        g
                        ws
                        wd
                        (skel0 sig rt (substParamsD Zero env f))
                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (altTy pis fs (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) d j (shiftTys Zero ts) (shiftTy Zero r) (TVar Zero : shiftTys Zero accTys))))
                        acc
                        e
                        (TyAppR dAcc de)
                        rAcc
                        re
             in case substAltTy @d @j
                    Zero
                    (RANom (CoRefl unitBody))
                    e
                    (typedCanon sig e de)
                    pis
                    fs
                    (ArgTy (TVar Zero) : shiftArgs Zero env)
                    (shiftTy Zero i)
                    (shiftTys Zero ts)
                    (shiftTy Zero r)
                    (TVar Zero : shiftTys Zero accTys) of
                    Refl -> case substShiftArgs Zero (termRepl e) env of
                        Refl -> case substShiftTy Zero (termRepl e) i of
                            Refl -> case substShiftTys Zero (termRepl e) ts of
                                Refl -> case substShiftTy Zero (termRepl e) r of
                                    Refl -> case substShiftTys Zero (termRepl e) accTys of
                                        Refl -> case eraseInstTm (altTy pis fs (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) d j (shiftTys Zero ts) (shiftTy Zero r) (TVar Zero : shiftTys Zero accTys)) e of
                                            Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vBody of
                                                Refl -> case skelUSubst sig rt (lenSig sig) Zero (eraseTy (TTm e)) [] vBody of
                                                    Refl ->
                                                        applyRedAltO
                                                            sig
                                                            rt
                                                            ws
                                                            g
                                                            wd
                                                            d
                                                            j
                                                            keptArgs
                                                            slots
                                                            (substFieldPis Zero (termRepl e) pis)
                                                            fs
                                                            (ArgTy (reflect e) : env)
                                                            (EApp acc e)
                                                            i
                                                            ts
                                                            r
                                                            (reflect e : accTys)
                                                            es
                                                            conCodes
                                                            (sameLenSubstFieldPis Zero (termRepl e) pis fs slen)
                                                            fo
                                                            (TyAppR dAcc de)
                                                            (validUSubst Zero (eraseTy (TTm e)) vBody)
                                                            restOk
                                                            restScm
                                                            irest
                                                            rStep

-- | 'LTyCase'. See Note [Open case alternatives].
fundCaseO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (q :: Ty) (e :: Expr) (r :: Ty) (alts :: List Expr) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g L0 e (tConApp d ts) ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalKArgs sig g ts ks [] ->
    FundRes sig rt gt sl L0 e (tConApp d ts) ->
    AltsIH sig rt gt sl g q alts cs ts r ->
    FundRes sig rt gt sl L0 (ECase q e r alts) r
fundCaseO sig rt ws ls rsig gt g sl q e r alts wd ss de ld lka re aih =
    case applyArgsSplit (typeOfD sig g e (logicalToHasType sig de)) (logicalKArgsToKArgs sig lka) of
        Is2 (TCon d) ts -> case lookupVal sig ld of
            Is (MkDecl ks csCons) -> case actEAtCase (lenEntries gt) Zero sl q e r alts of
                Refl -> case actTyAtConApp (lenEntries gt) Zero sl d ts of
                    Refl -> case actTysAtNil (lenEntries gt) Zero sl of
                        Refl -> case skel0ConAppEq sig rt d (actTysAt (lenEntries gt) Zero sl ts) ld of
                            Refl ->
                                case muDataBareAtConAppO
                                    sig
                                    rt
                                    gt
                                    d
                                    (actTysAt (lenEntries gt) Zero sl ts)
                                    (actEAt (lenEntries gt) Zero sl e)
                                    ws
                                    (worldNoCoer wd)
                                    (allCastClosedRed0 sig rt (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys (actTysAt (lenEntries gt) Zero sl ts)))) (declBases sig rt d)) gt)
                                    (hasTypeSubstList sig gt g sl [] e (semSubToSubOk ss) (logicalToHasType sig de))
                                    re of
                                    BareMuNe (NeReach n st ne) ->
                                        reflect0
                                            sig
                                            rt
                                            (skel0 sig rt (actTyAt (lenEntries gt) Zero sl r))
                                            (NVBase (ECase (actTyAt (lenEntries gt) Zero sl q) n (actTyAt (lenEntries gt) Zero sl r) (actEsAt (lenEntries gt) Zero sl alts)) (NeCase ne) (stepsCaseScrut st))
                                    BareMuDataO j ts2 ord xs kos es conCodes lcode st rdy ifields ->
                                        case preserveSteps sig gt ws (actEAt (lenEntries gt) Zero sl e) (ECon d j ts2 ord xs kos es) (hasTypeSubstList sig gt g sl [] e (semSubToSubOk ss) (logicalToHasType sig de)) st of
                                            TyCon ld' lcon _ okCon -> case lookupAlgUnique (lookupAlgInd ld) ld' of
                                                AlgEq Refl Refl -> case tConAppInj d ts2 (actTysAt (lenEntries gt) Zero sl ts) Refl of
                                                    Refl -> case lookupVal csCons lcon of
                                                        Is (MkCon slots) ->
                                                            case evalCompiledSlotsOpen sig rt d j ks ts2 slots xs kos es ws ls rsig (worldNoTypeVar wd) ld lcon (logicalKArgsSubstList sig gt g sl ts ks [] (semSubToSubOk ss) lka) okCon of
                                                                CompiledSlotsRes _ lcode' scm -> case lookupUnique lcode lcode' of
                                                                    Refl -> case selectAltO sig rt rsig gt g sl q j alts csCons slots ts r (worldNoTypeVar wd) (semSubToSubOk ss) lcon aih of
                                                                        EvalAltO pis alt' lalt dalt' vAlt rAlt -> case applyOrdSlotOrder slots alt' xs kos es of
                                                                            Refl ->
                                                                                red0Expand
                                                                                    sig
                                                                                    rt
                                                                                    (skel0 sig rt (actTyAt (lenEntries gt) Zero sl r))
                                                                                    (ncsTrans (stepsCaseScrut st) (ncsSingle Refl (SCase rdy lalt)))
                                                                                    ( applyRedGAltO
                                                                                        sig
                                                                                        rt
                                                                                        ws
                                                                                        gt
                                                                                        wd
                                                                                        d
                                                                                        (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts2)))
                                                                                        slots
                                                                                        pis
                                                                                        alt'
                                                                                        xs
                                                                                        kos
                                                                                        es
                                                                                        (tyArgs (revTys ts2))
                                                                                        (actTyAt (lenEntries gt) Zero sl r)
                                                                                        conCodes
                                                                                        dalt'
                                                                                        vAlt
                                                                                        okCon
                                                                                        rdy
                                                                                        scm
                                                                                        ifields
                                                                                        rAlt
                                                                                    )

-- | 'LTyCaseR'. See Note [Open case alternatives].
fundCaseRO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (q :: Ty) (i :: Ty) (e :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g L0 (ECaseR q i e co r alts) r ->
    LogicalHasType sig g L0 e (tConApp d ts) ->
    CoHas sig g co i (reflect e) ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalKArgs sig g ts ks [] ->
    FundRes sig rt gt sl L0 e (tConApp d ts) ->
    AltsRIH sig rt gt sl g q alts cs ts i d Zero r ->
    FundRes sig rt gt sl L0 (ECaseR q i e co r alts) r
fundCaseRO sig rt ws ls rsig gt g sl q i e co r alts wd ss der de hco ld lka re arih =
    case applyArgsSplit (typeOfD sig g e (logicalToHasType sig de)) (logicalKArgsToKArgs sig lka) of
        Is2 (TCon d) ts -> case lookupVal sig ld of
            Is (MkDecl ks csCons) -> case actEAtCaseR (lenEntries gt) Zero sl q i e co r alts of
                Refl -> case actTyAtConApp (lenEntries gt) Zero sl d ts of
                    Refl -> case actTysAtNil (lenEntries gt) Zero sl of
                        Refl -> case actTyReflect (lenEntries gt) Zero sl e of
                            Refl -> case skel0ConAppEq sig rt d (actTysAt (lenEntries gt) Zero sl ts) ld of
                                Refl ->
                                    case muDataBareAtConAppO
                                        sig
                                        rt
                                        gt
                                        d
                                        (actTysAt (lenEntries gt) Zero sl ts)
                                        (actEAt (lenEntries gt) Zero sl e)
                                        ws
                                        (worldNoCoer wd)
                                        (allCastClosedRed0 sig rt (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys (actTysAt (lenEntries gt) Zero sl ts)))) (declBases sig rt d)) gt)
                                        (hasTypeSubstList sig gt g sl [] e (semSubToSubOk ss) (logicalToHasType sig de))
                                        re of
                                        BareMuNe (NeReach n st ne) ->
                                            case stepsCaseRScrut
                                                sig
                                                gt
                                                (actTyAt (lenEntries gt) Zero sl q)
                                                (actTyAt (lenEntries gt) Zero sl i)
                                                (actEAt (lenEntries gt) Zero sl e)
                                                n
                                                (actCoAt (lenEntries gt) Zero sl co)
                                                (actTyAt (lenEntries gt) Zero sl r)
                                                (actEsAt (lenEntries gt) Zero sl alts)
                                                ws
                                                (hasTypeSubstList sig gt g sl [] e (semSubToSubOk ss) (logicalToHasType sig de))
                                                (coHasSubstList sig gt g sl [] co (semSubToSubOk ss) hco)
                                                st of
                                                CaseRScrutSteps coFinal _ stepsScrut ->
                                                    reflect0
                                                        sig
                                                        rt
                                                        (skel0 sig rt (actTyAt (lenEntries gt) Zero sl r))
                                                        (NVBase (ECaseR (actTyAt (lenEntries gt) Zero sl q) (actTyAt (lenEntries gt) Zero sl i) n coFinal (actTyAt (lenEntries gt) Zero sl r) (actEsAt (lenEntries gt) Zero sl alts)) (NeCaseR ne) stepsScrut)
                                        BareMuDataO j ts2 ord xs kos es conCodes lcode st rdy ifields ->
                                            case preserveSteps sig gt ws (actEAt (lenEntries gt) Zero sl e) (ECon d j ts2 ord xs kos es) (hasTypeSubstList sig gt g sl [] e (semSubToSubOk ss) (logicalToHasType sig de)) st of
                                                TyCon ld' lcon _ okCon -> case lookupAlgUnique (lookupAlgInd ld) ld' of
                                                    AlgEq Refl Refl -> case tConAppInj d ts2 (actTysAt (lenEntries gt) Zero sl ts) Refl of
                                                        Refl -> case lookupVal csCons lcon of
                                                            Is (MkCon slots) -> case selectAltRO sig rt rsig gt g sl q j alts csCons slots ts i d Zero r (worldNoTypeVar wd) (semSubToSubOk ss) lcon arih of
                                                                EvalAltRO _ fs pis alt' slen fo lalt dalt' vAlt rAlt -> case plusZeroR' j of
                                                                    Refl -> case fieldsOfZeroExCo fo okCon of
                                                                        FieldsOfEmpty Refl Refl ->
                                                                            case evalCompiledSlotsOpen sig rt d j ks ts2 slots [] [] es ws ls rsig (worldNoTypeVar wd) ld lcon (logicalKArgsSubstList sig gt g sl ts ks [] (semSubToSubOk ss) lka) okCon of
                                                                                CompiledSlotsRes _ lcode' scm -> case lookupUnique lcode lcode' of
                                                                                    Refl -> case stepsCaseRScrut
                                                                                        sig
                                                                                        gt
                                                                                        (actTyAt (lenEntries gt) Zero sl q)
                                                                                        (actTyAt (lenEntries gt) Zero sl i)
                                                                                        (actEAt (lenEntries gt) Zero sl e)
                                                                                        (ECon d j ts2 (slotOrder slots) [] [] es)
                                                                                        (actCoAt (lenEntries gt) Zero sl co)
                                                                                        (actTyAt (lenEntries gt) Zero sl r)
                                                                                        (actEsAt (lenEntries gt) Zero sl alts)
                                                                                        ws
                                                                                        (hasTypeSubstList sig gt g sl [] e (semSubToSubOk ss) (logicalToHasType sig de))
                                                                                        (coHasSubstList sig gt g sl [] co (semSubToSubOk ss) hco)
                                                                                        st of
                                                                                        CaseRScrutSteps coFinal _ stepsScrut -> case applyOrdFieldsOf slots alt' es fo okCon of
                                                                                            Refl ->
                                                                                                red0Expand
                                                                                                    sig
                                                                                                    rt
                                                                                                    (skel0 sig rt (actTyAt (lenEntries gt) Zero sl r))
                                                                                                    (ncsTrans stepsScrut (ncsSingle Refl (SCaseR rdy lalt)))
                                                                                                    ( elimRedCoArr
                                                                                                        sig
                                                                                                        rt
                                                                                                        gt
                                                                                                        ws
                                                                                                        wd
                                                                                                        (skel0 sig rt (actTyAt (lenEntries gt) Zero sl r))
                                                                                                        (applyArgs alt' es)
                                                                                                        coFinal
                                                                                                        ( preserveNcs
                                                                                                            sig
                                                                                                            gt
                                                                                                            ws
                                                                                                            (ECaseR (actTyAt (lenEntries gt) Zero sl q) (actTyAt (lenEntries gt) Zero sl i) (actEAt (lenEntries gt) Zero sl e) (actCoAt (lenEntries gt) Zero sl co) (actTyAt (lenEntries gt) Zero sl r) (actEsAt (lenEntries gt) Zero sl alts))
                                                                                                            (ECoApp (applyArgs alt' es) coFinal)
                                                                                                            (hasTypeSubstList sig gt g sl [] (ECaseR q i e co r alts) (semSubToSubOk ss) (logicalToHasType sig der))
                                                                                                            (ncsTrans stepsScrut (ncsSingle Refl (SCaseR rdy lalt)))
                                                                                                        )
                                                                                                        ( applyRedAltO
                                                                                                            sig
                                                                                                            rt
                                                                                                            ws
                                                                                                            gt
                                                                                                            wd
                                                                                                            d
                                                                                                            j
                                                                                                            (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts2)))
                                                                                                            slots
                                                                                                            pis
                                                                                                            fs
                                                                                                            (tyArgs (revTys ts2))
                                                                                                            alt'
                                                                                                            (actTyAt (lenEntries gt) Zero sl i)
                                                                                                            ts2
                                                                                                            (actTyAt (lenEntries gt) Zero sl r)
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
                                                                                                        )
                                                                                                    )
