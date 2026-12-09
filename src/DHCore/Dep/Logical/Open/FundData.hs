{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The data cases of the open fundamental theorem (step 13b-3e): the
constructor rule 'LTyCon'. See Note [Open constructors] and Note [The
open fundamental theorem] in "DHCore.Dep.Logical.Open.FundBase".
-}
module DHCore.Dep.Logical.Open.FundData (
    logicalKArgsSubstList,
    EvalSlotsO (..),
    evalSlotsO,
    fundConO,
) where

import DHCore.Dep.Context
import DHCore.Dep.Erase (eraseTys (..))
import DHCore.Dep.Logical.NbE (SubList (..), lenEntries (..), skel0ConAppEq)
import DHCore.Dep.Logical.Neutral (FieldsStuck (..), Ne (..), NeReach (..), NeVal (..), forceNeVal (..))
import DHCore.Dep.Logical.Open.FundBase (FundRes, SlotsIH (..))
import DHCore.Dep.Logical.Open.Relation
import DHCore.Dep.Logical.Open.SemSub (SemSub (..), semSubToSubOk)
import DHCore.Dep.Logical.Open.Steps (CastStack (..), FieldSteps (..), fieldStepsDropCast, fieldStepsErased, fieldStepsHere, fieldStepsLazy, fieldStepsPrim, fieldStepsToCon, fieldStepsTrans, preserveSteps)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (
    CompiledSlotsRes (..),
    PosCode (..),
    SkelTy (..),
    SlotsCodeMatch (..),
    declBases (..),
    declCodes (..),
    evalCompiledSlotsOpen,
    instOpenSkels (..),
    keepParamList (..),
    lenSig (..),
    primFromTagTag (..),
    skel0 (..),
    skelUsWith (..),
 )
import DHCore.Dep.Logical.SubAction (actArgsAt (..), actEAt (..), actEsAt (..), actRArgsAt (..), actTyAt (..), actTysAt (..))
import DHCore.Dep.Logical.SubActionAlt (actArgsAtConsCo, actArgsAtConsTy, actArgsAtTyArgs, actTyAtSubstParamsD, actTysAtRevTys)
import DHCore.Dep.Logical.SubActionCon (actEAtCon, actEsAtCons, actEsAtNil, actKindAtTy, actKindAtType, actRArgsAtConsNom, actRArgsAtConsRep, actTyAtPrim, actTysAtCons, actTysAtNil)
import DHCore.Dep.Logical.SubActionHelp (actTyAtConApp)
import DHCore.Dep.Logical.Subst (SubOk (..))
import DHCore.Dep.Logical.SubstCompose (actTyReflect, hasKindSubstList, hasTypeSubstList, logicalKindSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalKArgs (..), logicalToHasType)
import DHCore.Dep.Logical.Wk (Wk (..))
import DHCore.Dep.Prim (PrimLit, litType (..))
import DHCore.Dep.Sig
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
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
