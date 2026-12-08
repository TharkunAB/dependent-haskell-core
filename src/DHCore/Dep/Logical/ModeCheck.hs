{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Certified @%L@/@%P@ termination-mode overlay ('ModeOk') over Dependent Core
'HasType' and bridge into the System T strong normalization compiler
("DHCore.Dep.Hilbert.SystemTCompile").

See Note [Elevated logical mode checking and System T SN bridge].
-}
module DHCore.Dep.Logical.ModeCheck (
    -- * Mode contexts and lookup
    ModeCtx,
    LookupMode (..),

    -- * Certified termination-mode typing overlay
    SlotsModeOk (..),
    AltsModeOk (..),
    AltsRModeOk (..),
    LitBranchesModeOk (..),
    ModeOk (..),
    modeOkToHasType,

    -- * Type-level soundness guards
    noFixInLogicalMode,
    noCoDeclInLogicalMode,

    -- * System T strong normalization bridge
    logicalModeToSystemTSN,
    logicalModeExtToSystemTSN,
) where

import DHCore.Dep.Fresh (FreshTy, LetIndexOk)
import DHCore.Dep.Hilbert.SystemTCompile (
    CompiledSN (..),
    RecognizedLogicalSysT (..),
    compileSystemTExtSN,
    compileSystemTSN,
    recognizeLogicalSystemT,
    recognizeSystemTExt,
 )
import DHCore.Dep.Logical.Typing (LogicalWfSig (..))
import DHCore.Dep.Prim (PrimLit, UnliftedRep (..), litType (..))
import DHCore.Dep.PrimCase (validKeys (..))
import DHCore.Dep.Retained (mkRetFun (..))
import DHCore.Dep.Sig (
    AlgDecl (..),
    Con (..),
    Decl (..),
    Eqn (..),
    FieldsOf (..),
    Is (..),
    Lookup (..),
    LookupAlg (..),
    Sig,
    Slot (..),
    galtTy (..),
    lookupAlgInd,
    lookupUnique,
    slotOrder (..),
 )
import DHCore.Dep.Syntax (
    Arg (..),
    Co,
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo,
    RetVis,
    SizeOrdEv,
    SizeSort,
    SizeSubEv,
    SubMultCo,
    TermMode (..),
    Ty (..),
    altTy (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    lowerTy (..),
    reflect (..),
    revTys (..),
    shiftTy (..),
    sizeOrdPred (..),
    sizeSortKind (..),
    substParamsD (..),
    substParamsKindD (..),
    tConApp (..),
    tyArgs (..),
 )
import DHCore.Dep.Typing (
    AltsOk (..),
    AltsROk (..),
    CoHas,
    Entry (..),
    FieldMultsOk,
    HasKind,
    HasType (..),
    IsSizeOrdPred,
    KArgs,
    LitBranches (..),
    LookupEntry,
    RCoHas,
    RuntimeType,
    SizeOrdHas,
    SizeSubHas,
    SlotMultsOk,
    SlotsOk (..),
    SubMultHas,
    WfKind,
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

{- Note [Elevated logical mode checking and System T SN bridge]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC's @-XLogicalTypes@ distinguishes terminating logical arrows (@%L@ / 'ModeL')
from general programmatic arrows (@%P@ / 'ModeP') via 'TermMode' on 'TArr',
'TAll', and 'TPi'. This module layers a certified mode judgment
@ModeOk sig g ms m e a@ over Dependent Core's 'HasType sig g e a':

  1. A 'ModeL' derivation forbids general recursion ('EFix') and coinductive
     constructors ('MkCoDecl') by construction ('noFixInLogicalMode',
     'noCoDeclInLogicalMode').
  2. Calling a 'ModeL' function requires a 'ModeL' argument even from 'ModeP'
     code, whereas calling a 'ModeP' function is permitted only in 'ModeP'.
  3. Every closed 'ModeL' derivation erases to 'HasType' ('modeOkToHasType')
     and bridges via 'logicalModeToSystemTSN' into 'compileSystemTSN'
     (Layer 1) and via 'logicalModeExtToSystemTSN' into 'compileSystemTExtSN'
     (Layer 2, primitive-recursive 'Nat'), reusing the Agda-style strong
     normalization proof ('SNT', Urciuoli, LSFA 2022 / EPTCS 376, 2023).
-}

-- | Termination-mode context parallel to the typing context @g@.
type ModeCtx = List TermMode

-- | Mode lookup parallel to 'LookupEntry'.
type LookupMode :: ModeCtx -> Nat -> TermMode -> Type
data LookupMode ms x tm where
    LMHere :: LookupMode (tm : ms) Zero tm
    LMThere :: LookupMode ms x tm -> LookupMode (tm' : ms) (Succ x) tm

-- | Mode-checked constructor argument telescope.
type SlotsModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> List Slot -> List Ty -> List RArg -> List Expr -> List Arg -> Type
data SlotsModeOk sig g ms m slots xs kos es env where
    SMNil :: SlotsModeOk sig g ms m [] [] [] [] env
    SMEx ::
        HasKind sig g x (substParamsKindD Zero env k) ->
        SlotsModeOk sig g ms m slots xs kos es (ArgTy x : env) ->
        SlotsModeOk sig g ms m (SEx k : slots) (x : xs) kos es env
    SMEq ::
        CoHas sig g ko (substParamsD Zero env l) (substParamsD Zero env rt) ->
        SlotsModeOk sig g ms m slots xs kos es (ArgCo ko : env) ->
        SlotsModeOk sig g ms m (SEq (MkEqn l rt) : slots) xs (RANom ko : kos) es env
    SMEqR ::
        RCoHas sig g ko (substParamsD Zero env l) (substParamsD Zero env rt) ->
        SlotsModeOk sig g ms m slots xs kos es env ->
        SlotsModeOk sig g ms m (SEqR (MkEqn l rt) : slots) xs (RARep ko : kos) es env
    SMSizeOrd ::
        SizeOrdHas sig g ev (sizeOrdPred rel s (substParamsD Zero env l) (substParamsD Zero env rt)) ->
        SlotsModeOk sig g ms ModeP slots xs kos es env ->
        SlotsModeOk sig g ms ModeP (SSizeOrd rel s l rt : slots) xs (RASizeOrd ev : kos) es env
    SMPrim ::
        ModeOk sig g ms m e (TPrim p) ->
        SlotsModeOk sig g ms m slots xs kos es env ->
        SlotsModeOk sig g ms m (SPrimField p : slots) xs kos (e : es) env
    SMField ::
        ModeOk sig g ms m e (substParamsD Zero env f) ->
        SlotsModeOk sig g ms m slots xs kos es (ArgTy (reflect e) : env) ->
        SlotsModeOk sig g ms m (SField mp f : slots) xs kos (e : es) env

-- | Mode-checked ordinary case alternatives.
type AltsModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Type
data AltsModeOk sig g ms m q alts cs ts r where
    AMNil :: AltsModeOk sig g ms m q [] [] ts r
    AMCons ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        ModeOk sig g ms m alt (galtTy slots pis (tyArgs (revTys ts)) r) ->
        AltsModeOk sig g ms m q alts cs ts r ->
        AltsModeOk sig g ms m q (alt : alts) (MkCon slots : cs) ts r

-- | Mode-checked retained case alternatives.
type AltsRModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Nat -> Nat -> Ty -> Type
data AltsRModeOk sig g ms m q alts cs ts i d j r where
    AMRNil :: AltsRModeOk sig g ms m q [] [] ts i d j r
    AMRCons ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        ModeOk sig g ms m alt (altTy pis fs (tyArgs (revTys ts)) i d j ts r []) ->
        AltsRModeOk sig g ms m q alts cs ts i d (Succ j) r ->
        AltsRModeOk sig g ms m q (alt : alts) (MkCon slots : cs) ts i d j r

-- | Mode-checked primitive literal case branches.
type LitBranchesModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> List PrimLit -> List Expr -> Ty -> Type
data LitBranchesModeOk sig g ms m ks arms r where
    LBMNil :: LitBranchesModeOk sig g ms m [] [] r
    LBMCons ::
        ModeOk sig g ms m arm r ->
        LitBranchesModeOk sig g ms m ks arms r ->
        LitBranchesModeOk sig g ms m (k : ks) (arm : arms) r

-- | Mode-enforced typing overlay over Dependent Core 'HasType'.
type ModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> Expr -> Ty -> Type
data ModeOk sig g ms m e a where
    MO_VarL ::
        LookupEntry g x (ETerm a) ->
        LookupMode ms x ModeL ->
        ModeOk sig g ms m (EVar x) a
    MO_VarP ::
        LookupEntry g x (ETerm a) ->
        ModeOk sig g ms ModeP (EVar x) a
    MO_VarRL ::
        LookupEntry g x (ERet a) ->
        LookupMode ms x ModeL ->
        ModeOk sig g ms m (EVar x) a
    MO_VarRP ::
        LookupEntry g x (ERet a) ->
        ModeOk sig g ms ModeP (EVar x) a
    MO_Match :: ModeOk sig g ms m (EMatch mf) TMatchability
    MO_MultOne :: ModeOk sig g ms m EMultOne TMultiplicity
    MO_MultMany :: ModeOk sig g ms m EMultMany TMultiplicity
    MO_MultMul ::
        ModeOk sig g ms m p TMultiplicity ->
        ModeOk sig g ms m q TMultiplicity ->
        ModeOk sig g ms m (EMultMul p q) TMultiplicity
    MO_Lit :: ModeOk sig g ms m (ELit l) (TPrim (litType l))
    MO_Lam ::
        HasKind sig g mp (KTy TMultiplicity) ->
        HasKind sig g a KType ->
        ModeOk sig (ETerm a : g) (tm : ms) tm body b ->
        FreshTy Zero b ->
        ModeOk sig g ms m (ELam tm mp a body) (TArr tm (TTm (EMatch Unmatchable)) mp a (lowerTy b))
    MO_AppL ::
        ModeOk sig g ms m f (TArr ModeL mf mp a b) ->
        ModeOk sig g ms ModeL arg a ->
        ModeOk sig g ms m (EApp f arg) b
    MO_AppP ::
        ModeOk sig g ms ModeP f (TArr ModeP mf mp a b) ->
        ModeOk sig g ms ModeP arg a ->
        ModeOk sig g ms ModeP (EApp f arg) b
    MO_LamR ::
        HasKind sig g mp (KTy TMultiplicity) ->
        HasKind sig g a KType ->
        HasKind sig (ERet a : g) b KType ->
        ModeOk sig (ERet a : g) (tm : ms) tm body b ->
        ModeOk sig g ms m (ELamR tm vis mp a body) (mkRetFun tm vis mp a b)
    MO_AppRL ::
        ModeOk sig g ms m f (TPi ModeL vis mp a b) ->
        ModeOk sig g ms ModeL arg a ->
        ModeOk sig g ms m (EApp f arg) (instTm b arg)
    MO_AppRP ::
        ModeOk sig g ms ModeP f (TPi ModeP vis mp a b) ->
        ModeOk sig g ms ModeP arg a ->
        ModeOk sig g ms ModeP (EApp f arg) (instTm b arg)
    MO_TLam ::
        WfKind sig g k ->
        HasKind sig (EType k : g) b KType ->
        ModeOk sig (EType k : g) (tm : ms) tm body b ->
        ModeOk sig g ms m (ETLam tm k body) (TAll tm (TTm (EMatch Unmatchable)) k b)
    MO_TAppL ::
        ModeOk sig g ms m f (TAll ModeL mf k b) ->
        HasKind sig g t k ->
        ModeOk sig g ms m (ETApp f t) (instTy b t)
    MO_TAppP ::
        ModeOk sig g ms ModeP f (TAll ModeP mf k b) ->
        HasKind sig g t k ->
        ModeOk sig g ms ModeP (ETApp f t) (instTy b t)
    MO_CoLam ::
        HasKind sig g t1 k ->
        HasKind sig g t2 k ->
        HasKind sig (ECoer t1 t2 : g) b KType ->
        ModeOk sig (ECoer t1 t2 : g) (m : ms) m body b ->
        ModeOk sig g ms m (ECoLam t1 t2 body) (TCoArr t1 t2 b)
    MO_CoApp ::
        ModeOk sig g ms m f (TCoArr t1 t2 b) ->
        CoHas sig g co t1 t2 ->
        ModeOk sig g ms m (ECoApp f co) (instCo b co)
    MO_CoLamR ::
        HasKind sig g t1 KType ->
        HasKind sig g t2 KType ->
        HasKind sig (ECoerR t1 t2 : g) b KType ->
        ModeOk sig (ECoerR t1 t2 : g) (m : ms) m body b ->
        ModeOk sig g ms m (ECoLamR t1 t2 body) (TCoArrR t1 t2 b)
    MO_CoAppR ::
        ModeOk sig g ms m f (TCoArrR t1 t2 b) ->
        RCoHas sig g co t1 t2 ->
        ModeOk sig g ms m (ECoAppR f co) (instRCo b co)
    MO_Cast ::
        ModeOk sig g ms m e a ->
        CoHas sig g co a b ->
        HasKind sig g b KType ->
        ModeOk sig g ms m (ECast e co) b
    MO_CastR ::
        ModeOk sig g ms m e a ->
        RCoHas sig g co a b ->
        HasKind sig g b KType ->
        ModeOk sig g ms m (ECastR e co) b
    MO_SubMult ::
        ModeOk sig g ms m e a ->
        SubMultHas sig g sc a b ->
        ModeOk sig g ms m (ESubMult e sc) b
    MO_ConInd ::
        Lookup sig d (MkDecl ks cs) ->
        Lookup cs i (MkCon slots) ->
        KArgs sig g ts ks [] ->
        SlotsModeOk sig g ms m slots xs kos es (tyArgs (revTys ts)) ->
        ModeOk sig g ms m (ECon d i ts (slotOrder slots) xs kos es) (tConApp d ts)
    MO_ConCo ::
        Lookup sig d (MkCoDecl ks cs) ->
        Lookup cs i (MkCon slots) ->
        KArgs sig g ts ks [] ->
        SlotsModeOk sig g ms ModeP slots xs kos es (tyArgs (revTys ts)) ->
        ModeOk sig g ms ModeP (ECon d i ts (slotOrder slots) xs kos es) (tConApp d ts)
    MO_CaseMatch ::
        ModeOk sig g ms m e TMatchability ->
        RuntimeType sig g r ->
        ModeOk sig g ms m dm r ->
        ModeOk sig g ms m du r ->
        ModeOk sig g ms m (ECaseMatch e r dm du) r
    MO_CaseLit ::
        ModeOk sig g ms m e (TPrim p) ->
        RuntimeType sig g r ->
        validKeys p ks :~: True ->
        LitBranchesModeOk sig (ETerm (TPrim p) : g) (m : ms) m ks arms (shiftTy Zero r) ->
        ModeOk sig (ETerm (TPrim p) : g) (m : ms) m def (shiftTy Zero r) ->
        ModeOk sig g ms m (ECaseLit e r ks arms def) r
    MO_Case ::
        HasKind sig g q (KTy TMultiplicity) ->
        ModeOk sig g ms m e (tConApp d ts) ->
        LookupAlg sig d ks cs ->
        KArgs sig g ts ks [] ->
        RuntimeType sig g r ->
        AltsModeOk sig g ms m q alts cs ts r ->
        ModeOk sig g ms m (ECase q e r alts) r
    MO_CaseR ::
        HasKind sig g q (KTy TMultiplicity) ->
        ModeOk sig g ms m e (tConApp d ts) ->
        HasKind sig g i (KTy (tConApp d ts)) ->
        CoHas sig g co i (reflect e) ->
        LookupAlg sig d ks cs ->
        KArgs sig g ts ks [] ->
        HasKind sig g r KType ->
        AltsRModeOk sig g ms m q alts cs ts i d Zero r ->
        ModeOk sig g ms m (ECaseR q i e co r alts) r
    MO_Let ::
        HasKind sig g mp (KTy TMultiplicity) ->
        HasKind sig g a KType ->
        ModeOk sig g ms m e a ->
        ModeOk sig (ETerm a : g) (m : ms) m body b ->
        FreshTy Zero b ->
        LetIndexOk mp body ->
        ModeOk sig g ms m (ELet mp a e body) (lowerTy b)
    MO_FixP ::
        HasKind sig g a KType ->
        ModeOk sig (ETerm a : g) (ModeP : ms) ModeP body (shiftTy Zero a) ->
        ModeOk sig g ms ModeP (EFix a body) a
    MO_DelayP ::
        HasKind sig g i (sizeSortKind s) ->
        HasKind sig g f (KFun mf (KTy TSize) KType) ->
        ModeOk
            sig
            g
            ms
            ModeP
            body
            (TAll tm mfa (KTy TSize) (TSizeArr (TSizeLt s (TVar Zero) (shiftTy Zero i)) (TApp (shiftTy Zero f) (TVar Zero)))) ->
        ModeOk sig g ms ModeP (EDelay s i f body) (TDelayed s i f)
    MO_ForceP ::
        ModeOk sig g ms ModeP d (TDelayed s i f) ->
        HasKind sig g j (KTy TSize) ->
        SizeOrdHas sig g ev (TSizeLt s j i) ->
        ModeOk sig g ms ModeP (EForce j ev d) (TApp f j)
    MO_CoerceSizeP ::
        ModeOk sig g ms ModeP e a ->
        SizeSubHas sig g sc a b ->
        ModeOk sig g ms ModeP (ECoerceSize e sc) b
    MO_SizeOrdLamP ::
        IsSizeOrdPred p ->
        HasKind sig g p (KUnboxed ZeroBitRep) ->
        Is b ->
        HasKind sig g b KType ->
        ModeOk sig (ESizeOrd p : g) (ModeP : ms) ModeP body (shiftTy Zero b) ->
        ModeOk sig g ms ModeP (ESizeOrdLam p body) (TSizeArr p b)
    MO_SizeOrdAppP ::
        ModeOk sig g ms ModeP f (TSizeArr p b) ->
        SizeOrdHas sig g ev p ->
        ModeOk sig g ms ModeP (ESizeOrdApp f ev) b
    MO_SizeSubLamP ::
        HasKind sig g a KType ->
        HasKind sig g b KType ->
        Is r ->
        HasKind sig g r KType ->
        ModeOk sig (ESizeSub a b : g) (ModeP : ms) ModeP body (shiftTy Zero r) ->
        ModeOk sig g ms ModeP (ESizeSubLam a b body) (TSizeArr (TSizeSub a b) r)
    MO_SizeSubAppP ::
        ModeOk sig g ms ModeP f (TSizeArr (TSizeSub a b) r) ->
        SizeSubHas sig g sc a b ->
        ModeOk sig g ms ModeP (ESizeSubApp f sc) r

-- | Erase mode annotations from constructor slots back to 'SlotsOk'.
slotsModeToSlotsOk :: SlotsModeOk sig g ms m slots xs kos es env -> SlotsOk sig g slots xs kos es env
slotsModeToSlotsOk SMNil = SlotsNil
slotsModeToSlotsOk (SMEx hk rest) = SlotsEx hk (slotsModeToSlotsOk rest)
slotsModeToSlotsOk (SMEq co rest) = SlotsEq co (slotsModeToSlotsOk rest)
slotsModeToSlotsOk (SMEqR rco rest) = SlotsEqR rco (slotsModeToSlotsOk rest)
slotsModeToSlotsOk (SMSizeOrd ev rest) = SlotsSizeOrd ev (slotsModeToSlotsOk rest)
slotsModeToSlotsOk (SMPrim de rest) = SlotsPrim (modeOkToHasType de) (slotsModeToSlotsOk rest)
slotsModeToSlotsOk (SMField de rest) = SlotsField (modeOkToHasType de) (slotsModeToSlotsOk rest)

-- | Erase mode annotations from case alternatives back to 'AltsOk'.
altsModeToAltsOk :: AltsModeOk sig g ms m q alts cs ts r -> AltsOk sig g q alts cs ts r
altsModeToAltsOk AMNil = AltsNil
altsModeToAltsOk (AMCons sm da rest) = AltsCons sm (modeOkToHasType da) (altsModeToAltsOk rest)

-- | Erase mode annotations from retained case alternatives back to 'AltsROk'.
altsRModeToAltsROk :: AltsRModeOk sig g ms m q alts cs ts i d j r -> AltsROk sig g q alts cs ts i d j r
altsRModeToAltsROk AMRNil = AltsRNil
altsRModeToAltsROk (AMRCons fo fm da rest) = AltsRCons fo fm (modeOkToHasType da) (altsRModeToAltsROk rest)

-- | Erase mode annotations from primitive literal branches back to 'LitBranches'.
litBranchesModeToLitBranches :: LitBranchesModeOk sig g ms m ks arms r -> LitBranches sig g ks arms r
litBranchesModeToLitBranches LBMNil = LBNil
litBranchesModeToLitBranches (LBMCons da rest) = LBCons (modeOkToHasType da) (litBranchesModeToLitBranches rest)

-- | Forget termination-mode checks to obtain the underlying Dependent Core 'HasType' derivation.
modeOkToHasType :: ModeOk sig g ms m e a -> HasType sig g e a
modeOkToHasType (MO_VarL l _) = TyVar l
modeOkToHasType (MO_VarP l) = TyVar l
modeOkToHasType (MO_VarRL l _) = TyVarR l
modeOkToHasType (MO_VarRP l) = TyVarR l
modeOkToHasType MO_Match = TyMatch
modeOkToHasType MO_MultOne = TyMultOne
modeOkToHasType MO_MultMany = TyMultMany
modeOkToHasType (MO_MultMul dp dq) = TyMultMul (modeOkToHasType dp) (modeOkToHasType dq)
modeOkToHasType MO_Lit = TyLit
modeOkToHasType (MO_Lam kmp ka db fr) = TyLam kmp ka (modeOkToHasType db) fr
modeOkToHasType (MO_AppL df da) = TyApp (modeOkToHasType df) (modeOkToHasType da)
modeOkToHasType (MO_AppP df da) = TyApp (modeOkToHasType df) (modeOkToHasType da)
modeOkToHasType (MO_LamR kmp ka kb db) = TyLamR kmp ka kb (modeOkToHasType db)
modeOkToHasType (MO_AppRL df da) = TyAppR (modeOkToHasType df) (modeOkToHasType da)
modeOkToHasType (MO_AppRP df da) = TyAppR (modeOkToHasType df) (modeOkToHasType da)
modeOkToHasType (MO_TLam wk kb db) = TyTLam wk kb (modeOkToHasType db)
modeOkToHasType (MO_TAppL df kt) = TyTApp (modeOkToHasType df) kt
modeOkToHasType (MO_TAppP df kt) = TyTApp (modeOkToHasType df) kt
modeOkToHasType (MO_CoLam k1 k2 kb db) = TyCoLam k1 k2 kb (modeOkToHasType db)
modeOkToHasType (MO_CoApp df co) = TyCoApp (modeOkToHasType df) co
modeOkToHasType (MO_CoLamR k1 k2 kb db) = TyCoLamR k1 k2 kb (modeOkToHasType db)
modeOkToHasType (MO_CoAppR df rco) = TyCoAppR (modeOkToHasType df) rco
modeOkToHasType (MO_Cast de co kb) = TyCast (modeOkToHasType de) co kb
modeOkToHasType (MO_CastR de rco kb) = TyCastR (modeOkToHasType de) rco kb
modeOkToHasType (MO_SubMult de sm) = TySubMult (modeOkToHasType de) sm
modeOkToHasType (MO_ConInd ld lc ka sok) = TyCon (lookupAlgInd ld) lc ka (slotsModeToSlotsOk sok)
modeOkToHasType (MO_ConCo ld lc ka sok) = TyCon (LookupAlg ld AlgCo) lc ka (slotsModeToSlotsOk sok)
modeOkToHasType (MO_CaseMatch de kr dm du) = TyCaseMatch (modeOkToHasType de) kr (modeOkToHasType dm) (modeOkToHasType du)
modeOkToHasType (MO_CaseLit de kr vk lbs ddef) = TyCaseLit (modeOkToHasType de) kr vk (litBranchesModeToLitBranches lbs) (modeOkToHasType ddef)
modeOkToHasType (MO_Case kq de ld ka kr aok) = TyCase kq (modeOkToHasType de) ld ka kr (altsModeToAltsOk aok)
modeOkToHasType (MO_CaseR kq de ki co ld ka kr aok) = TyCaseR kq (modeOkToHasType de) ki co ld ka kr (altsRModeToAltsROk aok)
modeOkToHasType (MO_Let kmp ka de db fr lio) = TyLet kmp ka (modeOkToHasType de) (modeOkToHasType db) fr lio
modeOkToHasType (MO_FixP ka db) = TyFix ka (modeOkToHasType db)
modeOkToHasType (MO_DelayP ki kf db) = TyDelay ki kf (modeOkToHasType db)
modeOkToHasType (MO_ForceP dd kj ev) = TyForce (modeOkToHasType dd) kj ev
modeOkToHasType (MO_CoerceSizeP de sc) = TyCoerceSize (modeOkToHasType de) sc
modeOkToHasType (MO_SizeOrdLamP sp kp ir kb db) = TySizeOrdLam sp kp ir kb (modeOkToHasType db)
modeOkToHasType (MO_SizeOrdAppP df ev) = TySizeOrdApp (modeOkToHasType df) ev
modeOkToHasType (MO_SizeSubLamP ka kb ir kr db) = TySizeSubLam ka kb ir kr (modeOkToHasType db)
modeOkToHasType (MO_SizeSubAppP df sc) = TySizeSubApp (modeOkToHasType df) sc

-- | General recursion ('EFix') cannot inhabit logical mode ('ModeL').
noFixInLogicalMode :: ModeOk sig g ms ModeL (EFix a b) t -> Void
noFixInLogicalMode d = case d of {}

-- | Coinductive constructors ('MkCoDecl') cannot inhabit logical mode ('ModeL').
noCoDeclInLogicalMode ::
    ModeOk sig g ms ModeL (ECon d j ts ord xs kos es) t ->
    Lookup sig d (MkCoDecl ks cs) ->
    Void
noCoDeclInLogicalMode (MO_ConInd ld _ _ _) lco = case lookupUnique ld lco of {}

-- | Bridge a closed 'ModeL' derivation into Layer-1 System T strong normalization ('SNT').
logicalModeToSystemTSN ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalWfSig sig ->
    ModeOk sig [] [] ModeL e ty ->
    Maybe (CompiledSN sig e ty)
logicalModeToSystemTSN sig e ty lws dm =
    case recognizeLogicalSystemT sig e ty lws (modeOkToHasType dm) of
        Nothing -> Nothing
        Just (MkRecognizedLogicalSysT dl frag) -> Just (compileSystemTSN sig e ty dl frag)

-- | Bridge a closed derivation into Layer-2 System T strong normalization ('SNT', primitive-recursive 'Nat').
logicalModeExtToSystemTSN ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalWfSig sig ->
    ModeOk sig [] [] m e ty ->
    Maybe (CompiledSN sig e ty)
logicalModeExtToSystemTSN sig e ty lws dm =
    case recognizeSystemTExt sig e ty lws (modeOkToHasType dm) of
        Nothing -> Nothing
        Just frag -> Just (compileSystemTExtSN sig e ty (modeOkToHasType dm) frag)
