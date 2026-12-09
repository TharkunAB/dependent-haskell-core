{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Normalization by Evaluation (NbE) and logical-relations semantics for the
standalone Slice 10a-1 logical fragment.

See Note [AVW17 semantic domain and GHC strict positivity] and
Note [Closing substitutions via single-variable coherent steps].
-}
module DHCore.Dep.Logical.NbE (
    -- * Local closed-reduction aliases and normalization witnesses
    ClosedStep,
    ClosedValue,
    ClosedSteps,
    stepsTrans (..),
    stepsSingle (..),
    stepsCaseScrut (..),
    ncsToSteps (..),
    ncsTrans (..),
    liftCastNonCast (..),
    liftCastRNonCast (..),
    preserveSteps (..),
    NormalizesTo (..),
    RNormalizes (..),
    NeedNormalizes (..),
    CanonicalData (..),
    CanonicalMatch (..),
    CanonicalPrim (..),
    LogicalNF (..),

    -- * Weakening of the logical kind judgments
    logicalWfIdxWk (..),
    logicalKArgsWk (..),
    logicalKindWk (..),
    logicalRuntimeWk (..),

    -- * Substitution of the logical kind judgments
    LogicalTypeHit (..),
    lthWk (..),
    logicalWfIdxSubst (..),
    logicalKArgsSubst (..),
    logicalKindSubst (..),
    logicalRuntimeSubst (..),

    -- * Closing substitutions
    SubList (..),
    CloseSub (..),
    SemHit (..),
    semHitToHit (..),
    semHitToLth (..),
    closeEAt (..),
    closeEsAt (..),
    closeTAt (..),
    closeTsAt (..),
    closeKAt (..),
    closeCoAt (..),
    closeRCoAt (..),
    closeRArgsAt (..),
    closeArgsAt (..),
    closeEntryAt (..),
    shiftEN (..),
    shiftRArgN (..),
    shiftEntryN (..),
    lenEntries (..),

    -- * Semantic domain (Level 0 and Level 1)
    At,
    MatchVal (..),
    RedMatch,
    MultVal (..),
    RedMult,
    PrimVal (..),
    RedPrim,
    ArrVal (..),
    RedArr (..),
    BoxVal (..),
    RedBox (..),
    CoArrVal (..),
    RedCoArr (..),
    CoArrRVal (..),
    RedCoArrR (..),
    ConVal (..),
    InterpPos (..),
    InterpFields (..),
    MuData (..),
    Red0,
    Red0List,
    BareArrVal (..),
    Red1 (..),
    RedAt,
    red0Expand (..),
    CastStack (..),
    wrapCS (..),
    DummyK,
    closeEAtApp (..),
    closeEAtCase (..),
    closeEAtLam (..),
    closeEAtShift (..),
    closeEAtVarZero (..),
    closeEsAtCons (..),
    closeEsAtNil (..),

    -- * Regularity
    logicalRegularity0 (..),
    tConAppAbsurd (..),
    isLevel (..),
    validUNotConApp (..),
    logicalRuntimeToValidU (..),

    -- * Data types and case alternatives
    skel0ConAppEq (..),
    tConAppInj (..),
    applyOrdSlotOrder (..),
    multProdVal (..),
    slotMultsPis (..),
    fieldMultsPis (..),
    sameLenFieldMults (..),
    substGAltTyEnv' (..),
    plusZeroR' (..),
    plusSuccR' (..),
    fieldsOfVal (..),
    FieldsOfEmpty (..),
    fieldsOfZeroExCo (..),
    applyOrdFieldsOf (..),

    -- * Field multiplicities of retained case alternatives
    SameLenTy (..),
    sameLenSubstFieldPis (..),

    -- * Main theorems: fundamental theorem, normalization, canonical forms, reification
    logicalFundamentalClosed (..),
    logicalNormalize (..),
    logicalNormalizeRuntime (..),
    logicalNormalizeNeed (..),
    logicalCanonicalData (..),
    logicalCanonicalMatch (..),
    logicalCanonicalPrim (..),
    reifyClosed (..),
) where

import DHCore.Arith (LE (..), LTNat, thickEq)
import DHCore.Dep.Complete (absurdClosedWith)
import DHCore.Dep.Context (
    Insert (..),
    Is (..),
    Is2 (..),
    NoCoer (..),
    RolesDeclAt (..),
    applyArgsSplit,
    coEnds,
    entryAt,
    isConSpineVal,
    lookupVal,
    lookupWk,
    rcoEnds,
    rolesDeclAt,
    shiftSubstEntry,
    substShiftEntry,
    tConSpineConApp,
    typeOfD,
 )
import DHCore.Dep.Ends (
    conPushTy (..),
    kpushEs (..),
    kpushKos (..),
    kpushNextEq (..),
    kpushParams (..),
    kpushXs (..),
    pushEsOrdR (..),
    pushKosOrdR (..),
    pushXsOrdR (..),
 )
import DHCore.Dep.Erase (
    eraseInstCo,
    eraseInstRCo,
    eraseInstTm,
    eraseInstTy,
    eraseShiftTy,
    eraseTConApp,
    eraseTy (..),
    eraseTys (..),
    primTypeTag (..),
 )
import DHCore.Dep.EraseThm (eraseSteps, eraseTerm (..))
import DHCore.Dep.EraseThm.CallByNeed.Adequacy (NeedCompleteResult, needCompleteDirect)
import DHCore.Dep.EraseThm.Runtime (RTerm)
import DHCore.Dep.EraseThm.Step (RStepsTo, RValue, eraseValue, stepTarget)
import DHCore.Dep.Eval (Progress (..), progress)
import DHCore.Dep.Fresh (FreshTy (..), Neq (..), fTyTPrim, freshIndepTy, freshShiftTy, freshShiftedRepl, freshSubstTy, neqIrrefl)
import DHCore.Dep.Lemmas (
    shiftSubstE,
    shiftSubstTy,
    shiftSubstTys,
    substShiftE,
    substShiftTy,
    substShiftTys,
    substSubstTy,
 )
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (
    CompiledSlotsRes (..),
    DeclBoundPosCode (..),
    DeclBoundSkel (..),
    DeclBoundSkels (..),
    NoTypeVarCtx (..),
    OpenSkel (..),
    PosCode (..),
    SkelTy (..),
    SlotsCodeMatch (..),
    ValidU (..),
    coPreservesSkel,
    declBases (..),
    declCodes (..),
    evalCompiledSlots,
    evalPosCode (..),
    instOpenSkel (..),
    instOpenSkels (..),
    keepParamCons (..),
    keepParamList (..),
    lenSig (..),
    logicalKindToValidU,
    lookupDeclAt (..),
    lookupDeclAtSound,
    maskParamCons (..),
    maskParamList (..),
    nthSkel (..),
    nthSkelInstOpen,
    primFromTagTag,
    rcoPreservesSkel,
    revAppendSkels (..),
    revSkels (..),
    skel0 (..),
    skel0Bounded,
    skelShift,
    skelSubstCo,
    skelSubstIdxTy,
    skelSubstIndex,
    skelSubstRCo,
    skelU0 (..),
    skelUArrBind (..),
    skelUBoxBind (..),
    skelUCoArrBind (..),
    skelUCoArrRBind (..),
    skelUDeclApp (..),
    skelUDeclCase (..),
    skelUDeclNew (..),
    skelUEnvIndep,
    skelUNode1 (..),
    skelUNode11 (..),
    skelUNode2 (..),
    skelUNode4 (..),
    skelUSpine (..),
    skelUSubst,
    skelUWith (..),
    skelUWithDropShift,
    skelUsWith (..),
    validUConAppEq,
    validUSubst,
 )
import DHCore.Dep.Logical.Typing (
    Level (..),
    LogicalAltsOk (..),
    LogicalAltsROk (..),
    LogicalHasType (..),
    LogicalKArgs (..),
    LogicalKind (..),
    LogicalLitBranches (..),
    LogicalRuntimeType (..),
    LogicalSlotsOk (..),
    LogicalWfIdxKind (..),
    LogicalWfSig (..),
    logicalIdxToWfKind,
    logicalKArgsToKArgs,
    logicalToHasKind,
    logicalToHasType,
    logicalToRuntimeType,
    logicalToSlotsOk,
 )
import DHCore.Dep.Meta (
    applyAlt,
    applyFunction,
    applyGAlt,
    kindedCanon,
    lookupUnique,
    substAltTy,
    substGAltTy,
    typedCanon,
    unreflectTyping,
 )
import DHCore.Dep.Par (uConSpineConApp)
import DHCore.Dep.Params (
    shiftParamsKindU,
    shiftSubstArgs,
    shiftUR,
    substParamsDUK,
    substParamsDUTy,
    substParamsKindU,
    substShiftArgs,
    substTyArgs,
    substUnreflect,
 )
import DHCore.Dep.Preserve (preserve, stepReflect)
import DHCore.Dep.Prim (PrimLit, PrimTy (..), litType (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..), validKeys (..))
import DHCore.Dep.Reflect (shiftCohEvidence, shiftReflect)
import DHCore.Dep.Retained (RetFunView (..), lowerFresh, mkRetFun (..), retFunView, retFunction, shiftRetFun, substRetFun)
import DHCore.Dep.Roles (LeastRoles (..), rolesOfLookup)
import DHCore.Dep.Sig (
    AlgDecl (..),
    AlgEq (..),
    Con (..),
    Decl (..),
    Eqn (..),
    FieldsOf (..),
    Lookup (..),
    LookupAlg (..),
    MultProd (..),
    Role (..),
    RoleTable,
    Sig,
    Slot (..),
    declParams (..),
    galtTy (..),
    lookupAlgInd,
    lookupAlgUnique,
    rigidDecl (..),
    rolesOf (..),
    slotOrder (..),
    substFieldPis (..),
    substSlotPis (..),
 )
import DHCore.Dep.Step (
    CastRValue (..),
    Eq2 (..),
    LamValue (..),
    PrimFieldReduction (..),
    Star (..),
    Step (..),
    StepsTo,
    Value (..),
    applyEvidence (..),
    applyOrd (..),
    applySlots (..),
    rcoUnique,
    stepUnique,
    valueNoStep,
 )
import DHCore.Dep.StepLemmas (
    shiftApplyTyArgs,
    substApplyTyArgs,
    substReflect,
    substRevTys,
 )
import DHCore.Dep.StrictFields (
    ErasedSlot (..),
    FieldStep (..),
    FieldsReady (..),
    LazySlot (..),
 )
import DHCore.Dep.Subst (
    Hit (..),
    LookupSub (..),
    SubstAt (..),
    coSubst,
    hitOf,
    kindSubst,
    lookupSubst,
    rcoSubst,
    thickOf,
    tySubst,
    under,
 )
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    ConSpine (..),
    Expr (..),
    KCo (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    Repl (..),
    RetVis (..),
    SizeOrdRel (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    altTy (..),
    applyArgs (..),
    applyTyArgs (..),
    coerRepl (..),
    cohEvidence (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    lowerTy (..),
    reflect (..),
    reflects (..),
    repRepl (..),
    revTys (..),
    shiftArgs (..),
    shiftCo (..),
    shiftE (..),
    shiftEs (..),
    shiftKind (..),
    shiftRArg (..),
    shiftRCo (..),
    shiftRepl (..),
    shiftTy (..),
    shiftTys (..),
    substArgs (..),
    substCo (..),
    substE (..),
    substEs (..),
    substKind (..),
    substParams (..),
    substParamsD (..),
    substRArg (..),
    substRArgs (..),
    substRCo (..),
    substTy (..),
    substTys (..),
    tConApp (..),
    tConSpine (..),
    termRepl (..),
    tyArgs (..),
    typeRepl (..),
    unreflect (..),
 )
import DHCore.Dep.Typing (
    AltsOk (..),
    AltsROk (..),
    CastView (..),
    CoHas (..),
    Entry (..),
    FieldMultsOk (..),
    HasKind (..),
    HasType (..),
    LookupEntry (..),
    NonCastSteps (..),
    RCoHas (..),
    RolesSig,
    SlotMultsOk (..),
    SlotsOk (..),
    WfSig,
    castView (..),
    isCast (..),
    shiftEntry (..),
    substEntry (..),
 )
import DHCore.Dep.Untyped (U (..), UConSpine (..), shiftU (..), substShiftU, substU (..), uConApp (..), uConSpine (..))
import DHCore.Dep.Weaken (kindWk, tyWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Order.Dependent (leRefl, ltZeroSucc)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [AVW17 semantic domain and GHC strict positivity]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The semantic domain follows Abel, Vezzosi, and Winterhalter (ICFP 2017,
"Normalization by Evaluation for Sized Dependent Types") and is stratified so
GHC's totality and strict-positivity checker certifies every datatype and
function 100% total:

  1. Non-recursive Level-0 combinators ('RedMatch', 'RedPrim', 'RedArr',
     'RedBox', 'RedCoArr', 'RedCoArrR') are parameterized by @(Expr -> Type)@
     and never mention 'Red0' or 'MuData'. Each stores a value witness
     ('ArrVal', 'BoxVal', 'CoArrVal', 'CoArrRVal') pointing to the underlying
     bare lambda (bare or behind one representational cast 'ECastR'), so
     cast invariance ('CastClosed') holds for all six combinators with zero
     recursive calls.
  2. Strictly positive algebraic fixpoints ('MuData', 'InterpFields',
     'InterpPos') index their non-recursive base predicates through a closed
     type family @At env n :: Expr -> Type@. Neither 'MuData' nor 'InterpPos'
     mentions 'Red0' or uses higher-kinded existentials.
  3. 'Red0' is a closed, saturated type family mapping each 'SkelTy' to its
     predicate on closed expressions.
  4. 'Red1' is a strictly positive GADT layered strictly above 'Red0' for
     predicative Rank-1 polymorphism ('L1'). 'Red1' is not reachable from
     'Red0'.

All closed-reduction references go through the local aliases 'ClosedStep',
'ClosedValue', and 'ClosedSteps' so rebasing onto open-step extensions stays
localized to three lines.
-}

{- Note [Closing substitutions via single-variable coherent steps]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Rather than building a separate parallel substitution metatheory, a closing
substitution 'CloseSub' records a syntactic 'SubList' of closed coherent
replacements @(k0, e0)@ and applies them one binder at a time via
"DHCore.Dep.Subst" ('tySubst', 'kindSubst', 'coSubst', 'rcoSubst').

With @closeEAt c (SLCons k0 e0 rest) e = substE c (cohEvidence (shiftRArgN c
k0) (shiftEN c e0)) (closeEAt (Succ c) rest e)@, stepping under any binder
shifts @(k0, e0)@ via 'shiftCohEvidence' without modifying 'SubList', and
beta-reducing a closed lambda yields @closeE (SLCons k_u u sl) body@ by
definition ('Refl').
-}

--------------------------------------------------------------------------------
-- Section 1: Local closed-reduction aliases and operational witnesses
--------------------------------------------------------------------------------

-- | Local alias for closed one-step reduction.
type ClosedStep sig = Step sig []

-- | Local alias for closed values.
type ClosedValue sig = Value sig []

-- | Local alias for closed multi-step reduction.
type ClosedSteps sig = StepsTo sig []

-- | Local alias for closed multi-step reduction with no outer cast at any step.
type ClosedNonCast sig = NonCastSteps sig []

-- | Single-step 'ClosedNonCast' trace.
ncsSingle :: isCast e :~: False -> ClosedStep sig e e' -> ClosedNonCast sig e e'
ncsSingle eq st = NCSStep eq st NCSRefl

-- | Forget the non-cast invariant to recover 'ClosedSteps'.
ncsToSteps :: ClosedNonCast sig a b -> ClosedSteps sig a b
ncsToSteps NCSRefl = StarRefl
ncsToSteps (NCSStep _ st rest) = StarStep st (ncsToSteps rest)

-- | Concatenate two 'ClosedNonCast' traces.
ncsTrans :: ClosedNonCast sig a b -> ClosedNonCast sig b c -> ClosedNonCast sig a c
ncsTrans NCSRefl q = q
ncsTrans (NCSStep eq st rest) q = NCSStep eq st (ncsTrans rest q)

-- | Lift 'ClosedNonCast' into 'ECast' via 'SCastCong'.
liftCastNonCast :: foreach (co :: Co) -> ClosedNonCast sig a b -> ClosedSteps sig (ECast a co) (ECast b co)
liftCastNonCast _ NCSRefl = StarRefl
liftCastNonCast co (NCSStep eq st rest) = StarStep (SCastCong eq st) (liftCastNonCast co rest)

-- | Lift 'ClosedNonCast' into 'ECastR' via 'SCastRCong'.
liftCastRNonCast :: foreach (rco :: RCo) -> ClosedNonCast sig a b -> ClosedSteps sig (ECastR a rco) (ECastR b rco)
liftCastRNonCast _ NCSRefl = StarRefl
liftCastRNonCast rco (NCSStep eq st rest) = StarStep (SCastRCong eq st) (liftCastRNonCast rco rest)

-- | Weak-head normalization witness for a closed typed expression.
data NormalizesTo (sig :: Sig) (e :: Expr) where
    NormalizesTo ::
        foreach (v :: Expr) ->
        ClosedSteps sig e v ->
        ClosedValue sig v ->
        NormalizesTo sig e

-- | Weak-head normalization witness for an erased runtime term.
data RNormalizes (r :: RTerm) where
    RNormalizes ::
        foreach (rv :: RTerm) ->
        RStepsTo r rv ->
        RValue rv ->
        RNormalizes r

-- | Call-by-need normalization witness for an erased runtime term (with head-matching 'Answer').
data NeedNormalizes (r :: RTerm) where
    NeedNormalizes ::
        foreach (rv :: RTerm) ->
        RStepsTo r rv ->
        RValue rv ->
        NeedCompleteResult r rv ->
        NeedNormalizes r

-- | Canonical constructor value witness for an algebraic datatype.
data CanonicalData (sig :: Sig) (d :: Nat) (cs :: List Con) (ts :: List Ty) (e :: Expr) where
    CanonicalData ::
        forall sig d cs ts e slots.
        foreach (j :: Nat) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
        Lookup cs j (MkCon slots) ->
        ClosedSteps sig e (ECon d j ts (slotOrder slots) xs kos es) ->
        FieldsReady ELit (slotOrder slots) es ->
        CanonicalData sig d cs ts e

-- | Canonical matchability value witness.
data CanonicalMatch (sig :: Sig) (e :: Expr) where
    CanonicalMatch ::
        foreach (m :: MatchFlag) ->
        NormalizesTo sig e ->
        CanonicalMatch sig e

-- | Canonical primitive literal value witness.
data CanonicalPrim (sig :: Sig) (p :: PrimTy) (e :: Expr) where
    CanonicalPrim ::
        foreach (l :: PrimLit) ->
        litType l :~: p ->
        NormalizesTo sig e ->
        CanonicalPrim sig p e

-- | Reified weak-head normal form of a closed logical expression.
data LogicalNF (sig :: Sig) (e :: Expr) where
    NFValue ::
        forall sig e a.
        foreach (v :: Expr) ->
        ClosedSteps sig e v ->
        ClosedValue sig v ->
        HasType sig [] v a ->
        LogicalNF sig e

-- | Concatenate two multi-step reduction sequences.
stepsTrans :: ClosedSteps sig a b -> ClosedSteps sig b c -> ClosedSteps sig a c
stepsTrans StarRefl q = q
stepsTrans (StarStep s p) q = StarStep s (stepsTrans p q)

-- | One step lifted to 'ClosedSteps'.
stepsSingle :: ClosedStep sig a b -> ClosedSteps sig a b
stepsSingle s = StarStep s StarRefl

-- | Multi-step preservation for closed typed expressions.
preserveSteps ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) ->
    HasType sig [] e a ->
    ClosedSteps sig e v ->
    HasType sig [] v a
preserveSteps _ _ _ _ de StarRefl = de
preserveSteps sig ws e v de (StarStep st rest) =
    case stepTarget sig [] e st of
        Is e1 -> preserveSteps sig ws e1 v (preserve sig ws e de st) rest

-- | Multi-step preservation along a 'ClosedNonCast' trace.
preserveNcs ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) ->
    HasType sig [] e a ->
    ClosedNonCast sig e v ->
    HasType sig [] v a
preserveNcs sig ws e v de s = preserveSteps sig ws e v de (ncsToSteps s)

-- | Deterministic forward step on a reduction to a value.
stepsStepFwd :: ClosedSteps sig e v -> ClosedValue sig v -> ClosedStep sig e e' -> ClosedSteps sig e' v
stepsStepFwd StarRefl vv st = valueNoStep vv st
stepsStepFwd (StarStep st1 rest) _ st2 = case stepUnique st1 st2 of Refl -> rest

-- | Lift 'ClosedSteps' into the function position of 'EApp'.
stepsAppL :: ClosedSteps sig f f' -> ClosedNonCast sig (EApp f u) (EApp f' u)
stepsAppL StarRefl = NCSRefl
stepsAppL (StarStep s rest) = NCSStep Refl (SAppL s) (stepsAppL rest)

-- | Lift 'ClosedSteps' into the function position of 'ETApp'.
stepsTAppL :: ClosedSteps sig f f' -> ClosedNonCast sig (ETApp f t) (ETApp f' t)
stepsTAppL StarRefl = NCSRefl
stepsTAppL (StarStep s rest) = NCSStep Refl (STAppL s) (stepsTAppL rest)

-- | Lift 'ClosedSteps' into the function position of 'ECoApp'.
stepsCoAppL :: ClosedSteps sig f f' -> ClosedNonCast sig (ECoApp f co) (ECoApp f' co)
stepsCoAppL StarRefl = NCSRefl
stepsCoAppL (StarStep s rest) = NCSStep Refl (SCoAppL s) (stepsCoAppL rest)

-- | Lift 'ClosedSteps' into the function position of 'ECoAppR'.
stepsCoAppRL :: ClosedSteps sig f f' -> ClosedNonCast sig (ECoAppR f rco) (ECoAppR f' rco)
stepsCoAppRL StarRefl = NCSRefl
stepsCoAppRL (StarStep s rest) = NCSStep Refl (SCoAppLR s) (stepsCoAppRL rest)

-- | Lift 'ClosedSteps' into the scrutinee of 'ECase'.
stepsCaseScrut :: ClosedSteps sig e e' -> ClosedNonCast sig (ECase q e r alts) (ECase q e' r alts)
stepsCaseScrut StarRefl = NCSRefl
stepsCaseScrut (StarStep s rest) = NCSStep Refl (SCaseScrut s) (stepsCaseScrut rest)

-- | Lift 'ClosedSteps' into the scrutinee of 'ECaseMatch'.
stepsCaseMatchScrut :: ClosedSteps sig e e' -> ClosedNonCast sig (ECaseMatch e r m u) (ECaseMatch e' r m u)
stepsCaseMatchScrut StarRefl = NCSRefl
stepsCaseMatchScrut (StarStep s rest) = NCSStep Refl (SCaseMatchScrut s) (stepsCaseMatchScrut rest)

-- | Lift 'ClosedSteps' into the scrutinee of 'ECaseLit'.
stepsCaseLitScrut :: ClosedSteps sig e e' -> ClosedNonCast sig (ECaseLit e r ks arms def) (ECaseLit e' r ks arms def)
stepsCaseLitScrut StarRefl = NCSRefl
stepsCaseLitScrut (StarStep s rest) = NCSStep Refl (SCaseLitScrut s) (stepsCaseLitScrut rest)

-- | Result of stepping the scrutinee of 'ECaseR' while accumulating 'CoStep' coercions.
data CaseRScrutSteps (sig :: Sig) (q :: Ty) (i :: Ty) (e :: Expr) (v :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) where
    CaseRScrutSteps ::
        foreach (co' :: Co) ->
        CoHas sig [] co' i (reflect v) ->
        ClosedNonCast sig (ECaseR q i e co r alts) (ECaseR q i v co' r alts) ->
        CaseRScrutSteps sig q i e v co r alts

-- | Lift 'ClosedSteps' into the scrutinee of 'ECaseR'.
stepsCaseRScrut ::
    foreach (sig :: Sig) (q :: Ty) (i :: Ty) (e :: Expr) (v :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    WfSig sig ->
    HasType sig [] e a ->
    CoHas sig [] co i (reflect e) ->
    ClosedSteps sig e v ->
    CaseRScrutSteps sig q i e v co r alts
stepsCaseRScrut _ _ _ _ _ co _ _ _ _ hco StarRefl = CaseRScrutSteps co hco NCSRefl
stepsCaseRScrut sig q i e v co r alts ws de hco (StarStep st rest) =
    case stepTarget sig [] e st of
        Is e1 -> case stepReflect e st of
            Refl ->
                let de1 = preserve sig ws e de st
                 in case stepsCaseRScrut
                        sig
                        q
                        i
                        e1
                        v
                        (CoTrans co (CoStep e e1))
                        r
                        alts
                        ws
                        de1
                        (CTrans hco (CStep st de1 de))
                        rest of
                        CaseRScrutSteps co' hco' stepsRest ->
                            CaseRScrutSteps co' hco' (NCSStep Refl (SCaseRScrut st) stepsRest)

-- | Generic lift of a sequence of 'FieldStep's on constructor fields.
type FieldSteps :: Sig -> List SlotTag -> List Expr -> List Expr -> Type
data FieldSteps sig ord es es' where
    FSRefl :: FieldSteps sig ord es es
    FSStep :: FieldStep ELit (PrimFieldReduction sig []) ord es es1 -> FieldSteps sig ord es1 es' -> FieldSteps sig ord es es'

-- | Convert 'FieldSteps' into 'ClosedNonCast' on 'ECon'.
fieldStepsToCon ::
    FieldSteps sig ord es es' ->
    ClosedNonCast sig (ECon d i ts ord xs kos es) (ECon d i ts ord xs kos es')
fieldStepsToCon FSRefl = NCSRefl
fieldStepsToCon (FSStep fs rest) = NCSStep Refl (SConField fs) (fieldStepsToCon rest)

-- | Concatenate two 'FieldSteps'.
fieldStepsTrans :: FieldSteps sig ord a b -> FieldSteps sig ord b c -> FieldSteps sig ord a c
fieldStepsTrans FSRefl q = q
fieldStepsTrans (FSStep s p) q = FSStep s (fieldStepsTrans p q)

-- | Lift 'FieldSteps' past an erased slot tag.
fieldStepsErased :: ErasedSlot t -> FieldSteps sig ord es es' -> FieldSteps sig (t : ord) es es'
fieldStepsErased _ FSRefl = FSRefl
fieldStepsErased er (FSStep s rest) = FSStep (FieldPastErased er s) (fieldStepsErased er rest)

-- | Lift 'FieldSteps' past a lazy slot tag.
fieldStepsLazy :: LazySlot t -> FieldSteps sig ord es es' -> FieldSteps sig (t : ord) (e : es) (e : es')
fieldStepsLazy _ FSRefl = FSRefl
fieldStepsLazy lz (FSStep s rest) = FSStep (FieldPastLazy lz s) (fieldStepsLazy lz rest)

-- | Lift 'FieldSteps' past an already-ready primitive literal field.
fieldStepsPrim :: FieldSteps sig ord es es' -> FieldSteps sig (TagPrim : ord) (ELit l : es) (ELit l : es')
fieldStepsPrim FSRefl = FSRefl
fieldStepsPrim (FSStep s rest) = FSStep (FieldPastPrim s) (fieldStepsPrim rest)

-- | Lift 'ClosedSteps' on the head primitive field into 'FieldSteps'.
fieldStepsHere :: ClosedSteps sig x y -> FieldSteps sig (TagPrim : ord) (x : es) (y : es)
fieldStepsHere StarRefl = FSRefl
fieldStepsHere (StarStep s rest) = FSStep (FieldHere (FieldReduces s)) (fieldStepsHere rest)

-- | One 'FieldSteps' dropping an observed cast on a primitive literal field.
fieldStepsDropCast ::
    RCoHas sig [] r0 (TPrim (litType l)) (TPrim (litType l)) ->
    FieldSteps sig (TagPrim : ord) (ECastR (ELit l) r0 : es) (ELit l : es)
fieldStepsDropCast hrco = FSStep (FieldHere (FieldDropsCast hrco)) FSRefl

-- | 'kpushEs' preserves 'FieldsReady ELit'.
readyKpushEs ::
    foreach (slots :: List Slot) (c :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    SlotsOk sig [] slots xs kos es slotEnv ->
    FieldsReady ELit (slotOrder slots) es ->
    FieldsReady ELit (slotOrder slots) (kpushEs slots c xs kos es)
readyKpushEs [] _ [] [] [] SlotsNil ReadyEnd = ReadyEnd
readyKpushEs (SEx KType : slots) c (x : xs) kos es (SlotsEx _ ok) rdy = case rdy of
    ReadyErased EraseTy r -> ReadyErased EraseTy (readyKpushEs slots (CoInst c (CoRefl x)) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SEx (KUnboxed _) : slots) c (x : xs) kos es (SlotsEx _ ok) rdy = case rdy of
    ReadyErased EraseTy r -> ReadyErased EraseTy (readyKpushEs slots (CoInst c (CoRefl x)) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SEx (KTy _) : slots) c (x : xs) kos es (SlotsEx _ ok) rdy = case rdy of
    ReadyErased EraseTyK r -> ReadyErased EraseTyK (readyKpushEs slots (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c))))) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SEx (KFun _ _ _) : slots) c (x : xs) kos es (SlotsEx _ ok) rdy = case rdy of
    ReadyErased EraseTyArr r -> ReadyErased EraseTyArr (readyKpushEs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SEx (KCoFun _ _ _) : slots) c (x : xs) kos es (SlotsEx _ ok) rdy = case rdy of
    ReadyErased EraseTyArr r -> ReadyErased EraseTyArr (readyKpushEs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SEq _ : slots) c xs (ko : kos) es (SlotsEq _ ok) rdy = case rdy of
    ReadyErased EraseCo r -> ReadyErased EraseCo (readyKpushEs slots (kpushNextEq c ko) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SEqR _ : slots) c xs (_ : kos) es (SlotsEqR _ ok) rdy = case rdy of
    ReadyErased EraseCo r -> ReadyErased EraseCo (readyKpushEs slots (CoCod (CoCod c)) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SSizeOrd _ _ _ _ : slots) c xs (_ : kos) es (SlotsSizeOrd _ ok) rdy = case rdy of
    ReadyErased EraseCo r -> ReadyErased EraseCo (readyKpushEs slots (CoSizeArrCod c) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SPrimField _ : slots) c xs kos (_ : es) (SlotsPrim _ ok) rdy = case rdy of
    ReadyPrim r -> ReadyPrim (readyKpushEs slots c xs kos es ok r)
    ReadyErased er _ -> case er of {}
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SField _ _ : slots) c xs kos (e : es) (SlotsField _ ok) rdy = case rdy of
    ReadyLazy LazyTm r -> ReadyLazy LazyTm (readyKpushEs slots (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es ok r)
    ReadyErased er _ -> case er of {}

-- | 'pushEsOrdR' preserves 'FieldsReady ELit'.
readyPushEsOrdR ::
    foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    FieldsReady ELit ord es ->
    FieldsReady ELit ord (pushEsOrdR ord j rco xs k kos es kos0 es0)
readyPushEsOrdR [] _ _ _ _ _ _ _ _ ReadyEnd = ReadyEnd
readyPushEsOrdR (_ : ord) j rco xs k kos es kos0 es0 (ReadyErased er r) = case er of
    EraseTy -> ReadyErased EraseTy (readyPushEsOrdR ord j rco xs k kos es kos0 es0 r)
    EraseTyK -> ReadyErased EraseTyK (readyPushEsOrdR ord j rco xs (Succ k) kos es kos0 es0 r)
    EraseTyArr -> ReadyErased EraseTyArr (readyPushEsOrdR ord j rco xs (Succ k) kos es kos0 es0 r)
    EraseCo -> case kos of
        [] -> ReadyErased EraseCo (readyPushEsOrdR ord j rco xs (Succ (Succ k)) [] es kos0 es0 r)
        _ : kos' -> ReadyErased EraseCo (readyPushEsOrdR ord j rco xs (Succ (Succ k)) kos' es kos0 es0 r)
readyPushEsOrdR (_ : ord) j rco xs k kos (_ : es) kos0 es0 (ReadyLazy lz r) = case lz of
    LazyTm -> ReadyLazy LazyTm (readyPushEsOrdR ord j rco xs (Succ k) kos es kos0 es0 r)
readyPushEsOrdR (_ : ord) j rco xs k kos (_ : es) kos0 es0 (ReadyPrim r) =
    ReadyPrim (readyPushEsOrdR ord j rco xs (Succ k) kos es kos0 es0 r)

--------------------------------------------------------------------------------
-- Section 2: Non-recursive Level-0 semantic combinators and CastClosed
--------------------------------------------------------------------------------

-- | Predicate-level equality witness on @(Expr -> Type)@.
type PredEq :: (Expr -> Type) -> (Expr -> Type) -> Type
data PredEq p q where
    PredRefl :: PredEq p p

-- | Closure of a predicate on closed expressions under nominal and representational casts.
type CastClosed :: Sig -> (Expr -> Type) -> Type
data CastClosed sig p where
    CastClosed ::
        ( forall (e :: Expr) (co :: Co) (t1 :: Ty) (t2 :: Ty).
          Is e ->
          Is co ->
          HasType sig [] e t1 ->
          CoHas sig [] co t1 t2 ->
          HasType sig [] (ECast e co) t2 ->
          p e ->
          p (ECast e co)
        ) ->
        ( forall (e :: Expr) (rco :: RCo) (t1 :: Ty) (t2 :: Ty).
          Is e ->
          Is rco ->
          HasType sig [] e t1 ->
          RCoHas sig [] rco t1 t2 ->
          HasType sig [] (ECastR e rco) t2 ->
          p e ->
          p (ECastR e rco)
        ) ->
        CastClosed sig p

-- | Value witness for 'SKMatch' (bare 'EMatch' or cast 'CRVMatch').
type MatchVal :: Sig -> Expr -> Type
data MatchVal sig e where
    MVBare :: Is m -> ClosedSteps sig e (EMatch m) -> MatchVal sig e
    MVCast :: Is m -> Is r0 -> ClosedSteps sig e (ECastR (EMatch m) r0) -> MatchVal sig e

-- | Level-0 semantic predicate for 'SKMatch'.
type RedMatch sig = MatchVal sig

-- | Value witness for 'SKMult' (bare 'EMult*' or cast 'CRVMult*').
type MultVal :: Sig -> Expr -> Type
data MultVal sig e where
    MLVOneBare :: ClosedSteps sig e EMultOne -> MultVal sig e
    MLVOneCast :: Is r0 -> ClosedSteps sig e (ECastR EMultOne r0) -> MultVal sig e
    MLVManyBare :: ClosedSteps sig e EMultMany -> MultVal sig e
    MLVManyCast :: Is r0 -> ClosedSteps sig e (ECastR EMultMany r0) -> MultVal sig e
    MLVMulBare :: Is p -> Is q -> ClosedSteps sig e (EMultMul p q) -> MultVal sig e
    MLVMulCast :: Is p -> Is q -> Is r0 -> ClosedSteps sig e (ECastR (EMultMul p q) r0) -> MultVal sig e

-- | Level-0 semantic predicate for 'SKMult'.
type RedMult sig = MultVal sig

-- | Value witness for 'SKPrim' (bare 'ELit' or cast 'CRVLit').
type PrimVal :: Sig -> PrimTy -> Expr -> Type
data PrimVal sig p e where
    PVBare :: Is l -> litType l :~: p -> ClosedSteps sig e (ELit l) -> PrimVal sig p e
    PVCast :: Is l -> Is r0 -> litType l :~: p -> ClosedSteps sig e (ECastR (ELit l) r0) -> PrimVal sig p e

-- | Level-0 semantic predicate for 'SKPrim'.
type RedPrim sig p = PrimVal sig p

-- | Value witness for 'SKArr' pointing to the underlying bare lambda.
type ArrVal :: Sig -> Expr -> Expr -> Type
data ArrVal sig e lam where
    AVBareLam :: Is tm -> Is mp -> Is a -> Is b -> ClosedSteps sig e (ELam tm mp a b) -> ArrVal sig e (ELam tm mp a b)
    AVBareLamR :: Is tm -> Is vis -> Is mp -> Is a -> Is b -> ClosedSteps sig e (ELamR tm vis mp a b) -> ArrVal sig e (ELamR tm vis mp a b)
    AVCastLam :: Is tm -> Is mp -> Is a -> Is b -> Is r0 -> ClosedSteps sig e (ECastR (ELam tm mp a b) r0) -> ArrVal sig e (ELam tm mp a b)
    AVCastLamR :: Is tm -> Is vis -> Is mp -> Is a -> Is b -> Is r0 -> ClosedSteps sig e (ECastR (ELamR tm vis mp a b) r0) -> ArrVal sig e (ELamR tm vis mp a b)

-- | Non-recursive Level-0 semantic predicate for 'SKArr'.
type RedArr :: Sig -> (Expr -> Type) -> (Expr -> Type) -> Expr -> Type
data RedArr sig pa pb e where
    RedArr ::
        Is lam ->
        ArrVal sig e lam ->
        (forall (u :: Expr) (res :: Ty). Is u -> HasType sig [] (EApp lam u) res -> pa u -> pb (EApp lam u)) ->
        RedArr sig pa pb e

-- | Value witness for 'SKBox' pointing to the underlying bare index-type lambda.
type BoxVal :: Sig -> Expr -> Expr -> Type
data BoxVal sig e lam where
    BVBare :: Is tm -> Is a -> Is b -> ClosedSteps sig e (ETLam tm (KTy a) b) -> BoxVal sig e (ETLam tm (KTy a) b)
    BVCast :: Is tm -> Is a -> Is b -> Is r0 -> ClosedSteps sig e (ECastR (ETLam tm (KTy a) b) r0) -> BoxVal sig e (ETLam tm (KTy a) b)

-- | Non-recursive Level-0 semantic predicate for 'SKBox'.
type RedBox :: Sig -> (Expr -> Type) -> Expr -> Type
data RedBox sig pb e where
    RedBox ::
        Is lam ->
        BoxVal sig e lam ->
        (forall (t :: Ty) (res :: Ty). Is t -> HasType sig [] (ETApp lam t) res -> pb (ETApp lam t)) ->
        RedBox sig pb e

-- | Value witness for 'SKCoArr' pointing to the underlying bare coercion lambda.
type CoArrVal :: Sig -> Expr -> Expr -> Type
data CoArrVal sig e lam where
    CAVBare :: Is t1 -> Is t2 -> Is b -> ClosedSteps sig e (ECoLam t1 t2 b) -> CoArrVal sig e (ECoLam t1 t2 b)
    CAVCast :: Is t1 -> Is t2 -> Is b -> Is r0 -> ClosedSteps sig e (ECastR (ECoLam t1 t2 b) r0) -> CoArrVal sig e (ECoLam t1 t2 b)

-- | Non-recursive Level-0 semantic predicate for 'SKCoArr'.
type RedCoArr :: Sig -> (Expr -> Type) -> Expr -> Type
data RedCoArr sig pb e where
    RedCoArr ::
        Is lam ->
        CoArrVal sig e lam ->
        (forall (co :: Co) (res :: Ty). Is co -> HasType sig [] (ECoApp lam co) res -> pb (ECoApp lam co)) ->
        RedCoArr sig pb e

-- | Value witness for 'SKCoArrR' pointing to the underlying bare representational coercion lambda.
type CoArrRVal :: Sig -> Expr -> Expr -> Type
data CoArrRVal sig e lam where
    CARBare :: Is t1 -> Is t2 -> Is b -> ClosedSteps sig e (ECoLamR t1 t2 b) -> CoArrRVal sig e (ECoLamR t1 t2 b)
    CARCast :: Is t1 -> Is t2 -> Is b -> Is r0 -> ClosedSteps sig e (ECastR (ECoLamR t1 t2 b) r0) -> CoArrRVal sig e (ECoLamR t1 t2 b)

-- | Non-recursive Level-0 semantic predicate for 'SKCoArrR'.
type RedCoArrR :: Sig -> (Expr -> Type) -> Expr -> Type
data RedCoArrR sig pb e where
    RedCoArrR ::
        Is lam ->
        CoArrRVal sig e lam ->
        (forall (rco :: RCo) (res :: Ty). Is rco -> HasType sig [] (ECoAppR lam rco) res -> pb (ECoAppR lam rco)) ->
        RedCoArrR sig pb e

-- | A zero- or one-layer cast wrapper around an expression.
data CastStack
    = CSNone
    | CSNom Co
    | CSRep RCo
    deriving (Eq, Show)

-- | Apply a 'CastStack' to an expression.
wrapCS :: CastStack -> Expr -> Expr
wrapCS CSNone e = e
wrapCS (CSNom c) e = ECast e c
wrapCS (CSRep r) e = ECastR e r

-- | A non-empty single-layer outer cast wrapper.
data OuterCast
    = OCNom Co
    | OCRep RCo
    deriving (Eq, Show)

-- | Apply an 'OuterCast' to an expression.
wrapOC :: OuterCast -> Expr -> Expr
wrapOC (OCNom c) e = ECast e c
wrapOC (OCRep r) e = ECastR e r

-- | Non-constructor bare values whose casts downgrade to 'VCastR' without pushing.
type NonConBare :: Expr -> Type
data NonConBare v where
    NCBMatch :: Is m -> NonConBare (EMatch m)
    NCBMultOne :: NonConBare EMultOne
    NCBMultMany :: NonConBare EMultMany
    NCBMultMul :: Is p -> Is q -> NonConBare (EMultMul p q)
    NCBLit :: Is l -> NonConBare (ELit l)
    NCBLam :: Is tm -> Is mp -> Is a -> Is b -> NonConBare (ELam tm mp a b)
    NCBLamR :: Is tm -> Is vis -> Is mp -> Is a -> Is b -> NonConBare (ELamR tm vis mp a b)
    NCBTLam :: Is tm -> Is k -> Is b -> NonConBare (ETLam tm k b)
    NCBCoLam :: Is t1 -> Is t2 -> Is b -> NonConBare (ECoLam t1 t2 b)
    NCBCoLamR :: Is t1 -> Is t2 -> Is b -> NonConBare (ECoLamR t1 t2 b)

-- | A target expression that is either a bare non-constructor value or a representational cast of one.
type NonConTarget :: Expr -> Expr -> Type
data NonConTarget target v where
    NCTBare :: NonConBare v -> NonConTarget v v
    NCTCast :: Is r0 -> NonConBare v -> NonConTarget (ECastR v r0) v

-- | Result of fusing an outer cast with a trace to a non-constructor value.
type CastToRep :: Sig -> Expr -> Expr -> Type
data CastToRep sig e v where
    CastToRep :: Is r' -> ClosedSteps sig e (ECastR v r') -> CastToRep sig e v

-- | A constructor expression can never step to a non-constructor value or cast of one.
conNeverReachesNonCon ::
    ClosedSteps sig (ECon d j ts ord xs kos es) target ->
    NonConTarget target v ->
    a
conNeverReachesNonCon StarRefl (NCTBare ncb) = case ncb of {}
conNeverReachesNonCon (StarStep (SConField _) rest) nct = conNeverReachesNonCon rest nct

-- | Step a bare non-constructor value under an 'OuterCast' to @ECastR v r'@.
castStepBare :: foreach (oc :: OuterCast) -> NonConBare v -> CastToRep sig (wrapOC oc v) v
castStepBare (OCNom c) (NCBMatch _) = CastToRep (Is (RCoSub c)) (stepsSingle SCastMatch)
castStepBare (OCNom c) NCBMultOne = CastToRep (Is (RCoSub c)) (stepsSingle SCastMultOne)
castStepBare (OCNom c) NCBMultMany = CastToRep (Is (RCoSub c)) (stepsSingle SCastMultMany)
castStepBare (OCNom c) (NCBMultMul _ _) = CastToRep (Is (RCoSub c)) (stepsSingle SCastMultMul)
castStepBare (OCNom c) (NCBLit _) = CastToRep (Is (RCoSub c)) (stepsSingle SCastLit)
castStepBare (OCNom c) (NCBLam _ _ _ _) = CastToRep (Is (RCoSub c)) (stepsSingle (SCastLam LVLam))
castStepBare (OCNom c) (NCBLamR _ _ _ _ _) = CastToRep (Is (RCoSub c)) (stepsSingle (SCastLam LVLamR))
castStepBare (OCNom c) (NCBTLam _ _ _) = CastToRep (Is (RCoSub c)) (stepsSingle (SCastLam LVTLam))
castStepBare (OCNom c) (NCBCoLam _ _ _) = CastToRep (Is (RCoSub c)) (stepsSingle (SCastLam LVCoLam))
castStepBare (OCNom c) (NCBCoLamR _ _ _) = CastToRep (Is (RCoSub c)) (stepsSingle (SCastLam LVCoLamR))
castStepBare (OCRep r) _ = CastToRep (Is r) StarRefl

-- | Replace any leading 'CastStack' with an 'OuterCast' on a trace to a non-constructor value.
replaceCastStack ::
    foreach (sig :: Sig) (e :: Expr) (cs1 :: CastStack) (oc2 :: OuterCast) ->
    ClosedSteps sig (wrapCS cs1 e) target ->
    NonConTarget target v ->
    CastToRep sig (wrapOC oc2 e) v
replaceCastStack _ _ CSNone oc2 StarRefl (NCTBare ncb) = castStepBare oc2 ncb
replaceCastStack _ _ CSNone (OCNom c2) StarRefl (NCTCast (Is r0) _) =
    CastToRep (Is (RCoTrans r0 (RCoSub c2))) (stepsSingle SCastNomR)
replaceCastStack _ _ CSNone (OCRep r2) StarRefl (NCTCast (Is r0) _) =
    CastToRep (Is (RCoTrans r0 r2)) (stepsSingle SCastRTrans)
replaceCastStack _ _ (CSNom _) _ StarRefl (NCTBare ncb) = case ncb of {}
replaceCastStack _ _ (CSRep _) _ StarRefl (NCTBare ncb) = case ncb of {}
replaceCastStack _ _ (CSRep _) oc2 StarRefl (NCTCast _ ncb) = castStepBare oc2 ncb
replaceCastStack sig e CSNone oc2 (StarStep s rest) nct = case castView e of
    NotCast eq -> case stepTarget sig [] e s of
        Is e1 -> case oc2 of
            OCNom c2 -> case replaceCastStack sig e1 CSNone (OCNom c2) rest nct of
                CastToRep ir st' -> CastToRep ir (StarStep (SCastCong eq s) st')
            OCRep r2 -> case replaceCastStack sig e1 CSNone (OCRep r2) rest nct of
                CastToRep ir st' -> CastToRep ir (StarStep (SCastRCong eq s) st')
    IsNomCast e0 c0 -> case oc2 of
        OCNom c2 -> case replaceNomStep sig e0 c0 (OCNom (CoTrans c0 c2)) s rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastTrans st')
        OCRep r2 -> case replaceNomStep sig e0 c0 (OCRep (RCoTrans (RCoSub c0) r2)) s rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastRNom st')
    IsRepCast e0 r0 -> case oc2 of
        OCNom c2 -> case replaceRepStep sig e0 r0 (OCRep (RCoTrans r0 (RCoSub c2))) s rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastNomR st')
        OCRep r2 -> case replaceRepStep sig e0 r0 (OCRep (RCoTrans r0 r2)) s rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastRTrans st')
replaceCastStack sig e (CSNom c0) oc2 (StarStep s rest) nct = replaceNomStep sig e c0 oc2 s rest nct
replaceCastStack sig e (CSRep r0) oc2 (StarStep s rest) nct = replaceRepStep sig e r0 oc2 s rest nct

-- | Step case of 'replaceCastStack' when the source trace begins at @ECast e c0@.
replaceNomStep ::
    foreach (sig :: Sig) (e :: Expr) (c0 :: Co) (oc2 :: OuterCast) ->
    Step sig [] (ECast e c0) e1 ->
    ClosedSteps sig e1 target ->
    NonConTarget target v ->
    CastToRep sig (wrapOC oc2 e) v
replaceNomStep sig e c0 oc2 (SCastCong eq0 s0) rest nct = case stepTarget sig [] e s0 of
    Is e' -> case oc2 of
        OCNom c2 -> case replaceCastStack sig e' (CSNom c0) (OCNom c2) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep (SCastCong eq0 s0) st')
        OCRep r2 -> case replaceCastStack sig e' (CSNom c0) (OCRep r2) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep (SCastRCong eq0 s0) st')
replaceNomStep sig e c0 oc2 SCastTrans rest nct = case e of
    ECast e0 c1 -> case oc2 of
        OCNom c2 -> case replaceCastStack sig e0 (CSNom (CoTrans c1 c0)) (OCNom (CoTrans c1 c2)) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastTrans st')
        OCRep r2 -> case replaceCastStack sig e0 (CSNom (CoTrans c1 c0)) (OCRep (RCoTrans (RCoSub c1) r2)) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastRNom st')
replaceNomStep sig e c0 oc2 SCastNomR rest nct = case e of
    ECastR e0 r1 -> case oc2 of
        OCNom c2 -> case replaceCastStack sig e0 (CSRep (RCoTrans r1 (RCoSub c0))) (OCRep (RCoTrans r1 (RCoSub c2))) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastNomR st')
        OCRep r2 -> case replaceCastStack sig e0 (CSRep (RCoTrans r1 (RCoSub c0))) (OCRep (RCoTrans r1 r2)) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastRTrans st')
replaceNomStep _ _ _ _ SCastMatch StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ oc2 SCastMatch StarRefl (NCTCast _ ncb) = castStepBare oc2 ncb
replaceNomStep _ _ _ _ SCastMatch (StarStep sBad _) _ = valueNoStep (VCastR CRVMatch) sBad
replaceNomStep _ _ _ _ SCastMultOne StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ oc2 SCastMultOne StarRefl (NCTCast _ ncb) = castStepBare oc2 ncb
replaceNomStep _ _ _ _ SCastMultOne (StarStep sBad _) _ = valueNoStep (VCastR CRVMultOne) sBad
replaceNomStep _ _ _ _ SCastMultMany StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ oc2 SCastMultMany StarRefl (NCTCast _ ncb) = castStepBare oc2 ncb
replaceNomStep _ _ _ _ SCastMultMany (StarStep sBad _) _ = valueNoStep (VCastR CRVMultMany) sBad
replaceNomStep _ _ _ _ SCastMultMul StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ oc2 SCastMultMul StarRefl (NCTCast _ ncb) = castStepBare oc2 ncb
replaceNomStep _ _ _ _ SCastMultMul (StarStep sBad _) _ = valueNoStep (VCastR CRVMultMul) sBad
replaceNomStep _ _ _ _ SCastSize0 StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ SCastSize0 StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ SCastSize0 (StarStep sBad _) _ = valueNoStep (VCastR CRVSize0) sBad
replaceNomStep _ _ _ _ SCastSizeUp StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ SCastSizeUp StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ SCastSizeUp (StarStep sBad _) _ = valueNoStep (VCastR CRVSizeUp) sBad
replaceNomStep _ _ _ _ SCastSizeMax StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ SCastSizeMax StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ SCastSizeMax (StarStep sBad _) _ = valueNoStep (VCastR CRVSizeMax) sBad
replaceNomStep _ _ _ _ SCastSizeFin StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ SCastSizeFin StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ SCastSizeFin (StarStep sBad _) _ = valueNoStep (VCastR CRVSizeFin) sBad
replaceNomStep _ _ _ _ SCastSizeInfty StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ SCastSizeInfty StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ SCastSizeInfty (StarStep sBad _) _ = valueNoStep (VCastR CRVSizeInfty) sBad
replaceNomStep _ _ _ _ SCastDelay StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ SCastDelay StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ SCastDelay (StarStep sBad _) _ = valueNoStep (VCastR CRVDelay) sBad
replaceNomStep _ _ _ _ (SCastCoerceSize _ _) StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ (SCastCoerceSize _ _) StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ (SCastCoerceSize eqA vv) (StarStep sBad _) _ = valueNoStep (VCastR (CRVCoerceSize eqA vv)) sBad
replaceNomStep _ _ _ _ SCastLit StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ oc2 SCastLit StarRefl (NCTCast _ ncb) = castStepBare oc2 ncb
replaceNomStep _ _ _ _ SCastLit (StarStep sBad _) _ = valueNoStep (VCastR CRVLit) sBad
replaceNomStep _ _ _ _ (SCastLam _) StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ oc2 (SCastLam _) StarRefl (NCTCast _ ncb) = castStepBare oc2 ncb
replaceNomStep _ _ _ _ (SCastLam lv) (StarStep sBad _) _ = valueNoStep (VCastR (CRVLam lv)) sBad
replaceNomStep _ _ _ _ (SCastPack _) StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ (SCastPack _) StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ (SCastPack vp) (StarStep sBad _) _ = valueNoStep (VCastR (CRVPack vp)) sBad
replaceNomStep _ _ _ _ (SCastSubMult _ _) StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ (SCastSubMult _ _) StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ (SCastSubMult eqA vv) (StarStep sBad _) _ = valueNoStep (VCastR (CRVSubMult eqA vv)) sBad
replaceNomStep _ _ _ _ (SCastCon _ _ _) StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ (SCastCon _ _ _) StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ (SCastCon ready hco eqSp) (StarStep sBad _) _ = valueNoStep (VCastR (CRVCast ready (RCSub hco) eqSp)) sBad
replaceNomStep _ _ _ _ (SPush _ _ _ _ _) rest nct = conNeverReachesNonCon rest nct

-- | Step case of 'replaceCastStack' when the source trace begins at @ECastR e r0@.
replaceRepStep ::
    foreach (sig :: Sig) (e :: Expr) (r0 :: RCo) (oc2 :: OuterCast) ->
    Step sig [] (ECastR e r0) e1 ->
    ClosedSteps sig e1 target ->
    NonConTarget target v ->
    CastToRep sig (wrapOC oc2 e) v
replaceRepStep sig e r0 oc2 (SCastRCong eq0 s0) rest nct = case stepTarget sig [] e s0 of
    Is e' -> case oc2 of
        OCNom c2 -> case replaceCastStack sig e' (CSRep r0) (OCNom c2) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep (SCastCong eq0 s0) st')
        OCRep r2 -> case replaceCastStack sig e' (CSRep r0) (OCRep r2) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep (SCastRCong eq0 s0) st')
replaceRepStep sig e r0 oc2 SCastRNom rest nct = case e of
    ECast e0 c1 -> case oc2 of
        OCNom c2 -> case replaceCastStack sig e0 (CSRep (RCoTrans (RCoSub c1) r0)) (OCNom (CoTrans c1 c2)) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastTrans st')
        OCRep r2 -> case replaceCastStack sig e0 (CSRep (RCoTrans (RCoSub c1) r0)) (OCRep (RCoTrans (RCoSub c1) r2)) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastRNom st')
replaceRepStep sig e r0 oc2 SCastRTrans rest nct = case e of
    ECastR e0 r1 -> case oc2 of
        OCNom c2 -> case replaceCastStack sig e0 (CSRep (RCoTrans r1 r0)) (OCRep (RCoTrans r1 (RCoSub c2))) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastNomR st')
        OCRep r2 -> case replaceCastStack sig e0 (CSRep (RCoTrans r1 r0)) (OCRep (RCoTrans r1 r2)) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastRTrans st')
replaceRepStep _ _ _ _ (SPushRCon _ _ _) rest nct = conNeverReachesNonCon rest nct

-- | Zero-premise cast closure for 'RedMatch'.
castClosedMatch :: foreach (sig :: Sig) -> CastClosed sig (RedMatch sig)
castClosedMatch sig =
    CastClosed
        ( \(Is e) (Is co) _ _ _ mv -> case mv of
            MVBare im st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTBare (NCBMatch im)) of
                CastToRep ir st' -> MVCast im ir st'
            MVCast im ir0 st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTCast ir0 (NCBMatch im)) of
                CastToRep ir st' -> MVCast im ir st'
        )
        ( \(Is e) (Is rco) _ _ _ mv -> case mv of
            MVBare im st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTBare (NCBMatch im)) of
                CastToRep ir st' -> MVCast im ir st'
            MVCast im ir0 st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTCast ir0 (NCBMatch im)) of
                CastToRep ir st' -> MVCast im ir st'
        )

-- | Zero-premise cast closure for 'RedMult'.
castClosedMult :: foreach (sig :: Sig) -> CastClosed sig (RedMult sig)
castClosedMult sig =
    CastClosed
        ( \(Is e) (Is co) _ _ _ mv -> case mv of
            MLVOneBare st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTBare NCBMultOne) of
                CastToRep ir st' -> MLVOneCast ir st'
            MLVOneCast ir0 st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTCast ir0 NCBMultOne) of
                CastToRep ir st' -> MLVOneCast ir st'
            MLVManyBare st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTBare NCBMultMany) of
                CastToRep ir st' -> MLVManyCast ir st'
            MLVManyCast ir0 st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTCast ir0 NCBMultMany) of
                CastToRep ir st' -> MLVManyCast ir st'
            MLVMulBare ip iq st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTBare (NCBMultMul ip iq)) of
                CastToRep ir st' -> MLVMulCast ip iq ir st'
            MLVMulCast ip iq ir0 st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTCast ir0 (NCBMultMul ip iq)) of
                CastToRep ir st' -> MLVMulCast ip iq ir st'
        )
        ( \(Is e) (Is rco) _ _ _ mv -> case mv of
            MLVOneBare st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTBare NCBMultOne) of
                CastToRep ir st' -> MLVOneCast ir st'
            MLVOneCast ir0 st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTCast ir0 NCBMultOne) of
                CastToRep ir st' -> MLVOneCast ir st'
            MLVManyBare st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTBare NCBMultMany) of
                CastToRep ir st' -> MLVManyCast ir st'
            MLVManyCast ir0 st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTCast ir0 NCBMultMany) of
                CastToRep ir st' -> MLVManyCast ir st'
            MLVMulBare ip iq st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTBare (NCBMultMul ip iq)) of
                CastToRep ir st' -> MLVMulCast ip iq ir st'
            MLVMulCast ip iq ir0 st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTCast ir0 (NCBMultMul ip iq)) of
                CastToRep ir st' -> MLVMulCast ip iq ir st'
        )

-- | Zero-premise cast closure for 'RedPrim'.
castClosedPrim :: foreach (sig :: Sig) -> CastClosed sig (RedPrim sig p)
castClosedPrim sig =
    CastClosed
        ( \(Is e) (Is co) _ _ _ pv -> case pv of
            PVBare il eq st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTBare (NCBLit il)) of
                CastToRep ir st' -> PVCast il ir eq st'
            PVCast il ir0 eq st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTCast ir0 (NCBLit il)) of
                CastToRep ir st' -> PVCast il ir eq st'
        )
        ( \(Is e) (Is rco) _ _ _ pv -> case pv of
            PVBare il eq st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTBare (NCBLit il)) of
                CastToRep ir st' -> PVCast il ir eq st'
            PVCast il ir0 eq st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTCast ir0 (NCBLit il)) of
                CastToRep ir st' -> PVCast il ir eq st'
        )

-- | Zero-premise cast closure for 'RedArr'.
castClosedArr :: foreach (sig :: Sig) -> CastClosed sig (RedArr sig pa pb)
castClosedArr sig =
    CastClosed
        ( \(Is e) (Is co) _ _ _ (RedArr lam av fn) ->
            RedArr
                lam
                ( case av of
                    AVBareLam itm imp ia ib st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTBare (NCBLam itm imp ia ib)) of
                        CastToRep ir st' -> AVCastLam itm imp ia ib ir st'
                    AVBareLamR itm ivis imp ia ib st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTBare (NCBLamR itm ivis imp ia ib)) of
                        CastToRep ir st' -> AVCastLamR itm ivis imp ia ib ir st'
                    AVCastLam itm imp ia ib ir0 st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTCast ir0 (NCBLam itm imp ia ib)) of
                        CastToRep ir st' -> AVCastLam itm imp ia ib ir st'
                    AVCastLamR itm ivis imp ia ib ir0 st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTCast ir0 (NCBLamR itm ivis imp ia ib)) of
                        CastToRep ir st' -> AVCastLamR itm ivis imp ia ib ir st'
                )
                fn
        )
        ( \(Is e) (Is rco) _ _ _ (RedArr lam av fn) ->
            RedArr
                lam
                ( case av of
                    AVBareLam itm imp ia ib st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTBare (NCBLam itm imp ia ib)) of
                        CastToRep ir st' -> AVCastLam itm imp ia ib ir st'
                    AVBareLamR itm ivis imp ia ib st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTBare (NCBLamR itm ivis imp ia ib)) of
                        CastToRep ir st' -> AVCastLamR itm ivis imp ia ib ir st'
                    AVCastLam itm imp ia ib ir0 st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTCast ir0 (NCBLam itm imp ia ib)) of
                        CastToRep ir st' -> AVCastLam itm imp ia ib ir st'
                    AVCastLamR itm ivis imp ia ib ir0 st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTCast ir0 (NCBLamR itm ivis imp ia ib)) of
                        CastToRep ir st' -> AVCastLamR itm ivis imp ia ib ir st'
                )
                fn
        )

-- | Zero-premise cast closure for 'RedBox'.
castClosedBox :: foreach (sig :: Sig) -> CastClosed sig (RedBox sig pb)
castClosedBox sig =
    CastClosed
        ( \(Is e) (Is co) _ _ _ (RedBox lam bv fn) ->
            RedBox
                lam
                ( case bv of
                    BVBare itm ia@(Is a) ib st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTBare (NCBTLam itm (Is (KTy a)) ib)) of
                        CastToRep ir st' -> BVCast itm ia ib ir st'
                    BVCast itm ia@(Is a) ib ir0 st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTCast ir0 (NCBTLam itm (Is (KTy a)) ib)) of
                        CastToRep ir st' -> BVCast itm ia ib ir st'
                )
                fn
        )
        ( \(Is e) (Is rco) _ _ _ (RedBox lam bv fn) ->
            RedBox
                lam
                ( case bv of
                    BVBare itm ia@(Is a) ib st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTBare (NCBTLam itm (Is (KTy a)) ib)) of
                        CastToRep ir st' -> BVCast itm ia ib ir st'
                    BVCast itm ia@(Is a) ib ir0 st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTCast ir0 (NCBTLam itm (Is (KTy a)) ib)) of
                        CastToRep ir st' -> BVCast itm ia ib ir st'
                )
                fn
        )

-- | Zero-premise cast closure for 'RedCoArr'.
castClosedCoArr :: foreach (sig :: Sig) -> CastClosed sig (RedCoArr sig pb)
castClosedCoArr sig =
    CastClosed
        ( \(Is e) (Is co) _ _ _ (RedCoArr lam cv fn) ->
            RedCoArr
                lam
                ( case cv of
                    CAVBare it1 it2 ib st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTBare (NCBCoLam it1 it2 ib)) of
                        CastToRep ir st' -> CAVCast it1 it2 ib ir st'
                    CAVCast it1 it2 ib ir0 st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTCast ir0 (NCBCoLam it1 it2 ib)) of
                        CastToRep ir st' -> CAVCast it1 it2 ib ir st'
                )
                fn
        )
        ( \(Is e) (Is rco) _ _ _ (RedCoArr lam cv fn) ->
            RedCoArr
                lam
                ( case cv of
                    CAVBare it1 it2 ib st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTBare (NCBCoLam it1 it2 ib)) of
                        CastToRep ir st' -> CAVCast it1 it2 ib ir st'
                    CAVCast it1 it2 ib ir0 st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTCast ir0 (NCBCoLam it1 it2 ib)) of
                        CastToRep ir st' -> CAVCast it1 it2 ib ir st'
                )
                fn
        )

-- | Zero-premise cast closure for 'RedCoArrR'.
castClosedCoArrR :: foreach (sig :: Sig) -> CastClosed sig (RedCoArrR sig pb)
castClosedCoArrR sig =
    CastClosed
        ( \(Is e) (Is co) _ _ _ (RedCoArrR lam cv fn) ->
            RedCoArrR
                lam
                ( case cv of
                    CARBare it1 it2 ib st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTBare (NCBCoLamR it1 it2 ib)) of
                        CastToRep ir st' -> CARCast it1 it2 ib ir st'
                    CARCast it1 it2 ib ir0 st -> case replaceCastStack sig e CSNone (OCNom co) st (NCTCast ir0 (NCBCoLamR it1 it2 ib)) of
                        CastToRep ir st' -> CARCast it1 it2 ib ir st'
                )
                fn
        )
        ( \(Is e) (Is rco) _ _ _ (RedCoArrR lam cv fn) ->
            RedCoArrR
                lam
                ( case cv of
                    CARBare it1 it2 ib st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTBare (NCBCoLamR it1 it2 ib)) of
                        CastToRep ir st' -> CARCast it1 it2 ib ir st'
                    CARCast it1 it2 ib ir0 st -> case replaceCastStack sig e CSNone (OCRep rco) st (NCTCast ir0 (NCBCoLamR it1 it2 ib)) of
                        CastToRep ir st' -> CARCast it1 it2 ib ir st'
                )
                fn
        )

-- | Backward expansion of 'ArrVal'.
expandArrVal :: ClosedSteps sig e1 e2 -> ArrVal sig e2 lam -> ArrVal sig e1 lam
expandArrVal s (AVBareLam itm imp ia ib st) = AVBareLam itm imp ia ib (stepsTrans s st)
expandArrVal s (AVBareLamR itm ivis imp ia ib st) = AVBareLamR itm ivis imp ia ib (stepsTrans s st)
expandArrVal s (AVCastLam itm imp ia ib ir0 st) = AVCastLam itm imp ia ib ir0 (stepsTrans s st)
expandArrVal s (AVCastLamR itm ivis imp ia ib ir0 st) = AVCastLamR itm ivis imp ia ib ir0 (stepsTrans s st)

-- | Covariant functoriality of 'RedArr' in its codomain.
mapRedArr :: (forall x. pb1 x -> pb2 x) -> RedArr sig pa pb1 e -> RedArr sig pa pb2 e
mapRedArr f (RedArr lam av fn) = RedArr lam av (\iu d pu -> f (fn iu d pu))

-- | Covariant functoriality of 'RedBox' in its codomain.
mapRedBox :: (forall x. pb1 x -> pb2 x) -> RedBox sig pb1 e -> RedBox sig pb2 e
mapRedBox f (RedBox lam bv fn) = RedBox lam bv (\it d -> f (fn it d))

-- | Covariant functoriality of 'RedCoArr' in its codomain.
mapRedCoArr :: (forall x. pb1 x -> pb2 x) -> RedCoArr sig pb1 e -> RedCoArr sig pb2 e
mapRedCoArr f (RedCoArr lam cv fn) = RedCoArr lam cv (\ic d -> f (fn ic d))

-- | Covariant functoriality of 'RedCoArrR' in its codomain.
mapRedCoArrR :: (forall x. pb1 x -> pb2 x) -> RedCoArrR sig pb1 e -> RedCoArrR sig pb2 e
mapRedCoArrR f (RedCoArrR lam cv fn) = RedCoArrR lam cv (\ic d -> f (fn ic d))

-- | Normalization from 'ArrVal'.
normArrVal :: ArrVal sig e lam -> NormalizesTo sig e
normArrVal (AVBareLam (Is tm) (Is mp) (Is a) (Is b) st) = NormalizesTo (ELam tm mp a b) st VLam
normArrVal (AVBareLamR (Is tm) (Is vis) (Is mp) (Is a) (Is b) st) = NormalizesTo (ELamR tm vis mp a b) st VLamR
normArrVal (AVCastLam (Is tm) (Is mp) (Is a) (Is b) (Is r0) st) = NormalizesTo (ECastR (ELam tm mp a b) r0) st (VCastR (CRVLam LVLam))
normArrVal (AVCastLamR (Is tm) (Is vis) (Is mp) (Is a) (Is b) (Is r0) st) = NormalizesTo (ECastR (ELamR tm vis mp a b) r0) st (VCastR (CRVLam LVLamR))

--------------------------------------------------------------------------------
-- Section 3: Strictly positive MuData, InterpPos, At, Red0, and Red1
--------------------------------------------------------------------------------

-- | Closed predicate lookup into a list of semantic predicates (never mentions 'Red0').
type family At (sig :: Sig) (env :: List (Expr -> Type)) (n :: Nat) :: Expr -> Type where
    At _ (p : _) Zero = p
    At sig (_ : ps) (Succ n) = At sig ps n
    At sig [] _ = RedMatch sig

-- | Value witness for an algebraic datatype constructor (bare or behind a fused cast stack).
type ConVal :: Sig -> Nat -> Expr -> Nat -> List Ty -> List SlotTag -> List Ty -> List RArg -> List Expr -> Type
data ConVal sig d e j ts ord xs kos es where
    CVBare ::
        ClosedNonCast sig e (ECon d j ts ord xs kos es) ->
        FieldsReady ELit ord es ->
        ConVal sig d e j ts ord xs kos es
    CVNom ::
        foreach (e0 :: Expr) (c0 :: Co) ->
        ConVal sig d e0 j ts ord xs kos es ->
        ClosedNonCast sig e (ECast e0 c0) ->
        ConVal sig d e j ts ord xs kos es
    CVRep ::
        foreach (e0 :: Expr) (r0 :: RCo) ->
        ConVal sig d e0 j ts ord xs kos es ->
        ClosedNonCast sig e (ECastR e0 r0) ->
        ConVal sig d e j ts ord xs kos es

-- | Backward expansion on 'ConVal' along a non-cast trace.
expandConVal ::
    ClosedNonCast sig e1 e2 ->
    ConVal sig d e2 j ts ord xs kos es ->
    ConVal sig d e1 j ts ord xs kos es
expandConVal s (CVBare ncs rdy) = CVBare (ncsTrans s ncs) rdy
expandConVal s (CVNom e0 c0 cv0 ncs) = CVNom e0 c0 cv0 (ncsTrans s ncs)
expandConVal s (CVRep e0 r0 cv0 ncs) = CVRep e0 r0 cv0 (ncsTrans s ncs)

-- | Strictly positive interpretation of one 'PosCode' field.
type InterpPos :: Sig -> List (Expr -> Type) -> (Expr -> Type) -> PosCode -> Expr -> Type
data InterpPos sig env self code e where
    IPBase :: Is n -> At sig env n e -> InterpPos sig env self (PCBase n) e
    IPSelf :: self e -> InterpPos sig env self PCSelf e
    IPArr :: RedArr sig (At sig env n) (InterpPos sig env self cod) e -> InterpPos sig env self (PCArr n cod) e
    IPBox :: RedBox sig (InterpPos sig env self cod) e -> InterpPos sig env self (PCBox cod) e
    IPCoArr :: RedCoArr sig (InterpPos sig env self cod) e -> InterpPos sig env self (PCCoArr cod) e
    IPCoArrR :: RedCoArrR sig (InterpPos sig env self cod) e -> InterpPos sig env self (PCCoArrR cod) e

-- | Pointwise 'InterpPos' across a constructor's runtime fields.
type InterpFields :: Sig -> List (Expr -> Type) -> (Expr -> Type) -> List PosCode -> List Expr -> Type
data InterpFields sig env self codes es where
    IFNil :: InterpFields sig env self [] []
    IFCons ::
        InterpPos sig env self code e ->
        InterpFields sig env self codes es ->
        InterpFields sig env self (code : codes) (e : es)

-- | Strictly positive inductive semantic domain for algebraic datatype @d@.
type MuData :: Sig -> RoleTable -> Nat -> List (Expr -> Type) -> List (List PosCode) -> Expr -> Type
data MuData sig rt d env codes e where
    MkMuData ::
        forall sig rt d env codes e.
        foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (conCodes :: List PosCode) ->
        Lookup codes j conCodes ->
        ConVal sig d e j ts ord xs kos es ->
        InterpFields sig env (MuData sig rt d env codes) conCodes es ->
        MuData sig rt d env codes e

-- | Closed saturated Level-0 reducibility predicate family driven by 'SkelTy'.
type family Red0 (sig :: Sig) (rt :: RoleTable) (s :: SkelTy) :: Expr -> Type where
    Red0 sig _ SKMatch = RedMatch sig
    Red0 sig _ SKMult = RedMult sig
    Red0 sig _ (SKPrim p) = RedPrim sig p
    Red0 sig rt (SKArr a b) = RedArr sig (Red0 sig rt a) (Red0 sig rt b)
    Red0 sig rt (SKBox b) = RedBox sig (Red0 sig rt b)
    Red0 sig rt (SKCoArr b) = RedCoArr sig (Red0 sig rt b)
    Red0 sig rt (SKCoArrR b) = RedCoArrR sig (Red0 sig rt b)
    Red0 sig rt (SKCon d args) =
        MuData sig rt d (Red0List sig rt (instOpenSkels args (declBases sig rt d))) (declCodes sig rt d)

-- | Map 'Red0' over a list of 'SkelTy's.
type family Red0List (sig :: Sig) (rt :: RoleTable) (ss :: List SkelTy) :: List (Expr -> Type) where
    Red0List _ _ [] = []
    Red0List sig rt (s : ss) = Red0 sig rt s : Red0List sig rt ss

-- | Bare lambda value witness for Level-1 non-dependent function types @TArr mf mp a b@.
type BareArrVal :: Sig -> Expr -> Expr -> Type
data BareArrVal sig e lam where
    BAVLam :: Is tm -> Is mp -> Is a -> Is body -> ClosedSteps sig e (ELam tm mp a body) -> BareArrVal sig e (ELam tm mp a body)
    BAVLamR :: Is tm -> Is vis -> Is mp -> Is a -> Is body -> ClosedSteps sig e (ELamR tm vis mp a body) -> BareArrVal sig e (ELamR tm vis mp a body)

-- | Convert a 'BareArrVal' into a Level-0 'ArrVal'.
bareToArrVal :: BareArrVal sig e lam -> ArrVal sig e lam
bareToArrVal (BAVLam itm imp ia ib st) = AVBareLam itm imp ia ib st
bareToArrVal (BAVLamR itm ivis imp ia ib st) = AVBareLamR itm ivis imp ia ib st

-- | Strictly positive Level-1 reducibility GADT layered strictly above 'Red0'.
type Red1 :: Sig -> RoleTable -> Ty -> Expr -> Type
data Red1 sig rt t e where
    R1Base ::
        LogicalRuntimeType sig [] L0 t ->
        Red0 sig rt (skel0 sig rt t) e ->
        Red1 sig rt t e
    R1AllType ::
        Is tm ->
        Is body ->
        ClosedSteps sig e (ETLam tm KType body) ->
        ( forall (u :: Ty) (res :: Ty).
          Is u ->
          LogicalKind sig [] L0 u KType ->
          HasType sig [] (ETApp (ETLam tm KType body) u) res ->
          Red1 sig rt (instTy b u) (ETApp (ETLam tm KType body) u)
        ) ->
        Red1 sig rt (TAll tm mf KType b) e
    R1AllIdx ::
        Is tm ->
        Is body ->
        ClosedSteps sig e (ETLam tm (KTy a) body) ->
        ( forall (t :: Ty) (res :: Ty).
          Is t ->
          HasKind sig [] t (KTy a) ->
          HasType sig [] (ETApp (ETLam tm (KTy a) body) t) res ->
          Red1 sig rt (instTy b t) (ETApp (ETLam tm (KTy a) body) t)
        ) ->
        Red1 sig rt (TAll tm mf (KTy a) b) e
    R1Arr ::
        Is lam ->
        BareArrVal sig e lam ->
        LogicalKind sig [] L0 a KType ->
        ( forall (u :: Expr) (res :: Ty).
          Is u ->
          HasType sig [] (EApp lam u) res ->
          Red0 sig rt (skel0 sig rt a) u ->
          Red1 sig rt b (EApp lam u)
        ) ->
        Red1 sig rt (TArr tm mf mp a b) e
    R1Pi ::
        Is tm ->
        Is body ->
        ClosedSteps sig e (ELamR tm vis mp a body) ->
        LogicalKind sig [] L0 a KType ->
        ( forall (u :: Expr) (res :: Ty).
          Is u ->
          HasType sig [] (EApp (ELamR tm vis mp a body) u) res ->
          Red0 sig rt (skel0 sig rt a) u ->
          Red1 sig rt (instTm b u) (EApp (ELamR tm vis mp a body) u)
        ) ->
        Red1 sig rt (TPi tm vis mp a b) e
    R1CoArr ::
        Is body ->
        ClosedSteps sig e (ECoLam t1 t2 body) ->
        ( forall (co :: Co) (res :: Ty).
          Is co ->
          CoHas sig [] co t1 t2 ->
          HasType sig [] (ECoApp (ECoLam t1 t2 body) co) res ->
          Red1 sig rt (instCo b co) (ECoApp (ECoLam t1 t2 body) co)
        ) ->
        Red1 sig rt (TCoArr t1 t2 b) e
    R1CoArrR ::
        Is body ->
        ClosedSteps sig e (ECoLamR t1 t2 body) ->
        ( forall (rco :: RCo) (res :: Ty).
          Is rco ->
          RCoHas sig [] rco t1 t2 ->
          HasType sig [] (ECoAppR (ECoLamR t1 t2 body) rco) res ->
          Red1 sig rt (instRCo b rco) (ECoAppR (ECoLamR t1 t2 body) rco)
        ) ->
        Red1 sig rt (TCoArrR t1 t2 b) e

-- | Unified reducibility predicate indexed by 'Level'.
type family RedAt (sig :: Sig) (rt :: RoleTable) (lvl :: Level) (t :: Ty) :: Expr -> Type where
    RedAt sig rt L0 t = Red0 sig rt (skel0 sig rt t)
    RedAt sig rt L1 t = Red1 sig rt t

-- | Looking up @s@ at index @n@ in @ss@ identifies @At sig (Red0List sig rt ss) n@ with @Red0 sig rt s@.
atRed0List ::
    forall sig rt ss n s.
    Lookup ss n s ->
    PredEq (At sig (Red0List sig rt ss) n) (Red0 sig rt s)
atRed0List LHere = PredRefl
atRed0List (LThere l) = atRed0List @sig @rt l

-- | 'instOpenSkels' preserves 'Lookup'.
lookupInstOpenSkels ::
    foreach (args :: List SkelTy) ->
    Lookup os n o ->
    Lookup (instOpenSkels args os) n (instOpenSkel args o)
lookupInstOpenSkels _ LHere = LHere
lookupInstOpenSkels args (LThere l) = LThere (lookupInstOpenSkels args l)

-- | Extract index @n@ from a 'Lookup' witness.
lookupIdx :: Lookup xs n x -> Is n
lookupIdx LHere = Is Zero
lookupIdx (LThere l) = case lookupIdx l of Is n -> Is (Succ n)

-- | Convert 'Red0' at @evalPosCode@ into 'InterpPos' (structural on 'DeclBoundPosCode').
toInterpPos ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (args :: List SkelTy) ->
    DeclBoundPosCode (declBases sig rt d) code ->
    Red0 sig rt (evalPosCode (instOpenSkels args (declBases sig rt d)) (SKCon d args) code) e ->
    InterpPos sig (Red0List sig rt (instOpenSkels args (declBases sig rt d))) (Red0 sig rt (SKCon d args)) code e
toInterpPos sig rt d args (DBPCBase l) r =
    case lookupIdx l of
        Is n -> case nthSkelInstOpen args (declBases sig rt d) n l of
            Refl -> case atRed0List @sig @rt (lookupInstOpenSkels args l) of
                PredRefl -> IPBase (Is n) r
toInterpPos _ _ _ _ DBPCSelf r = IPSelf r
toInterpPos sig rt d args (DBPCArr l dcod) r =
    case lookupIdx l of
        Is n -> case nthSkelInstOpen args (declBases sig rt d) n l of
            Refl -> case atRed0List @sig @rt (lookupInstOpenSkels args l) of
                PredRefl -> IPArr (mapRedArr (toInterpPos sig rt d args dcod) r)
toInterpPos sig rt d args (DBPCBox dcod) r = IPBox (mapRedBox (toInterpPos sig rt d args dcod) r)
toInterpPos sig rt d args (DBPCCoArr dcod) r = IPCoArr (mapRedCoArr (toInterpPos sig rt d args dcod) r)
toInterpPos sig rt d args (DBPCCoArrR dcod) r = IPCoArrR (mapRedCoArrR (toInterpPos sig rt d args dcod) r)

-- | Convert 'InterpPos' back into 'Red0' at @evalPosCode@ (structural on 'DeclBoundPosCode').
fromInterpPos ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (args :: List SkelTy) ->
    DeclBoundPosCode (declBases sig rt d) code ->
    InterpPos sig (Red0List sig rt (instOpenSkels args (declBases sig rt d))) (Red0 sig rt (SKCon d args)) code e ->
    Red0 sig rt (evalPosCode (instOpenSkels args (declBases sig rt d)) (SKCon d args) code) e
fromInterpPos sig rt d args (DBPCBase l) (IPBase _ r) =
    case lookupIdx l of
        Is n -> case nthSkelInstOpen args (declBases sig rt d) n l of
            Refl -> case atRed0List @sig @rt (lookupInstOpenSkels args l) of
                PredRefl -> r
fromInterpPos _ _ _ _ DBPCSelf (IPSelf r) = r
fromInterpPos sig rt d args (DBPCArr l dcod) (IPArr r) =
    case lookupIdx l of
        Is n -> case nthSkelInstOpen args (declBases sig rt d) n l of
            Refl -> case atRed0List @sig @rt (lookupInstOpenSkels args l) of
                PredRefl -> mapRedArr (fromInterpPos sig rt d args dcod) r
fromInterpPos sig rt d args (DBPCBox dcod) (IPBox r) = mapRedBox (fromInterpPos sig rt d args dcod) r
fromInterpPos sig rt d args (DBPCCoArr dcod) (IPCoArr r) = mapRedCoArr (fromInterpPos sig rt d args dcod) r
fromInterpPos sig rt d args (DBPCCoArrR dcod) (IPCoArrR r) = mapRedCoArrR (fromInterpPos sig rt d args dcod) r

-- | Normalization of any 'Red0' witness (structural on 'SkelTy').
red0Norm ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (s :: SkelTy) (e :: Expr) ->
    HasType sig [] e a ->
    Red0 sig rt s e ->
    NormalizesTo sig e
red0Norm _ _ _ SKMatch _ _ (MVBare (Is m) st) = NormalizesTo (EMatch m) st VMatch
red0Norm _ _ _ SKMatch _ _ (MVCast (Is m) (Is r0) st) = NormalizesTo (ECastR (EMatch m) r0) st (VCastR CRVMatch)
red0Norm _ _ _ SKMult _ _ (MLVOneBare st) = NormalizesTo EMultOne st VMultOne
red0Norm _ _ _ SKMult _ _ (MLVOneCast (Is r0) st) = NormalizesTo (ECastR EMultOne r0) st (VCastR CRVMultOne)
red0Norm _ _ _ SKMult _ _ (MLVManyBare st) = NormalizesTo EMultMany st VMultMany
red0Norm _ _ _ SKMult _ _ (MLVManyCast (Is r0) st) = NormalizesTo (ECastR EMultMany r0) st (VCastR CRVMultMany)
red0Norm _ _ _ SKMult _ _ (MLVMulBare (Is p) (Is q) st) = NormalizesTo (EMultMul p q) st VMultMul
red0Norm _ _ _ SKMult _ _ (MLVMulCast (Is p) (Is q) (Is r0) st) = NormalizesTo (ECastR (EMultMul p q) r0) st (VCastR CRVMultMul)
red0Norm _ _ _ (SKPrim _) _ _ (PVBare (Is l) _ st) = NormalizesTo (ELit l) st VLit
red0Norm _ _ _ (SKPrim _) _ _ (PVCast (Is l) (Is r0) _ st) = NormalizesTo (ECastR (ELit l) r0) st (VCastR CRVLit)
red0Norm _ _ _ (SKArr _ _) _ _ (RedArr _ av _) = normArrVal av
red0Norm _ _ _ (SKBox _) _ _ (RedBox _ bv _) = case bv of
    BVBare (Is tm) (Is a) (Is b) st -> NormalizesTo (ETLam tm (KTy a) b) st VTLam
    BVCast (Is tm) (Is a) (Is b) (Is r0) st -> NormalizesTo (ECastR (ETLam tm (KTy a) b) r0) st (VCastR (CRVLam LVTLam))
red0Norm _ _ _ (SKCoArr _) _ _ (RedCoArr _ cv _) = case cv of
    CAVBare (Is t1) (Is t2) (Is b) st -> NormalizesTo (ECoLam t1 t2 b) st VCoLam
    CAVCast (Is t1) (Is t2) (Is b) (Is r0) st -> NormalizesTo (ECastR (ECoLam t1 t2 b) r0) st (VCastR (CRVLam LVCoLam))
red0Norm _ _ _ (SKCoArrR _) _ _ (RedCoArrR _ cv _) = case cv of
    CARBare (Is t1) (Is t2) (Is b) st -> NormalizesTo (ECoLamR t1 t2 b) st VCoLamR
    CARCast (Is t1) (Is t2) (Is b) (Is r0) st -> NormalizesTo (ECastR (ECoLamR t1 t2 b) r0) st (VCastR (CRVLam LVCoLamR))
red0Norm sig _ ws (SKCon d _) e de (MkMuData j ts ord xs kos es _ _ cv _) =
    forceConValNorm sig d ws CSNone e j ts ord xs kos es de cv

-- | Backward expansion of any 'Red0' witness along a non-cast trace (structural on 'SkelTy').
red0Expand ::
    foreach (sig :: Sig) (rt :: RoleTable) (s :: SkelTy) ->
    ClosedNonCast sig e1 e2 ->
    Red0 sig rt s e2 ->
    Red0 sig rt s e1
red0Expand _ _ SKMatch s (MVBare m st) = MVBare m (stepsTrans (ncsToSteps s) st)
red0Expand _ _ SKMatch s (MVCast m r0 st) = MVCast m r0 (stepsTrans (ncsToSteps s) st)
red0Expand _ _ SKMult s (MLVOneBare st) = MLVOneBare (stepsTrans (ncsToSteps s) st)
red0Expand _ _ SKMult s (MLVOneCast r0 st) = MLVOneCast r0 (stepsTrans (ncsToSteps s) st)
red0Expand _ _ SKMult s (MLVManyBare st) = MLVManyBare (stepsTrans (ncsToSteps s) st)
red0Expand _ _ SKMult s (MLVManyCast r0 st) = MLVManyCast r0 (stepsTrans (ncsToSteps s) st)
red0Expand _ _ SKMult s (MLVMulBare ip iq st) = MLVMulBare ip iq (stepsTrans (ncsToSteps s) st)
red0Expand _ _ SKMult s (MLVMulCast ip iq r0 st) = MLVMulCast ip iq r0 (stepsTrans (ncsToSteps s) st)
red0Expand _ _ (SKPrim _) s (PVBare l eq st) = PVBare l eq (stepsTrans (ncsToSteps s) st)
red0Expand _ _ (SKPrim _) s (PVCast l r0 eq st) = PVCast l r0 eq (stepsTrans (ncsToSteps s) st)
red0Expand _ _ (SKArr _ _) s (RedArr lam av fn) = RedArr lam (expandArrVal (ncsToSteps s) av) fn
red0Expand _ _ (SKBox _) s (RedBox lam bv fn) =
    RedBox lam (case bv of BVBare itm ia ib st -> BVBare itm ia ib (stepsTrans (ncsToSteps s) st); BVCast itm ia ib ir0 st -> BVCast itm ia ib ir0 (stepsTrans (ncsToSteps s) st)) fn
red0Expand _ _ (SKCoArr _) s (RedCoArr lam cv fn) =
    RedCoArr lam (case cv of CAVBare it1 it2 ib st -> CAVBare it1 it2 ib (stepsTrans (ncsToSteps s) st); CAVCast it1 it2 ib ir0 st -> CAVCast it1 it2 ib ir0 (stepsTrans (ncsToSteps s) st)) fn
red0Expand _ _ (SKCoArrR _) s (RedCoArrR lam cv fn) =
    RedCoArrR lam (case cv of CARBare it1 it2 ib st -> CARBare it1 it2 ib (stepsTrans (ncsToSteps s) st); CARCast it1 it2 ib ir0 st -> CARCast it1 it2 ib ir0 (stepsTrans (ncsToSteps s) st)) fn
red0Expand _ _ (SKCon _ _) s (MkMuData j ts ord xs kos es codes lcode cv ifields) =
    MkMuData j ts ord xs kos es codes lcode (expandConVal s cv) ifields

-- | Normalization of any 'Red1' witness.
red1Norm ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (t :: Ty) (e :: Expr) ->
    HasType sig [] e a ->
    Red1 sig rt t e ->
    NormalizesTo sig e
red1Norm sig rt ws t e de (R1Base _ r0) = red0Norm sig rt ws (skel0 sig rt t) e de r0
red1Norm _ _ _ _ _ _ (R1AllType (Is tm) (Is body) st _) = NormalizesTo (ETLam tm KType body) st VTLam
red1Norm _ _ _ (TAll _ _ (KTy a) _) _ _ (R1AllIdx (Is tm) (Is body) st _) = NormalizesTo (ETLam tm (KTy a) body) st VTLam
red1Norm _ _ _ _ _ _ (R1Arr _ bav _ _) = normArrVal (bareToArrVal bav)
red1Norm _ _ _ (TPi _ vis mp a _) _ _ (R1Pi (Is tm) (Is body) st _ _) = NormalizesTo (ELamR tm vis mp a body) st VLamR
red1Norm _ _ _ (TCoArr t1 t2 _) _ _ (R1CoArr (Is body) st _) = NormalizesTo (ECoLam t1 t2 body) st VCoLam
red1Norm _ _ _ (TCoArrR t1 t2 _) _ _ (R1CoArrR (Is body) st _) = NormalizesTo (ECoLamR t1 t2 body) st VCoLamR

-- | Backward expansion of any 'Red1' witness along a non-cast trace.
red1Expand ::
    foreach (sig :: Sig) (rt :: RoleTable) (t :: Ty) ->
    ClosedNonCast sig e1 e2 ->
    Red1 sig rt t e2 ->
    Red1 sig rt t e1
red1Expand sig rt t s (R1Base lrt r0) = R1Base lrt (red0Expand sig rt (skel0 sig rt t) s r0)
red1Expand _ _ _ s (R1AllType itm ibody st fn) = R1AllType itm ibody (stepsTrans (ncsToSteps s) st) fn
red1Expand _ _ _ s (R1AllIdx itm ibody st fn) = R1AllIdx itm ibody (stepsTrans (ncsToSteps s) st) fn
red1Expand _ _ _ s (R1Arr ilam bav ka fn) =
    R1Arr
        ilam
        ( case bav of
            BAVLam itm imp ia ib st -> BAVLam itm imp ia ib (stepsTrans (ncsToSteps s) st)
            BAVLamR itm ivis imp ia ib st -> BAVLamR itm ivis imp ia ib (stepsTrans (ncsToSteps s) st)
        )
        ka
        fn
red1Expand _ _ _ s (R1Pi itm ibody st ka fn) = R1Pi itm ibody (stepsTrans (ncsToSteps s) st) ka fn
red1Expand _ _ _ s (R1CoArr ibody st fn) = R1CoArr ibody (stepsTrans (ncsToSteps s) st) fn
red1Expand _ _ _ s (R1CoArrR ibody st fn) = R1CoArrR ibody (stepsTrans (ncsToSteps s) st) fn

--------------------------------------------------------------------------------
-- Section 4: CastClosed for MuData / Red0 and Level-0 eliminators
--------------------------------------------------------------------------------

-- | Pointwise 'CastClosed' lookup function for a list of semantic predicates (no datatype wrapper).
type AllCastClosed sig ps = forall (n :: Nat). Is n -> CastClosed sig (At sig ps n)

-- | Zero-premise cast closure for 'MuData' via fused 'CVNom'/'CVRep' layers.
castClosedMu :: CastClosed sig (MuData sig rt d env codes)
castClosedMu =
    CastClosed
        (\(Is e) (Is co) _ _ _ (MkMuData j ts ord xs kos es codes lcode cv ifields) -> MkMuData j ts ord xs kos es codes lcode (CVNom e co cv NCSRefl) ifields)
        (\(Is e) (Is rco) _ _ _ (MkMuData j ts ord xs kos es codes lcode cv ifields) -> MkMuData j ts ord xs kos es codes lcode (CVRep e rco cv NCSRefl) ifields)

-- | Apply a 'CastClosed' witness to a nominal cast.
applyCastNom ::
    CastClosed sig p ->
    foreach (e :: Expr) (co :: Co) ->
    HasType sig [] e t1 ->
    CoHas sig [] co t1 t2 ->
    HasType sig [] (ECast e co) t2 ->
    p e ->
    p (ECast e co)
applyCastNom (CastClosed fNom _) e co de hco dcast pe = fNom (Is e) (Is co) de hco dcast pe

-- | Apply a 'CastClosed' witness to a representational cast.
applyCastRep ::
    CastClosed sig p ->
    foreach (e :: Expr) (rco :: RCo) ->
    HasType sig [] e t1 ->
    RCoHas sig [] rco t1 t2 ->
    HasType sig [] (ECastR e rco) t2 ->
    p e ->
    p (ECastR e rco)
applyCastRep (CastClosed _ fRep) e rco de hrco dcast pe = fRep (Is e) (Is rco) de hrco dcast pe

-- | Push a nominal cast through a single 'InterpPos' field.
castClosedPosNom ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) ->
    WfSig sig ->
    AllCastClosed sig env ->
    foreach (e :: Expr) (co :: Co) ->
    HasType sig [] e t1 ->
    CoHas sig [] co t1 t2 ->
    HasType sig [] (ECast e co) t2 ->
    InterpPos sig env (MuData sig rt d env codes) code e ->
    InterpPos sig env (MuData sig rt d env codes) code (ECast e co)
castClosedPosNom _ _ _ _ acc e co de hco dcast (IPBase (Is n) r) =
    IPBase (Is n) (applyCastNom (acc (Is n)) e co de hco dcast r)
castClosedPosNom _ _ _ _ _ e co de hco dcast (IPSelf mu) =
    IPSelf (applyCastNom castClosedMu e co de hco dcast mu)
castClosedPosNom sig _ _ _ _ e co de hco dcast (IPArr r) = IPArr (applyCastNom (castClosedArr sig) e co de hco dcast r)
castClosedPosNom sig _ _ _ _ e co de hco dcast (IPBox r) = IPBox (applyCastNom (castClosedBox sig) e co de hco dcast r)
castClosedPosNom sig _ _ _ _ e co de hco dcast (IPCoArr r) = IPCoArr (applyCastNom (castClosedCoArr sig) e co de hco dcast r)
castClosedPosNom sig _ _ _ _ e co de hco dcast (IPCoArrR r) = IPCoArrR (applyCastNom (castClosedCoArrR sig) e co de hco dcast r)

-- | Push a representational cast through a single 'InterpPos' field.
castClosedPosRep ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) ->
    WfSig sig ->
    AllCastClosed sig env ->
    foreach (e :: Expr) (rco :: RCo) ->
    HasType sig [] e t1 ->
    RCoHas sig [] rco t1 t2 ->
    HasType sig [] (ECastR e rco) t2 ->
    InterpPos sig env (MuData sig rt d env codes) code e ->
    InterpPos sig env (MuData sig rt d env codes) code (ECastR e rco)
castClosedPosRep _ _ _ _ acc e rco de hrco dcast (IPBase (Is n) r) =
    IPBase (Is n) (applyCastRep (acc (Is n)) e rco de hrco dcast r)
castClosedPosRep _ _ _ _ _ e rco de hrco dcast (IPSelf mu) =
    IPSelf (applyCastRep castClosedMu e rco de hrco dcast mu)
castClosedPosRep sig _ _ _ _ e rco de hrco dcast (IPArr r) = IPArr (applyCastRep (castClosedArr sig) e rco de hrco dcast r)
castClosedPosRep sig _ _ _ _ e rco de hrco dcast (IPBox r) = IPBox (applyCastRep (castClosedBox sig) e rco de hrco dcast r)
castClosedPosRep sig _ _ _ _ e rco de hrco dcast (IPCoArr r) = IPCoArr (applyCastRep (castClosedCoArr sig) e rco de hrco dcast r)
castClosedPosRep sig _ _ _ _ e rco de hrco dcast (IPCoArrR r) = IPCoArrR (applyCastRep (castClosedCoArrR sig) e rco de hrco dcast r)

-- | Existential wrapper carrying 'SlotsOk' for a bare constructor expression.
data ConSlotsOk (sig :: Sig) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) where
    ConSlotsOk :: SlotsOk sig [] slots xs kos es env -> ConSlotsOk sig slots xs kos es

algDeclVal :: forall d ks cs. foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Is2 ks cs
algDeclVal sig (LookupAlg ld AlgInd) = case lookupVal sig ld of Is (MkDecl ks cs) -> Is2 ks cs
algDeclVal sig (LookupAlg ld AlgCo) = case lookupVal sig ld of Is (MkCoDecl ks cs) -> Is2 ks cs

-- | Extract 'SlotsOk' for the bare constructor inside a typed nominal cast.
castConSlotsOk ::
    HasType sig [] (ECast (ECon d j ts ord xs kos es) co) t2 ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    ConSlotsOk sig slots xs kos es
castConSlotsOk (TyCast (TyCon ld0 lcon0 _ ok0) _ _) ld lcon =
    case lookupAlgUnique ld ld0 of
        AlgEq Refl Refl -> case lookupUnique lcon lcon0 of
            Refl -> ConSlotsOk ok0
castConSlotsOk (TyCastPrim (TyCon ld0 lcon0 _ ok0) _) ld lcon =
    case lookupAlgUnique ld ld0 of
        AlgEq Refl Refl -> case lookupUnique lcon lcon0 of
            Refl -> ConSlotsOk ok0

-- | Extract 'SlotsOk' for the bare constructor inside a typed representational cast.
castRConSlotsOk ::
    HasType sig [] (ECastR (ECon d j ts ord xs kos es) rco) t2 ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    ConSlotsOk sig slots xs kos es
castRConSlotsOk (TyCastR (TyCon ld0 lcon0 _ ok0) _ _) ld lcon =
    case lookupAlgUnique ld ld0 of
        AlgEq Refl Refl -> case lookupUnique lcon lcon0 of
            Refl -> ConSlotsOk ok0
castRConSlotsOk (TyCastRPrim (TyCon ld0 lcon0 _ ok0) _) ld lcon =
    case lookupAlgUnique ld ld0 of
        AlgEq Refl Refl -> case lookupUnique lcon lcon0 of
            Refl -> ConSlotsOk ok0

-- | Push a nominal cast across every field of 'kpushEs' guided by 'SlotsOk' and 'FieldsReady'.
castPushFieldsNom ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) ->
    WfSig sig ->
    AllCastClosed sig env ->
    foreach (c :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (slots :: List Slot) ->
    SlotsOk sig [] slots xs kos es slotEnvOrig ->
    FieldsReady ELit (slotOrder slots) es ->
    SlotsOk sig [] slots xs' kos' (kpushEs slots c xs kos es) slotEnv ->
    InterpFields sig env (MuData sig rt d env codes) conCodes es ->
    InterpFields sig env (MuData sig rt d env codes) conCodes (kpushEs slots c xs kos es)
castPushFieldsNom _ _ _ _ _ _ _ _ _ [] ok0 _ SlotsNil ifields = case ok0 of
    SlotsNil -> case ifields of
        IFNil -> IFNil
castPushFieldsNom sig rt d ws acc c (x : xs) kos es (SEx KType : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig rt d ws acc (CoInst c (CoRefl x)) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig rt d ws acc c (x : xs) kos es (SEx (KUnboxed _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig rt d ws acc (CoInst c (CoRefl x)) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig rt d ws acc c (x : xs) kos es (SEx (KTy _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig rt d ws acc (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c))))) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig rt d ws acc c (x : xs) kos es (SEx (KFun _ _ _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig rt d ws acc (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig rt d ws acc c (x : xs) kos es (SEx (KCoFun _ _ _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig rt d ws acc (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig rt d ws acc c xs (ko : kos) es (SEq _ : slots) (SlotsEq _ ok0) rdy (SlotsEq _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig rt d ws acc (kpushNextEq c ko) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig rt d ws acc c xs (_ : kos) es (SEqR _ : slots) (SlotsEqR _ ok0) rdy (SlotsEqR _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig rt d ws acc (CoCod (CoCod c)) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig rt d ws acc c xs (_ : kos) es (SSizeOrd _ _ _ _ : slots) (SlotsSizeOrd _ ok0) rdy (SlotsSizeOrd _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig rt d ws acc (CoSizeArrCod c) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig rt d ws acc c xs kos (_ : es) (SPrimField _ : slots) (SlotsPrim _ ok0) rdy (SlotsPrim _ rest) (IFCons ip irest) = case rdy of
    ReadyPrim rdy' -> IFCons ip (castPushFieldsNom sig rt d ws acc c xs kos es slots ok0 rdy' rest irest)
    ReadyErased er _ -> case er of {}
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig rt d ws acc c xs kos (e : es) (SField _ _ : slots) (SlotsField _ ok0) rdy (SlotsField dcast rest) (IFCons ip irest) = case rdy of
    ReadyErased er _ -> case er of {}
    ReadyLazy _ rdy' -> case dcast of
        TyCast de hco _ ->
            IFCons
                (castClosedPosNom sig rt d ws acc e (CoPiDom c) de hco dcast ip)
                (castPushFieldsNom sig rt d ws acc (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es slots ok0 rdy' rest irest)
        TyCastPrim de hco ->
            IFCons
                (castClosedPosNom sig rt d ws acc e (CoPiDom c) de hco dcast ip)
                (castPushFieldsNom sig rt d ws acc (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es slots ok0 rdy' rest irest)

-- | Push a representational cast across every field of 'pushEsOrdR' guided by 'SlotsOk' and 'FieldsReady'.
castPushFieldsRep ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) ->
    WfSig sig ->
    AllCastClosed sig env ->
    foreach (j :: Nat) (rco :: RCo) (xs0 :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) (slots :: List Slot) ->
    SlotsOk sig [] slots xsOrig kos es slotEnvOrig ->
    FieldsReady ELit (slotOrder slots) es ->
    SlotsOk sig [] slots xs' kos' (pushEsOrdR (slotOrder slots) j rco xs0 k kos es kos0 es0) slotEnv ->
    InterpFields sig env (MuData sig rt d env codes) conCodes es ->
    InterpFields sig env (MuData sig rt d env codes) conCodes (pushEsOrdR (slotOrder slots) j rco xs0 k kos es kos0 es0)
castPushFieldsRep _ _ _ _ _ _ _ _ _ _ _ _ _ [] ok0 _ SlotsNil ifields = case ok0 of
    SlotsNil -> case ifields of
        IFNil -> IFNil
castPushFieldsRep sig rt d ws acc j rco xs0 k kos es kos0 es0 (SEx KType : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsRep sig rt d ws acc j rco xs0 k kos es kos0 es0 slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig rt d ws acc j rco xs0 k kos es kos0 es0 (SEx (KUnboxed _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsRep sig rt d ws acc j rco xs0 k kos es kos0 es0 slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig rt d ws acc j rco xs0 k kos es kos0 es0 (SEx (KTy _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsRep sig rt d ws acc j rco xs0 (Succ k) kos es kos0 es0 slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig rt d ws acc j rco xs0 k kos es kos0 es0 (SEx (KFun _ _ _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsRep sig rt d ws acc j rco xs0 (Succ k) kos es kos0 es0 slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig rt d ws acc j rco xs0 k kos es kos0 es0 (SEx (KCoFun _ _ _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsRep sig rt d ws acc j rco xs0 (Succ k) kos es kos0 es0 slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig rt d ws acc j rco xs0 k kos es kos0 es0 (SEq _ : slots) (SlotsEq _ ok0) rdy okNext ifields = case kos of
    _ : kos' -> case okNext of
        SlotsEq _ rest -> case rdy of
            ReadyErased _ rdy' -> castPushFieldsRep sig rt d ws acc j rco xs0 (Succ (Succ k)) kos' es kos0 es0 slots ok0 rdy' rest ifields
            ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig rt d ws acc j rco xs0 k kos es kos0 es0 (SEqR _ : slots) (SlotsEqR _ ok0) rdy okNext ifields = case kos of
    _ : kos' -> case okNext of
        SlotsEqR _ rest -> case rdy of
            ReadyErased _ rdy' -> castPushFieldsRep sig rt d ws acc j rco xs0 (Succ (Succ k)) kos' es kos0 es0 slots ok0 rdy' rest ifields
            ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig rt d ws acc j rco xs0 k kos es kos0 es0 (SSizeOrd _ _ _ _ : slots) (SlotsSizeOrd _ ok0) rdy okNext ifields = case kos of
    _ : kos' -> case okNext of
        SlotsSizeOrd _ rest -> case rdy of
            ReadyErased _ rdy' -> castPushFieldsRep sig rt d ws acc j rco xs0 (Succ (Succ k)) kos' es kos0 es0 slots ok0 rdy' rest ifields
            ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig rt d ws acc j rco xs0 k kos es kos0 es0 (SPrimField _ : slots) (SlotsPrim _ ok0) rdy okNext ifields = case es of
    _ : es' -> case okNext of
        SlotsPrim _ rest -> case ifields of
            IFCons ip irest -> case rdy of
                ReadyPrim rdy' -> IFCons ip (castPushFieldsRep sig rt d ws acc j rco xs0 (Succ k) kos es' kos0 es0 slots ok0 rdy' rest irest)
                ReadyErased er _ -> case er of {}
                ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig rt d ws acc j rco xs0 k kos es kos0 es0 (SField _ _ : slots) (SlotsField _ ok0) rdy okNext ifields = case es of
    e : es' -> case okNext of
        SlotsField dcast rest -> case ifields of
            IFCons ip irest -> case rdy of
                ReadyErased er _ -> case er of {}
                ReadyLazy _ rdy' -> case dcast of
                    TyCastR de hrco _ ->
                        IFCons
                            (castClosedPosRep sig rt d ws acc e (RCoField j k xs0 kos0 es0 rco) de hrco dcast ip)
                            (castPushFieldsRep sig rt d ws acc j rco xs0 (Succ k) kos es' kos0 es0 slots ok0 rdy' rest irest)
                    TyCastRPrim de hrco ->
                        IFCons
                            (castClosedPosRep sig rt d ws acc e (RCoField j k xs0 kos0 es0 rco) de hrco dcast ip)
                            (castPushFieldsRep sig rt d ws acc j rco xs0 (Succ k) kos es' kos0 es0 slots ok0 rdy' rest irest)

-- | Evaluated constructor value after forcing any fused cast stack: either a bare constructor or an irreducible cast value.
type ForcedConVal :: Sig -> Nat -> Expr -> Nat -> List Ty -> List SlotTag -> List Ty -> List RArg -> List Expr -> Type
data ForcedConVal sig d e j ts ord xs kos es where
    FCVBare ::
        ClosedSteps sig e (ECon d j ts ord xs kos es) ->
        FieldsReady ELit ord es ->
        ForcedConVal sig d e j ts ord xs kos es
    FCVCast ::
        foreach (r0 :: RCo) ->
        ClosedSteps sig e (ECastR (ECon d j ts ord xs kos es) r0) ->
        CastRValue sig [] (ECon d j ts ord xs kos es) r0 ->
        FieldsReady ELit ord es ->
        ForcedConVal sig d e j ts ord xs kos es

-- | Evaluated 'MuData' after forcing any fused cast stack into either a bare constructor or a 'CastRValue'.
type ForcedMuData :: Sig -> RoleTable -> Nat -> List (Expr -> Type) -> List (List PosCode) -> Expr -> Type
data ForcedMuData sig rt d env codes e where
    MkForcedMuData ::
        forall sig rt d env codes e.
        foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (conCodes :: List PosCode) ->
        Lookup codes j conCodes ->
        ForcedConVal sig d e j ts ord xs kos es ->
        InterpFields sig env (MuData sig rt d env codes) conCodes es ->
        ForcedMuData sig rt d env codes e

-- | Prepend closed reduction steps to a 'ForcedConVal'.
prependForcedConVal ::
    ClosedSteps sig e1 e2 ->
    ForcedConVal sig d e2 j ts ord xs kos es ->
    ForcedConVal sig d e1 j ts ord xs kos es
prependForcedConVal s (FCVBare st rdy) = FCVBare (stepsTrans s st) rdy
prependForcedConVal s (FCVCast r0 st crv rdy) = FCVCast r0 (stepsTrans s st) crv rdy

-- | Prepend closed reduction steps to a 'ForcedMuData'.
prependForcedMuData ::
    ClosedSteps sig e1 e2 ->
    ForcedMuData sig rt d env codes e2 ->
    ForcedMuData sig rt d env codes e1
prependForcedMuData s (MkForcedMuData j ts ord xs kos es conCodes lcode fcv ifields) =
    MkForcedMuData j ts ord xs kos es conCodes lcode (prependForcedConVal s fcv) ifields

-- | Force a 'ConVal' under a pending 'CastStack' to a weak-head normal form (structural on 'ConVal').
forceConValNorm ::
    foreach (sig :: Sig) (d :: Nat) ->
    WfSig sig ->
    foreach (cs :: CastStack) (e :: Expr) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    HasType sig [] (wrapCS cs e) t ->
    ConVal sig d e j ts ord xs kos es ->
    NormalizesTo sig (wrapCS cs e)
forceConValNorm sig d ws cs e j ts ord xs kos es de (CVBare ncs rdy) = case cs of
    CSNone ->
        NormalizesTo (ECon d j ts ord xs kos es) (ncsToSteps ncs) (VCon rdy)
    CSNom co ->
        let stepsToCast = liftCastNonCast co ncs
            dcastV0 = preserveSteps sig ws (ECast e co) (ECast (ECon d j ts ord xs kos es) co) de stepsToCast
         in case progress sig ws (ECast (ECon d j ts ord xs kos es) co) dcastV0 of
                Done v -> case v of {}
                Next eNext stPush -> case stPush of
                    SCastCong _ stBad -> valueNoStep (VCon rdy) stBad
                    SCastLam lv -> case lv of {}
                    SCastCon ready' hco eqSp ->
                        NormalizesTo
                            (ECastR (ECon d j ts ord xs kos es) (RCoSub co))
                            (stepsTrans stepsToCast (stepsSingle stPush))
                            (VCastR (CRVCast ready' (RCSub hco) eqSp))
                    SPush ld lcon ready' _ _ ->
                        case algDeclVal sig ld of
                            Is2 ks csCons -> case lookupVal csCons lcon of
                                Is (MkCon slots) -> case castConSlotsOk dcastV0 ld lcon of
                                    ConSlotsOk ok0 ->
                                        let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                                         in NormalizesTo
                                                eNext
                                                (stepsTrans stepsToCast (stepsSingle stPush))
                                                (VCon (readyKpushEs slots c0 xs kos es ok0 ready'))
    CSRep rco ->
        let stepsToCast = liftCastRNonCast rco ncs
            dcastV0 = preserveSteps sig ws (ECastR e rco) (ECastR (ECon d j ts ord xs kos es) rco) de stepsToCast
         in case progress sig ws (ECastR (ECon d j ts ord xs kos es) rco) dcastV0 of
                Done v -> NormalizesTo (ECastR (ECon d j ts ord xs kos es) rco) stepsToCast v
                Next eNext stPush -> case stPush of
                    SCastRCong _ stBad -> valueNoStep (VCon rdy) stBad
                    SPushRCon ready' _ _ ->
                        NormalizesTo
                            eNext
                            (stepsTrans stepsToCast (stepsSingle stPush))
                            (VCon (readyPushEsOrdR ord j rco xs Zero kos es kos es ready'))
forceConValNorm sig d ws cs e j ts ord xs kos es de (CVNom e0 c0 cv0 ncs) = case cs of
    CSNone ->
        let steps0 = ncsToSteps ncs
            de0 = preserveSteps sig ws e (ECast e0 c0) de steps0
         in case forceConValNorm sig d ws (CSNom c0) e0 j ts ord xs kos es de0 cv0 of
                NormalizesTo v st val -> NormalizesTo v (stepsTrans steps0 st) val
    CSNom c1 ->
        let steps0 = stepsTrans (liftCastNonCast c1 ncs) (stepsSingle SCastTrans)
            de0 = preserveSteps sig ws (ECast e c1) (ECast e0 (CoTrans c0 c1)) de steps0
         in case forceConValNorm sig d ws (CSNom (CoTrans c0 c1)) e0 j ts ord xs kos es de0 cv0 of
                NormalizesTo v st val -> NormalizesTo v (stepsTrans steps0 st) val
    CSRep r1 ->
        let steps0 = stepsTrans (liftCastRNonCast r1 ncs) (stepsSingle SCastRNom)
            de0 = preserveSteps sig ws (ECastR e r1) (ECastR e0 (RCoTrans (RCoSub c0) r1)) de steps0
         in case forceConValNorm sig d ws (CSRep (RCoTrans (RCoSub c0) r1)) e0 j ts ord xs kos es de0 cv0 of
                NormalizesTo v st val -> NormalizesTo v (stepsTrans steps0 st) val
forceConValNorm sig d ws cs e j ts ord xs kos es de (CVRep e0 r0 cv0 ncs) = case cs of
    CSNone ->
        let steps0 = ncsToSteps ncs
            de0 = preserveSteps sig ws e (ECastR e0 r0) de steps0
         in case forceConValNorm sig d ws (CSRep r0) e0 j ts ord xs kos es de0 cv0 of
                NormalizesTo v st val -> NormalizesTo v (stepsTrans steps0 st) val
    CSNom c1 ->
        let steps0 = stepsTrans (liftCastNonCast c1 ncs) (stepsSingle SCastNomR)
            de0 = preserveSteps sig ws (ECast e c1) (ECastR e0 (RCoTrans r0 (RCoSub c1))) de steps0
         in case forceConValNorm sig d ws (CSRep (RCoTrans r0 (RCoSub c1))) e0 j ts ord xs kos es de0 cv0 of
                NormalizesTo v st val -> NormalizesTo v (stepsTrans steps0 st) val
    CSRep r1 ->
        let steps0 = stepsTrans (liftCastRNonCast r1 ncs) (stepsSingle SCastRTrans)
            de0 = preserveSteps sig ws (ECastR e r1) (ECastR e0 (RCoTrans r0 r1)) de steps0
         in case forceConValNorm sig d ws (CSRep (RCoTrans r0 r1)) e0 j ts ord xs kos es de0 cv0 of
                NormalizesTo v st val -> NormalizesTo v (stepsTrans steps0 st) val

-- | Finish a nominal constructor-cast push once 'SPush' has fired.
castClosedMuNomPush ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) ->
    WfSig sig ->
    AllCastClosed sig env ->
    foreach (e :: Expr) (co :: Co) (j :: Nat) (ts :: List Ty) (ks :: List Kind) (cs :: List Con) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (conCodes :: List PosCode) (eNext :: Expr) ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    ClosedSteps sig (ECast e co) (ECast (ECon d j ts (slotOrder slots) xs kos es) co) ->
    HasType sig [] (ECast (ECon d j ts (slotOrder slots) xs kos es) co) t2 ->
    Lookup codes j conCodes ->
    FieldsReady ELit (slotOrder slots) es ->
    InterpFields sig env (MuData sig rt d env codes) conCodes es ->
    Step sig [] (ECast (ECon d j ts (slotOrder slots) xs kos es) co) eNext ->
    CoHas sig [] co u1 u2 ->
    tConSpine u2 :~: IsConSpine d ts' ->
    eNext
        :~: ECon
                d
                j
                ts'
                (slotOrder slots)
                (kpushXs slots (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es)
                (kpushKos slots (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es)
                (kpushEs slots (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es) ->
    ForcedMuData sig rt d env codes (ECast e co)
castClosedMuNomPush sig rt d ws acc _ co j ts ks _ slots xs kos es conCodes _ ld lcon stepsToCast dcastV0 lcode ready' ifields stPush hco eqPush eqNext =
    case coEnds sig [] co hco of
        Is2 _ u2 -> case isConSpineVal (tConSpine u2) eqPush of
            Is2 _ ts2 -> case eqNext of
                Refl ->
                    let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                        dNext = preserve sig ws (ECast (ECon d j ts (slotOrder slots) xs kos es) co) dcastV0 stPush
                     in case dNext of
                            TyCon ld' lcon' _ okNext -> case lookupAlgUnique ld ld' of
                                AlgEq Refl Refl -> case lookupUnique lcon lcon' of
                                    Refl -> case castConSlotsOk dcastV0 ld lcon of
                                        ConSlotsOk ok0 ->
                                            MkForcedMuData
                                                j
                                                ts2
                                                (slotOrder slots)
                                                (kpushXs slots c0 xs kos es)
                                                (kpushKos slots c0 xs kos es)
                                                (kpushEs slots c0 xs kos es)
                                                conCodes
                                                lcode
                                                (FCVBare (stepsTrans stepsToCast (stepsSingle stPush)) (readyKpushEs slots c0 xs kos es ok0 ready'))
                                                (castPushFieldsNom sig rt d ws acc c0 xs kos es slots ok0 ready' okNext ifields)

-- | Finish a representational constructor-cast push once 'SPushRCon' has fired.
castClosedMuRepPush ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) ->
    WfSig sig ->
    AllCastClosed sig env ->
    foreach (rco :: RCo) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (conCodes :: List PosCode) (eNext :: Expr) ->
    HasType sig [] (ECastR (ECon d j ts ord xs kos es) rco) t2 ->
    Lookup codes j conCodes ->
    FieldsReady ELit ord es ->
    InterpFields sig env (MuData sig rt d env codes) conCodes es ->
    Step sig [] (ECastR (ECon d j ts ord xs kos es) rco) eNext ->
    RCoHas sig [] rco u1 u2 ->
    tConSpine u2 :~: IsConSpine d ts' ->
    eNext :~: ECon d j ts' ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es) ->
    ForcedMuData sig rt d env codes (ECastR (ECon d j ts ord xs kos es) rco)
castClosedMuRepPush sig rt d ws acc rco j ts ord xs kos es conCodes _ dcastR lcode ready' ifields stPush hrco eqPush eqNext =
    case rcoEnds sig [] rco hrco of
        Is2 _ u2 -> case isConSpineVal (tConSpine u2) eqPush of
            Is2 _ ts2 -> case eqNext of
                Refl ->
                    let dNext = preserve sig ws (ECastR (ECon d j ts ord xs kos es) rco) dcastR stPush
                     in case dNext of
                            TyCon ld lcon _ okNext -> case algDeclVal sig ld of
                                Is2 _ cs -> case lookupVal cs lcon of
                                    Is (MkCon slots) -> case castRConSlotsOk dcastR ld lcon of
                                        ConSlotsOk ok0 ->
                                            MkForcedMuData
                                                j
                                                ts2
                                                ord
                                                (pushXsOrdR ord j rco xs Zero xs kos es)
                                                (pushKosOrdR ord j rco xs Zero kos es kos es)
                                                (pushEsOrdR ord j rco xs Zero kos es kos es)
                                                conCodes
                                                lcode
                                                (FCVBare (stepsSingle stPush) (readyPushEsOrdR ord j rco xs Zero kos es kos es ready'))
                                                (castPushFieldsRep sig rt d ws acc j rco xs Zero kos es kos es slots ok0 ready' okNext ifields)

-- | Force an unpacked 'MuData' under a pending 'CastStack' (structural on 'ConVal').
forceMuDataCV ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) ->
    WfSig sig ->
    AllCastClosed sig env ->
    foreach (cs :: CastStack) (e :: Expr) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (conCodes :: List PosCode) ->
    HasType sig [] (wrapCS cs e) t ->
    Lookup codes j conCodes ->
    ConVal sig d e j ts ord xs kos es ->
    InterpFields sig env (MuData sig rt d env codes) conCodes es ->
    ForcedMuData sig rt d env codes (wrapCS cs e)
forceMuDataCV sig rt d ws acc cs e j ts ord xs kos es conCodes de lcode (CVBare ncs ready) ifields = case cs of
    CSNone ->
        MkForcedMuData j ts ord xs kos es conCodes lcode (FCVBare (ncsToSteps ncs) ready) ifields
    CSNom co ->
        let stepsToCast = liftCastNonCast co ncs
            dcastV0 = preserveSteps sig ws (ECast e co) (ECast (ECon d j ts ord xs kos es) co) de stepsToCast
         in case progress sig ws (ECast (ECon d j ts ord xs kos es) co) dcastV0 of
                Done v -> case v of {}
                Next eNext stPush -> case stPush of
                    SCastCong _ stBad -> valueNoStep (VCon ready) stBad
                    SCastLam lv -> case lv of {}
                    SCastCon ready' hco eqSp ->
                        MkForcedMuData
                            j
                            ts
                            ord
                            xs
                            kos
                            es
                            conCodes
                            lcode
                            (FCVCast (RCoSub co) (stepsTrans stepsToCast (stepsSingle stPush)) (CRVCast ready' (RCSub hco) eqSp) ready')
                            ifields
                    SPush ld lcon ready' hco eqPush ->
                        case algDeclVal sig ld of
                            Is2 ks csCons -> case lookupVal csCons lcon of
                                Is (MkCon slots) ->
                                    castClosedMuNomPush sig rt d ws acc e co j ts ks csCons slots xs kos es conCodes eNext ld lcon stepsToCast dcastV0 lcode ready' ifields stPush hco eqPush Refl
    CSRep rco ->
        let stepsToCast = liftCastRNonCast rco ncs
            dcastV0 = preserveSteps sig ws (ECastR e rco) (ECastR (ECon d j ts ord xs kos es) rco) de stepsToCast
         in case progress sig ws (ECastR (ECon d j ts ord xs kos es) rco) dcastV0 of
                Done (VCastR crv) ->
                    MkForcedMuData j ts ord xs kos es conCodes lcode (FCVCast rco stepsToCast crv ready) ifields
                Next eNext stPush -> case stPush of
                    SCastRCong _ stBad -> valueNoStep (VCon ready) stBad
                    SPushRCon ready' hrco eqPush ->
                        prependForcedMuData
                            stepsToCast
                            (castClosedMuRepPush sig rt d ws acc rco j ts ord xs kos es conCodes eNext dcastV0 lcode ready' ifields stPush hrco eqPush Refl)
forceMuDataCV sig rt d ws acc cs e j ts ord xs kos es conCodes de lcode (CVNom e0 c0 cv0 ncs) ifields = case cs of
    CSNone ->
        let steps0 = ncsToSteps ncs
            de0 = preserveSteps sig ws e (ECast e0 c0) de steps0
         in prependForcedMuData steps0 (forceMuDataCV sig rt d ws acc (CSNom c0) e0 j ts ord xs kos es conCodes de0 lcode cv0 ifields)
    CSNom c1 ->
        let steps0 = stepsTrans (liftCastNonCast c1 ncs) (stepsSingle SCastTrans)
            de0 = preserveSteps sig ws (ECast e c1) (ECast e0 (CoTrans c0 c1)) de steps0
         in prependForcedMuData steps0 (forceMuDataCV sig rt d ws acc (CSNom (CoTrans c0 c1)) e0 j ts ord xs kos es conCodes de0 lcode cv0 ifields)
    CSRep r1 ->
        let steps0 = stepsTrans (liftCastRNonCast r1 ncs) (stepsSingle SCastRNom)
            de0 = preserveSteps sig ws (ECastR e r1) (ECastR e0 (RCoTrans (RCoSub c0) r1)) de steps0
         in prependForcedMuData steps0 (forceMuDataCV sig rt d ws acc (CSRep (RCoTrans (RCoSub c0) r1)) e0 j ts ord xs kos es conCodes de0 lcode cv0 ifields)
forceMuDataCV sig rt d ws acc cs e j ts ord xs kos es conCodes de lcode (CVRep e0 r0 cv0 ncs) ifields = case cs of
    CSNone ->
        let steps0 = ncsToSteps ncs
            de0 = preserveSteps sig ws e (ECastR e0 r0) de steps0
         in prependForcedMuData steps0 (forceMuDataCV sig rt d ws acc (CSRep r0) e0 j ts ord xs kos es conCodes de0 lcode cv0 ifields)
    CSNom c1 ->
        let steps0 = stepsTrans (liftCastNonCast c1 ncs) (stepsSingle SCastNomR)
            de0 = preserveSteps sig ws (ECast e c1) (ECastR e0 (RCoTrans r0 (RCoSub c1))) de steps0
         in prependForcedMuData steps0 (forceMuDataCV sig rt d ws acc (CSRep (RCoTrans r0 (RCoSub c1))) e0 j ts ord xs kos es conCodes de0 lcode cv0 ifields)
    CSRep r1 ->
        let steps0 = stepsTrans (liftCastRNonCast r1 ncs) (stepsSingle SCastRTrans)
            de0 = preserveSteps sig ws (ECastR e r1) (ECastR e0 (RCoTrans r0 r1)) de steps0
         in prependForcedMuData steps0 (forceMuDataCV sig rt d ws acc (CSRep (RCoTrans r0 r1)) e0 j ts ord xs kos es conCodes de0 lcode cv0 ifields)

-- | Force a 'MuData' under a pending 'CastStack'.
forceMuData ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) ->
    WfSig sig ->
    AllCastClosed sig env ->
    foreach (cs :: CastStack) (e :: Expr) ->
    HasType sig [] (wrapCS cs e) t ->
    MuData sig rt d env codes e ->
    ForcedMuData sig rt d env codes (wrapCS cs e)
forceMuData sig rt d ws acc cs e de (MkMuData j ts ord xs kos es conCodes lcode cv ifields) =
    forceMuDataCV sig rt d ws acc cs e j ts ord xs kos es conCodes de lcode cv ifields

-- | Every Level-0 skeleton predicate satisfies 'CastClosed' unconditionally.
castClosedRed0Uncond ::
    foreach (sig :: Sig) (rt :: RoleTable) (s :: SkelTy) ->
    CastClosed sig (Red0 sig rt s)
castClosedRed0Uncond sig _ SKMatch = castClosedMatch sig
castClosedRed0Uncond sig _ SKMult = castClosedMult sig
castClosedRed0Uncond sig _ (SKPrim _) = castClosedPrim sig
castClosedRed0Uncond sig _ (SKArr _ _) = castClosedArr sig
castClosedRed0Uncond sig _ (SKBox _) = castClosedBox sig
castClosedRed0Uncond sig _ (SKCoArr _) = castClosedCoArr sig
castClosedRed0Uncond sig _ (SKCoArrR _) = castClosedCoArrR sig
castClosedRed0Uncond _ _ (SKCon _ _) = castClosedMu

-- | Pointwise 'CastClosed' for any 'Red0List' (structural on the list).
allCastClosedRed0 ::
    foreach (sig :: Sig) (rt :: RoleTable) (ss :: List SkelTy) ->
    AllCastClosed sig (Red0List sig rt ss)
allCastClosedRed0 sig _ [] _ = castClosedMatch sig
allCastClosedRed0 sig rt (s : _) (Is Zero) = castClosedRed0Uncond sig rt s
allCastClosedRed0 sig rt (_ : ss) (Is (Succ n)) = allCastClosedRed0 sig rt ss (Is n)

-- | Every declaration-bounded 'SkelTy' satisfies 'CastClosed'.
castClosedRed0 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    foreach (s :: SkelTy) ->
    DeclBoundSkel (lenSig sig) s ->
    CastClosed sig (Red0 sig rt s)
castClosedRed0 sig rt _ _ s _ = castClosedRed0Uncond sig rt s

-- | Eliminate 'RedArr' on a closed application @EApp f u@, pushing casts through 'SPushRApp'/'SPushRAppR'.
elimRedArr ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    foreach (sA :: SkelTy) (sB :: SkelTy) (f :: Expr) (u :: Expr) ->
    DeclBoundSkel (lenSig sig) sA ->
    DeclBoundSkel (lenSig sig) sB ->
    HasType sig [] (EApp f u) res ->
    Red0 sig rt (SKArr sA sB) f ->
    Red0 sig rt sA u ->
    Red0 sig rt sB (EApp f u)
elimRedArr sig rt ws ls sA sB f u dbA dbB dapp (RedArr lam av fn) ru =
    case av of
        AVBareLam (Is tm) (Is mp) (Is a) (Is b) st ->
            let stepsL = stepsAppL st
                dLamApp = preserveNcs sig ws (EApp f u) (EApp (ELam tm mp a b) u) dapp stepsL
             in red0Expand sig rt sB stepsL (fn (Is u) dLamApp ru)
        AVBareLamR (Is tm) (Is vis) (Is mp) (Is a) (Is b) st ->
            let stepsL = stepsAppL st
                dLamApp = preserveNcs sig ws (EApp f u) (EApp (ELamR tm vis mp a b) u) dapp stepsL
             in red0Expand sig rt sB stepsL (fn (Is u) dLamApp ru)
        AVCastLam (Is tm) (Is mp) (Is a) (Is b) (Is r0) st ->
            let stepsToPush = ncsTrans (stepsAppL st) (ncsSingle Refl SPushRApp)
                dPushed = preserveNcs sig ws (EApp f u) (ECastR (EApp (ELam tm mp a b) (ECastR u (RCoSym (RCoFunDom r0)))) (RCoFunInst r0 u)) dapp stepsToPush
             in elimPushedApp sig rt ws ls sA sB (ELam tm mp a b) u r0 dbA dbB dPushed fn ru stepsToPush
        AVCastLamR (Is tm) (Is vis) (Is mp) (Is a) (Is b) (Is r0) st ->
            let stepsToPush = ncsTrans (stepsAppL st) (ncsSingle Refl SPushRAppR)
                dPushed = preserveNcs sig ws (EApp f u) (ECastR (EApp (ELamR tm vis mp a b) (ECastR u (RCoSym (RCoFunDom r0)))) (RCoFunInst r0 u)) dapp stepsToPush
             in elimPushedApp sig rt ws ls sA sB (ELamR tm vis mp a b) u r0 dbA dbB dPushed fn ru stepsToPush

-- | Shared helper extracting cast evidence from a pushed function application @ECastR (EApp lam (ECastR u _)) _@.
elimPushedApp ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    foreach (sA :: SkelTy) (sB :: SkelTy) (lam :: Expr) (u :: Expr) (r0 :: RCo) ->
    DeclBoundSkel (lenSig sig) sA ->
    DeclBoundSkel (lenSig sig) sB ->
    HasType sig [] (ECastR (EApp lam (ECastR u (RCoSym (RCoFunDom r0)))) (RCoFunInst r0 u)) res ->
    (forall (x :: Expr) (r :: Ty). Is x -> HasType sig [] (EApp lam x) r -> Red0 sig rt sA x -> Red0 sig rt sB (EApp lam x)) ->
    Red0 sig rt sA u ->
    ClosedNonCast sig orig (ECastR (EApp lam (ECastR u (RCoSym (RCoFunDom r0)))) (RCoFunInst r0 u)) ->
    Red0 sig rt sB orig
elimPushedApp sig rt ws ls sA sB lam u r0 dbA dbB dPushed fn ru stepsToPush =
    case dPushed of
        TyCastR dInner hrcoRes _ -> elimPushedAppInner sig rt ws ls sA sB lam u r0 dbA dbB dInner hrcoRes dPushed fn ru stepsToPush
        TyCastRPrim dInner hrcoRes -> elimPushedAppInner sig rt ws ls sA sB lam u r0 dbA dbB dInner hrcoRes dPushed fn ru stepsToPush
  where
    elimPushedAppInner ::
        foreach (sig' :: Sig) (rt' :: RoleTable) ->
        WfSig sig' ->
        LogicalSig sig' ->
        foreach (sA' :: SkelTy) (sB' :: SkelTy) (lam' :: Expr) (u' :: Expr) (r0' :: RCo) ->
        DeclBoundSkel (lenSig sig') sA' ->
        DeclBoundSkel (lenSig sig') sB' ->
        HasType sig' [] (EApp lam' (ECastR u' (RCoSym (RCoFunDom r0')))) res1 ->
        RCoHas sig' [] (RCoFunInst r0' u') res1 res2 ->
        HasType sig' [] (ECastR (EApp lam' (ECastR u' (RCoSym (RCoFunDom r0')))) (RCoFunInst r0' u')) res2 ->
        (forall (x :: Expr) (r :: Ty). Is x -> HasType sig' [] (EApp lam' x) r -> Red0 sig' rt' sA' x -> Red0 sig' rt' sB' (EApp lam' x)) ->
        Red0 sig' rt' sA' u' ->
        ClosedNonCast sig' orig' (ECastR (EApp lam' (ECastR u' (RCoSym (RCoFunDom r0')))) (RCoFunInst r0' u')) ->
        Red0 sig' rt' sB' orig'
    elimPushedAppInner sig' rt' ws' ls' sA' sB' lam' u' r0' dbA' dbB' dInner hrcoRes dP fn' ru' steps' =
        let castArg :: HasType sig' [] (ECastR u' (RCoSym (RCoFunDom r0'))) dom -> Red0 sig' rt' sA' (ECastR u' (RCoSym (RCoFunDom r0')))
            castArg duCast@(TyCastR du hrcoDom _) = applyCastRep (castClosedRed0 sig' rt' ws' ls' sA' dbA') u' (RCoSym (RCoFunDom r0')) du hrcoDom duCast ru'
            castArg duCast@(TyCastRPrim du hrcoDom) = applyCastRep (castClosedRed0 sig' rt' ws' ls' sA' dbA') u' (RCoSym (RCoFunDom r0')) du hrcoDom duCast ru'
            ruCast' = case dInner of
                TyApp _ duCast -> castArg duCast
                TyAppR _ duCast -> castArg duCast
            rbInner = fn' (Is (ECastR u' (RCoSym (RCoFunDom r0')))) dInner ruCast'
            rbPushed = applyCastRep (castClosedRed0 sig' rt' ws' ls' sB' dbB') (EApp lam' (ECastR u' (RCoSym (RCoFunDom r0')))) (RCoFunInst r0' u') dInner hrcoRes dP rbInner
         in red0Expand sig' rt' sB' steps' rbPushed

-- | Eliminate 'RedBox' on a closed index-type application @ETApp f t@.
elimRedBox ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    foreach (sB :: SkelTy) (f :: Expr) (t :: Ty) ->
    DeclBoundSkel (lenSig sig) sB ->
    HasType sig [] (ETApp f t) res ->
    Red0 sig rt (SKBox sB) f ->
    Red0 sig rt sB (ETApp f t)
elimRedBox sig rt ws ls sB f t dbB dtapp (RedBox _ bv fn) =
    case bv of
        BVBare (Is tm) (Is a) (Is b) st ->
            let stepsL = stepsTAppL st
                dLam = preserveNcs sig ws (ETApp f t) (ETApp (ETLam tm (KTy a) b) t) dtapp stepsL
             in red0Expand sig rt sB stepsL (fn (Is t) dLam)
        BVCast (Is tm) (Is a) (Is b) (Is r0) st ->
            let stepsL = stepsTAppL st
                dCastApp = preserveNcs sig ws (ETApp f t) (ETApp (ECastR (ETLam tm (KTy a) b) r0) t) dtapp stepsL
             in case progress sig ws (ETApp (ECastR (ETLam tm (KTy a) b) r0) t) dCastApp of
                    Done v -> case v of {}
                    Next _ stPush -> case stPush of
                        STAppL stBad -> valueNoStep (VCastR (CRVLam LVTLam)) stBad
                        SPushRTAppArr shk _ -> case shk of {}
                        SPushRTAppK _ ->
                            let stepsToPush = ncsTrans stepsL (ncsSingle Refl stPush)
                                dPushed = preserveNcs sig ws (ETApp f t) (ECastR (ETApp (ETLam tm (KTy a) b) (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r0)))))) (RCoInstK r0 t)) dtapp stepsToPush
                             in case dPushed of
                                    TyCastR dInner hrcoRes _ ->
                                        red0Expand
                                            sig
                                            rt
                                            sB
                                            stepsToPush
                                            (applyCastRep (castClosedRed0 sig rt ws ls sB dbB) (ETApp (ETLam tm (KTy a) b) (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r0)))))) (RCoInstK r0 t) dInner hrcoRes dPushed (fn (Is (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r0)))))) dInner))
                                    TyCastRPrim dInner hrcoRes ->
                                        red0Expand
                                            sig
                                            rt
                                            sB
                                            stepsToPush
                                            (applyCastRep (castClosedRed0 sig rt ws ls sB dbB) (ETApp (ETLam tm (KTy a) b) (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r0)))))) (RCoInstK r0 t) dInner hrcoRes dPushed (fn (Is (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r0)))))) dInner))

-- | Eliminate 'RedCoArr' on a closed nominal coercion application @ECoApp f co@.
elimRedCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    foreach (sB :: SkelTy) (f :: Expr) (co :: Co) ->
    DeclBoundSkel (lenSig sig) sB ->
    HasType sig [] (ECoApp f co) res ->
    Red0 sig rt (SKCoArr sB) f ->
    Red0 sig rt sB (ECoApp f co)
elimRedCoArr sig rt ws ls sB f co dbB dcoapp (RedCoArr _ cv fn) =
    case cv of
        CAVBare (Is t1) (Is t2) (Is b) st ->
            let stepsL = stepsCoAppL st
                dLam = preserveNcs sig ws (ECoApp f co) (ECoApp (ECoLam t1 t2 b) co) dcoapp stepsL
             in red0Expand sig rt sB stepsL (fn (Is co) dLam)
        CAVCast (Is t1) (Is t2) (Is b) (Is r0) st ->
            let stepsToPush = ncsTrans (stepsCoAppL st) (ncsSingle Refl SPushRCoApp)
                dPushed = preserveNcs sig ws (ECoApp f co) (ECastR (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL r0) (CoTrans co (CoSym (CoCoArrR r0))))) (RCoCoInst r0 co)) dcoapp stepsToPush
             in case dPushed of
                    TyCastR dInner hrcoRes _ ->
                        red0Expand
                            sig
                            rt
                            sB
                            stepsToPush
                            (applyCastRep (castClosedRed0 sig rt ws ls sB dbB) (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL r0) (CoTrans co (CoSym (CoCoArrR r0))))) (RCoCoInst r0 co) dInner hrcoRes dPushed (fn (Is (CoTrans (CoCoArrL r0) (CoTrans co (CoSym (CoCoArrR r0))))) dInner))
                    TyCastRPrim dInner hrcoRes ->
                        red0Expand
                            sig
                            rt
                            sB
                            stepsToPush
                            (applyCastRep (castClosedRed0 sig rt ws ls sB dbB) (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL r0) (CoTrans co (CoSym (CoCoArrR r0))))) (RCoCoInst r0 co) dInner hrcoRes dPushed (fn (Is (CoTrans (CoCoArrL r0) (CoTrans co (CoSym (CoCoArrR r0))))) dInner))

-- | Eliminate 'RedCoArrR' on a closed representational coercion application @ECoAppR f rco@.
elimRedCoArrR ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    foreach (sB :: SkelTy) (f :: Expr) (rco :: RCo) ->
    DeclBoundSkel (lenSig sig) sB ->
    HasType sig [] (ECoAppR f rco) res ->
    Red0 sig rt (SKCoArrR sB) f ->
    Red0 sig rt sB (ECoAppR f rco)
elimRedCoArrR sig rt ws ls sB f rco dbB dcoapp (RedCoArrR _ cv fn) =
    case cv of
        CARBare (Is t1) (Is t2) (Is b) st ->
            let stepsL = stepsCoAppRL st
                dLam = preserveNcs sig ws (ECoAppR f rco) (ECoAppR (ECoLamR t1 t2 b) rco) dcoapp stepsL
             in red0Expand sig rt sB stepsL (fn (Is rco) dLam)
        CARCast (Is t1) (Is t2) (Is b) (Is r0) st ->
            let stepsToPush = ncsTrans (stepsCoAppRL st) (ncsSingle Refl SPushRCoAppR)
                dPushed = preserveNcs sig ws (ECoAppR f rco) (ECastR (ECoAppR (ECoLamR t1 t2 b) (RCoTrans (RCoRCoArrL r0) (RCoTrans rco (RCoSym (RCoRCoArrR r0))))) (RCoRCoInst r0 rco)) dcoapp stepsToPush
             in case dPushed of
                    TyCastR dInner hrcoRes _ ->
                        red0Expand
                            sig
                            rt
                            sB
                            stepsToPush
                            (applyCastRep (castClosedRed0 sig rt ws ls sB dbB) (ECoAppR (ECoLamR t1 t2 b) (RCoTrans (RCoRCoArrL r0) (RCoTrans rco (RCoSym (RCoRCoArrR r0))))) (RCoRCoInst r0 rco) dInner hrcoRes dPushed (fn (Is (RCoTrans (RCoRCoArrL r0) (RCoTrans rco (RCoSym (RCoRCoArrR r0))))) dInner))
                    TyCastRPrim dInner hrcoRes ->
                        red0Expand
                            sig
                            rt
                            sB
                            stepsToPush
                            (applyCastRep (castClosedRed0 sig rt ws ls sB dbB) (ECoAppR (ECoLamR t1 t2 b) (RCoTrans (RCoRCoArrL r0) (RCoTrans rco (RCoSym (RCoRCoArrR r0))))) (RCoRCoInst r0 rco) dInner hrcoRes dPushed (fn (Is (RCoTrans (RCoRCoArrL r0) (RCoTrans rco (RCoSym (RCoRCoArrR r0))))) dInner))

--------------------------------------------------------------------------------
-- Section 5: Unconditional DeclBoundSkel, LogicalKind weakening/subst, Regularity, red1ToRed0
--------------------------------------------------------------------------------

-- | Dummy closed type used in unused substitution components (matches 'DHCore.Dep.Regularity').
type DummyTy = TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))

-- | Dummy nominal reflexivity evidence used in unused substitution components.
type DummyK = RANom (CoRefl DummyTy)

-- | Dummy type expression used in unused substitution components.
type DummyE = ETy DummyTy

-- | Dummy lowering replacement used by 'lowerTy'.
type LowerRepl = 'Repl DummyTy DummyK DummyE

-- | Exact view of 'lookupDeclAt' returning either a 'Lookup' witness or @Nothing@.
data LookupDeclView (sig :: Sig) (d :: Nat) where
    LDVFound :: Lookup sig d decl -> LookupDeclView sig d
    LDVNone :: lookupDeclAt sig d :~: Nothing -> LookupDeclView sig d

-- | Inspect 'lookupDeclAt' with its exact proof witness.
lookupDeclView :: foreach (sig :: Sig) (d :: Nat) -> LookupDeclView sig d
lookupDeclView [] _ = LDVNone Refl
lookupDeclView (_ : _) Zero = LDVFound LHere
lookupDeclView (_ : ds) (Succ d) = case lookupDeclView ds d of
    LDVFound l -> LDVFound (LThere l)
    LDVNone eq -> LDVNone eq

-- | A found declaration index in 'lookupDeclAt' is strictly less than 'lenSig'.
lookupDeclAtLtLen ::
    foreach (sig :: Sig) (d :: Nat) ->
    lookupDeclAt sig d :~: Just decl ->
    LTNat d (lenSig sig)
lookupDeclAtLtLen [] _ eq = case eq of {}
lookupDeclAtLtLen (_ : _) Zero _ = LESucc LEZero
lookupDeclAtLtLen (_ : ds) (Succ d) eq = LESucc (lookupDeclAtLtLen ds d eq)

-- | 'nthSkel' preserves 'DeclBoundSkel'.
nthSkelBounded ::
    foreach (env :: List SkelTy) (x :: Nat) ->
    DeclBoundSkels bound env ->
    DeclBoundSkel bound (nthSkel env x)
nthSkelBounded [] _ DBSKNil = DBSKMatch
nthSkelBounded (_ : _) Zero (DBSKCons db _) = db
nthSkelBounded (_ : xs) (Succ x) (DBSKCons _ rest) = nthSkelBounded xs x rest

-- | 'keepParamList' preserves 'DeclBoundSkels'.
keepParamListBounded ::
    foreach (ks :: List Kind) (rs :: List Role) (args :: List SkelTy) ->
    DeclBoundSkels bound args ->
    DeclBoundSkels bound (keepParamList ks rs args)
keepParamListBounded [] _ _ _ = DBSKNil
keepParamListBounded (_ : _) [] _ _ = DBSKNil
keepParamListBounded (_ : _) (_ : _) [] DBSKNil = DBSKNil
keepParamListBounded (KType : ks) (RNom : rs) (a : args) (DBSKCons db rest) =
    DBSKCons db (keepParamListBounded ks rs args rest)
keepParamListBounded (KType : ks) (RRep : rs) (a : args) (DBSKCons db rest) =
    DBSKCons db (keepParamListBounded ks rs args rest)
keepParamListBounded (KType : ks) (RPhant : rs) (_ : args) (DBSKCons _ rest) =
    keepParamListBounded ks rs args rest
keepParamListBounded (KUnboxed _ : ks) (_ : rs) (_ : args) (DBSKCons _ rest) =
    keepParamListBounded ks rs args rest
keepParamListBounded (KTy _ : ks) (_ : rs) (_ : args) (DBSKCons _ rest) =
    keepParamListBounded ks rs args rest
keepParamListBounded (KFun _ _ _ : ks) (_ : rs) (_ : args) (DBSKCons _ rest) =
    keepParamListBounded ks rs args rest
keepParamListBounded (KCoFun _ _ _ : ks) (_ : rs) (_ : args) (DBSKCons _ rest) =
    keepParamListBounded ks rs args rest

-- | 'maskParamList' with 'SKMatch' preserves 'DeclBoundSkels'.
maskParamListBounded ::
    foreach (ks :: List Kind) (rs :: List Role) (args :: List SkelTy) ->
    DeclBoundSkels bound args ->
    DeclBoundSkels bound (maskParamList SKMatch ks rs args)
maskParamListBounded [] _ _ _ = DBSKNil
maskParamListBounded (_ : _) [] _ _ = DBSKNil
maskParamListBounded (_ : _) (_ : _) [] DBSKNil = DBSKNil
maskParamListBounded (KType : ks) (RNom : rs) (_ : args) (DBSKCons db rest) =
    DBSKCons db (maskParamListBounded ks rs args rest)
maskParamListBounded (KType : ks) (RRep : rs) (_ : args) (DBSKCons db rest) =
    DBSKCons db (maskParamListBounded ks rs args rest)
maskParamListBounded (KType : ks) (RPhant : rs) (_ : args) (DBSKCons _ rest) =
    DBSKCons DBSKMatch (maskParamListBounded ks rs args rest)
maskParamListBounded (KUnboxed _ : ks) (_ : rs) (_ : args) (DBSKCons _ rest) =
    DBSKCons DBSKMatch (maskParamListBounded ks rs args rest)
maskParamListBounded (KTy _ : ks) (_ : rs) (_ : args) (DBSKCons _ rest) =
    DBSKCons DBSKMatch (maskParamListBounded ks rs args rest)
maskParamListBounded (KFun _ _ _ : ks) (_ : rs) (_ : args) (DBSKCons _ rest) =
    DBSKCons DBSKMatch (maskParamListBounded ks rs args rest)
maskParamListBounded (KCoFun _ _ _ : ks) (_ : rs) (_ : args) (DBSKCons _ rest) =
    DBSKCons DBSKMatch (maskParamListBounded ks rs args rest)

-- | 'revAppendSkels' preserves 'DeclBoundSkels'.
revAppendSkelsBounded ::
    foreach (xs :: List SkelTy) (acc :: List SkelTy) ->
    DeclBoundSkels bound xs ->
    DeclBoundSkels bound acc ->
    DeclBoundSkels bound (revAppendSkels xs acc)
revAppendSkelsBounded [] _ DBSKNil dAcc = dAcc
revAppendSkelsBounded (x : xs) acc (DBSKCons db rest) dAcc =
    revAppendSkelsBounded xs (x : acc) rest (DBSKCons db dAcc)

-- | 'revSkels' preserves 'DeclBoundSkels'.
revSkelsBounded ::
    foreach (xs :: List SkelTy) ->
    DeclBoundSkels bound xs ->
    DeclBoundSkels bound (revSkels xs)
revSkelsBounded xs dxs = revAppendSkelsBounded xs [] dxs DBSKNil

-- | Unconditional declaration-boundedness of 'skelUDeclApp'.
skelUDeclAppBounded ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (d :: Nat) (args :: List SkelTy) ->
    DeclBoundSkels (lenSig sig) args ->
    DeclBoundSkel (lenSig sig) (skelUDeclApp sig rt fuel d args)
skelUDeclAppBounded sig rt fuel d args dArgs = case lookupDeclView sig d of
    LDVNone Refl -> DBSKMatch
    LDVFound ld -> case lookupDeclAtSound sig ld of
        Refl -> case lookupVal sig ld of
            Is (MkDecl ks _) ->
                DBSKCon
                    (lookupDeclAtLtLen sig d (lookupDeclAtSound sig ld))
                    (keepParamListBounded ks (rolesOf rt d) args dArgs)
            Is (MkNewDecl ks rep) -> case fuel of
                Zero -> DBSKMatch
                Succ fuel' ->
                    skelUWithBounded
                        sig
                        rt
                        fuel'
                        (revSkels (maskParamList SKMatch ks (rolesOf rt d) args))
                        (eraseTy rep)
                        (revSkelsBounded (maskParamList SKMatch ks (rolesOf rt d) args) (maskParamListBounded ks (rolesOf rt d) args dArgs))
            Is (MkCoDecl _ _) -> DBSKMatch
            Is (MkFamilyDecl _ _ _) -> DBSKMatch

-- | Walk a 'UTyApp' spine in 'skelUSpine' preserving 'DeclBoundSkel' (lexicographic on @(fuel, fn)@).
skelUSpineBounded ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env :: List SkelTy) (fn :: U) (acc :: List SkelTy) ->
    DeclBoundSkels (lenSig sig) env ->
    DeclBoundSkels (lenSig sig) acc ->
    DeclBoundSkel (lenSig sig) (skelUSpine sig rt fuel env fn acc)
skelUSpineBounded sig rt fuel _ (UNode Zero d []) acc _ dAcc =
    skelUDeclAppBounded sig rt fuel d acc dAcc
skelUSpineBounded sig rt fuel env (UTyApp f a) acc dEnv dAcc =
    skelUSpineBounded
        sig
        rt
        fuel
        env
        f
        (skelUWith sig rt fuel env a : acc)
        dEnv
        (DBSKCons (skelUWithBounded sig rt fuel env a dEnv) dAcc)
skelUSpineBounded _ _ _ _ (UVar _) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (UVisibility _) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (ULit _) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (ULam _) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (UPack _ _) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (UOpen _ _) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (UApp _ _) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (UCon _ _ _) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (UBind _) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (UNom _) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (UCase _ _) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (UCaseLit _ _ _ _) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (UCaseR _ _) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (UFam _ _) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (UFix _) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (UNode Zero _ (_ : _)) _ _ _ = DBSKMatch
skelUSpineBounded _ _ _ _ (UNode (Succ _) _ _) _ _ _ = DBSKMatch

-- | Unconditional declaration-boundedness of 'skelUWith' for any 'U' (lexicographic on @(fuel, u)@).
skelUWithBounded ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env :: List SkelTy) (u :: U) ->
    DeclBoundSkels (lenSig sig) env ->
    DeclBoundSkel (lenSig sig) (skelUWith sig rt fuel env u)
skelUWithBounded _ _ _ env (UVar x) dEnv = nthSkelBounded env x dEnv
skelUWithBounded sig rt fuel env (UTyApp f a) dEnv =
    skelUSpineBounded sig rt fuel env f [skelUWith sig rt fuel env a] dEnv (DBSKCons (skelUWithBounded sig rt fuel env a dEnv) DBSKNil)
skelUWithBounded _ _ _ _ (UVisibility _) _ = DBSKMatch
skelUWithBounded _ _ _ _ (ULit _) _ = DBSKMatch
skelUWithBounded _ _ _ _ (ULam _) _ = DBSKMatch
skelUWithBounded _ _ _ _ (UPack _ _) _ = DBSKMatch
skelUWithBounded _ _ _ _ (UOpen _ _) _ = DBSKMatch
skelUWithBounded _ _ _ _ (UApp _ _) _ = DBSKMatch
skelUWithBounded _ _ _ _ (UCon _ _ _) _ = DBSKMatch
skelUWithBounded _ _ _ _ (UBind _) _ = DBSKMatch
skelUWithBounded _ _ _ _ (UNom _) _ = DBSKMatch
skelUWithBounded _ _ _ _ (UCase _ _) _ = DBSKMatch
skelUWithBounded _ _ _ _ (UCaseLit _ _ _ _) _ = DBSKMatch
skelUWithBounded _ _ _ _ (UCaseR _ _) _ = DBSKMatch
skelUWithBounded _ _ _ _ (UFam _ _) _ = DBSKMatch
skelUWithBounded _ _ _ _ (UFix _) _ = DBSKMatch
skelUWithBounded sig rt fuel env (UNode tag d as) dEnv = case tag of
    Zero -> case as of
        [] -> skelUDeclAppBounded sig rt fuel d [] DBSKNil
        _ : _ -> DBSKMatch
    Succ Zero -> skelUNode1Bounded sig rt fuel env as dEnv
    Succ (Succ Zero) -> skelUNode2Bounded sig rt fuel env as dEnv
    Succ (Succ (Succ Zero)) -> DBSKMatch
    Succ (Succ (Succ (Succ Zero))) -> case d of
        Zero -> skelUNode4Bounded sig rt fuel env as dEnv
        Succ _ -> DBSKMatch
    Succ (Succ (Succ (Succ (Succ Zero)))) -> DBSKMatch
    Succ (Succ (Succ (Succ (Succ (Succ Zero))))) -> DBSKMatch
    Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) -> DBSKMatch
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) -> DBSKMatch
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) -> case as of
        [] -> DBSKPrim
        _ : _ -> DBSKMatch
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) -> case d of
        Zero -> case as of
            [] -> DBSKMatch
            _ : _ -> DBSKMatch
        Succ _ -> DBSKMatch
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) -> case d of
        Zero -> skelUNode11Bounded sig rt fuel env as dEnv
        Succ _ -> DBSKMatch
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) -> case d of
        Zero -> case as of
            [] -> DBSKMult
            _ : _ -> DBSKMatch
        Succ _ -> DBSKMatch
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ _)))))))))))) -> DBSKMatch

-- | Helper for 'skelUWithBounded' on arrow nodes (tag 1).
skelUNode1Bounded ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env :: List SkelTy) (as :: List U) ->
    DeclBoundSkels (lenSig sig) env ->
    DeclBoundSkel (lenSig sig) (skelUNode1 sig rt fuel env as)
skelUNode1Bounded _ _ _ _ [] _ = DBSKMatch
skelUNode1Bounded _ _ _ _ [_] _ = DBSKMatch
skelUNode1Bounded _ _ _ _ [_, _] _ = DBSKMatch
skelUNode1Bounded _ _ _ _ [_, _, _] _ = DBSKMatch
skelUNode1Bounded _ _ _ _ [_, _, _, _] _ = DBSKMatch
skelUNode1Bounded sig rt fuel env [_, _, _, a, b] dEnv = case b of
    UBind body ->
        DBSKArr
            (skelUWithBounded sig rt fuel env a dEnv)
            (skelUWithBounded sig rt fuel (SKMatch : env) body (DBSKCons DBSKMatch dEnv))
    UVar _ -> DBSKMatch
    UVisibility _ -> DBSKMatch
    ULit _ -> DBSKMatch
    ULam _ -> DBSKMatch
    UPack _ _ -> DBSKMatch
    UOpen _ _ -> DBSKMatch
    UApp _ _ -> DBSKMatch
    UCon _ _ _ -> DBSKMatch
    UNode _ _ _ -> DBSKMatch
    UTyApp _ _ -> DBSKMatch
    UNom _ -> DBSKMatch
    UCase _ _ -> DBSKMatch
    UCaseLit _ _ _ _ -> DBSKMatch
    UCaseR _ _ -> DBSKMatch
    UFam _ _ -> DBSKMatch
    UFix _ -> DBSKMatch
skelUNode1Bounded _ _ _ _ (_ : _ : _ : _ : _ : _ : _) _ = DBSKMatch

-- | Helper for 'skelUWithBounded' on index-forall nodes (tag 2).
skelUNode2Bounded ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env :: List SkelTy) (as :: List U) ->
    DeclBoundSkels (lenSig sig) env ->
    DeclBoundSkel (lenSig sig) (skelUNode2 sig rt fuel env as)
skelUNode2Bounded _ _ _ _ [] _ = DBSKMatch
skelUNode2Bounded _ _ _ _ [_] _ = DBSKMatch
skelUNode2Bounded _ _ _ _ [_, _] _ = DBSKMatch
skelUNode2Bounded sig rt fuel env [_, k, b] dEnv = case k of
    UNode t d _ -> case t of
        Zero -> DBSKMatch
        Succ Zero -> DBSKMatch
        Succ (Succ Zero) -> DBSKMatch
        Succ (Succ (Succ Zero)) -> DBSKMatch
        Succ (Succ (Succ (Succ Zero))) -> DBSKMatch
        Succ (Succ (Succ (Succ (Succ Zero)))) -> DBSKMatch
        Succ (Succ (Succ (Succ (Succ (Succ Zero))))) -> case d of
            Zero -> DBSKMatch
            Succ Zero -> case b of
                UBind body -> DBSKBox (skelUWithBounded sig rt fuel (SKMatch : env) body (DBSKCons DBSKMatch dEnv))
                UVar _ -> DBSKMatch
                UVisibility _ -> DBSKMatch
                ULit _ -> DBSKMatch
                ULam _ -> DBSKMatch
                UPack _ _ -> DBSKMatch
                UOpen _ _ -> DBSKMatch
                UApp _ _ -> DBSKMatch
                UCon _ _ _ -> DBSKMatch
                UNode _ _ _ -> DBSKMatch
                UTyApp _ _ -> DBSKMatch
                UNom _ -> DBSKMatch
                UCase _ _ -> DBSKMatch
                UCaseLit _ _ _ _ -> DBSKMatch
                UCaseR _ _ -> DBSKMatch
                UFam _ _ -> DBSKMatch
                UFix _ -> DBSKMatch
            Succ (Succ _) -> DBSKMatch
        Succ (Succ (Succ (Succ (Succ (Succ (Succ _)))))) -> DBSKMatch
    UVar _ -> DBSKMatch
    UVisibility _ -> DBSKMatch
    ULit _ -> DBSKMatch
    ULam _ -> DBSKMatch
    UPack _ _ -> DBSKMatch
    UOpen _ _ -> DBSKMatch
    UApp _ _ -> DBSKMatch
    UCon _ _ _ -> DBSKMatch
    UTyApp _ _ -> DBSKMatch
    UBind _ -> DBSKMatch
    UNom _ -> DBSKMatch
    UCase _ _ -> DBSKMatch
    UCaseLit _ _ _ _ -> DBSKMatch
    UCaseR _ _ -> DBSKMatch
    UFam _ _ -> DBSKMatch
    UFix _ -> DBSKMatch
skelUNode2Bounded _ _ _ _ (_ : _ : _ : _ : _) _ = DBSKMatch

-- | Helper for 'skelUWithBounded' on nominal coercion-arrow nodes (tag 4).
skelUNode4Bounded ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env :: List SkelTy) (as :: List U) ->
    DeclBoundSkels (lenSig sig) env ->
    DeclBoundSkel (lenSig sig) (skelUNode4 sig rt fuel env as)
skelUNode4Bounded _ _ _ _ [] _ = DBSKMatch
skelUNode4Bounded _ _ _ _ [_] _ = DBSKMatch
skelUNode4Bounded _ _ _ _ [_, _] _ = DBSKMatch
skelUNode4Bounded sig rt fuel env [_, _, b] dEnv = case b of
    UBind body -> DBSKCoArr (skelUWithBounded sig rt fuel (SKMatch : env) body (DBSKCons DBSKMatch dEnv))
    UVar _ -> DBSKMatch
    UVisibility _ -> DBSKMatch
    ULit _ -> DBSKMatch
    ULam _ -> DBSKMatch
    UPack _ _ -> DBSKMatch
    UOpen _ _ -> DBSKMatch
    UApp _ _ -> DBSKMatch
    UCon _ _ _ -> DBSKMatch
    UNode _ _ _ -> DBSKMatch
    UTyApp _ _ -> DBSKMatch
    UNom _ -> DBSKMatch
    UCase _ _ -> DBSKMatch
    UCaseLit _ _ _ _ -> DBSKMatch
    UCaseR _ _ -> DBSKMatch
    UFam _ _ -> DBSKMatch
    UFix _ -> DBSKMatch
skelUNode4Bounded _ _ _ _ (_ : _ : _ : _ : _) _ = DBSKMatch

-- | Helper for 'skelUWithBounded' on representational coercion-arrow nodes (tag 11).
skelUNode11Bounded ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env :: List SkelTy) (as :: List U) ->
    DeclBoundSkels (lenSig sig) env ->
    DeclBoundSkel (lenSig sig) (skelUNode11 sig rt fuel env as)
skelUNode11Bounded _ _ _ _ [] _ = DBSKMatch
skelUNode11Bounded _ _ _ _ [_] _ = DBSKMatch
skelUNode11Bounded _ _ _ _ [_, _] _ = DBSKMatch
skelUNode11Bounded sig rt fuel env [_, _, b] dEnv = case b of
    UBind body -> DBSKCoArrR (skelUWithBounded sig rt fuel (SKMatch : env) body (DBSKCons DBSKMatch dEnv))
    UVar _ -> DBSKMatch
    UVisibility _ -> DBSKMatch
    ULit _ -> DBSKMatch
    ULam _ -> DBSKMatch
    UPack _ _ -> DBSKMatch
    UOpen _ _ -> DBSKMatch
    UApp _ _ -> DBSKMatch
    UCon _ _ _ -> DBSKMatch
    UNode _ _ _ -> DBSKMatch
    UTyApp _ _ -> DBSKMatch
    UNom _ -> DBSKMatch
    UCase _ _ -> DBSKMatch
    UCaseLit _ _ _ _ -> DBSKMatch
    UCaseR _ _ -> DBSKMatch
    UFam _ _ -> DBSKMatch
    UFix _ -> DBSKMatch
skelUNode11Bounded _ _ _ _ (_ : _ : _ : _ : _) _ = DBSKMatch

-- | Unconditional declaration-boundedness of 'skel0' for any type @t@.
skel0BoundedAny ::
    foreach (sig :: Sig) (rt :: RoleTable) (t :: Ty) ->
    DeclBoundSkel (lenSig sig) (skel0 sig rt t)
skel0BoundedAny sig rt t = skelUWithBounded sig rt (lenSig sig) [] (eraseTy t) DBSKNil

-- | Weakening for 'LogicalWfIdxKind'.
logicalWfIdxWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (k :: Kind) ->
    Insert c en g g' ->
    LogicalWfIdxKind sig g k ->
    LogicalWfIdxKind sig g' (shiftKind c k)
logicalWfIdxWk _ _ _ (KTy (TPrim _)) _ LWIKPrim = LWIKPrim
logicalWfIdxWk sig c g (KTy a) ins (LWIKTy ka) = LWIKTy (logicalKindWk sig c g a ins ka)

-- | Weakening for 'LogicalKArgs'.
logicalKArgsWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    Insert c en g g' ->
    LogicalKArgs sig g ts ks env ->
    LogicalKArgs sig g' (shiftTys c ts) ks (shiftTys c env)
logicalKArgsWk _ _ _ [] [] _ _ LKArgsNil = LKArgsNil
logicalKArgsWk sig c g (t : ts) (KType : ks) env ins (LKArgsType kt rest) =
    LKArgsType (logicalKindWk sig c g t ins kt) (logicalKArgsWk sig c g ts ks (t : env) ins rest)
logicalKArgsWk sig c g (t : ts) (KTy a : ks) env ins (LKArgsIdx ki rest) =
    case shiftParamsKindU c env (KTy a) of
        Refl -> LKArgsIdx (kindWk sig c g t ins ki) (logicalKArgsWk sig c g ts ks (t : env) ins rest)

-- | Weakening for 'LogicalKind'.
logicalKindWk ::
    forall en g' lvl k.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) ->
    Insert c en g g' ->
    LogicalKind sig g lvl t k ->
    LogicalKind sig g' lvl (shiftTy c t) (shiftKind c k)
logicalKindWk _ _ g (TVar _) ins (LKVarT l) = LKVarT (lookupWk g ins l)
logicalKindWk _ _ _ TMatchability _ LKMatchability = LKMatchability
logicalKindWk _ _ _ TMultiplicity _ LKMultiplicity = LKMultiplicity
logicalKindWk _ _ _ (TPrim _) _ LKPrim = LKPrim
logicalKindWk sig c g (TArr _ mf mp a _) ins (LKArrPrim km kmp ka) =
    LKArrPrim (kindWk sig c g mf ins km) (kindWk sig c g mp ins kmp) (logicalKindWk sig c g a ins ka)
logicalKindWk sig c g (TArr _ mf mp a b) ins (LKArr km kmp ka kb) =
    LKArr (kindWk sig c g mf ins km) (kindWk sig c g mp ins kmp) (logicalKindWk sig c g a ins ka) (logicalKindWk sig c g b ins kb)
logicalKindWk sig c g (TPi tm vis mp a b) ins (LKPi Refl kmp ka kb) = case shiftRetFun c tm vis mp a b of
    Refl ->
        LKPi
            Refl
            (kindWk sig c g mp ins kmp)
            (logicalKindWk sig c g a ins ka)
            (logicalKindWk sig (Succ c) (ERet a : g) b (InsS ins) kb)
logicalKindWk sig c g (TAll _ mf k b) ins (LKAllIdx km wk kb) =
    LKAllIdx
        (kindWk sig c g mf ins km)
        (logicalWfIdxWk sig c g k ins wk)
        (logicalKindWk sig (Succ c) (EType k : g) b (InsS ins) kb)
logicalKindWk sig c g (TAll _ mf KType b) ins (LKAllType km kb) =
    LKAllType
        (kindWk sig c g mf ins km)
        (logicalKindWk sig (Succ c) (EType KType : g) b (InsS ins) kb)
logicalKindWk sig c g (TCoArr t1 t2 b) ins (LKCoArr k1 k2 kb) =
    LKCoArr
        (kindWk sig c g t1 ins k1)
        (kindWk sig c g t2 ins k2)
        (logicalKindWk sig (Succ c) (ECoer t1 t2 : g) b (InsS ins) kb)
logicalKindWk sig c g (TCoArrR t1 t2 b) ins (LKCoArrR k1 k2 kb) =
    LKCoArrR
        (kindWk sig c g t1 ins k1)
        (kindWk sig c g t2 ins k2)
        (logicalKindWk sig (Succ c) (ECoerR t1 t2 : g) b (InsS ins) kb)
logicalKindWk sig c g _ ins (LKConApp (Is d) (Is ts) ld lka) =
    case shiftApplyTyArgs c (TCon d) ts of
        Refl -> case lookupVal sig ld of
            Is decl -> LKConApp (Is d) (Is (shiftTys c ts)) ld (logicalKArgsWk sig c g ts (declParams decl) [] ins lka)
logicalKindWk sig c g t ins (LK0To1 k) = LK0To1 (logicalKindWk sig c g t ins k)

-- | Weakening for 'LogicalRuntimeType'.
logicalRuntimeWk ::
    forall en g' lvl.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) ->
    Insert c en g g' ->
    LogicalRuntimeType sig g lvl t ->
    LogicalRuntimeType sig g' lvl (shiftTy c t)
logicalRuntimeWk sig c g t ins (LLiftedResult kt) = LLiftedResult (logicalKindWk sig c g t ins kt)
logicalRuntimeWk _ _ _ (TPrim _) _ LPrimitiveResult = LPrimitiveResult

-- | Extra logical kinding witness for the substituted entry of a 'SubstAt' (only non-trivial at @EType KType@).
type LogicalTypeHit :: Sig -> List Entry -> Expr -> Entry -> Type
data LogicalTypeHit sig g e0 h where
    LTHType ::
        Is t ->
        reflect e0 :~: t ->
        LogicalKind sig g L0 t KType ->
        LogicalTypeHit sig g e0 (EType KType)
    LTHIdx :: LogicalTypeHit sig g e0 (EType (KTy a))
    LTHTerm :: LogicalTypeHit sig g e0 (ETerm a)
    LTHRet :: LogicalTypeHit sig g e0 (ERet a)
    LTHTypeR :: LogicalTypeHit sig g e0 (ETypeR a)
    LTHCoer :: LogicalTypeHit sig g e0 (ECoer t1 t2)
    LTHCoerR :: LogicalTypeHit sig g e0 (ECoerR t1 t2)

-- | Weaken a 'LogicalTypeHit' across one newly pushed binder.
lthWk ::
    forall b h.
    foreach (sig :: Sig) (g :: List Entry) (e0 :: Expr) ->
    LogicalTypeHit sig g e0 h ->
    LogicalTypeHit sig (b : g) (shiftE Zero e0) (shiftEntry Zero h)
lthWk sig g e0 (LTHType (Is t) eq kt) = case shiftReflect Zero e0 of
    Refl -> case eq of
        Refl -> LTHType (Is (shiftTy Zero t)) Refl (logicalKindWk sig Zero g t InsZ kt)
lthWk _ _ _ LTHIdx = LTHIdx
lthWk _ _ _ LTHTerm = LTHTerm
lthWk _ _ _ LTHRet = LTHRet
lthWk _ _ _ LTHTypeR = LTHTypeR
lthWk _ _ _ LTHCoer = LTHCoer
lthWk _ _ _ LTHCoerR = LTHCoerR

-- | Local canonical-expression witness for any 'Hit'.
hitCanon' :: foreach (sig :: Sig) -> Hit sig g k0 e0 en -> unreflect (reflect e0) :~: e0
hitCanon' _ (HitType (Is t) k) = case kindedCanon t k of Refl -> Refl
hitCanon' sig (HitTerm (Is e) d) = typedCanon sig e d
hitCanon' sig (HitRet (Is e) d) = typedCanon sig e d
hitCanon' _ (HitRep _ _) = Refl
hitCanon' _ (HitCoer _ _) = Refl
hitCanon' _ (HitSizeOrd _ _) = Refl
hitCanon' _ (HitSizeSub _ _) = Refl
hitCanon' _ (HitTypeR (Is t) k _) = case kindedCanon t k of Refl -> Refl

-- | Substitution for 'LogicalWfIdxKind'.
logicalWfIdxSubst ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (k :: Kind) ->
    SubstAt sig c g g' k0 e0 h ->
    LogicalTypeHit sig g' e0 h ->
    LogicalWfIdxKind sig g k ->
    LogicalWfIdxKind sig g' (substKind c (cohEvidence k0 e0) k)
logicalWfIdxSubst _ _ _ _ _ _ (KTy (TPrim _)) _ _ LWIKPrim = LWIKPrim
logicalWfIdxSubst sig c g g' k0 e0 (KTy a) sub lth (LWIKTy ka) =
    LWIKTy (logicalKindSubst sig c g g' k0 e0 a sub lth ka)

-- | Substitution for 'LogicalKArgs'.
logicalKArgsSubst ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    LogicalTypeHit sig g' e0 h ->
    LogicalKArgs sig g ts ks env ->
    LogicalKArgs sig g' (substTys c (cohEvidence k0 e0) ts) ks (substTys c (cohEvidence k0 e0) env)
logicalKArgsSubst _ _ _ _ _ _ [] [] _ _ _ LKArgsNil = LKArgsNil
logicalKArgsSubst sig c g g' k0 e0 (t : ts) (KType : ks) env sub lth (LKArgsType kt rest) =
    LKArgsType
        (logicalKindSubst sig c g g' k0 e0 t sub lth kt)
        (logicalKArgsSubst sig c g g' k0 e0 ts ks (t : env) sub lth rest)
logicalKArgsSubst sig c g g' k0 e0 (t : ts) (KTy a : ks) env sub lth (LKArgsIdx ki rest) =
    case substParamsKindU c k0 e0 (hitCanon' sig (hitOf sub)) env (KTy a) of
        Refl ->
            LKArgsIdx
                (kindSubst sig c g g' k0 e0 t sub ki)
                (logicalKArgsSubst sig c g g' k0 e0 ts ks (t : env) sub lth rest)

-- | Substitution for 'LogicalKind'.
logicalKindSubst ::
    forall h lvl k.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (t :: Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    LogicalTypeHit sig g' e0 h ->
    LogicalKind sig g lvl t k ->
    LogicalKind sig g' lvl (substTy c (cohEvidence k0 e0) t) (substKind c (cohEvidence k0 e0) k)
logicalKindSubst _ c g _ _ _ (TVar x) sub lth (LKVarT l) =
    case lookupSubst g sub l of
        LSHit Refl -> case thickEq c of
            Refl -> case lth of
                LTHType _ Refl kt -> kt
        LSMiss th l' -> case thickOf th of
            Refl -> LKVarT l'
logicalKindSubst _ _ _ _ _ _ TMatchability _ _ LKMatchability = LKMatchability
logicalKindSubst _ _ _ _ _ _ TMultiplicity _ _ LKMultiplicity = LKMultiplicity
logicalKindSubst _ _ _ _ _ _ (TPrim _) _ _ LKPrim = LKPrim
logicalKindSubst sig c g g' k0 e0 (TArr _ mf mp a _) sub lth (LKArrPrim km kmp ka) =
    LKArrPrim
        (kindSubst sig c g g' k0 e0 mf sub km)
        (kindSubst sig c g g' k0 e0 mp sub kmp)
        (logicalKindSubst sig c g g' k0 e0 a sub lth ka)
logicalKindSubst sig c g g' k0 e0 (TArr _ mf mp a b) sub lth (LKArr km kmp ka kb) =
    LKArr
        (kindSubst sig c g g' k0 e0 mf sub km)
        (kindSubst sig c g g' k0 e0 mp sub kmp)
        (logicalKindSubst sig c g g' k0 e0 a sub lth ka)
        (logicalKindSubst sig c g g' k0 e0 b sub lth kb)
logicalKindSubst sig c g g' k0 e0 (TPi tm vis mp a b) sub lth (LKPi Refl kmp ka kb) =
    case substRetFun c (cohEvidence k0 e0) tm vis mp a b of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                LKPi
                    Refl
                    (kindSubst sig c g g' k0 e0 mp sub kmp)
                    (logicalKindSubst sig c g g' k0 e0 a sub lth ka)
                    ( logicalKindSubst
                        sig
                        (Succ c)
                        (ERet a : g)
                        (ERet (substTy c (cohEvidence k0 e0) a) : g')
                        (shiftRArg Zero k0)
                        (shiftE Zero e0)
                        b
                        (under sig c g' sub)
                        (lthWk sig g' e0 lth)
                        kb
                    )
logicalKindSubst sig c g g' k0 e0 (TAll _ mf k b) sub lth (LKAllIdx km wk kb) =
    case shiftCohEvidence Zero k0 e0 of
        Refl ->
            LKAllIdx
                (kindSubst sig c g g' k0 e0 mf sub km)
                (logicalWfIdxSubst sig c g g' k0 e0 k sub lth wk)
                ( logicalKindSubst
                    sig
                    (Succ c)
                    (EType k : g)
                    (EType (substKind c (cohEvidence k0 e0) k) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    b
                    (under sig c g' sub)
                    (lthWk sig g' e0 lth)
                    kb
                )
logicalKindSubst sig c g g' k0 e0 (TAll _ mf KType b) sub lth (LKAllType km kb) =
    case shiftCohEvidence Zero k0 e0 of
        Refl ->
            LKAllType
                (kindSubst sig c g g' k0 e0 mf sub km)
                ( logicalKindSubst
                    sig
                    (Succ c)
                    (EType KType : g)
                    (EType KType : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    b
                    (under sig c g' sub)
                    (lthWk sig g' e0 lth)
                    kb
                )
logicalKindSubst sig c g g' k0 e0 (TCoArr t1 t2 b) sub lth (LKCoArr k1 k2 kb) =
    case shiftCohEvidence Zero k0 e0 of
        Refl ->
            LKCoArr
                (kindSubst sig c g g' k0 e0 t1 sub k1)
                (kindSubst sig c g g' k0 e0 t2 sub k2)
                ( logicalKindSubst
                    sig
                    (Succ c)
                    (ECoer t1 t2 : g)
                    (ECoer (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    b
                    (under sig c g' sub)
                    (lthWk sig g' e0 lth)
                    kb
                )
logicalKindSubst sig c g g' k0 e0 (TCoArrR t1 t2 b) sub lth (LKCoArrR k1 k2 kb) =
    case shiftCohEvidence Zero k0 e0 of
        Refl ->
            LKCoArrR
                (kindSubst sig c g g' k0 e0 t1 sub k1)
                (kindSubst sig c g g' k0 e0 t2 sub k2)
                ( logicalKindSubst
                    sig
                    (Succ c)
                    (ECoerR t1 t2 : g)
                    (ECoerR (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    b
                    (under sig c g' sub)
                    (lthWk sig g' e0 lth)
                    kb
                )
logicalKindSubst sig c g g' k0 e0 _ sub lth (LKConApp (Is d) (Is ts) ld lka) =
    case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts of
        Refl -> case lookupVal sig ld of
            Is decl ->
                LKConApp
                    (Is d)
                    (Is (substTys c (cohEvidence k0 e0) ts))
                    ld
                    (logicalKArgsSubst sig c g g' k0 e0 ts (declParams decl) [] sub lth lka)
logicalKindSubst sig c g g' k0 e0 t sub lth (LK0To1 k) =
    LK0To1 (logicalKindSubst sig c g g' k0 e0 t sub lth k)

-- | Substitution for 'LogicalRuntimeType'.
logicalRuntimeSubst ::
    forall h lvl.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (t :: Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    LogicalTypeHit sig g' e0 h ->
    LogicalRuntimeType sig g lvl t ->
    LogicalRuntimeType sig g' lvl (substTy c (cohEvidence k0 e0) t)
logicalRuntimeSubst sig c g g' k0 e0 t sub lth (LLiftedResult kt) =
    LLiftedResult (logicalKindSubst sig c g g' k0 e0 t sub lth kt)
logicalRuntimeSubst _ _ _ _ _ _ (TPrim _) _ _ LPrimitiveResult = LPrimitiveResult

-- | Lower a 'LogicalKind' across an unused 'ETerm' binder (mirrors 'DHCore.Dep.Regularity.lowerFreshTerm').
lowerFreshLogicalKind ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (b :: Ty) ->
    HasKind sig g a KType ->
    FreshTy Zero b ->
    LogicalKind sig (ETerm a : g) lvl b KType ->
    LogicalKind sig g lvl (lowerTy b) KType
lowerFreshLogicalKind sig g a b ka fr kb =
    case freshIndepTy @(termRepl (EFix a (EVar Zero))) @LowerRepl fr of
        Refl ->
            logicalKindSubst
                sig
                Zero
                (ETerm a : g)
                g
                (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                (EFix a (EVar Zero))
                b
                (SZ (Is (ETerm a)) (HitTerm (Is (EFix a (EVar Zero))) (TyFix ka (TyVar EHere))))
                LTHTerm
                kb

-- | Lower a 'LogicalKind' across an unused 'ERet' binder.
lowerFreshLogicalRetKind ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (b :: Ty) ->
    HasKind sig g a KType ->
    FreshTy Zero b ->
    LogicalKind sig (ERet a : g) lvl b KType ->
    LogicalKind sig g lvl (lowerTy b) KType
lowerFreshLogicalRetKind sig g a b ka fr kb =
    case freshIndepTy @(termRepl (EFix a (EVar Zero))) @LowerRepl fr of
        Refl ->
            logicalKindSubst
                sig
                Zero
                (ERet a : g)
                g
                (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                (EFix a (EVar Zero))
                b
                (SZ (Is (ERet a)) (HitRet (Is (EFix a (EVar Zero))) (TyFix ka (TyVar EHere))))
                LTHRet
                kb

-- | Lower a 'LogicalRuntimeType' across an unused 'ETerm' binder.
lowerFreshLogicalRuntime ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (b :: Ty) ->
    HasKind sig g a KType ->
    FreshTy Zero b ->
    LogicalRuntimeType sig (ETerm a : g) lvl b ->
    LogicalRuntimeType sig g lvl (lowerTy b)
lowerFreshLogicalRuntime sig g a b ka fr (LLiftedResult kb) =
    LLiftedResult (lowerFreshLogicalKind sig g a b ka fr kb)
lowerFreshLogicalRuntime _ _ _ (TPrim _) _ _ LPrimitiveResult = LPrimitiveResult

-- | Head-form witness showing @tConApp d ts@ is always 'TCon' or 'TApp'.
data IsConOrApp (t :: Ty) where
    IsHeadCon :: IsConOrApp (TCon d)
    IsHeadApp :: IsConOrApp (TApp f a)

-- | Every @applyTyArgs f ts@ starting from 'TCon' or 'TApp' stays 'TCon' or 'TApp'.
applyTyArgsHead :: foreach (f :: Ty) (ts :: List Ty) -> IsConOrApp f -> IsConOrApp (applyTyArgs f ts)
applyTyArgsHead _ [] h = h
applyTyArgsHead f (t : ts) _ = applyTyArgsHead (TApp f t) ts IsHeadApp

-- | Every @tConApp d ts@ has head 'TCon' or 'TApp'.
tConAppHead :: foreach (d :: Nat) (ts :: List Ty) -> IsConOrApp (tConApp d ts)
tConAppHead d ts = applyTyArgsHead (TCon d) ts IsHeadCon

-- | Refute a 'tConApp' equal to a non-constructor type head (whose 'tConSpine' is 'NoConSpine').
tConAppAbsurd ::
    foreach (d :: Nat) (ts :: List Ty) ->
    tConSpine (tConApp d ts) :~: NoConSpine ->
    a
tConAppAbsurd d ts eq = case tConSpineConApp d ts of
    Refl -> case eq of {}

-- | Refute a 'uConApp' equal to a non-constructor erased node (whose 'uConSpine' is 'NoUConSpine').
validUNotConApp ::
    foreach (d :: Nat) (as :: List U) ->
    uConSpine (uConApp d as) :~: NoUConSpine ->
    a
validUNotConApp d as eq = case uConSpineConApp d as of
    Refl -> case eq of {}

-- | Level-0 regularity: every Level-0 logical typing derivation has a Level-0 logical runtime type.
logicalRegularity0 ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (a :: Ty) ->
    LogicalHasType sig g L0 e a ->
    LogicalRuntimeType sig g L0 a
logicalRegularity0 _ _ _ _ (LTyVar _ lrt) = lrt
logicalRegularity0 _ _ _ _ (LTyVarR _ ka) = LLiftedResult ka
logicalRegularity0 _ _ _ _ (LTyVarTR _ ka) = LLiftedResult ka
logicalRegularity0 _ _ _ _ LTyMatch = LLiftedResult LKMatchability
logicalRegularity0 _ _ _ _ LTyMultOne = LLiftedResult LKMultiplicity
logicalRegularity0 _ _ _ _ LTyMultMany = LLiftedResult LKMultiplicity
logicalRegularity0 _ _ _ _ (LTyMultMul _ _) = LLiftedResult LKMultiplicity
logicalRegularity0 _ _ _ _ LTyLit = LPrimitiveResult
logicalRegularity0 sig g (ELam _ mp a body) _ (LTyLam kmp ka de fr) =
    case typeOfD sig (ETerm a : g) body (logicalToHasType sig de) of
        Is b -> case lowerFreshLogicalRuntime sig g a b (logicalToHasKind sig ka) fr (logicalRegularity0 sig (ETerm a : g) body b de) of
            LLiftedResult kb' -> LLiftedResult (LKArr (KTm TyMatch Refl) kmp ka kb')
            LPrimitiveResult -> LLiftedResult (LKArrPrim (KTm TyMatch Refl) kmp ka)
logicalRegularity0 sig g (ELamR tm vis mp a body) _ (LTyLamR kmp ka kb de) =
    case typeOfD sig (ERet a : g) body (logicalToHasType sig de) of
        Is b -> case retFunView tm vis mp a b of
            KeptRetained -> LLiftedResult (LKPi Refl kmp ka kb)
            RequiredUnused fr -> LLiftedResult (LKArr (KTm TyMatch Refl) kmp ka (lowerFreshLogicalRetKind sig g a b (logicalToHasKind sig ka) fr kb))
logicalRegularity0 sig g (EApp f _) _ (LTyApp df _) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TArr tm mf mp a b) -> case logicalRegularity0 sig g f (TArr tm mf mp a b) df of
            LLiftedResult kFun -> case kFun of
                LKArr _ _ _ kb -> LLiftedResult kb
                LKArrPrim _ _ _ -> LPrimitiveResult
                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
logicalRegularity0 sig g (EApp f u) _ (LTyAppR df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TPi tm vis mp a b) -> case logicalRegularity0 sig g f (TPi tm vis mp a b) df of
            LLiftedResult kFun -> case kFun of
                LKPi _ _ _ kb ->
                    LLiftedResult
                        ( logicalKindSubst
                            sig
                            Zero
                            (ERet a : g)
                            g
                            (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                            u
                            b
                            (SZ (Is (ERet a)) (HitRet (Is u) (logicalToHasType sig de)))
                            LTHRet
                            kb
                        )
                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
logicalRegularity0 _ _ _ _ (LTyTLamIdx wk kb _) = LLiftedResult (LKAllIdx (KTm TyMatch Refl) wk kb)
logicalRegularity0 sig g (ETApp f t) _ (LTyTAppIdx df kt) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TAll tm mf (KTy a) b) -> case logicalRegularity0 sig g f (TAll tm mf (KTy a) b) df of
            LLiftedResult kFun -> case kFun of
                LKAllIdx _ _ kb -> case kindedCanon t kt of
                    Refl ->
                        LLiftedResult
                            ( logicalKindSubst
                                sig
                                Zero
                                (EType (KTy a) : g)
                                g
                                (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                                (unreflect t)
                                b
                                (SZ (Is (EType (KTy a))) (HitType (Is t) kt))
                                LTHIdx
                                kb
                            )
                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
logicalRegularity0 _ _ _ _ (LTyCoLam k1 k2 kb _) = LLiftedResult (LKCoArr k1 k2 kb)
logicalRegularity0 _ _ _ _ (LTyCoLamR k1 k2 kb _) = LLiftedResult (LKCoArrR k1 k2 kb)
logicalRegularity0 sig g (ECoApp f co) _ (LTyCoApp df hco) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArr t1 t2 b) -> case logicalRegularity0 sig g f (TCoArr t1 t2 b) df of
            LLiftedResult kFun -> case kFun of
                LKCoArr _ _ kb ->
                    LLiftedResult
                        ( logicalKindSubst
                            sig
                            Zero
                            (ECoer t1 t2 : g)
                            g
                            (RANom co)
                            (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                            b
                            (SZ (Is (ECoer t1 t2)) (HitCoer (Is co) hco))
                            LTHCoer
                            kb
                        )
                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
logicalRegularity0 sig g (ECoAppR f rco) _ (LTyCoAppR df hrco) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArrR t1 t2 b) -> case logicalRegularity0 sig g f (TCoArrR t1 t2 b) df of
            LLiftedResult kFun -> case kFun of
                LKCoArrR _ _ kb ->
                    LLiftedResult
                        ( logicalKindSubst
                            sig
                            Zero
                            (ECoerR t1 t2 : g)
                            g
                            (RARep rco)
                            (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                            b
                            (SZ (Is (ECoerR t1 t2)) (HitRep (Is rco) hrco))
                            LTHCoerR
                            kb
                        )
                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
logicalRegularity0 _ _ _ _ (LTyCastPrim _ _) = LPrimitiveResult
logicalRegularity0 _ _ _ _ (LTyCast _ _ kt2) = LLiftedResult kt2
logicalRegularity0 _ _ _ _ (LTyCastRPrim _ _) = LPrimitiveResult
logicalRegularity0 _ _ _ _ (LTyCastR _ _ kt2) = LLiftedResult kt2
logicalRegularity0 _ _ (ECon d _ ts _ _ _ _) _ (LTyCon ld _ lka _) =
    LLiftedResult (LKConApp (Is d) (Is ts) ld lka)
logicalRegularity0 _ _ _ _ (LTyCaseMatch _ lr _ _) = lr
logicalRegularity0 _ _ _ _ (LTyCaseLit _ lr _ _ _) = lr
logicalRegularity0 _ _ _ _ (LTyCase _ _ _ _ lr _) = lr
logicalRegularity0 _ _ _ _ (LTyCaseR _ _ _ _ _ _ kr _) = LLiftedResult kr
logicalRegularity0 sig g (ELet _ a _ body) _ (LTyLet _ ka _ db fr _) =
    case typeOfD sig (ETerm a : g) body (logicalToHasType sig db) of
        Is r -> lowerFreshLogicalRuntime sig g a r (logicalToHasKind sig ka) fr (logicalRegularity0 sig (ETerm a : g) body r db)
logicalRegularity0 _ _ _ _ (LTyAbsurd _ _ kr) = LLiftedResult kr

-- | Convert a Level-0 'LogicalRuntimeType' into 'ValidU'.
logicalRuntimeToValidU ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (t :: Ty) ->
    NoTypeVarCtx g ->
    LogicalRuntimeType sig g L0 t ->
    ValidU sig rt (eraseTy t)
logicalRuntimeToValidU sig rt rsig t ntv (LLiftedResult kt) = logicalKindToValidU sig rt rsig t ntv kt
logicalRuntimeToValidU _ _ _ (TPrim p) _ LPrimitiveResult = VUPrim (Is p)

-- | Extract the closed argument derivation at the declared domain type of an 'ELamR' application.
appLamRArg ::
    foreach (sig :: Sig) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (body :: Expr) ->
    HasType sig [] (EApp (ELamR tm vis mp a body) u) res ->
    HasType sig [] u a
appLamRArg sig tm vis mp a body (TyApp (TyLamR _ _ _ dBody) dArg) =
    case typeOfD sig [ERet a] body dBody of
        Is r -> case retFunView tm vis mp a r of
            RequiredUnused _ -> dArg
appLamRArg sig tm vis mp a body (TyAppR (TyLamR _ _ _ dBody) dArg) =
    case typeOfD sig [ERet a] body dBody of
        Is r -> case retFunView tm vis mp a r of
            KeptRetained -> dArg

-- | Project a Level-1 reducibility witness at a Level-0 type down to 'Red0' (purely structural on 'SkelTy').
red1ToRed0 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (t :: Ty) (s :: SkelTy) (e :: Expr) ->
    s :~: skel0 sig rt t ->
    LogicalRuntimeType sig [] L0 t ->
    Red1 sig rt t e ->
    Red0 sig rt s e
red1ToRed0 _ _ _ _ _ _ Refl _ (R1Base _ r0) = r0
red1ToRed0 _ _ _ _ _ _ _ lrt (R1AllType _ _ _ _) = case lrt of
    LLiftedResult k -> case k of
        LKAllIdx _ wk _ -> case wk of {}
        LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
red1ToRed0 sig rt rsig (TAll _ _ (KTy a) b) s _ eq lrt (R1AllIdx (Is tm) (Is body) st fn) =
    case lrt of
        LLiftedResult k -> case k of
            LKAllIdx _ _ kb -> case eq of
                Refl ->
                    RedBox
                        (Is (ETLam tm (KTy a) body))
                        (BVBare (Is tm) (Is a) (Is body) st)
                        ( \(Is u) dTApp -> case dTApp of
                            TyTApp (TyTLam _ _ _) ku ->
                                let vb = logicalKindToValidU sig rt rsig b (NTVTypeIdx NTVNil) kb
                                    kbInst = case kindedCanon u ku of
                                        Refl ->
                                            logicalKindSubst
                                                sig
                                                Zero
                                                [EType (KTy a)]
                                                []
                                                (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                                                (unreflect u)
                                                b
                                                (SZ (Is (EType (KTy a))) (HitType (Is u) ku))
                                                LTHIdx
                                                kb
                                    eqSkel = case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                                        Refl -> case skelSubstIdxTy sig rt rsig u b (NTVTypeIdx NTVNil) kb of
                                            Refl -> Refl
                                 in red1ToRed0
                                        sig
                                        rt
                                        rsig
                                        (instTy b u)
                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b))
                                        (ETApp (ETLam tm (KTy a) body) u)
                                        eqSkel
                                        (LLiftedResult kbInst)
                                        (fn (Is u) ku dTApp)
                        )
            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
red1ToRed0 sig rt rsig (TArr _ _ _ a b) s _ eq lrt (R1Arr (Is lam) bav _ fn) =
    case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy b) of
        Refl -> case eq of
            Refl ->
                let lrtB = case lrt of
                        LLiftedResult k -> case k of
                            LKArr _ _ _ kb -> LLiftedResult kb
                            LKArrPrim _ _ _ -> LPrimitiveResult
                            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                 in RedArr
                        (Is lam)
                        (bareToArrVal bav)
                        ( \(Is u) dApp ru ->
                            red1ToRed0
                                sig
                                rt
                                rsig
                                b
                                (skel0 sig rt b)
                                (EApp lam u)
                                Refl
                                lrtB
                                (fn (Is u) dApp ru)
                        )
red1ToRed0 sig rt rsig (TPi _ vis mp a b) s _ eq lrt (R1Pi (Is tm) (Is body) st _ fn) =
    case lrt of
        LLiftedResult k -> case k of
            LKPi _ _ _ kb -> case eq of
                Refl ->
                    RedArr
                        (Is (ELamR tm vis mp a body))
                        (AVBareLamR (Is tm) (Is vis) (Is mp) (Is a) (Is body) st)
                        ( \(Is u) dApp ru ->
                            let du = appLamRArg sig tm vis mp a body dApp
                                vb = logicalKindToValidU sig rt rsig b (NTVRet NTVNil) kb
                                kbInst =
                                    logicalKindSubst
                                        sig
                                        Zero
                                        [ERet a]
                                        []
                                        (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                                        u
                                        b
                                        (SZ (Is (ERet a)) (HitRet (Is u) du))
                                        LTHRet
                                        kb
                                eqSkel = case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                                    Refl -> case skelSubstIndex sig rt rsig u b (NTVRet NTVNil) kb of
                                        Refl -> Refl
                             in red1ToRed0
                                    sig
                                    rt
                                    rsig
                                    (instTm b u)
                                    (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b))
                                    (EApp (ELamR tm vis mp a body) u)
                                    eqSkel
                                    (LLiftedResult kbInst)
                                    (fn (Is u) dApp ru)
                        )
            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
red1ToRed0 sig rt rsig (TCoArr t1 t2 b) s _ eq lrt (R1CoArr (Is body) st fn) =
    case lrt of
        LLiftedResult k -> case k of
            LKCoArr _ _ kb -> case eq of
                Refl ->
                    RedCoArr
                        (Is (ECoLam t1 t2 body))
                        (CAVBare (Is t1) (Is t2) (Is body) st)
                        ( \(Is co) dCoApp -> case dCoApp of
                            TyCoApp (TyCoLam _ _ _ _) hco ->
                                let vb = logicalKindToValidU sig rt rsig b (NTVCoer NTVNil) kb
                                    kbInst =
                                        logicalKindSubst
                                            sig
                                            Zero
                                            [ECoer t1 t2]
                                            []
                                            (RANom co)
                                            (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                                            b
                                            (SZ (Is (ECoer t1 t2)) (HitCoer (Is co) hco))
                                            LTHCoer
                                            kb
                                    eqSkel = case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                                        Refl -> case skelSubstCo sig rt rsig co b (NTVCoer NTVNil) kb of
                                            Refl -> Refl
                                 in red1ToRed0
                                        sig
                                        rt
                                        rsig
                                        (instCo b co)
                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b))
                                        (ECoApp (ECoLam t1 t2 body) co)
                                        eqSkel
                                        (LLiftedResult kbInst)
                                        (fn (Is co) hco dCoApp)
                        )
            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
red1ToRed0 sig rt rsig (TCoArrR t1 t2 b) s _ eq lrt (R1CoArrR (Is body) st fn) =
    case lrt of
        LLiftedResult k -> case k of
            LKCoArrR _ _ kb -> case eq of
                Refl ->
                    RedCoArrR
                        (Is (ECoLamR t1 t2 body))
                        (CARBare (Is t1) (Is t2) (Is body) st)
                        ( \(Is rco) dCoAppR -> case dCoAppR of
                            TyCoAppR (TyCoLamR _ _ _ _) hrco ->
                                let vb = logicalKindToValidU sig rt rsig b (NTVCoerR NTVNil) kb
                                    kbInst =
                                        logicalKindSubst
                                            sig
                                            Zero
                                            [ECoerR t1 t2]
                                            []
                                            (RARep rco)
                                            (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                                            b
                                            (SZ (Is (ECoerR t1 t2)) (HitRep (Is rco) hrco))
                                            LTHCoerR
                                            kb
                                    eqSkel = case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                                        Refl -> case skelSubstRCo sig rt rsig rco b (NTVCoerR NTVNil) kb of
                                            Refl -> Refl
                                 in red1ToRed0
                                        sig
                                        rt
                                        rsig
                                        (instRCo b rco)
                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b))
                                        (ECoAppR (ECoLamR t1 t2 body) rco)
                                        eqSkel
                                        (LLiftedResult kbInst)
                                        (fn (Is rco) hrco dCoAppR)
                        )
            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl

--------------------------------------------------------------------------------
-- Section 6: Closing substitutions (SubList, CloseSub, close*Pre, closeVar, commutations)
--------------------------------------------------------------------------------

-- | Syntactic list of closed coherent replacements @(k0, e0)@ applied head-last.
data SubList
    = SLNil
    | SLCons RArg Expr SubList
    deriving (Eq, Show)

-- | Shift an expression @n@ times at cutoff @Zero@.
shiftEN :: Nat -> Expr -> Expr
shiftEN Zero e = e
shiftEN (Succ n) e = shiftE Zero (shiftEN n e)

-- | Shift an 'RArg' @n@ times at cutoff @Zero@.
shiftRArgN :: Nat -> RArg -> RArg
shiftRArgN Zero k = k
shiftRArgN (Succ n) k = shiftRArg Zero (shiftRArgN n k)

-- | Shift a context 'Entry' @n@ times at cutoff @Zero@.
shiftEntryN :: Nat -> Entry -> Entry
shiftEntryN Zero en = en
shiftEntryN (Succ n) en = shiftEntry Zero (shiftEntryN n en)

-- | Apply a 'SubList' to an expression at cutoff @c@.
closeEAt :: Nat -> SubList -> Expr -> Expr
closeEAt _ SLNil e = e
closeEAt c (SLCons k0 e0 rest) e =
    substE c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeEAt (Succ c) rest e)

-- | Apply a 'SubList' to an expression list at cutoff @c@.
closeEsAt :: Nat -> SubList -> List Expr -> List Expr
closeEsAt _ SLNil es = es
closeEsAt c (SLCons k0 e0 rest) es =
    substEs c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeEsAt (Succ c) rest es)

-- | Apply a 'SubList' to a type at cutoff @c@.
closeTAt :: Nat -> SubList -> Ty -> Ty
closeTAt _ SLNil t = t
closeTAt c (SLCons k0 e0 rest) t =
    substTy c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeTAt (Succ c) rest t)

-- | Apply a 'SubList' to a type list at cutoff @c@.
closeTsAt :: Nat -> SubList -> List Ty -> List Ty
closeTsAt _ SLNil ts = ts
closeTsAt c (SLCons k0 e0 rest) ts =
    substTys c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeTsAt (Succ c) rest ts)

-- | Apply a 'SubList' to a kind at cutoff @c@.
closeKAt :: Nat -> SubList -> Kind -> Kind
closeKAt _ SLNil k = k
closeKAt c (SLCons k0 e0 rest) k =
    substKind c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeKAt (Succ c) rest k)

-- | Apply a 'SubList' to a nominal coercion at cutoff @c@.
closeCoAt :: Nat -> SubList -> Co -> Co
closeCoAt _ SLNil co = co
closeCoAt c (SLCons k0 e0 rest) co =
    substCo c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeCoAt (Succ c) rest co)

-- | Apply a 'SubList' to a representational coercion at cutoff @c@.
closeRCoAt :: Nat -> SubList -> RCo -> RCo
closeRCoAt _ SLNil rco = rco
closeRCoAt c (SLCons k0 e0 rest) rco =
    substRCo c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeRCoAt (Succ c) rest rco)

-- | Apply a 'SubList' to an 'RArg' list at cutoff @c@.
closeRArgsAt :: Nat -> SubList -> List RArg -> List RArg
closeRArgsAt _ SLNil kos = kos
closeRArgsAt c (SLCons k0 e0 rest) kos =
    substRArgs c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeRArgsAt (Succ c) rest kos)

-- | Apply a 'SubList' to a constructor telescope argument list at cutoff @c@.
closeArgsAt :: Nat -> SubList -> List Arg -> List Arg
closeArgsAt _ SLNil args = args
closeArgsAt c (SLCons k0 e0 rest) args =
    substArgs c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeArgsAt (Succ c) rest args)

-- | Apply a 'SubList' to a context 'Entry' at cutoff @c@.
closeEntryAt :: Nat -> SubList -> Entry -> Entry
closeEntryAt _ SLNil en = en
closeEntryAt c (SLCons k0 e0 rest) en =
    substEntry c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeEntryAt (Succ c) rest en)

-- | Closed-context shorthands at cutoff @Zero@.
closeE :: SubList -> Expr -> Expr
closeE sl e = closeEAt Zero sl e

closeEs :: SubList -> List Expr -> List Expr
closeEs sl es = closeEsAt Zero sl es

closeT :: SubList -> Ty -> Ty
closeT sl t = closeTAt Zero sl t

closeTs :: SubList -> List Ty -> List Ty
closeTs sl ts = closeTsAt Zero sl ts

closeK :: SubList -> Kind -> Kind
closeK sl k = closeKAt Zero sl k

closeCo :: SubList -> Co -> Co
closeCo sl co = closeCoAt Zero sl co

closeRCo :: SubList -> RCo -> RCo
closeRCo sl rco = closeRCoAt Zero sl rco

closeRArgs :: SubList -> List RArg -> List RArg
closeRArgs sl kos = closeRArgsAt Zero sl kos

closeArgs :: SubList -> List Arg -> List Arg
closeArgs sl args = closeArgsAt Zero sl args

closeEntry :: SubList -> Entry -> Entry
closeEntry sl en = closeEntryAt Zero sl en

-- | Length of a context prefix.
lenEntries :: List Entry -> Nat
lenEntries [] = Zero
lenEntries (_ : xs) = Succ (lenEntries xs)

-- | Append two context segments.
appendEntries :: List Entry -> List Entry -> List Entry
appendEntries [] ys = ys
appendEntries (x : xs) ys = x : appendEntries xs ys

-- | Append one entry at the end of a context prefix.
snocEntry :: List Entry -> Entry -> List Entry
snocEntry [] y = [y]
snocEntry (x : xs) y = x : snocEntry xs y

-- | Apply one closed coherent replacement @(k0, e0)@ across a context prefix.
substPre :: RArg -> Expr -> List Entry -> List Entry
substPre _ _ [] = []
substPre k0 e0 (b : pre) =
    substEntry (lenEntries pre) (cohEvidence (shiftRArgN (lenEntries pre) k0) (shiftEN (lenEntries pre) e0)) b
        : substPre k0 e0 pre

-- | Apply a 'SubList' across a context prefix at offset @off@.
closePreOff :: Nat -> SubList -> List Entry -> List Entry
closePreOff _ _ [] = []
closePreOff off sl (b : pre) =
    closeEntryAt (plus off (lenEntries pre)) sl b : closePreOff off sl pre

-- | Close a context prefix at offset @Zero@.
closePre :: SubList -> List Entry -> List Entry
closePre sl pre = closePreOff Zero sl pre

-- | @appendEntries pre [] == pre@.
appendEntriesNil :: foreach (pre :: List Entry) -> appendEntries pre [] :~: pre
appendEntriesNil [] = Refl
appendEntriesNil (_ : pre) = case appendEntriesNil pre of Refl -> Refl

-- | @appendEntries (snocEntry pre en) g == appendEntries pre (en : g)@.
appendSnoc :: foreach (pre :: List Entry) (en :: Entry) (g :: List Entry) -> appendEntries (snocEntry pre en) g :~: appendEntries pre (en : g)
appendSnoc [] _ _ = Refl
appendSnoc (_ : pre) en g = case appendSnoc pre en g of Refl -> Refl

-- | @lenEntries (snocEntry pre en) == Succ (lenEntries pre)@.
lenEntriesSnoc :: foreach (pre :: List Entry) (en :: Entry) -> lenEntries (snocEntry pre en) :~: Succ (lenEntries pre)
lenEntriesSnoc [] _ = Refl
lenEntriesSnoc (_ : pre) en = case lenEntriesSnoc pre en of Refl -> Refl

-- | @closePreOff off SLNil pre == pre@.
closePreOffNil :: foreach (off :: Nat) (pre :: List Entry) -> closePreOff off SLNil pre :~: pre
closePreOffNil _ [] = Refl
closePreOffNil off (_ : pre) = case closePreOffNil off pre of Refl -> Refl

-- | @lenEntries (closePreOff off sl pre) == lenEntries pre@.
lenEntriesClosePreOff :: foreach (off :: Nat) (sl :: SubList) (pre :: List Entry) -> lenEntries (closePreOff off sl pre) :~: lenEntries pre
lenEntriesClosePreOff _ _ [] = Refl
lenEntriesClosePreOff off sl (_ : pre) = case lenEntriesClosePreOff off sl pre of Refl -> Refl

-- | @closePreOff Zero sl (snocEntry pre en) == appendEntries (closePreOff (Succ Zero) sl pre) [closeEntryAt Zero sl en]@.
closePreSnoc ::
    foreach (sl :: SubList) (pre :: List Entry) (en :: Entry) ->
    closePreOff Zero sl (snocEntry pre en) :~: appendEntries (closePreOff (Succ Zero) sl pre) [closeEntryAt Zero sl en]
closePreSnoc _ [] _ = Refl
closePreSnoc sl (_ : pre) en =
    case lenEntriesSnoc pre en of
        Refl -> case closePreSnoc sl pre en of
            Refl -> Refl

-- | @substPre k0 e0 (closePreOff (Succ Zero) rest pre) == closePreOff Zero (SLCons k0 e0 rest) pre@.
substPreCloseStep ::
    foreach (k0 :: RArg) (e0 :: Expr) (rest :: SubList) (pre :: List Entry) ->
    substPre k0 e0 (closePreOff (Succ Zero) rest pre) :~: closePreOff Zero (SLCons k0 e0 rest) pre
substPreCloseStep _ _ _ [] = Refl
substPreCloseStep k0 e0 rest (_ : pre) =
    case lenEntriesClosePreOff (Succ Zero) rest pre of
        Refl -> case substPreCloseStep k0 e0 rest pre of
            Refl -> Refl

-- | Semantic replacement for one closed context entry in 'CloseSub'.
type SemHit :: Sig -> RoleTable -> RArg -> Expr -> Entry -> Type
data SemHit sig rt k0 e0 en where
    SHType ::
        Is t ->
        LogicalKind sig [] L0 t KType ->
        SemHit sig rt DummyK (unreflect t) (EType KType)
    SHIdx ::
        Is t ->
        HasKind sig [] t (KTy a) ->
        SemHit sig rt DummyK (unreflect t) (EType (KTy a))
    SHTerm ::
        Is e ->
        HasType sig [] e a ->
        Red1 sig rt a e ->
        SemHit sig rt DummyK e (ETerm a)
    SHRet ::
        Is e ->
        HasType sig [] e a ->
        Red0 sig rt (skel0 sig rt a) e ->
        SemHit sig rt DummyK e (ERet a)
    SHTypeR ::
        Is t ->
        HasKind sig [] t (KTy a) ->
        HasType sig [] (unreflect t) a ->
        Red0 sig rt (skel0 sig rt a) (unreflect t) ->
        SemHit sig rt DummyK (unreflect t) (ETypeR a)
    SHCoer ::
        Is co ->
        CoHas sig [] co t1 t2 ->
        SemHit sig rt (RANom co) DummyE (ECoer t1 t2)
    SHCoerR ::
        Is rco ->
        RCoHas sig [] rco t1 t2 ->
        SemHit sig rt (RARep rco) DummyE (ECoerR t1 t2)

-- | Extract the syntactic kernel 'Hit' from a 'SemHit'.
semHitToHit :: foreach (sig :: Sig) -> SemHit sig rt k0 e0 en -> Hit sig [] k0 e0 en
semHitToHit sig (SHType (Is t) kt) = HitType (Is t) (logicalToHasKind sig kt)
semHitToHit _ (SHIdx (Is t) kt) = HitType (Is t) kt
semHitToHit _ (SHTerm (Is e) de _) = HitTerm (Is e) de
semHitToHit _ (SHRet (Is e) de _) = HitRet (Is e) de
semHitToHit _ (SHTypeR (Is t) kt de _) = HitTypeR (Is t) kt de
semHitToHit _ (SHCoer (Is co) hco) = HitCoer (Is co) hco
semHitToHit _ (SHCoerR (Is rco) hrco) = HitRep (Is rco) hrco

-- | Extract the 'LogicalTypeHit' from a 'SemHit'.
semHitToLth :: foreach (sig :: Sig) -> SemHit sig rt k0 e0 en -> LogicalTypeHit sig [] e0 en
semHitToLth sig (SHType (Is t) kt) = LTHType (Is t) (kindedCanon t (logicalToHasKind sig kt)) kt
semHitToLth _ (SHIdx _ _) = LTHIdx
semHitToLth _ (SHTerm _ _ _) = LTHTerm
semHitToLth _ (SHRet _ _ _) = LTHRet
semHitToLth _ (SHTypeR _ _ _ _) = LTHTypeR
semHitToLth _ (SHCoer _ _) = LTHCoer
semHitToLth _ (SHCoerR _ _) = LTHCoerR

-- | Semantic closing substitution witnessing every entry of @g@ via closed replacements in @sl@.
type CloseSub :: Sig -> RoleTable -> List Entry -> SubList -> Type
data CloseSub sig rt g sl where
    CSNil :: CloseSub sig rt [] SLNil
    CSCons ::
        CloseSub sig rt g rest ->
        SemHit sig rt k0 e0 (closeEntryAt Zero rest en) ->
        CloseSub sig rt (en : g) (SLCons k0 e0 rest)

-- | Build a single-variable 'SubstAt' under an arbitrary context prefix @pre@.
buildSubUnderPre ::
    foreach (sig :: Sig) (k0 :: RArg) (e0 :: Expr) (en :: Entry) (pre :: List Entry) ->
    Hit sig [] k0 e0 en ->
    SubstAt sig (lenEntries pre) (appendEntries pre [en]) (substPre k0 e0 pre) (shiftRArgN (lenEntries pre) k0) (shiftEN (lenEntries pre) e0) (shiftEntryN (lenEntries pre) en)
buildSubUnderPre _ _ _ en [] hit = SZ (Is en) hit
buildSubUnderPre sig k0 e0 en (_ : pre) hit =
    under sig (lenEntries pre) (substPre k0 e0 pre) (buildSubUnderPre sig k0 e0 en pre hit)

-- | Build a 'LogicalTypeHit' weakened under an arbitrary context prefix @pre@.
buildLthUnderPre ::
    foreach (sig :: Sig) (k0 :: RArg) (e0 :: Expr) (en :: Entry) (pre :: List Entry) ->
    LogicalTypeHit sig [] e0 en ->
    LogicalTypeHit sig (substPre k0 e0 pre) (shiftEN (lenEntries pre) e0) (shiftEntryN (lenEntries pre) en)
buildLthUnderPre _ _ _ _ [] lth = lth
buildLthUnderPre sig k0 e0 en (_ : pre) lth =
    lthWk sig (substPre k0 e0 pre) (shiftEN (lenEntries pre) e0) (buildLthUnderPre sig k0 e0 en pre lth)

-- | Close a 'HasType' derivation under an arbitrary context prefix @pre@.
closeHasTypePre ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (e :: Expr) (a :: Ty) ->
    CloseSub sig rt g sl ->
    HasType sig (appendEntries pre g) e a ->
    HasType sig (closePre sl pre) (closeEAt (lenEntries pre) sl e) (closeTAt (lenEntries pre) sl a)
closeHasTypePre _ _ [] SLNil pre _ _ CSNil d =
    case appendEntriesNil pre of
        Refl -> case closePreOffNil Zero pre of
            Refl -> d
closeHasTypePre sig rt (en : g) (SLCons k0 e0 rest) pre e a (CSCons cs hit) d =
    case appendSnoc pre en g of
        Refl ->
            let d1 = closeHasTypePre sig rt g rest (snocEntry pre en) e a cs d
             in case lenEntriesSnoc pre en of
                    Refl -> case closePreSnoc rest pre en of
                        Refl -> case lenEntriesClosePreOff (Succ Zero) rest pre of
                            Refl -> case substPreCloseStep k0 e0 rest pre of
                                Refl ->
                                    tySubst
                                        sig
                                        (lenEntries pre)
                                        (appendEntries (closePreOff (Succ Zero) rest pre) [closeEntryAt Zero rest en])
                                        (substPre k0 e0 (closePreOff (Succ Zero) rest pre))
                                        (shiftRArgN (lenEntries pre) k0)
                                        (shiftEN (lenEntries pre) e0)
                                        (closeEAt (Succ (lenEntries pre)) rest e)
                                        (buildSubUnderPre sig k0 e0 (closeEntryAt Zero rest en) (closePreOff (Succ Zero) rest pre) (semHitToHit sig hit))
                                        d1

-- | Close a 'HasKind' derivation under an arbitrary context prefix @pre@.
closeHasKindPre ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (t :: Ty) (k :: Kind) ->
    CloseSub sig rt g sl ->
    HasKind sig (appendEntries pre g) t k ->
    HasKind sig (closePre sl pre) (closeTAt (lenEntries pre) sl t) (closeKAt (lenEntries pre) sl k)
closeHasKindPre _ _ [] SLNil pre _ _ CSNil d =
    case appendEntriesNil pre of
        Refl -> case closePreOffNil Zero pre of
            Refl -> d
closeHasKindPre sig rt (en : g) (SLCons k0 e0 rest) pre t k (CSCons cs hit) d =
    case appendSnoc pre en g of
        Refl ->
            let d1 = closeHasKindPre sig rt g rest (snocEntry pre en) t k cs d
             in case lenEntriesSnoc pre en of
                    Refl -> case closePreSnoc rest pre en of
                        Refl -> case lenEntriesClosePreOff (Succ Zero) rest pre of
                            Refl -> case substPreCloseStep k0 e0 rest pre of
                                Refl ->
                                    kindSubst
                                        sig
                                        (lenEntries pre)
                                        (appendEntries (closePreOff (Succ Zero) rest pre) [closeEntryAt Zero rest en])
                                        (substPre k0 e0 (closePreOff (Succ Zero) rest pre))
                                        (shiftRArgN (lenEntries pre) k0)
                                        (shiftEN (lenEntries pre) e0)
                                        (closeTAt (Succ (lenEntries pre)) rest t)
                                        (buildSubUnderPre sig k0 e0 (closeEntryAt Zero rest en) (closePreOff (Succ Zero) rest pre) (semHitToHit sig hit))
                                        d1

-- | Close a 'CoHas' derivation under an arbitrary context prefix @pre@.
closeCoHasPre ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    CloseSub sig rt g sl ->
    CoHas sig (appendEntries pre g) co t1 t2 ->
    CoHas sig (closePre sl pre) (closeCoAt (lenEntries pre) sl co) (closeTAt (lenEntries pre) sl t1) (closeTAt (lenEntries pre) sl t2)
closeCoHasPre _ _ [] SLNil pre _ _ _ CSNil d =
    case appendEntriesNil pre of
        Refl -> case closePreOffNil Zero pre of
            Refl -> d
closeCoHasPre sig rt (en : g) (SLCons k0 e0 rest) pre co t1 t2 (CSCons cs hit) d =
    case appendSnoc pre en g of
        Refl ->
            let d1 = closeCoHasPre sig rt g rest (snocEntry pre en) co t1 t2 cs d
             in case lenEntriesSnoc pre en of
                    Refl -> case closePreSnoc rest pre en of
                        Refl -> case lenEntriesClosePreOff (Succ Zero) rest pre of
                            Refl -> case substPreCloseStep k0 e0 rest pre of
                                Refl ->
                                    coSubst
                                        sig
                                        (lenEntries pre)
                                        (appendEntries (closePreOff (Succ Zero) rest pre) [closeEntryAt Zero rest en])
                                        (substPre k0 e0 (closePreOff (Succ Zero) rest pre))
                                        (shiftRArgN (lenEntries pre) k0)
                                        (shiftEN (lenEntries pre) e0)
                                        (closeCoAt (Succ (lenEntries pre)) rest co)
                                        (buildSubUnderPre sig k0 e0 (closeEntryAt Zero rest en) (closePreOff (Succ Zero) rest pre) (semHitToHit sig hit))
                                        d1

-- | Close an 'RCoHas' derivation under an arbitrary context prefix @pre@.
closeRCoHasPre ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    CloseSub sig rt g sl ->
    RCoHas sig (appendEntries pre g) rco t1 t2 ->
    RCoHas sig (closePre sl pre) (closeRCoAt (lenEntries pre) sl rco) (closeTAt (lenEntries pre) sl t1) (closeTAt (lenEntries pre) sl t2)
closeRCoHasPre _ _ [] SLNil pre _ _ _ CSNil d =
    case appendEntriesNil pre of
        Refl -> case closePreOffNil Zero pre of
            Refl -> d
closeRCoHasPre sig rt (en : g) (SLCons k0 e0 rest) pre rco t1 t2 (CSCons cs hit) d =
    case appendSnoc pre en g of
        Refl ->
            let d1 = closeRCoHasPre sig rt g rest (snocEntry pre en) rco t1 t2 cs d
             in case lenEntriesSnoc pre en of
                    Refl -> case closePreSnoc rest pre en of
                        Refl -> case lenEntriesClosePreOff (Succ Zero) rest pre of
                            Refl -> case substPreCloseStep k0 e0 rest pre of
                                Refl ->
                                    rcoSubst
                                        sig
                                        (lenEntries pre)
                                        (appendEntries (closePreOff (Succ Zero) rest pre) [closeEntryAt Zero rest en])
                                        (substPre k0 e0 (closePreOff (Succ Zero) rest pre))
                                        (shiftRArgN (lenEntries pre) k0)
                                        (shiftEN (lenEntries pre) e0)
                                        (closeRCoAt (Succ (lenEntries pre)) rest rco)
                                        (buildSubUnderPre sig k0 e0 (closeEntryAt Zero rest en) (closePreOff (Succ Zero) rest pre) (semHitToHit sig hit))
                                        d1

-- | Close a 'LogicalKind' derivation under an arbitrary context prefix @pre@.
closeLogicalKindPre ::
    forall lvl.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (t :: Ty) (k :: Kind) ->
    CloseSub sig rt g sl ->
    LogicalKind sig (appendEntries pre g) lvl t k ->
    LogicalKind sig (closePre sl pre) lvl (closeTAt (lenEntries pre) sl t) (closeKAt (lenEntries pre) sl k)
closeLogicalKindPre _ _ [] SLNil pre _ _ CSNil d =
    case appendEntriesNil pre of
        Refl -> case closePreOffNil Zero pre of
            Refl -> d
closeLogicalKindPre sig rt (en : g) (SLCons k0 e0 rest) pre t k (CSCons cs hit) d =
    case appendSnoc pre en g of
        Refl ->
            let d1 = closeLogicalKindPre sig rt g rest (snocEntry pre en) t k cs d
             in case lenEntriesSnoc pre en of
                    Refl -> case closePreSnoc rest pre en of
                        Refl -> case lenEntriesClosePreOff (Succ Zero) rest pre of
                            Refl -> case substPreCloseStep k0 e0 rest pre of
                                Refl ->
                                    logicalKindSubst
                                        sig
                                        (lenEntries pre)
                                        (appendEntries (closePreOff (Succ Zero) rest pre) [closeEntryAt Zero rest en])
                                        (substPre k0 e0 (closePreOff (Succ Zero) rest pre))
                                        (shiftRArgN (lenEntries pre) k0)
                                        (shiftEN (lenEntries pre) e0)
                                        (closeTAt (Succ (lenEntries pre)) rest t)
                                        (buildSubUnderPre sig k0 e0 (closeEntryAt Zero rest en) (closePreOff (Succ Zero) rest pre) (semHitToHit sig hit))
                                        (buildLthUnderPre sig k0 e0 (closeEntryAt Zero rest en) (closePreOff (Succ Zero) rest pre) (semHitToLth sig hit))
                                        d1

-- | Close a 'LogicalRuntimeType' derivation under an arbitrary context prefix @pre@.
closeLogicalRuntimePre ::
    forall lvl.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (t :: Ty) ->
    CloseSub sig rt g sl ->
    LogicalRuntimeType sig (appendEntries pre g) lvl t ->
    LogicalRuntimeType sig (closePre sl pre) lvl (closeTAt (lenEntries pre) sl t)
closeLogicalRuntimePre sig rt g sl pre t cs (LLiftedResult kt) =
    case closeKAtType (lenEntries pre) sl of
        Refl -> LLiftedResult (closeLogicalKindPre sig rt g sl pre t KType cs kt)
closeLogicalRuntimePre _ _ _ sl pre (TPrim p) _ LPrimitiveResult =
    case closeTAtPrim (lenEntries pre) sl p of
        Refl -> LPrimitiveResult

-- | Close a 'LogicalKArgs' derivation at the closed empty context.
closeLogicalKArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    CloseSub sig rt g sl ->
    LogicalKArgs sig g ts ks env ->
    LogicalKArgs sig [] (closeTs sl ts) ks (closeTs sl env)
closeLogicalKArgs sig rt g sl ts ks env cs lka = closeLogicalKArgsPre sig rt g sl [] ts ks env cs lka

-- | Close a 'LogicalKArgs' derivation under an arbitrary context prefix @pre@.
closeLogicalKArgsPre ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    CloseSub sig rt g sl ->
    LogicalKArgs sig (appendEntries pre g) ts ks env ->
    LogicalKArgs sig (closePre sl pre) (closeTsAt (lenEntries pre) sl ts) ks (closeTsAt (lenEntries pre) sl env)
closeLogicalKArgsPre _ _ [] SLNil pre _ _ _ CSNil lka =
    case appendEntriesNil pre of
        Refl -> case closePreOffNil Zero pre of
            Refl -> lka
closeLogicalKArgsPre sig rt (en : g) (SLCons k0 e0 rest) pre ts ks env (CSCons cs hit) lka =
    case appendSnoc pre en g of
        Refl ->
            let lka1 = closeLogicalKArgsPre sig rt g rest (snocEntry pre en) ts ks env cs lka
             in case lenEntriesSnoc pre en of
                    Refl -> case closePreSnoc rest pre en of
                        Refl -> case lenEntriesClosePreOff (Succ Zero) rest pre of
                            Refl -> case substPreCloseStep k0 e0 rest pre of
                                Refl ->
                                    logicalKArgsSubst
                                        sig
                                        (lenEntries pre)
                                        (appendEntries (closePreOff (Succ Zero) rest pre) [closeEntryAt Zero rest en])
                                        (substPre k0 e0 (closePreOff (Succ Zero) rest pre))
                                        (shiftRArgN (lenEntries pre) k0)
                                        (shiftEN (lenEntries pre) e0)
                                        (closeTsAt (Succ (lenEntries pre)) rest ts)
                                        ks
                                        (closeTsAt (Succ (lenEntries pre)) rest env)
                                        (buildSubUnderPre sig k0 e0 (closeEntryAt Zero rest en) (closePreOff (Succ Zero) rest pre) (semHitToHit sig hit))
                                        (buildLthUnderPre sig k0 e0 (closeEntryAt Zero rest en) (closePreOff (Succ Zero) rest pre) (semHitToLth sig hit))
                                        lka1

-- | Closed-context shorthands for closing derivations.
closeHasType ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (e :: Expr) (a :: Ty) ->
    CloseSub sig rt g sl ->
    HasType sig g e a ->
    HasType sig [] (closeE sl e) (closeT sl a)
closeHasType sig rt g sl e a cs d = closeHasTypePre sig rt g sl [] e a cs d

closeHasKind ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (t :: Ty) (k :: Kind) ->
    CloseSub sig rt g sl ->
    HasKind sig g t k ->
    HasKind sig [] (closeT sl t) (closeK sl k)
closeHasKind sig rt g sl t k cs d = closeHasKindPre sig rt g sl [] t k cs d

closeCoHas ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    CloseSub sig rt g sl ->
    CoHas sig g co t1 t2 ->
    CoHas sig [] (closeCo sl co) (closeT sl t1) (closeT sl t2)
closeCoHas sig rt g sl co t1 t2 cs d = closeCoHasPre sig rt g sl [] co t1 t2 cs d

closeRCoHas ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    CloseSub sig rt g sl ->
    RCoHas sig g rco t1 t2 ->
    RCoHas sig [] (closeRCo sl rco) (closeT sl t1) (closeT sl t2)
closeRCoHas sig rt g sl rco t1 t2 cs d = closeRCoHasPre sig rt g sl [] rco t1 t2 cs d

closeLogicalKind ::
    forall lvl.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (t :: Ty) (k :: Kind) ->
    CloseSub sig rt g sl ->
    LogicalKind sig g lvl t k ->
    LogicalKind sig [] lvl (closeT sl t) (closeK sl k)
closeLogicalKind sig rt g sl t k cs d = closeLogicalKindPre sig rt g sl [] t k cs d

closeLogicalRuntime ::
    forall lvl.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (t :: Ty) ->
    CloseSub sig rt g sl ->
    LogicalRuntimeType sig g lvl t ->
    LogicalRuntimeType sig [] lvl (closeT sl t)
closeLogicalRuntime sig rt g sl t cs d = closeLogicalRuntimePre sig rt g sl [] t cs d

-- | @closeEAt (Succ c) sl (EVar Zero) == EVar Zero@.
closeEAtVarZero :: foreach (c :: Nat) (sl :: SubList) -> closeEAt (Succ c) sl (EVar Zero) :~: EVar Zero
closeEAtVarZero _ SLNil = Refl
closeEAtVarZero c (SLCons _ _ rest) = case closeEAtVarZero (Succ c) rest of Refl -> Refl

-- | @closeEAt (Succ c) sl (shiftE Zero e) == shiftE Zero (closeEAt c sl e)@.
closeEAtShift :: foreach (c :: Nat) (sl :: SubList) (e :: Expr) -> closeEAt (Succ c) sl (shiftE Zero e) :~: shiftE Zero (closeEAt c sl e)
closeEAtShift _ SLNil _ = Refl
closeEAtShift c (SLCons k0 e0 rest) e =
    case closeEAtShift (Succ c) rest e of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of
            Refl -> shiftSubstE Zero c LEZero (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeEAt (Succ c) rest e)

-- | @closeTAt (Succ c) sl (shiftTy Zero t) == shiftTy Zero (closeTAt c sl t)@.
closeTAtShift :: foreach (c :: Nat) (sl :: SubList) (t :: Ty) -> closeTAt (Succ c) sl (shiftTy Zero t) :~: shiftTy Zero (closeTAt c sl t)
closeTAtShift _ SLNil _ = Refl
closeTAtShift c (SLCons k0 e0 rest) t =
    case closeTAtShift (Succ c) rest t of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of
            Refl -> shiftSubstTy Zero c LEZero (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeTAt (Succ c) rest t)

-- | @closeEntryAt (Succ c) sl (shiftEntry Zero en) == shiftEntry Zero (closeEntryAt c sl en)@.
closeEntryAtShift :: foreach (c :: Nat) (sl :: SubList) (en :: Entry) -> closeEntryAt (Succ c) sl (shiftEntry Zero en) :~: shiftEntry Zero (closeEntryAt c sl en)
closeEntryAtShift _ SLNil _ = Refl
closeEntryAtShift c (SLCons k0 e0 rest) en =
    case closeEntryAtShift (Succ c) rest en of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of
            Refl -> shiftSubstEntry Zero c LEZero (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeEntryAt (Succ c) rest en)

-- | Result of looking up a variable @x@ in 'CloseSub'.
data CloseVarRes (sig :: Sig) (rt :: RoleTable) (e :: Expr) (en :: Entry) where
    CloseVarRes :: foreach (k0 :: RArg) -> SemHit sig rt k0 e en -> CloseVarRes sig rt e en

-- | Look up a context variable in 'CloseSub', returning its semantic replacement.
closeVar ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (x :: Nat) ->
    CloseSub sig rt g sl ->
    LookupEntry g x en ->
    CloseVarRes sig rt (closeE sl (EVar x)) (closeEntry sl en)
closeVar _ _ (en0 : _) (SLCons k0 e0 rest) Zero (CSCons _ hit) EHere =
    case closeEAtVarZero Zero rest of
        Refl -> case closeEntryAtShift Zero rest en0 of
            Refl -> case substShiftEntry Zero (cohEvidence k0 e0) (closeEntryAt Zero rest en0) of
                Refl -> CloseVarRes k0 hit
closeVar sig rt (_ : g) (SLCons k0 e0 rest) (Succ x) (CSCons cs _) (EThere l) =
    case entryAt g l of
        Is en' -> case closeEAtShift Zero rest (EVar x) of
            Refl -> case substShiftE Zero (cohEvidence k0 e0) (closeEAt Zero rest (EVar x)) of
                Refl -> case closeEntryAtShift Zero rest en' of
                    Refl -> case substShiftEntry Zero (cohEvidence k0 e0) (closeEntryAt Zero rest en') of
                        Refl -> closeVar sig rt g rest x cs l

-- | Constructor commutation lemmas for 'closeEAt', 'closeTAt', 'closeKAt', 'closeEntryAt'.
closeKAtType :: foreach (c :: Nat) (sl :: SubList) -> closeKAt c sl KType :~: KType
closeKAtType _ SLNil = Refl
closeKAtType c (SLCons _ _ rest) = case closeKAtType (Succ c) rest of Refl -> Refl

closeKAtTy :: foreach (c :: Nat) (sl :: SubList) (a :: Ty) -> closeKAt c sl (KTy a) :~: KTy (closeTAt c sl a)
closeKAtTy _ SLNil _ = Refl
closeKAtTy c (SLCons _ _ rest) a = case closeKAtTy (Succ c) rest a of Refl -> Refl

closeEntryAtTerm :: foreach (c :: Nat) (sl :: SubList) (a :: Ty) -> closeEntryAt c sl (ETerm a) :~: ETerm (closeTAt c sl a)
closeEntryAtTerm _ SLNil _ = Refl
closeEntryAtTerm c (SLCons _ _ rest) a = case closeEntryAtTerm (Succ c) rest a of Refl -> Refl

closeEntryAtRet :: foreach (c :: Nat) (sl :: SubList) (a :: Ty) -> closeEntryAt c sl (ERet a) :~: ERet (closeTAt c sl a)
closeEntryAtRet _ SLNil _ = Refl
closeEntryAtRet c (SLCons _ _ rest) a = case closeEntryAtRet (Succ c) rest a of Refl -> Refl

closeEntryAtTypeR :: foreach (c :: Nat) (sl :: SubList) (a :: Ty) -> closeEntryAt c sl (ETypeR a) :~: ETypeR (closeTAt c sl a)
closeEntryAtTypeR _ SLNil _ = Refl
closeEntryAtTypeR c (SLCons _ _ rest) a = case closeEntryAtTypeR (Succ c) rest a of Refl -> Refl

closeEntryAtType :: foreach (c :: Nat) (sl :: SubList) (k :: Kind) -> closeEntryAt c sl (EType k) :~: EType (closeKAt c sl k)
closeEntryAtType _ SLNil _ = Refl
closeEntryAtType c (SLCons _ _ rest) k = case closeEntryAtType (Succ c) rest k of Refl -> Refl

closeEntryAtCoer :: foreach (c :: Nat) (sl :: SubList) (t1 :: Ty) (t2 :: Ty) -> closeEntryAt c sl (ECoer t1 t2) :~: ECoer (closeTAt c sl t1) (closeTAt c sl t2)
closeEntryAtCoer _ SLNil _ _ = Refl
closeEntryAtCoer c (SLCons _ _ rest) t1 t2 = case closeEntryAtCoer (Succ c) rest t1 t2 of Refl -> Refl

closeEntryAtCoerR :: foreach (c :: Nat) (sl :: SubList) (t1 :: Ty) (t2 :: Ty) -> closeEntryAt c sl (ECoerR t1 t2) :~: ECoerR (closeTAt c sl t1) (closeTAt c sl t2)
closeEntryAtCoerR _ SLNil _ _ = Refl
closeEntryAtCoerR c (SLCons _ _ rest) t1 t2 = case closeEntryAtCoerR (Succ c) rest t1 t2 of Refl -> Refl

closeTAtMatch :: foreach (c :: Nat) (sl :: SubList) -> closeTAt c sl TMatchability :~: TMatchability
closeTAtMatch _ SLNil = Refl
closeTAtMatch c (SLCons _ _ rest) = case closeTAtMatch (Succ c) rest of Refl -> Refl

closeTAtMultiplicity :: foreach (c :: Nat) (sl :: SubList) -> closeTAt c sl TMultiplicity :~: TMultiplicity
closeTAtMultiplicity _ SLNil = Refl
closeTAtMultiplicity c (SLCons _ _ rest) = case closeTAtMultiplicity (Succ c) rest of Refl -> Refl

closeTAtPrim :: foreach (c :: Nat) (sl :: SubList) (p :: PrimTy) -> closeTAt c sl (TPrim p) :~: TPrim p
closeTAtPrim _ SLNil _ = Refl
closeTAtPrim c (SLCons _ _ rest) p = case closeTAtPrim (Succ c) rest p of Refl -> Refl

closeTAtArr :: foreach (c :: Nat) (sl :: SubList) (tm :: TermMode) (mf :: Ty) (mp :: Ty) (a :: Ty) (b :: Ty) -> closeTAt c sl (TArr tm mf mp a b) :~: TArr tm (closeTAt c sl mf) (closeTAt c sl mp) (closeTAt c sl a) (closeTAt c sl b)
closeTAtArr _ SLNil _ _ _ _ _ = Refl
closeTAtArr c (SLCons _ _ rest) tm mf mp a b = case closeTAtArr (Succ c) rest tm mf mp a b of Refl -> Refl

closeTAtPi :: foreach (c :: Nat) (sl :: SubList) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) -> closeTAt c sl (TPi tm vis mp a b) :~: TPi tm vis (closeTAt c sl mp) (closeTAt c sl a) (closeTAt (Succ c) sl b)
closeTAtPi _ SLNil _ _ _ _ _ = Refl
closeTAtPi c (SLCons k0 e0 rest) tm vis mp a b =
    case closeTAtPi (Succ c) rest tm vis mp a b of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

closeTAtAll :: foreach (c :: Nat) (sl :: SubList) (tm :: TermMode) (mf :: Ty) (k :: Kind) (b :: Ty) -> closeTAt c sl (TAll tm mf k b) :~: TAll tm (closeTAt c sl mf) (closeKAt c sl k) (closeTAt (Succ c) sl b)
closeTAtAll _ SLNil _ _ _ _ = Refl
closeTAtAll c (SLCons k0 e0 rest) tm mf k b =
    case closeTAtAll (Succ c) rest tm mf k b of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

closeTAtCoArr :: foreach (c :: Nat) (sl :: SubList) (t1 :: Ty) (t2 :: Ty) (b :: Ty) -> closeTAt c sl (TCoArr t1 t2 b) :~: TCoArr (closeTAt c sl t1) (closeTAt c sl t2) (closeTAt (Succ c) sl b)
closeTAtCoArr _ SLNil _ _ _ = Refl
closeTAtCoArr c (SLCons k0 e0 rest) t1 t2 b =
    case closeTAtCoArr (Succ c) rest t1 t2 b of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

closeTAtCoArrR :: foreach (c :: Nat) (sl :: SubList) (t1 :: Ty) (t2 :: Ty) (b :: Ty) -> closeTAt c sl (TCoArrR t1 t2 b) :~: TCoArrR (closeTAt c sl t1) (closeTAt c sl t2) (closeTAt (Succ c) sl b)
closeTAtCoArrR _ SLNil _ _ _ = Refl
closeTAtCoArrR c (SLCons k0 e0 rest) t1 t2 b =
    case closeTAtCoArrR (Succ c) rest t1 t2 b of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

closeTAtConApp :: foreach (c :: Nat) (sl :: SubList) (d :: Nat) (ts :: List Ty) -> closeTAt c sl (tConApp d ts) :~: tConApp d (closeTsAt c sl ts)
closeTAtConApp _ SLNil _ _ = Refl
closeTAtConApp c (SLCons k0 e0 rest) d ts =
    case closeTAtConApp (Succ c) rest d ts of
        Refl -> substApplyTyArgs c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (TCon d) (closeTsAt (Succ c) rest ts)

closeTAtRetFun :: foreach (c :: Nat) (sl :: SubList) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) -> closeTAt c sl (mkRetFun tm vis mp a b) :~: mkRetFun tm vis (closeTAt c sl mp) (closeTAt c sl a) (closeTAt (Succ c) sl b)
closeTAtRetFun _ SLNil _ _ _ _ _ = Refl
closeTAtRetFun c (SLCons k0 e0 rest) tm vis mp a b =
    case closeTAtRetFun (Succ c) rest tm vis mp a b of
        Refl -> case substRetFun c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) tm vis (closeTAt (Succ c) rest mp) (closeTAt (Succ c) rest a) (closeTAt (Succ (Succ c)) rest b) of
            Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

closeTAtLower :: foreach (c :: Nat) (sl :: SubList) (b :: Ty) -> closeTAt c sl (lowerTy b) :~: lowerTy (closeTAt (Succ c) sl b)
closeTAtLower _ SLNil _ = Refl
closeTAtLower c (SLCons k0 e0 rest) b =
    case closeTAtLower (Succ c) rest b of
        Refl ->
            case substSubstTy Zero c LEZero (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (coerRepl (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (closeTAt (Succ (Succ c)) rest b) of
                Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

closeFreshTyZero :: foreach (c :: Nat) (sl :: SubList) (b :: Ty) -> FreshTy Zero b -> FreshTy Zero (closeTAt (Succ c) sl b)
closeFreshTyZero _ SLNil _ fr = fr
closeFreshTyZero c (SLCons k0 e0 rest) b fr =
    case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of
        Refl ->
            freshSubstTy
                (Succ c)
                (closeTAt (Succ (Succ c)) rest b)
                ltZeroSucc
                (freshShiftedRepl (cohEvidence (shiftRArgN c k0) (shiftEN c e0)))
                (closeFreshTyZero (Succ c) rest b fr)

-- | @shiftUR@ iterated @n@ times at cutoff @Zero@.
shiftURN :: foreach (n :: Nat) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> unreflect (reflect (shiftEN n e0)) :~: shiftEN n e0
shiftURN Zero _ ur = ur
shiftURN (Succ n) e0 ur = shiftUR Zero (shiftEN n e0) (shiftURN n e0 ur)

-- | Canonical-expression witness for every entry of 'CloseSub'.
closeTAtInstTm :: foreach (c :: Nat) (sl :: SubList) (b :: Ty) (e :: Expr) -> closeTAt c sl (instTm b e) :~: instTm (closeTAt (Succ c) sl b) (closeEAt c sl e)
closeTAtInstTm _ SLNil _ _ = Refl
closeTAtInstTm c (SLCons k0 e0 rest) b e =
    case closeTAtInstTm (Succ c) rest b e of
        Refl ->
            case substSubstTy Zero c LEZero (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (termRepl (closeEAt (Succ c) rest e)) (closeTAt (Succ (Succ c)) rest b) of
                Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of
                    Refl -> case substReflect c (shiftRArgN c k0) (shiftEN c e0) (closeEAt (Succ c) rest e) of
                        Refl -> Refl

closeTAtInstTy ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (c :: Nat) (sl :: SubList) (b :: Ty) (t :: Ty) ->
    CloseSub sig rt g sl ->
    closeTAt c sl (instTy b t) :~: instTy (closeTAt (Succ c) sl b) (closeTAt c sl t)
closeTAtInstTy _ _ [] _ SLNil _ _ CSNil = Refl
closeTAtInstTy sig rt (_ : g) c (SLCons k0 e0 rest) b t (CSCons cs hit) =
    case closeTAtInstTy sig rt g (Succ c) rest b t cs of
        Refl ->
            case substSubstTy Zero c LEZero (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (typeRepl (closeTAt (Succ c) rest t)) (closeTAt (Succ (Succ c)) rest b) of
                Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of
                    Refl -> case substReflect c (shiftRArgN c k0) (shiftEN c e0) (unreflect (closeTAt (Succ c) rest t)) of
                        Refl -> case substUnreflect c (shiftRArgN c k0) (shiftEN c e0) (closeTAt (Succ c) rest t) (shiftURN c e0 (hitCanon' sig (semHitToHit sig hit))) of
                            Refl -> Refl

closeTAtInstCo :: foreach (c :: Nat) (sl :: SubList) (b :: Ty) (co :: Co) -> closeTAt c sl (instCo b co) :~: instCo (closeTAt (Succ c) sl b) (closeCoAt c sl co)
closeTAtInstCo _ SLNil _ _ = Refl
closeTAtInstCo c (SLCons k0 e0 rest) b co =
    case closeTAtInstCo (Succ c) rest b co of
        Refl ->
            case substSubstTy Zero c LEZero (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (coerRepl (closeCoAt (Succ c) rest co)) (closeTAt (Succ (Succ c)) rest b) of
                Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

closeTAtInstRCo :: foreach (c :: Nat) (sl :: SubList) (b :: Ty) (rco :: RCo) -> closeTAt c sl (instRCo b rco) :~: instRCo (closeTAt (Succ c) sl b) (closeRCoAt c sl rco)
closeTAtInstRCo _ SLNil _ _ = Refl
closeTAtInstRCo c (SLCons k0 e0 rest) b rco =
    case closeTAtInstRCo (Succ c) rest b rco of
        Refl ->
            case substSubstTy Zero c LEZero (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (repRepl (closeRCoAt (Succ c) rest rco)) (closeTAt (Succ (Succ c)) rest b) of
                Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

-- | Apply a 'SubList' to telescope-scoped slot field multiplicities at cutoff @c@.
closeSlotPisAt :: Nat -> SubList -> List Slot -> List Ty -> List Ty
closeSlotPisAt _ SLNil _ pis = pis
closeSlotPisAt c (SLCons k0 e0 rest) slots pis =
    substSlotPis c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) slots (closeSlotPisAt (Succ c) rest slots pis)

-- | Apply a 'SubList' to telescope-scoped retained-case field multiplicities at cutoff @c@.
closeFieldPisAt :: Nat -> SubList -> List Ty -> List Ty
closeFieldPisAt _ SLNil pis = pis
closeFieldPisAt c (SLCons k0 e0 rest) pis =
    substFieldPis c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeFieldPisAt (Succ c) rest pis)

closeTAtGAltTy ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (c :: Nat) (sl :: SubList) (slots :: List Slot) (pis :: List Ty) (ts :: List Ty) (r :: Ty) ->
    CloseSub sig rt g sl ->
    closeTAt c sl (galtTy slots pis (tyArgs (revTys ts)) r) :~: galtTy slots (closeSlotPisAt c sl slots pis) (tyArgs (revTys (closeTsAt c sl ts))) (closeTAt c sl r)
closeTAtGAltTy _ _ [] _ SLNil _ _ _ _ CSNil = Refl
closeTAtGAltTy sig rt (_ : g) c (SLCons k0 e0 rest) slots pis ts r (CSCons cs hit) =
    case closeTAtGAltTy sig rt g (Succ c) rest slots pis ts r cs of
        Refl -> case substGAltTy c (shiftRArgN c k0) (shiftEN c e0) (shiftURN c e0 (hitCanon' sig (semHitToHit sig hit))) slots (closeSlotPisAt (Succ c) rest slots pis) (revTys (closeTsAt (Succ c) rest ts)) (closeTAt (Succ c) rest r) of
            Refl -> case substRevTys c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeTsAt (Succ c) rest ts) of
                Refl -> Refl

closeTAtAltTy ::
    forall d j.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (c :: Nat) (sl :: SubList) (pis :: List Ty) (fs :: List Ty) (env :: List Arg) (i :: Ty) (ts :: List Ty) (r :: Ty) (acc :: List Ty) ->
    CloseSub sig rt g sl ->
    closeTAt c sl (altTy pis fs env i d j ts r acc) :~: altTy (closeFieldPisAt c sl pis) fs (closeArgsAt c sl env) (closeTAt c sl i) d j (closeTsAt c sl ts) (closeTAt c sl r) (closeTsAt c sl acc)
closeTAtAltTy _ _ [] _ SLNil _ _ _ _ _ _ _ CSNil = Refl
closeTAtAltTy sig rt (_ : g) c (SLCons k0 e0 rest) pis fs env i ts r acc (CSCons cs hit) =
    case closeTAtAltTy @d @j sig rt g (Succ c) rest pis fs env i ts r acc cs of
        Refl ->
            substAltTy @d @j
                c
                (shiftRArgN c k0)
                (shiftEN c e0)
                (shiftURN c e0 (hitCanon' sig (semHitToHit sig hit)))
                (closeFieldPisAt (Succ c) rest pis)
                fs
                (closeArgsAt (Succ c) rest env)
                (closeTAt (Succ c) rest i)
                (closeTsAt (Succ c) rest ts)
                (closeTAt (Succ c) rest r)
                (closeTsAt (Succ c) rest acc)

closeTAtSubstParamsD ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (c :: Nat) (sl :: SubList) (env :: List Arg) (f :: Ty) ->
    CloseSub sig rt g sl ->
    closeTAt c sl (substParamsD Zero env f) :~: substParamsD Zero (closeArgsAt c sl env) f
closeTAtSubstParamsD _ _ [] _ SLNil _ _ CSNil = Refl
closeTAtSubstParamsD sig rt (_ : g) c (SLCons k0 e0 rest) env f (CSCons cs hit) =
    case closeTAtSubstParamsD sig rt g (Succ c) rest env f cs of
        Refl -> substParamsDUTy Zero c (shiftRArgN c k0) (shiftEN c e0) (shiftURN c e0 (hitCanon' sig (semHitToHit sig hit))) (closeArgsAt (Succ c) rest env) f

closeArgsAtTyArgs :: foreach (c :: Nat) (sl :: SubList) (ts :: List Ty) -> closeArgsAt c sl (tyArgs ts) :~: tyArgs (closeTsAt c sl ts)
closeArgsAtTyArgs _ SLNil _ = Refl
closeArgsAtTyArgs c (SLCons k0 e0 rest) ts =
    case closeArgsAtTyArgs (Succ c) rest ts of
        Refl -> substTyArgs c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeTsAt (Succ c) rest ts)

closeTsAtRevTys :: foreach (c :: Nat) (sl :: SubList) (ts :: List Ty) -> closeTsAt c sl (revTys ts) :~: revTys (closeTsAt c sl ts)
closeTsAtRevTys _ SLNil _ = Refl
closeTsAtRevTys c (SLCons k0 e0 rest) ts =
    case closeTsAtRevTys (Succ c) rest ts of
        Refl -> substRevTys c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeTsAt (Succ c) rest ts)

closeArgsAtConsTy :: foreach (c :: Nat) (sl :: SubList) (t :: Ty) (env :: List Arg) -> closeArgsAt c sl (ArgTy t : env) :~: ArgTy (closeTAt c sl t) : closeArgsAt c sl env
closeArgsAtConsTy _ SLNil _ _ = Refl
closeArgsAtConsTy c (SLCons _ _ rest) t env = case closeArgsAtConsTy (Succ c) rest t env of Refl -> Refl

closeArgsAtConsCo :: foreach (c :: Nat) (sl :: SubList) (co :: Co) (env :: List Arg) -> closeArgsAt c sl (ArgCo co : env) :~: ArgCo (closeCoAt c sl co) : closeArgsAt c sl env
closeArgsAtConsCo _ SLNil _ _ = Refl
closeArgsAtConsCo c (SLCons _ _ rest) co env = case closeArgsAtConsCo (Succ c) rest co env of Refl -> Refl

closeTAtReflect :: foreach (c :: Nat) (sl :: SubList) (e :: Expr) -> closeTAt c sl (reflect e) :~: reflect (closeEAt c sl e)
closeTAtReflect _ SLNil _ = Refl
closeTAtReflect c (SLCons k0 e0 rest) e =
    case closeTAtReflect (Succ c) rest e of
        Refl -> substReflect c (shiftRArgN c k0) (shiftEN c e0) (closeEAt (Succ c) rest e)

closeEAtMatch :: foreach (c :: Nat) (sl :: SubList) (m :: MatchFlag) -> closeEAt c sl (EMatch m) :~: EMatch m
closeEAtMatch _ SLNil _ = Refl
closeEAtMatch c (SLCons _ _ rest) m = case closeEAtMatch (Succ c) rest m of Refl -> Refl

closeEAtMultOne :: foreach (c :: Nat) (sl :: SubList) -> closeEAt c sl EMultOne :~: EMultOne
closeEAtMultOne _ SLNil = Refl
closeEAtMultOne c (SLCons _ _ rest) = case closeEAtMultOne (Succ c) rest of Refl -> Refl

closeEAtMultMany :: foreach (c :: Nat) (sl :: SubList) -> closeEAt c sl EMultMany :~: EMultMany
closeEAtMultMany _ SLNil = Refl
closeEAtMultMany c (SLCons _ _ rest) = case closeEAtMultMany (Succ c) rest of Refl -> Refl

closeEAtMultMul :: foreach (c :: Nat) (sl :: SubList) (p :: Expr) (q :: Expr) -> closeEAt c sl (EMultMul p q) :~: EMultMul (closeEAt c sl p) (closeEAt c sl q)
closeEAtMultMul _ SLNil _ _ = Refl
closeEAtMultMul c (SLCons _ _ rest) p q = case closeEAtMultMul (Succ c) rest p q of Refl -> Refl

closeEAtLit :: foreach (c :: Nat) (sl :: SubList) (l :: PrimLit) -> closeEAt c sl (ELit l) :~: ELit l
closeEAtLit _ SLNil _ = Refl
closeEAtLit c (SLCons _ _ rest) l = case closeEAtLit (Succ c) rest l of Refl -> Refl

closeEAtLam :: foreach (c :: Nat) (sl :: SubList) (tm :: TermMode) (mp :: Ty) (a :: Ty) (body :: Expr) -> closeEAt c sl (ELam tm mp a body) :~: ELam tm (closeTAt c sl mp) (closeTAt c sl a) (closeEAt (Succ c) sl body)
closeEAtLam _ SLNil _ _ _ _ = Refl
closeEAtLam c (SLCons k0 e0 rest) tm mp a body =
    case closeEAtLam (Succ c) rest tm mp a body of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

closeEAtLamR :: foreach (c :: Nat) (sl :: SubList) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (body :: Expr) -> closeEAt c sl (ELamR tm vis mp a body) :~: ELamR tm vis (closeTAt c sl mp) (closeTAt c sl a) (closeEAt (Succ c) sl body)
closeEAtLamR _ SLNil _ _ _ _ _ = Refl
closeEAtLamR c (SLCons k0 e0 rest) tm vis mp a body =
    case closeEAtLamR (Succ c) rest tm vis mp a body of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

closeEAtApp :: foreach (c :: Nat) (sl :: SubList) (f :: Expr) (u :: Expr) -> closeEAt c sl (EApp f u) :~: EApp (closeEAt c sl f) (closeEAt c sl u)
closeEAtApp _ SLNil _ _ = Refl
closeEAtApp c (SLCons _ _ rest) f u = case closeEAtApp (Succ c) rest f u of Refl -> Refl

closeEAtTLam :: foreach (c :: Nat) (sl :: SubList) (tm :: TermMode) (k :: Kind) (body :: Expr) -> closeEAt c sl (ETLam tm k body) :~: ETLam tm (closeKAt c sl k) (closeEAt (Succ c) sl body)
closeEAtTLam _ SLNil _ _ _ = Refl
closeEAtTLam c (SLCons k0 e0 rest) tm k body =
    case closeEAtTLam (Succ c) rest tm k body of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

closeEAtTApp :: foreach (c :: Nat) (sl :: SubList) (f :: Expr) (t :: Ty) -> closeEAt c sl (ETApp f t) :~: ETApp (closeEAt c sl f) (closeTAt c sl t)
closeEAtTApp _ SLNil _ _ = Refl
closeEAtTApp c (SLCons _ _ rest) f t = case closeEAtTApp (Succ c) rest f t of Refl -> Refl

closeEAtCoLam :: foreach (c :: Nat) (sl :: SubList) (t1 :: Ty) (t2 :: Ty) (body :: Expr) -> closeEAt c sl (ECoLam t1 t2 body) :~: ECoLam (closeTAt c sl t1) (closeTAt c sl t2) (closeEAt (Succ c) sl body)
closeEAtCoLam _ SLNil _ _ _ = Refl
closeEAtCoLam c (SLCons k0 e0 rest) t1 t2 body =
    case closeEAtCoLam (Succ c) rest t1 t2 body of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

closeEAtCoLamR :: foreach (c :: Nat) (sl :: SubList) (t1 :: Ty) (t2 :: Ty) (body :: Expr) -> closeEAt c sl (ECoLamR t1 t2 body) :~: ECoLamR (closeTAt c sl t1) (closeTAt c sl t2) (closeEAt (Succ c) sl body)
closeEAtCoLamR _ SLNil _ _ _ = Refl
closeEAtCoLamR c (SLCons k0 e0 rest) t1 t2 body =
    case closeEAtCoLamR (Succ c) rest t1 t2 body of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

closeEAtCoApp :: foreach (c :: Nat) (sl :: SubList) (f :: Expr) (co :: Co) -> closeEAt c sl (ECoApp f co) :~: ECoApp (closeEAt c sl f) (closeCoAt c sl co)
closeEAtCoApp _ SLNil _ _ = Refl
closeEAtCoApp c (SLCons _ _ rest) f co = case closeEAtCoApp (Succ c) rest f co of Refl -> Refl

closeEAtCoAppR :: foreach (c :: Nat) (sl :: SubList) (f :: Expr) (rco :: RCo) -> closeEAt c sl (ECoAppR f rco) :~: ECoAppR (closeEAt c sl f) (closeRCoAt c sl rco)
closeEAtCoAppR _ SLNil _ _ = Refl
closeEAtCoAppR c (SLCons _ _ rest) f rco = case closeEAtCoAppR (Succ c) rest f rco of Refl -> Refl

closeEAtCast :: foreach (c :: Nat) (sl :: SubList) (e :: Expr) (co :: Co) -> closeEAt c sl (ECast e co) :~: ECast (closeEAt c sl e) (closeCoAt c sl co)
closeEAtCast _ SLNil _ _ = Refl
closeEAtCast c (SLCons _ _ rest) e co = case closeEAtCast (Succ c) rest e co of Refl -> Refl

closeEAtCastR :: foreach (c :: Nat) (sl :: SubList) (e :: Expr) (rco :: RCo) -> closeEAt c sl (ECastR e rco) :~: ECastR (closeEAt c sl e) (closeRCoAt c sl rco)
closeEAtCastR _ SLNil _ _ = Refl
closeEAtCastR c (SLCons _ _ rest) e rco = case closeEAtCastR (Succ c) rest e rco of Refl -> Refl

closeEAtCon ::
    foreach (c :: Nat) (sl :: SubList) (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    closeEAt c sl (ECon d j ts ord xs kos es) :~: ECon d j (closeTsAt c sl ts) ord (closeTsAt c sl xs) (closeRArgsAt c sl kos) (closeEsAt c sl es)
closeEAtCon _ SLNil _ _ _ _ _ _ _ = Refl
closeEAtCon c (SLCons _ _ rest) d j ts ord xs kos es =
    case closeEAtCon (Succ c) rest d j ts ord xs kos es of Refl -> Refl

closeEAtCaseMatch ::
    foreach (c :: Nat) (sl :: SubList) (e :: Expr) (r :: Ty) (m :: Expr) (u :: Expr) ->
    closeEAt c sl (ECaseMatch e r m u) :~: ECaseMatch (closeEAt c sl e) (closeTAt c sl r) (closeEAt c sl m) (closeEAt c sl u)
closeEAtCaseMatch _ SLNil _ _ _ _ = Refl
closeEAtCaseMatch c (SLCons _ _ rest) e r m u =
    case closeEAtCaseMatch (Succ c) rest e r m u of Refl -> Refl

closeEAtCaseLit ::
    foreach (c :: Nat) (sl :: SubList) (e :: Expr) (r :: Ty) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) ->
    closeEAt c sl (ECaseLit e r ks arms def) :~: ECaseLit (closeEAt c sl e) (closeTAt c sl r) ks (closeEsAt (Succ c) sl arms) (closeEAt (Succ c) sl def)
closeEAtCaseLit _ SLNil _ _ _ _ _ = Refl
closeEAtCaseLit c (SLCons k0 e0 rest) e r ks arms def =
    case closeEAtCaseLit (Succ c) rest e r ks arms def of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

closeEAtCase ::
    foreach (c :: Nat) (sl :: SubList) (q :: Ty) (e :: Expr) (r :: Ty) (alts :: List Expr) ->
    closeEAt c sl (ECase q e r alts) :~: ECase (closeTAt c sl q) (closeEAt c sl e) (closeTAt c sl r) (closeEsAt c sl alts)
closeEAtCase _ SLNil _ _ _ _ = Refl
closeEAtCase c (SLCons _ _ rest) q e r alts =
    case closeEAtCase (Succ c) rest q e r alts of Refl -> Refl

closeEAtCaseR ::
    foreach (c :: Nat) (sl :: SubList) (q :: Ty) (i :: Ty) (e :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    closeEAt c sl (ECaseR q i e co r alts) :~: ECaseR (closeTAt c sl q) (closeTAt c sl i) (closeEAt c sl e) (closeCoAt c sl co) (closeTAt c sl r) (closeEsAt c sl alts)
closeEAtCaseR _ SLNil _ _ _ _ _ _ = Refl
closeEAtCaseR c (SLCons _ _ rest) q i e co r alts =
    case closeEAtCaseR (Succ c) rest q i e co r alts of Refl -> Refl

closeEAtLet ::
    foreach (c :: Nat) (sl :: SubList) (mp :: Ty) (a :: Ty) (e :: Expr) (body :: Expr) ->
    closeEAt c sl (ELet mp a e body) :~: ELet (closeTAt c sl mp) (closeTAt c sl a) (closeEAt c sl e) (closeEAt (Succ c) sl body)
closeEAtLet _ SLNil _ _ _ _ = Refl
closeEAtLet c (SLCons k0 e0 rest) mp a e body =
    case closeEAtLet (Succ c) rest mp a e body of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

closeEAtAbsurd ::
    foreach (c :: Nat) (sl :: SubList) (r :: Ty) (co :: Co) ->
    closeEAt c sl (EAbsurd r co) :~: EAbsurd (closeTAt c sl r) (closeCoAt c sl co)
closeEAtAbsurd _ SLNil _ _ = Refl
closeEAtAbsurd c (SLCons _ _ rest) r co = case closeEAtAbsurd (Succ c) rest r co of Refl -> Refl

closeEsAtNil :: foreach (c :: Nat) (sl :: SubList) -> closeEsAt c sl [] :~: []
closeEsAtNil _ SLNil = Refl
closeEsAtNil c (SLCons _ _ rest) = case closeEsAtNil (Succ c) rest of Refl -> Refl

closeEsAtCons :: foreach (c :: Nat) (sl :: SubList) (e :: Expr) (es :: List Expr) -> closeEsAt c sl (e : es) :~: closeEAt c sl e : closeEsAt c sl es
closeEsAtCons _ SLNil _ _ = Refl
closeEsAtCons c (SLCons _ _ rest) e es = case closeEsAtCons (Succ c) rest e es of Refl -> Refl

closeTsAtNil :: foreach (c :: Nat) (sl :: SubList) -> closeTsAt c sl [] :~: []
closeTsAtNil _ SLNil = Refl
closeTsAtNil c (SLCons _ _ rest) = case closeTsAtNil (Succ c) rest of Refl -> Refl

closeTsAtCons :: foreach (c :: Nat) (sl :: SubList) (t :: Ty) (ts :: List Ty) -> closeTsAt c sl (t : ts) :~: closeTAt c sl t : closeTsAt c sl ts
closeTsAtCons _ SLNil _ _ = Refl
closeTsAtCons c (SLCons _ _ rest) t ts = case closeTsAtCons (Succ c) rest t ts of Refl -> Refl

closeRArgsAtNil :: foreach (c :: Nat) (sl :: SubList) -> closeRArgsAt c sl [] :~: []
closeRArgsAtNil _ SLNil = Refl
closeRArgsAtNil c (SLCons _ _ rest) = case closeRArgsAtNil (Succ c) rest of Refl -> Refl

closeRArgsAtConsNom :: foreach (c :: Nat) (sl :: SubList) (co :: Co) (kos :: List RArg) -> closeRArgsAt c sl (RANom co : kos) :~: RANom (closeCoAt c sl co) : closeRArgsAt c sl kos
closeRArgsAtConsNom _ SLNil _ _ = Refl
closeRArgsAtConsNom c (SLCons _ _ rest) co kos = case closeRArgsAtConsNom (Succ c) rest co kos of Refl -> Refl

closeRArgsAtConsRep :: foreach (c :: Nat) (sl :: SubList) (rco :: RCo) (kos :: List RArg) -> closeRArgsAt c sl (RARep rco : kos) :~: RARep (closeRCoAt c sl rco) : closeRArgsAt c sl kos
closeRArgsAtConsRep _ SLNil _ _ = Refl
closeRArgsAtConsRep c (SLCons _ _ rest) rco kos = case closeRArgsAtConsRep (Succ c) rest rco kos of Refl -> Refl

-- | Looking up an alternative commutes with 'closeEsAt'.
lookupCloseEsAt ::
    foreach (c :: Nat) (sl :: SubList) (alts :: List Expr) (alt :: Expr) ->
    Lookup alts j alt ->
    Lookup (closeEsAt c sl alts) j (closeEAt c sl alt)
lookupCloseEsAt c sl (a : as) _ LHere = case closeEsAtCons c sl a as of Refl -> LHere
lookupCloseEsAt c sl (a : as) alt (LThere l) = case closeEsAtCons c sl a as of Refl -> LThere (lookupCloseEsAt c sl as alt l)

-- | 'branchAt' commutes with 'closeEAt'/'closeEsAt'.
closeBranchAt ::
    foreach (c :: Nat) (sl :: SubList) (idx :: Maybe Nat) (arms :: List Expr) (def :: Expr) ->
    closeEAt c sl (branchAt idx arms def) :~: branchAt idx (closeEsAt c sl arms) (closeEAt c sl def)
closeBranchAt _ _ Nothing _ _ = Refl
closeBranchAt c sl (Just _) [] _ = case closeEsAtNil c sl of Refl -> Refl
closeBranchAt c sl (Just Zero) (a : as) _ = case closeEsAtCons c sl a as of Refl -> Refl
closeBranchAt c sl (Just (Succ n)) (a : as) def =
    case closeEsAtCons c sl a as of
        Refl -> closeBranchAt c sl (Just n) as def

--------------------------------------------------------------------------------
-- Section 7: Fundamental theorem (case eliminators + unified Level-0/Level-1 proof)
--------------------------------------------------------------------------------

-- | Closed 'skel0' of a datatype application @tConApp d ts@.
skel0ConAppEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ts :: List Ty) ->
    Lookup sig d (MkDecl ks cs) ->
    skel0 sig rt (tConApp d ts) :~: SKCon d (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts)))
skel0ConAppEq sig rt d ts ld = case eraseTConApp d ts of
    Refl -> validUConAppEq sig rt d (eraseTys ts) ld

-- | Injectivity of 'tConApp' in its type arguments.
tConAppInj ::
    foreach (d :: Nat) (ts1 :: List Ty) (ts2 :: List Ty) ->
    tConApp d ts1 :~: tConApp d ts2 ->
    ts1 :~: ts2
tConAppInj d ts1 ts2 Refl = case tConSpineConApp d ts1 of
    Refl -> case tConSpineConApp d ts2 of
        Refl -> Refl

-- | Local right-identity of 'plus'.
plusZeroR' :: foreach (n :: Nat) -> plus n Zero :~: n
plusZeroR' Zero = Refl
plusZeroR' (Succ n) = case plusZeroR' n of Refl -> Refl

-- | Local right-successor of 'plus'.
plusSuccR' :: foreach (m :: Nat) (n :: Nat) -> plus m (Succ n) :~: Succ (plus m n)
plusSuccR' Zero _ = Refl
plusSuccR' (Succ m) n = case plusSuccR' m n of Refl -> Refl

-- | 'substSlotPis' on an empty multiplicity list is empty.
substSlotPisNil' :: foreach (c :: Nat) (s :: Repl) (slots :: List Slot) -> substSlotPis c s slots [] :~: []
substSlotPisNil' _ _ [] = Refl
substSlotPisNil' c s (SEx _ : slots) = substSlotPisNil' (Succ c) (shiftRepl Zero s) slots
substSlotPisNil' c s (SEq _ : slots) = substSlotPisNil' (Succ c) (shiftRepl Zero s) slots
substSlotPisNil' c s (SEqR _ : slots) = substSlotPisNil' (Succ c) (shiftRepl Zero s) slots
substSlotPisNil' c s (SPrimField _ : slots) = substSlotPisNil' c s slots
substSlotPisNil' c s (SSizeOrd _ _ _ _ : slots) = substSlotPisNil' c s slots
substSlotPisNil' _ _ (SField _ _ : _) = Refl

-- | Coherent substitution commutes with 'galtTy' at an arbitrary telescope environment 'env'.
substGAltTyEnv' ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (slots :: List Slot) (pis :: List Ty) (env :: List Arg) (r :: Ty) ->
    substTy c (cohEvidence k0 e0) (galtTy slots pis env r) :~: galtTy slots (substSlotPis c (cohEvidence k0 e0) slots pis) (substArgs c (cohEvidence k0 e0) env) (substTy c (cohEvidence k0 e0) r)
substGAltTyEnv' _ _ _ _ [] _ _ _ = Refl
substGAltTyEnv' c k0 e0 ur (SEx k : slots) pis env r = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        case substGAltTyEnv' (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
            Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                    Refl -> case substParamsDUK Zero c k0 e0 ur env k of
                        Refl -> Refl
substGAltTyEnv' c k0 e0 ur (SEq (MkEqn l rt') : slots) pis env r = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        case substGAltTyEnv' (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
            Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                    Refl -> case substParamsDUTy Zero c k0 e0 ur env l of
                        Refl -> case substParamsDUTy Zero c k0 e0 ur env rt' of
                            Refl -> Refl
substGAltTyEnv' c k0 e0 ur (SEqR (MkEqn l rt') : slots) pis env r = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        case substGAltTyEnv' (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (shiftArgs Zero env) (shiftTy Zero r) of
            Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                    Refl -> case substParamsDUTy Zero c k0 e0 ur env l of
                        Refl -> case substParamsDUTy Zero c k0 e0 ur env rt' of
                            Refl -> Refl
substGAltTyEnv' c k0 e0 ur (SPrimField _ : slots) pis env r = case substGAltTyEnv' c k0 e0 ur slots pis env r of Refl -> Refl
substGAltTyEnv' c k0 e0 ur (SSizeOrd rel _ l rt' : slots) pis env r =
    case substGAltTyEnv' c k0 e0 ur slots pis env r of
        Refl -> case substParamsDUTy Zero c k0 e0 ur env l of
            Refl -> case substParamsDUTy Zero c k0 e0 ur env rt' of
                Refl -> case rel of
                    SizeLt -> Refl
                    SizeLe -> Refl
substGAltTyEnv' c k0 e0 ur (SField _ f : slots) (altPi : pis) env r =
    case substRetFun c (cohEvidence k0 e0) ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                case substGAltTyEnv' (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
                    Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                        Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                            Refl -> case substParamsDUTy Zero c k0 e0 ur env f of
                                Refl -> Refl
substGAltTyEnv' c k0 e0 ur (SField _ f : slots) [] env r =
    case substRetFun c (cohEvidence k0 e0) ModeP Required TMultMany (substParamsD Zero env f) (galtTy slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl -> case substSlotPisNil' (Succ c) (cohEvidence (shiftRArg Zero k0) (shiftE Zero e0)) slots of
                Refl ->
                    case substGAltTyEnv' (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
                        Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                            Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                                Refl -> case substParamsDUTy Zero c k0 e0 ur env f of
                                    Refl -> Refl

-- | 'applyOrd' at @slotOrder slots@ coincides with 'applySlots'.
applyOrdSlotOrder ::
    foreach (slots :: List Slot) (f :: Expr) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    applyOrd (slotOrder slots) f xs kos es :~: applySlots slots f xs kos es
applyOrdSlotOrder [] _ _ _ _ = Refl
applyOrdSlotOrder (SEx KType : slots) f (x : xs) kos es = applyOrdSlotOrder slots (ETApp f x) xs kos es
applyOrdSlotOrder (SEx KType : _) _ [] _ _ = Refl
applyOrdSlotOrder (SEx (KUnboxed _) : slots) f (x : xs) kos es = applyOrdSlotOrder slots (ETApp f x) xs kos es
applyOrdSlotOrder (SEx (KUnboxed _) : _) _ [] _ _ = Refl
applyOrdSlotOrder (SEx (KTy _) : slots) f (x : xs) kos es = applyOrdSlotOrder slots (ETApp f x) xs kos es
applyOrdSlotOrder (SEx (KTy _) : _) _ [] _ _ = Refl
applyOrdSlotOrder (SEx (KFun _ _ _) : slots) f (x : xs) kos es = applyOrdSlotOrder slots (ETApp f x) xs kos es
applyOrdSlotOrder (SEx (KFun _ _ _) : _) _ [] _ _ = Refl
applyOrdSlotOrder (SEx (KCoFun _ _ _) : slots) f (x : xs) kos es = applyOrdSlotOrder slots (ETApp f x) xs kos es
applyOrdSlotOrder (SEx (KCoFun _ _ _) : _) _ [] _ _ = Refl
applyOrdSlotOrder (SEq _ : slots) f xs (c : kos) es = applyOrdSlotOrder slots (applyEvidence f c) xs kos es
applyOrdSlotOrder (SEq _ : _) _ _ [] _ = Refl
applyOrdSlotOrder (SEqR _ : slots) f xs (c : kos) es = applyOrdSlotOrder slots (applyEvidence f c) xs kos es
applyOrdSlotOrder (SEqR _ : _) _ _ [] _ = Refl
applyOrdSlotOrder (SSizeOrd _ _ _ _ : slots) f xs (c : kos) es = applyOrdSlotOrder slots (applyEvidence f c) xs kos es
applyOrdSlotOrder (SSizeOrd _ _ _ _ : _) _ _ [] _ = Refl
applyOrdSlotOrder (SPrimField _ : slots) f xs kos (e : es) = applyOrdSlotOrder slots (EApp f (ELam ModeP TMultMany TMatchability (shiftE Zero e))) xs kos es
applyOrdSlotOrder (SPrimField _ : _) _ _ _ [] = Refl
applyOrdSlotOrder (SField _ _ : slots) f xs kos (e : es) = applyOrdSlotOrder slots (EApp f e) xs kos es
applyOrdSlotOrder (SField _ _ : _) _ _ _ [] = Refl

-- | A constructor satisfying 'FieldsOf' has no existentials or coercions.
data FieldsOfEmpty (xs :: List Ty) (kos :: List RArg) where
    FieldsOfEmpty :: xs :~: [] -> kos :~: [] -> FieldsOfEmpty xs kos

fieldsOfZeroExCo ::
    FieldsOf slots mpis fs ->
    SlotsOk sig g slots xs kos es env ->
    FieldsOfEmpty xs kos
fieldsOfZeroExCo FieldsOfNil SlotsNil = FieldsOfEmpty Refl Refl
fieldsOfZeroExCo (FieldsOfCons fo) (SlotsField _ rest) = fieldsOfZeroExCo fo rest

-- | 'applyOrd' for a 'FieldsOf' constructor equals 'applyArgs'.
applyOrdFieldsOf ::
    foreach (slots :: List Slot) (f :: Expr) (es :: List Expr) ->
    FieldsOf slots mpis fs ->
    SlotsOk sig g slots [] [] es env ->
    applyOrd (slotOrder slots) f [] [] es :~: applyArgs f es
applyOrdFieldsOf [] _ [] FieldsOfNil SlotsNil = Refl
applyOrdFieldsOf (SField _ _ : slots) f (e : es) (FieldsOfCons fo) (SlotsField _ rest) =
    applyOrdFieldsOf slots (EApp f e) es fo rest

-- | Bare-constructor witness extracted from 'MuData' when the expression is typed at @tConApp d ts@.
data BareMuData (sig :: Sig) (rt :: RoleTable) (d :: Nat) (env :: List (Expr -> Type)) (codes :: List (List PosCode)) (e :: Expr) where
    BareMuData ::
        foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (conCodes :: List PosCode) ->
        Lookup codes j conCodes ->
        ClosedSteps sig e (ECon d j ts ord xs kos es) ->
        FieldsReady ELit ord es ->
        InterpFields sig env (MuData sig rt d env codes) conCodes es ->
        BareMuData sig rt d env codes e

-- | A 'MuData' value typed at @tConApp d ts@ cannot terminate in a representational cast 'ECastR'.
muDataBareAtConApp ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ts :: List Ty) (e :: Expr) ->
    WfSig sig ->
    AllCastClosed sig env ->
    HasType sig [] e (tConApp d ts) ->
    MuData sig rt d env codes e ->
    BareMuData sig rt d env codes e
muDataBareAtConApp sig rt d ts e ws acc de md =
    case forceMuData sig rt d ws acc CSNone e de md of
        MkForcedMuData j ts2 ord xs kos es conCodes lcode fcv ifields -> case fcv of
            FCVBare st ready -> BareMuData j ts2 ord xs kos es conCodes lcode st ready ifields
            FCVCast r0 st crv _ ->
                case preserveSteps sig ws e (ECastR (ECon d j ts2 ord xs kos es) r0) de st of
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

-- | Eliminate a 'Red0' witness of an ordinary case alternative @galtTy slots pis env r@ across all constructor arguments.
applyRedGAlt ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    foreach (d :: Nat) (keptArgs :: List SkelTy) (slots :: List Slot) (pis :: List Ty) (acc :: Expr) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) (r :: Ty) (conCodes :: List PosCode) ->
    HasType sig [] acc (galtTy slots pis env r) ->
    ValidU sig rt (eraseTy (galtTy slots pis env r)) ->
    SlotsOk sig [] slots xs kos es env ->
    FieldsReady ELit (slotOrder slots) es ->
    SlotsCodeMatch sig rt d keptArgs slots xs kos es env conCodes ->
    InterpFields sig (Red0List sig rt (instOpenSkels keptArgs (declBases sig rt d))) (Red0 sig rt (SKCon d keptArgs)) conCodes es ->
    Red0 sig rt (skel0 sig rt (galtTy slots pis env r)) acc ->
    Red0 sig rt (skel0 sig rt r) (applySlots slots acc xs kos es)
applyRedGAlt _ _ _ _ _ _ [] _ _ [] [] [] _ _ [] _ _ SlotsNil ReadyEnd SCMNil IFNil rAcc = rAcc
applyRedGAlt sig rt ws ls d keptArgs (SEx _ : slots) pis acc (x : xs) kos es env r conCodes dAcc vAcc (SlotsEx kx restOk) rdy (SCMEx restScm) ifields rAcc =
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
                            ws
                            ls
                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))))
                            acc
                            x
                            (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) (DBSKCons DBSKMatch DBSKNil))
                            (TyTApp dAcc kx)
                            rAcc
                 in case kindedCanon x kx of
                        Refl ->
                            case substGAltTyEnv'
                                Zero
                                (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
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
                                                        applyRedGAlt
                                                            sig
                                                            rt
                                                            ws
                                                            ls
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
applyRedGAlt sig rt ws ls d keptArgs (SEq _ : slots) pis acc xs (RANom k : kos) es env r conCodes dAcc vAcc (SlotsEq dk restOk) rdy (SCMEq restScm) ifields rAcc =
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
                            ws
                            ls
                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r))))
                            acc
                            k
                            (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) (DBSKCons DBSKMatch DBSKNil))
                            (TyCoApp dAcc dk)
                            rAcc
                 in case substGAltTyEnv'
                        Zero
                        (RANom k)
                        (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                        Refl
                        slots
                        pis
                        (ArgCo (CoVar Zero) : shiftArgs Zero env)
                        (shiftTy Zero r) of
                        Refl -> case substShiftArgs Zero (coerRepl k) env of
                            Refl -> case substShiftTy Zero (coerRepl k) r of
                                Refl -> case eraseInstCo (galtTy slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) k of
                                    Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vBody of
                                        Refl -> case skelUSubst sig rt (lenSig sig) Zero (eraseTy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) [] vBody of
                                            Refl ->
                                                applyRedGAlt
                                                    sig
                                                    rt
                                                    ws
                                                    ls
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
                                                    (validUSubst Zero (eraseTy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) vBody)
                                                    restOk
                                                    rdy'
                                                    restScm
                                                    ifields
                                                    rStep
applyRedGAlt sig rt ws ls d keptArgs (SEqR _ : slots) pis acc xs (RARep k : kos) es env r conCodes dAcc vAcc (SlotsEqR dk restOk) rdy (SCMEqR restScm) ifields rAcc =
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
                            ws
                            ls
                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (shiftArgs Zero env) (shiftTy Zero r))))
                            acc
                            k
                            (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (shiftArgs Zero env) (shiftTy Zero r))) (DBSKCons DBSKMatch DBSKNil))
                            (TyCoAppR dAcc dk)
                            rAcc
                 in case substGAltTyEnv'
                        Zero
                        (RARep k)
                        (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                        Refl
                        slots
                        pis
                        (shiftArgs Zero env)
                        (shiftTy Zero r) of
                        Refl -> case substShiftArgs Zero (repRepl k) env of
                            Refl -> case substShiftTy Zero (repRepl k) r of
                                Refl -> case eraseInstRCo (galtTy slots pis (shiftArgs Zero env) (shiftTy Zero r)) k of
                                    Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vBody of
                                        Refl -> case skelUSubst sig rt (lenSig sig) Zero (eraseTy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) [] vBody of
                                            Refl ->
                                                applyRedGAlt
                                                    sig
                                                    rt
                                                    ws
                                                    ls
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
                                                    (validUSubst Zero (eraseTy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) vBody)
                                                    restOk
                                                    rdy'
                                                    restScm
                                                    ifields
                                                    rStep
applyRedGAlt sig rt ws ls d keptArgs (SPrimField p : slots) pis acc xs kos (e : es) env r (_ : conCodes) dAcc vAcc (SlotsPrim de restOk) rdy (SCMPrim _ _ restScm) (IFCons _ irest) rAcc =
    case rdy of
        ReadyErased er _ -> case er of {}
        ReadyLazy lz _ -> case lz of {}
        ReadyPrim rdy' -> case e of
            ELit l -> case de of
                TyLit -> case vAcc of
                    VUDecl (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                    VUNew (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                    VUArr _ _ _ vBodyShift ->
                        let dThunk = TyLam KMultMany KMatchability (tyWk sig Zero [] (ELit l) InsZ de) (fTyTPrim p)
                            rThunk :: Red0 sig rt (skel0 sig rt (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability (TPrim p))) (ELam ModeP TMultMany TMatchability (shiftE Zero (ELit l)))
                            rThunk =
                                case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (TPrim p)) of
                                    Refl -> case primFromTagTag p of
                                        Refl ->
                                            RedArr
                                                (Is (ELam ModeP TMultMany TMatchability (shiftE Zero (ELit l))))
                                                (AVBareLam (Is ModeP) (Is TMultMany) (Is TMatchability) (Is (shiftE Zero (ELit l))) StarRefl)
                                                (\(Is _) _ _ -> red0Expand sig rt (SKPrim p) (ncsSingle Refl SBeta) (PVBare (Is l) Refl StarRefl))
                         in case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (galtTy slots pis env r)) of
                                Refl -> case substShiftU Zero (eraseTy TMatchability) (eraseTy (galtTy slots pis env r)) of
                                    Refl ->
                                        applyRedGAlt
                                            sig
                                            rt
                                            ws
                                            ls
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
                                                ws
                                                ls
                                                (skel0 sig rt (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability (TPrim p)))
                                                (skel0 sig rt (galtTy slots pis env r))
                                                acc
                                                (ELam ModeP TMultMany TMatchability (shiftE Zero (ELit l)))
                                                (skel0BoundedAny sig rt (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability (TPrim p)))
                                                (skel0BoundedAny sig rt (galtTy slots pis env r))
                                                (TyApp dAcc dThunk)
                                                rAcc
                                                rThunk
                                            )
applyRedGAlt sig rt ws ls d keptArgs (SField _ f : slots) (altPi : pis) acc xs kos (e : es) env r (_ : conCodes) dAcc vAcc (SlotsField de restOk) rdy (SCMField dbpc eqCode restScm) (IFCons ip irest) rAcc =
    applyRedGAltField sig rt ws ls d keptArgs f slots altPi pis acc xs kos e es env r conCodes dAcc vAcc de restOk rdy dbpc eqCode restScm ip irest rAcc
applyRedGAlt sig rt ws ls d keptArgs (SField _ f : slots) [] acc xs kos (e : es) env r (_ : conCodes) dAcc vAcc (SlotsField de restOk) rdy (SCMField dbpc eqCode restScm) (IFCons ip irest) rAcc =
    applyRedGAltField sig rt ws ls d keptArgs f slots TMultMany [] acc xs kos e es env r conCodes dAcc vAcc de restOk rdy dbpc eqCode restScm ip irest rAcc

-- | Shared field step for 'applyRedGAlt' handling both non-empty and empty multiplicity lists.
applyRedGAltField ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    foreach (d :: Nat) (keptArgs :: List SkelTy) (f :: Ty) (slots :: List Slot) (altPi :: Ty) (pis :: List Ty) (acc :: Expr) (xs :: List Ty) (kos :: List RArg) (e :: Expr) (es :: List Expr) (env :: List Arg) (r :: Ty) (conCodes :: List PosCode) ->
    HasType sig [] acc (mkRetFun ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) ->
    ValidU sig rt (eraseTy (mkRetFun ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)))) ->
    HasType sig [] e (substParamsD Zero env f) ->
    SlotsOk sig [] slots xs kos es (ArgTy (reflect e) : env) ->
    FieldsReady ELit (TagTm : slotOrder slots) (e : es) ->
    DeclBoundPosCode (declBases sig rt d) code ->
    skel0 sig rt (substParamsD Zero env f) :~: evalPosCode (instOpenSkels keptArgs (declBases sig rt d)) (SKCon d keptArgs) code ->
    SlotsCodeMatch sig rt d keptArgs slots xs kos es (ArgTy (reflect e) : env) conCodes ->
    InterpPos sig (Red0List sig rt (instOpenSkels keptArgs (declBases sig rt d))) (Red0 sig rt (SKCon d keptArgs)) code e ->
    InterpFields sig (Red0List sig rt (instOpenSkels keptArgs (declBases sig rt d))) (Red0 sig rt (SKCon d keptArgs)) conCodes es ->
    Red0 sig rt (skel0 sig rt (mkRetFun ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)))) acc ->
    Red0 sig rt (skel0 sig rt r) (applySlots slots (EApp acc e) xs kos es)
applyRedGAltField sig rt ws ls d keptArgs f slots altPi pis acc xs kos e es env r conCodes dAcc vAcc de restOk rdy dbpc eqCode restScm ip irest rAcc =
    case rdy of
        ReadyErased er _ -> case er of {}
        ReadyLazy _ rdy' ->
            let re :: Red0 sig rt (skel0 sig rt (substParamsD Zero env f)) e
                re = case eqCode of
                    Refl -> fromInterpPos sig rt d keptArgs dbpc ip
                dApp = applyFunction (mkRetFun ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) e (retFunction ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) dAcc de
             in case substGAltTyEnv'
                    Zero
                    (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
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
                                                                applyRedGAlt
                                                                    sig
                                                                    rt
                                                                    ws
                                                                    ls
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
                                                                        ws
                                                                        ls
                                                                        (skel0 sig rt (substParamsD Zero env f))
                                                                        (skel0 sig rt (lowerTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))))
                                                                        acc
                                                                        e
                                                                        (skel0BoundedAny sig rt (substParamsD Zero env f))
                                                                        (skel0BoundedAny sig rt (lowerTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))))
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
                                                        ws
                                                        ls
                                                        (skel0 sig rt (substParamsD Zero env f))
                                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))))
                                                        acc
                                                        e
                                                        (skel0BoundedAny sig rt (substParamsD Zero env f))
                                                        (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) (DBSKCons DBSKMatch DBSKNil))
                                                        dApp
                                                        rAcc
                                                        re
                                             in case eraseInstTm (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) e of
                                                    Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vBody of
                                                        Refl -> case skelUSubst sig rt (lenSig sig) Zero (eraseTy (TTm e)) [] vBody of
                                                            Refl ->
                                                                applyRedGAlt
                                                                    sig
                                                                    rt
                                                                    ws
                                                                    ls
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

-- | Equal-length witness pairing retained-case alternative multiplicities with field types.
type SameLenTy :: List Ty -> List Ty -> Type
data SameLenTy xs ys where
    SLTyNil :: SameLenTy [] []
    SLTyCons :: SameLenTy xs ys -> SameLenTy (x : xs) (y : ys)

-- | 'substFieldPis' preserves 'SameLenTy'.
sameLenSubstFieldPis ::
    foreach (c :: Nat) (s :: Repl) (pis :: List Ty) (fs :: List Ty) ->
    SameLenTy pis fs ->
    SameLenTy (substFieldPis c s pis) fs
sameLenSubstFieldPis _ _ [] [] SLTyNil = SLTyNil
sameLenSubstFieldPis c s (_ : pis) (_ : fs) (SLTyCons rest) =
    SLTyCons (sameLenSubstFieldPis (Succ c) (shiftRepl Zero s) pis fs rest)

-- | 'closeFieldPisAt' preserves 'SameLenTy'.
sameLenCloseFieldPis ::
    foreach (c :: Nat) (sl :: SubList) (pis :: List Ty) (fs :: List Ty) ->
    SameLenTy pis fs ->
    SameLenTy (closeFieldPisAt c sl pis) fs
sameLenCloseFieldPis _ SLNil _ _ slen = slen
sameLenCloseFieldPis c (SLCons k0 e0 rest) pis fs slen =
    sameLenSubstFieldPis c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeFieldPisAt (Succ c) rest pis) fs (sameLenCloseFieldPis (Succ c) rest pis fs slen)

-- | Extract the product type from 'MultProd'.
multProdVal :: foreach (p :: Ty) (q :: Ty) -> MultProd p q r -> Is r
multProdVal _ q MPOneL = Is q
multProdVal p _ MPOneR = Is p
multProdVal _ _ MPManyL = Is TMultMany
multProdVal _ _ MPManyR = Is TMultMany
multProdVal p q MPMul = Is (TMultMul p q)

-- | Extract alternative field multiplicities from 'SlotMultsOk'.
slotMultsPis ::
    foreach (q :: Ty) (slots :: List Slot) (env :: List Arg) ->
    SlotMultsOk q slots env pis ->
    Is pis
slotMultsPis _ [] _ SlotMultsNil = Is []
slotMultsPis q (SEx _ : slots) env (SlotMultsEx rest) =
    slotMultsPis (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) rest
slotMultsPis q (SEq _ : slots) env (SlotMultsEq rest) =
    slotMultsPis (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero env) rest
slotMultsPis q (SEqR _ : slots) env (SlotMultsEqR rest) =
    slotMultsPis (shiftTy Zero q) slots (shiftArgs Zero env) rest
slotMultsPis q (SPrimField _ : slots) env (SlotMultsPrim rest) =
    slotMultsPis q slots env rest
slotMultsPis q (SSizeOrd _ _ _ _ : slots) env (SlotMultsSizeOrd rest) =
    slotMultsPis q slots env rest
slotMultsPis q (SField fieldPi _ : slots) env (SlotMultsField mp rest) =
    case multProdVal q (substParamsD Zero env fieldPi) mp of
        Is altPi -> case slotMultsPis (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) rest of
            Is pis -> Is (altPi : pis)

-- | Extract alternative field multiplicities from 'FieldMultsOk'.
fieldMultsPis ::
    foreach (q :: Ty) (mpis :: List Ty) (env :: List Arg) ->
    FieldMultsOk q mpis env pis ->
    Is pis
fieldMultsPis _ [] _ FieldMultsNil = Is []
fieldMultsPis q (fieldPi : mpis) env (FieldMultsCons mp rest) =
    case multProdVal q (substParamsD Zero env fieldPi) mp of
        Is altPi -> case fieldMultsPis (shiftTy Zero q) mpis (ArgTy (TVar Zero) : shiftArgs Zero env) rest of
            Is pis -> Is (altPi : pis)

-- | 'FieldsOf' and 'FieldMultsOk' witness that @pis@ and @fs@ have the same length.
sameLenFieldMults ::
    FieldsOf slots mpis fs ->
    FieldMultsOk q mpis env pis ->
    SameLenTy pis fs
sameLenFieldMults FieldsOfNil FieldMultsNil = SLTyNil
sameLenFieldMults (FieldsOfCons fo) (FieldMultsCons _ fm) = SLTyCons (sameLenFieldMults fo fm)

-- | Eliminate a 'Red0' witness of a retained case alternative @altTy pis fs env i d j ts r accTys@ across all fields.
applyRedAlt ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    foreach (d :: Nat) (j :: Nat) (keptArgs :: List SkelTy) (slots :: List Slot) (pis :: List Ty) (fs :: List Ty) (env :: List Arg) (acc :: Expr) (i :: Ty) (ts :: List Ty) (r :: Ty) (accTys :: List Ty) (es :: List Expr) (conCodes :: List PosCode) ->
    SameLenTy pis fs ->
    FieldsOf slots mpis fs ->
    HasType sig [] acc (altTy pis fs env i d j ts r accTys) ->
    ValidU sig rt (eraseTy (altTy pis fs env i d j ts r accTys)) ->
    SlotsOk sig [] slots [] [] es env ->
    SlotsCodeMatch sig rt d keptArgs slots [] [] es env conCodes ->
    InterpFields sig (Red0List sig rt (instOpenSkels keptArgs (declBases sig rt d))) (Red0 sig rt (SKCon d keptArgs)) conCodes es ->
    Red0 sig rt (skel0 sig rt (altTy pis fs env i d j ts r accTys)) acc ->
    Red0 sig rt (SKCoArr (skel0 sig rt r)) (applyArgs acc es)
applyRedAlt sig rt _ _ _ _ _ [] [] [] _ _ _ _ r _ [] [] SLTyNil FieldsOfNil _ _ SlotsNil SCMNil IFNil rAcc =
    case eraseShiftTy Zero r of
        Refl -> case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy r) of
            Refl -> rAcc
applyRedAlt sig rt ws ls d j keptArgs (SField _ f : slots) (_ : pis) (_ : fs) env acc i ts r accTys (e : es) (_ : conCodes) (SLTyCons slen) (FieldsOfCons fo) dAcc vAcc (SlotsField de restOk) (SCMField dbpc eqCode restScm) (IFCons ip irest) rAcc =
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
                        ws
                        ls
                        (skel0 sig rt (substParamsD Zero env f))
                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (altTy pis fs (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) d j (shiftTys Zero ts) (shiftTy Zero r) (TVar Zero : shiftTys Zero accTys))))
                        acc
                        e
                        (skel0BoundedAny sig rt (substParamsD Zero env f))
                        (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (altTy pis fs (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) d j (shiftTys Zero ts) (shiftTy Zero r) (TVar Zero : shiftTys Zero accTys))) (DBSKCons DBSKMatch DBSKNil))
                        (TyAppR dAcc de)
                        rAcc
                        re
             in case substAltTy @d @j
                    Zero
                    (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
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
                                                        applyRedAlt
                                                            sig
                                                            rt
                                                            ws
                                                            ls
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

-- | Level-indexed backward expansion on 'RedAt'.
redAtExpand ::
    foreach (sig :: Sig) (rt :: RoleTable) (lvl :: Level) (t :: Ty) ->
    ClosedNonCast sig e1 e2 ->
    RedAt sig rt lvl t e2 ->
    RedAt sig rt lvl t e1
redAtExpand sig rt L0 t st r = red0Expand sig rt (skel0 sig rt t) st r
redAtExpand sig rt L1 t st r = red1Expand sig rt t st r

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

-- | Extract retained field multiplicities and types from a 'FieldsOf' witness.
fieldsOfVal :: foreach (slots :: List Slot) -> FieldsOf slots mpis fs -> Is2 mpis fs
fieldsOfVal [] FieldsOfNil = Is2 [] []
fieldsOfVal (SField mp f : slots) (FieldsOfCons fo) = case fieldsOfVal slots fo of
    Is2 mpis fs -> Is2 (mp : mpis) (f : fs)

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
fundamental sig rt ws ls lr g sl L1 e a cs (LTy0To1 d0) =
    R1Base
        (closeLogicalRuntime sig rt g sl a cs (logicalRegularity0 sig g e a d0))
        (fundamental sig rt ws ls lr g sl L0 e a cs d0)

-- | Result of stepping a literal-case scrutinee to its chosen substituted branch.
data LitScrutStep (sig :: Sig) (p :: PrimTy) (e :: Expr) (r :: Ty) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) where
    LitScrutStep ::
        foreach (l :: PrimLit) ->
        litType l :~: p ->
        ClosedNonCast sig (ECaseLit e r ks arms def) (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) arms def)) ->
        LitScrutStep sig p e r ks arms def

-- | Step a 'RedPrim' scrutinee of 'ECaseLit' to its chosen substituted branch.
litScrutStep ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e (TPrim p) ->
    PrimVal sig p e ->
    LitScrutStep sig p e r ks arms def
litScrutStep _ _ _ _ (PVBare (Is l) eqL st) = LitScrutStep l eqL (ncsTrans (stepsCaseLitScrut st) (ncsSingle Refl SLitCase))
litScrutStep sig ws e de (PVCast (Is l) (Is r0) eqL st) =
    let hrco = case preserveSteps sig ws e (ECastR (ELit l) r0) de st of
            TyCastR TyLit h _ -> case eqL of Refl -> h
            TyCastRPrim TyLit h -> case eqL of Refl -> h
     in LitScrutStep l eqL (ncsTrans (stepsCaseLitScrut st) (ncsSingle Refl (SLitCaseCast hrco)))

-- | Extract the retained universe 'Level' from a 'LogicalKind' derivation.
isLevel :: LogicalKind sig g lvl t k -> Is lvl
isLevel (LKVarT _) = Is L0
isLevel LKMatchability = Is L0
isLevel LKMultiplicity = Is L0
isLevel LKPrim = Is L0
isLevel (LKArrPrim _ _ _) = Is L0
isLevel (LKArr _ _ _ kb) = isLevel kb
isLevel (LKPi _ _ _ kb) = isLevel kb
isLevel (LKAllIdx _ _ kb) = isLevel kb
isLevel (LKAllType _ _) = Is L1
isLevel (LKCoArr _ _ kb) = isLevel kb
isLevel (LKCoArrR _ _ kb) = isLevel kb
isLevel (LKConApp _ _ _ _) = Is L0
isLevel (LK0To1 _) = Is L1

--------------------------------------------------------------------------------
-- Section 8: Public theorems (normalization, runtime/need transfer, canonical forms, reification)
--------------------------------------------------------------------------------

-- | Extract the retained universe 'Level' from a 'LogicalRuntimeType'.
isLevelRT :: LogicalRuntimeType sig g lvl t -> Is lvl
isLevelRT (LLiftedResult kt) = isLevel kt
isLevelRT LPrimitiveResult = Is L0

-- | Extract the retained universe 'Level' from a 'LogicalHasType' derivation.
isLevelHT :: LogicalHasType sig g lvl e a -> Is lvl
isLevelHT (LTyVar _ lrt) = isLevelRT lrt
isLevelHT (LTyVarR _ _) = Is L0
isLevelHT (LTyVarTR _ _) = Is L0
isLevelHT LTyMatch = Is L0
isLevelHT LTyMultOne = Is L0
isLevelHT LTyMultMany = Is L0
isLevelHT (LTyMultMul _ _) = Is L0
isLevelHT LTyLit = Is L0
isLevelHT (LTyLam _ _ de _) = isLevelHT de
isLevelHT (LTyLamR _ _ _ de) = isLevelHT de
isLevelHT (LTyApp df _) = isLevelHT df
isLevelHT (LTyAppR df _) = isLevelHT df
isLevelHT (LTyTLamIdx _ _ de) = isLevelHT de
isLevelHT (LTyTAppIdx df _) = isLevelHT df
isLevelHT (LTyTLamType _ _) = Is L1
isLevelHT (LTyTAppType _ _) = Is L1
isLevelHT (LTyCoLam _ _ _ de) = isLevelHT de
isLevelHT (LTyCoLamR _ _ _ de) = isLevelHT de
isLevelHT (LTyCoApp df _) = isLevelHT df
isLevelHT (LTyCoAppR df _) = isLevelHT df
isLevelHT (LTyCastPrim _ _) = Is L0
isLevelHT (LTyCast _ _ _) = Is L0
isLevelHT (LTyCastRPrim _ _) = Is L0
isLevelHT (LTyCastR _ _ _) = Is L0
isLevelHT (LTyCon _ _ _ _) = Is L0
isLevelHT (LTyCaseMatch _ _ dm _) = isLevelHT dm
isLevelHT (LTyCaseLit _ _ _ _ ddef) = isLevelHT ddef
isLevelHT (LTyCase _ _ _ _ _ _) = Is L0
isLevelHT (LTyCaseR _ _ _ _ _ _ _ _) = Is L0
isLevelHT (LTyLet _ _ _ db _ _) = isLevelHT db
isLevelHT (LTyAbsurd _ _ kr) = isLevel kr
isLevelHT (LTy0To1 _) = Is L1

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
