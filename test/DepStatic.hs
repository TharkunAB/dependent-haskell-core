{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -freduction-depth=2000 #-}

{- | Compile-time tests for the second kernel: typing derivations,
representational coercions, reduction traces, and type-erasure simulations
checked directly by GHC while compiling this module.
-}
module DepStatic (
    AgeSig,
    ageSig (..),
    depDerivId (..),
    depDerivWrapAge (..),
    depDerivUnwrapAge (..),
    depTraceUnwrapAge (..),
    depErasedUnwrapAge (..),
    depTraceIdApp (..),
    depErasedIdApp (..),
    depReflectIdApp (..),
    depDerivRCoPiD (..),
    depDerivCoPiDom (..),
    depDerivCoGRefl (..),
    depDerivRCoExists (..),
    requiredFresh (..),
    requiredDependent (..),
    specifiedFresh (..),
    inferredFresh (..),
    nestedBound (..),
    tmSlotSig (..),
    wfTmSlotSig (..),
    substKeepsEntry (..),
    coVarReadsEntry (..),
    coVarBelowBound (..),
    coVarReadsShifted (..),
    rcoVarBelowBound (..),
    rcoVarAtNomEntry (..),
    rcoVarAtTyEntry (..),
    tyVarAtCoEntry (..),
    coVarAtTyEntry (..),
    depDevRBeta (..),
    depNeedAdequateId (..),
    depC83UntypedStep (..),
    depC83EraseNotStepsTo (..),
    depStrengthenUninhabited (..),
    depOpenProgressIrrel (..),
    depOpenReflectIrrel (..),
    depTyUniqueId (..),
    depPreserveInconsistent (..),
    depPreserveInconsistentR (..),
    depSubctxLookup (..),
    depIdTelescope (..),
    depTeleInstCo (..),
    depBareValueType (..),
    depLiftCo (..),
    depSurfaceEraseId (..),
    depSurfaceReflectId (..),
    depTeleVecCev (..),
    depExprTeleApp (..),
    depAppSpineInvertKnown (..),
    depC30UnrestrictedFalse (..),
    depVecSubstType (..),
    depCompileMhsZero (..),
    depCompileIotaZeroPure (..),
    depLowerK4Adequacy (..),
    depTypedToMhsIdApp (..),
    depTypedToIotaIdApp (..),
    depIotaBoolIffIdApp (..),
    depIotaOmegaClosedPure (..),
    depCompileIotaHaltZeroClosedPure (..),
    depTypedToIotaHaltTrueHead (..),
    depTypedToIotaHaltIff (..),
    depTypedToIotaTotalIff (..),
    depCompileCheckedMhs (..),
    depCompileCheckedIotaHalt (..),
    depSurfaceNamedBetaSim (..),
    depSurfaceClosedMhsIff (..),
    depSurfaceClosedIotaHaltIff (..),
    depSurfaceClosedIotaTotalIff (..),
    depDerivWfKCoFun (..),
    depDerivKCApp (..),
    depDerivCappKindWf (..),
    depDerivCoCApp (..),
    depDerivCoCoArr (..),
    depPreservePushCoFun (..),
    depLogicalConsistent (..),
    depLogicalIdNorm (..),
    depEfixVoid (..),
    depNegNewtypeVoid (..),
    depNegDataVoid (..),
    depLinearDupRejected,
    depLinearDropRejected,
    depLinearBranchDropRejected,
    depLinearAbsurdDupRejected,
    depLinearAbsurdUntouchedOk (..),
    depLinearLazyManyAbsurdRejected,
    depLinearSymBreaks,
    depLinearLetTermVarRejected,
    depLinearForEachOk (..),
    depLinearSingleUseNeed (..),
    depDerivHetCoArr (..),
    depDerivHetKCoFun (..),
    depDerivKCoTyKindDom (..),
    depDerivKCoCoFun (..),
    depDerivCoAllD (..),
    depDerivRCoAllD (..),
    depDerivCoLam (..),
    depDerivCoLamR (..),
    depDerivCoTLam (..),
    depDerivCoCoLam (..),
    depDerivCoFix (..),
    depDerivCoLet (..),
    depDerivCoAbsurd (..),
    depLiftTAbsurd (..),
    depLiftTTLam (..),
    depZetaBRed (..),
    depKappaCRed (..),
    depRhoWRed (..),
    depIotaIotaUntypable (..),
    depYTrompBitLen (..),
    depBLCRoundTripYTromp (..),
    depSizedConsistent,
    depSizedConsistentCoind,
    depAgda1946Rejected,
    depSizedEvalUp,
    depSizedCheckLt,
    depBadInftyVoid,
    depBadAgda1946Void,
    depBadSymSubVoid,
    depSystemDEConsistent,
    depSystemDENoFalseEq,
    depSystemDENoFalseTreeEq,
    depSystemDENoTypeInTypeL,
    depSystemDENoType0InType0L,
    depSystemDEImpredRejected,
    depSystemDETypeInTypeP,
    depSystemDEMirrorSize,
    depSystemDEAddComm,
    depSystemDEProgReflLogic,
    depSystemDEIdL0AtNat,
    depSystemDECopyTreeNeed,
    depSystemDEModeSep,
    depSystemDEProgressNatAdd,
    depSystemDEWeakNormCopyTree,
    LinearNeedNorm (..),
    depLogicalLinearNeedCompose,
    depSizedLinearNeedCompose,
    depSystemDELinearNeedCompose,
    depSysTNormalizesRec (..),
    depSysTStronglyNormalizesRec (..),
    depOpenSysTStronglyNormalizes (..),
    depWhnfToFullSteps (..),
    depCompileSystemTType (..),
    depCompileSystemTSNType (..),
    depCompileSystemTExtType (..),
    depCompileSystemTExtSNType (..),
    depLFDagToLF,
    depLFDagBitsRoundTrip,
    depReflectLFDag,
    depReflectLFDagHasType,
    depReflectLFDagHasKind,
    depReflectLFDagCoHas,
    depReflectLFDagRCoHas,
    depDerivESubMult (..),
    depEraseESubMultZero (..),
    depDerivCoSelMult (..),
    depDerivCoSelMultR (..),
    depDerivCoMultMul (..),
    depTyToMultMultToTy (..),
    depSuperoptApartUnreachable,
    depSuperoptDeadBranchScoped,
    depSuperoptStripCaseRJoin,
    depSuperoptApplyHoistPlanSound,
    depSuperoptApplyHoistPlanMono,
    depSuperoptBLCMono,
    depSuperoptBLCRoundTrip,
    depSuperoptTypedStepsToBLC,
    depSuperoptPruneDeadCaseEquiv,
    depSuperoptContextualCaseReuseEquiv,
    depSuperoptEfixReflDiverges,
    depSuperoptKeepBottomDiverges,
    depSuperoptToBLCWithPlan,
) where

import DHCore.Dep.AlmostDevoid (DevoidCo (..), DevoidKCo (..))
import DHCore.Dep.AppendixC (
    AppSpineKnownInv,
    AppSpineUnrestrictedInv,
    BareValue (..),
    ExprArg (..),
    ExprTeleEntry (..),
    ExprTeleVecOk (..),
    IrrelOnly (..),
    LiftTy (..),
    LiftedCo,
    OpenReflectSteps,
    OpenStepProgress,
    SubItem (..),
    SubctxTypeVar,
    TeleCevOk,
    TeleCoArg (..),
    TeleCoVecOk (..),
    TeleEntry (..),
    TeleVal (..),
    TeleVecOk (..),
    ValueTy,
    VecSubstOk (..),
    appSpineInvertKnown,
    applyExprSpine (..),
    applyExprTeleVals (..),
    bareValueType,
    c30Args (..),
    c30Ctx (..),
    c30Head (..),
    c30UnrestrictedFalse,
    c83BadExpr (..),
    c83BadExpr' (..),
    c83EraseNotStepsTo,
    c83UntypedStep,
    domVars (..),
    exprTeleApp,
    exprTeleTy (..),
    idTelescopeKArgs,
    instTeleCo (..),
    lenKinds (..),
    liftCoZero,
    lookupTypeVarSubctx,
    openProgress,
    openReflectSteps,
    teleInstCo,
    teleTy (..),
    teleVecToCev,
    tyStrengthenShiftEq,
    tyUnique,
    vecSubstType,
 )
import DHCore.Dep.Comb (
    VerifiedIotaHalt,
    VerifiedMhs,
    compileCheckedIotaHalt,
    compileCheckedMhs,
    compileIota (..),
    compileIotaHalt (..),
    compileIotaHaltClosedPure,
    compileIotaPure,
    compileIotaTotal (..),
    compileMhs (..),
    iotaBoolIff,
    typedToIotaCon,
    typedToIotaHaltIff,
    typedToIotaHaltTrueHead,
    typedToIotaTotalIff,
    typedToMhsCon,
 )
import DHCore.Dep.Comb.BLC (NoProbeLam, blcRoundTrip, yTrompBitLen, yTrompPure)
import DHCore.Dep.Comb.BLCSyntax (blcBitLen (..), decodeBLC (..), elimYLam (..), encodeBLC (..), hoistDup (..), optLamIter (..))
import DHCore.Dep.Comb.Confluence (CombHeadStepsTo)
import DHCore.Dep.Comb.Elim (lowerToSKIBCYAdequacy)
import DHCore.Dep.Comb.Iota (BetaStep, BetaStepsTo, ClosedPureIota, IotaHeadStepsTo, IotaStepsTo, PureIota, iotaOmegaClosedPure)
import DHCore.Dep.Comb.IotaSyntax (IotaTerm (..), appProbesI (..), iotaSIIOf (..))
import DHCore.Dep.Comb.Lambda (
    LTerm (..),
    appList (..),
    lId (..),
    rtermToLam (..),
    scottCon (..),
 )
import DHCore.Dep.Comb.Scott (
    PureRTerm (..),
    PureSlots (..),
 )
import DHCore.Dep.Comb.Syntax (CombOp (..), CombTerm (CApp, CComb, CProbe), appProbesC (..), lowerToSKIBCY (..))
import DHCore.Dep.Context (Insert (..))
import DHCore.Dep.Env (CheckedDefs (..), EnvMode (Complete))
import DHCore.Dep.EraseThm (RStep (..), RStepsTo, ReflectSteps, eraseTerm (..), reflectSteps)
import DHCore.Dep.EraseThm.CallByNeed (Answer, NeedStepsTo)
import DHCore.Dep.EraseThm.CallByNeed.Adequacy (NeedAdequate, NeedCompleteResult (..), devR (..), needAdequate)
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (Absurd)
import DHCore.Dep.Fresh (LetIndexOk (..), Neq (..), fEEMatch, fKKType, fTyTCon, fTyTMultMany, fTyTTm, fTyVar)
import DHCore.Dep.Hilbert.BetaSyntax (BasisComb (..), BasisKind (..), CombName (..), basisCombTree (..), basisLeaf (..), combPTerm (..), expandBetaTree (..))
import qualified DHCore.Dep.Hilbert.BetaSyntax as BS
import DHCore.Dep.Hilbert.Bracket (HasNDSK)
import DHCore.Dep.Hilbert.LF (HasLFType)
import DHCore.Dep.Hilbert.LFDag (checkLFDagToLF, lfDagBitsRoundTrip)
import DHCore.Dep.Hilbert.LFDagSyntax (LFDag, checkLFDag (..), decodeLFDagBits (..), encodeLFDagBits (..), unfoldDag (..))
import DHCore.Dep.Hilbert.LFReflect (
    CoreJudgment (..),
    ValidCoreJudgment (..),
    coreSig,
    encodeJudgment,
    reflectLFDag,
    reflectLFDagCoHas,
    reflectLFDagHasKind,
    reflectLFDagHasType,
    reflectLFDagRCoHas,
 )
import DHCore.Dep.Hilbert.LFSyntax (LFFam, LFSig)
import DHCore.Dep.Hilbert.LinearBasis (PBetaStepsTo, iotaIotaUntypable, kappaCRed, rhoWRed, zetaBRed)
import DHCore.Dep.Hilbert.Syntax (Form (..))
import DHCore.Dep.Hilbert.SystemT (HaltsNat, HasSysT (..), TWhnfStep)
import DHCore.Dep.Hilbert.SystemTCompile (
    CompiledIotaResult,
    CompiledSN,
    CompiledSysT,
    FullTSteps,
    HasTOpen (..),
    SNT,
    SNTOpen,
    SystemTExtFragment,
    SystemTFragment,
    TOpen (..),
    compileSystemT,
    compileSystemTExt,
    compileSystemTExtSN,
    compileSystemTExtToIota,
    compileSystemTSN,
    compileSystemTToIota,
    openSysTStronglyNormalizes,
    sysTNormalizes,
    sysTStronglyNormalizes,
    whnfStepToFullSteps,
 )
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Linear (
    EraseUsageResult (..),
    ForEachLinearExpr,
    LEntry (..),
    LTy (..),
    LetTermVarOk,
    LinCon (..),
    LinField (..),
    LinSig,
    LinTestSig,
    Mult (..),
    NeedStepResult (..),
    NeedUsageOk,
    SingleUseTrace,
    SubCtx,
    SubMult,
    UsageCtx,
    UsageOk,
    absurdDupExpr (..),
    absurdUntouchedExpr (..),
    absurdUntouchedLinearOk,
    absurdWithDupNotLinear,
    branchDropExpr (..),
    branchDropNotLinear,
    dBool (..),
    dEmpty (..),
    dNat (..),
    dPair (..),
    dTag (..),
    dUnit (..),
    dropExpr (..),
    dropNotLinear,
    dupExpr (..),
    dupNotLinear,
    eraseLTy (..),
    eraseLinSig (..),
    eraseUsageOk,
    forEachLinearTermVarOk,
    lazyManyAbsurdDropExpr (..),
    lazyManyAbsurdDropNotLinear,
    linLetTermVarBody (..),
    linLetTermVarRejected,
    needUsagePreserveStar,
    singleUseLinearThunk,
    subCtxTrans,
    symSubMultBreaksLinearity,
 )
import DHCore.Dep.Linear.Bridge (multToTy (..), tyToMult (..), tyToMultMultToTy)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Logical (
    EFixVoidExpr,
    Level (..),
    LogicalHasType (..),
    LogicalKind (..),
    LogicalRuntimeType (..),
    LogicalWfSig,
    NeedNormalizes (..),
    NegDataSig,
    NegDataVoidExpr,
    NegNewtypeSig,
    NegNewtypeVoidExpr,
    NormalizesTo,
    VoidSig,
    efixInhabitsVoid,
    logicalConsistent,
    logicalNormalize,
    logicalNormalizeNeed,
    negDataInhabitsVoid,
    negNewtypeInhabitsVoid,
 )
import DHCore.Dep.Preserve (preserveOpen)
import DHCore.Dep.Regularity (cappKindWf)
import DHCore.Dep.Retained (FunView (..), mkRetFun (..))
import DHCore.Dep.Sig (Is (..))
import qualified DHCore.Dep.Sized as Sz
import DHCore.Dep.Step (CastRValue (..), Star (..), Step (..), StepsTo, Value, applyOrd (..))
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Subst (Hit (..))
import DHCore.Dep.Superopt (
    CoreWhnfEquiv,
    HasApartEqSlot,
    HoistPlan,
    PrunedAltsRel,
    SuperoptBLCResult,
    apartBranchUnreachable,
    applyHoistPlan (..),
    applyHoistPlanMono,
    applyHoistPlanSound,
    contextualCaseReuseEquiv,
    deadBranchTerm (..),
    deadBranchTermScoped,
    efixReflCaseExpr (..),
    efixReflDiverges,
    efixReflSig (..),
    keepBotCaseExpr (..),
    keepBotSig (..),
    keepBottomDiverges,
    listLenNat (..),
    pruneDeadCaseEquiv,
    stripCaseRAlts (..),
    stripCaseRConJoin,
    superoptBLCWithPlan (..),
    superoptBLCWithPlanMono,
    superoptBLCWithPlanRoundTrip,
    superoptToBLCWithPlan,
    typedStepsToSuperoptBLC,
    varsBelowL (..),
 )
import DHCore.Dep.Surface.AST (Name (..), SExpr (..), STy (..))
import DHCore.Dep.Surface.Bridge (surfaceEraseSteps, surfaceReflectSteps)
import DHCore.Dep.Surface.Comb (
    verifiedSurfaceClosedIotaHaltIff,
    verifiedSurfaceClosedIotaTotalIff,
    verifiedSurfaceClosedMhsIff,
 )
import DHCore.Dep.Surface.Resolve (RawSigTable (..), SigEnv (..))
import DHCore.Dep.Surface.Semantics (SurfaceSimR, SurfaceStep (..), surfaceStepToRSteps)
import DHCore.Dep.Syntax (Arg (..), Co (..), ExistsFlag (..), Expr (..), KCo (..), Kind (..), MatchFlag (..), RArg (..), RCo (..), RetVis (..), SlotTag (..), SubMultCo (..), TermMode (..), Ty (..), adjustCoLamBody (..), adjustFixBody (..), adjustLamBody (..), adjustTLamBody (..), coerRepl (..), cohEvidence (..), instCo (..), lowerTy (..), shiftCo (..), shiftTy (..), substArgs (..), substCo (..), substKind (..), substParamsCoD (..), substParamsD (..), substParamsRCoD (..), tConApp (..), unitBody (..))
import DHCore.Dep.SystemDE (
    ClosedProof,
    DCo (..),
    DHasType,
    DNeedNormalizes (..),
    DNormalizes,
    DProgress,
    DTm (..),
    Delta (..),
    ModeSepWitness,
    Rel (..),
    addCommProof,
    addCommTy (..),
    copyTreeNeedNorm,
    copyTreeTm (..),
    copyTreeTyped,
    eraseToRTerm (..),
    idL0AtNatTyped,
    idL0Tm (..),
    impredAllL0NotInType0,
    logicalWeakNorm,
    mirrorSizeProof,
    mirrorSizeProofTy (..),
    natAddTm (..),
    natAddTyped,
    noFalseEqL,
    noFalseTreeEqL,
    noType0InType0L,
    noTypeInTypeL,
    progReflLogicTyped,
    progressClosed,
    systemDEConsistent,
    systemDENeedNorm,
    typeInTypeAllowedP,
    typeInTypeModeSeparation,
 )
import qualified DHCore.Dep.SystemDE as SDE
import DHCore.Dep.Typing
import Data.Decision (Iff)
import Data.Fin.Dependent (Fin (..))
import Data.List.Thinning.Dependent (Len)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (..), ltZeroSucc)
import Data.Relation.Rewriting.Dependent (Join)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | A signature with @data Nat = Z | S Nat@ (0) and @newtype Age = MkAge Nat@ (1).
type AgeSig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]
    , MkNewDecl [] (TCon Zero)
    ]

-- | Value-level copy of 'AgeSig' for retained compile-time theorem calls.
ageSig :: Sig
ageSig =
    MkDecl [] (MkCon [] : MkCon (SField TMultMany (TCon Zero) : []) : [])
        : MkNewDecl [] (TCon Zero)
        : []

-- | @/\(a :: Type). \(x :: a). x@ has type @forall (a :: Type). a -> a@.
depDerivId ::
    HasType
        sig
        []
        (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero)))
        (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
depDerivId =
    TyTLam
        WfKType
        (KArr (KTm TyMatch Refl) KMultMany (KVarT EHere) (KVarT EHere))
        ( TyLam
            KMultMany
            (KVarT EHere)
            (TyVar EHere :: HasType sig [ETerm (TVar Zero), EType KType] (EVar Zero) (TVar (Succ Zero)))
            (fTyVar (Succ Zero) (NeqLt ltZeroSucc))
        )

-- | @MkAge Z :: Age@ via representational cast with symmetric newtype axiom.
depDerivWrapAge ::
    HasType
        AgeSig
        []
        (ECastR (ECon Zero Zero [] [] [] [] []) (RCoSym (RCoNew (Succ Zero) [])))
        (TCon (Succ Zero))
depDerivWrapAge =
    TyCastR
        (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil)
        (RCSym (RCNew (LThere LHere) KArgsNil))
        (KCon (LThere LHere))

-- | @unAge (MkAge Z) :: Nat@.
depDerivUnwrapAge ::
    HasType
        AgeSig
        []
        (ECastR (ECastR (ECon Zero Zero [] [] [] [] []) (RCoSym (RCoNew (Succ Zero) []))) (RCoNew (Succ Zero) []))
        (TCon Zero)
depDerivUnwrapAge =
    TyCastR
        depDerivWrapAge
        (RCNew (LThere LHere) KArgsNil)
        (KCon LHere)

{- | @unAge (MkAge Z)@ reduces in two typed steps ('SCastRTrans' then
'SPushRCon') to @Z@.
-}
depTraceUnwrapAge ::
    StepsTo
        AgeSig
        []
        (ECastR (ECastR (ECon Zero Zero [] [] [] [] []) (RCoSym (RCoNew (Succ Zero) []))) (RCoNew (Succ Zero) []))
        (ECon Zero Zero [] [] [] [] [])
depTraceUnwrapAge =
    StarStep
        SCastRTrans
        (StarStep (SPushRCon ReadyEnd (RCTrans (RCSym (RCNew (LThere LHere) KArgsNil)) (RCNew (LThere LHere) KArgsNil)) Refl) StarRefl)

{- | After type erasure, @unAge (MkAge Z)@ and @Z@ are already equal,
requiring zero runtime steps.
-}
depErasedUnwrapAge ::
    RStepsTo
        (eraseTerm (ECastR (ECastR (ECon Zero Zero [] [] [] [] []) (RCoSym (RCoNew (Succ Zero) []))) (RCoNew (Succ Zero) [])))
        (eraseTerm (ECon Zero Zero [] [] [] [] []))
depErasedUnwrapAge = StarRefl

-- | @(/\a. \(x :: a). x) \@Nat Z@ reduces to @Z@ in two steps ('STBeta' then 'SBeta').
depTraceIdApp ::
    StepsTo
        AgeSig
        []
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (ECon Zero Zero [] [] [] [] [])
depTraceIdApp = StarStep (SAppL STBeta) (StarStep SBeta StarRefl)

-- | The erased reduction of @(/\a. \(x :: a). x) \@Nat Z@ takes 'RSUnbox' then 'RSBeta'.
depErasedIdApp ::
    RStepsTo
        (eraseTerm (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] [])))
        (eraseTerm (ECon Zero Zero [] [] [] [] []))
depErasedIdApp = StarStep (RSAppL RSUnbox) (StarStep RSBeta StarRefl)

-- | Scope evidence for a constructor position at any telescope.
scopedCon :: forall (d :: Nat) (n :: Nat). foreach (j :: Nat) -> ScopedTy d n (TCon j)
scopedCon j = I.ImageTy (Is (I.TCon j)) Refl

-- | Scope evidence for 'TMultMany' at any telescope.
scopedMultMany :: forall (d :: Nat) (n :: Nat). ScopedTy d n TMultMany
scopedMultMany = I.ImageTy (Is I.TMultMany) Refl

-- | Scope evidence for an index kind headed by a constructor.
scopedConKind :: forall (d :: Nat) (n :: Nat). foreach (j :: Nat) -> ScopedK d n (KTy (TCon j))
scopedConKind j = I.ImageK (Is (I.KTy (I.TCon j))) Refl

-- | Keep the projection of a field type in the signature proof.
scopedField :: forall {d :: Nat} {n :: Nat}. foreach (tree :: I.Ty (I.Bounds d n)) -> ScopedTy d n (I.forgetTy tree)
scopedField tree = I.ImageTy (Is tree) Refl

-- | Well-formedness derivation for 'ageSig'.
wfAgeSig :: WfSig ageSig
wfAgeSig =
    WfDeclsCons
        WfKindsNil
        ( WfConsCons
            (WfCon WfSlotsNil)
            (WfConsCons (WfCon (WfSlotsField KMultMany scopedMultMany (KCon LHere) (scopedCon Zero) WfSlotsNil)) WfConsNil)
        )
        (WfDeclsNew (WfNew WfKindsNil (KCon LHere) (scopedCon Zero)) WfDeclsNil)

-- | Converse erasure simulation ('reflectSteps') on @(/\a. \(x :: a). x) \@Nat Z@ checked at compile time.
depReflectIdApp ::
    ReflectSteps
        ageSig
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (eraseTerm (ECon Zero Zero [] [] [] [] []))
depReflectIdApp =
    reflectSteps
        ageSig
        wfAgeSig
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (TyApp (TyTApp depDerivId (KCon LHere)) (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil))
        depErasedIdApp

-- | Transport an Age result to Nat under a nominal Nat domain.
depDerivRCoPiD ::
    RCoHas
        AgeSig
        []
        (RCoPiD ModeP Specified Inferred (CoRefl TMultMany) (CoRefl (TCon Zero)) (RCoNew (Succ Zero) []))
        (TPi ModeP Specified TMultMany (TCon Zero) (TCon (Succ Zero)))
        (TPi ModeP Inferred TMultMany (TCon Zero) (TCon Zero))
depDerivRCoPiD =
    RCPiD Refl (CRefl KMultMany) KMultMany KMultMany (CRefl (KCon LHere)) (KCon LHere) (KCon LHere) (KCon (LThere LHere)) (KCon LHere) (RCNew (LThere LHere) KArgsNil)

-- | Lift @Age ~R Nat@ under the witness binder of an explicit existential.
depDerivRCoExists ::
    RCoHas
        AgeSig
        []
        (RCoExists ExplicitExists (RCoAll ModeP (TTm (EMatch Unmatchable)) KType (RCoNew (Succ Zero) [])))
        (TExists ExplicitExists KType (TCon (Succ Zero)))
        (TExists ExplicitExists KType (TCon Zero))
depDerivRCoExists =
    RCExists
        (RCAll (KTm TyMatch Refl) WfKType (RCNew (LThere LHere) KArgsNil))
        (KAll (KTm TyMatch Refl) WfKType (KCon (LThere LHere)))
        (KAll (KTm TyMatch Refl) WfKType (KCon LHere))

-- | Nominal domain decomposition 'CoPiDom' checked at compile time.
depDerivCoPiDom ::
    CoHas
        AgeSig
        []
        (CoPiDom (CoPiD ModeP Specified Inferred (CoRefl TMultMany) (CoRefl (TCon Zero)) (CoRefl (TCon Zero))))
        (TCon Zero)
        (TCon Zero)
depDerivCoPiDom = CPiDom (CPiD SpecifiedInferred (CRefl KMultMany) KMultMany KMultMany (CRefl (KCon LHere)) (KCon LHere) (KCon LHere) (KCon LHere) (KCon LHere) (CRefl (KCon LHere)))

-- | Heterogeneous nominal coherence coercion 'CoGRefl' checked at compile time.
depDerivCoGRefl ::
    CoHas
        AgeSig
        []
        (CoGRefl (TPro Zero Zero [] []) (CoRefl (TCon Zero)))
        (TPro Zero Zero [] [])
        (TTm (ECast (ECon Zero Zero [] [] [] [] []) (CoRefl (TCon Zero))))
depDerivCoGRefl = CGRefl (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil) (CRefl (KCon LHere)) (KTm (TyCast (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil) (CRefl (KCon LHere)) (KCon LHere)) Refl)

{- | A signature with @Nat@ (0), @Tag (n :: Nat) = MkTag Nat@ (1), and
@TmBox (n :: Nat) = MkTmBox (Tag ((\x -> x) n))@ (2), containing a 'TTm'
expression referencing parameter @n@ inside a constructor field slot (slice 8c).
-}
tmSlotSig :: Sig
tmSlotSig =
    MkDecl [] (MkCon [] : MkCon (SField TMultMany (TCon Zero) : []) : [])
        : MkDecl (KTy (TCon Zero) : []) (MkCon (SField TMultMany (TCon Zero) : []) : [])
        : MkDecl
            (KTy (TCon Zero) : [])
            (MkCon (SField TMultMany (TApp (TCon (Succ Zero)) (TTm (EApp (ELam ModeP TMultMany (TCon Zero) (EVar Zero)) (EVar Zero)))) : []) : [])
        : []

-- | Compile-time well-formedness derivation for 'tmSlotSig' (slice 8c).
wfTmSlotSig :: WfSig tmSlotSig
wfTmSlotSig =
    WfDeclsCons
        WfKindsNil
        ( WfConsCons
            (WfCon WfSlotsNil)
            (WfConsCons (WfCon (WfSlotsField KMultMany scopedMultMany (KCon LHere) (scopedCon Zero) WfSlotsNil)) WfConsNil)
        )
        ( WfDeclsCons
            (WfKindsCons (WfKTy (KCon LHere)) (scopedConKind Zero) WfKindsNil)
            (WfConsCons (WfCon (WfSlotsField KMultMany scopedMultMany (KCon LHere) (scopedCon Zero) WfSlotsNil)) WfConsNil)
            ( WfDeclsCons
                (WfKindsCons (WfKTy (KCon LHere)) (scopedConKind Zero) WfKindsNil)
                ( WfConsCons
                    ( WfCon
                        ( WfSlotsField
                            KMultMany
                            scopedMultMany
                            ( KApp
                                (KCon (LThere LHere))
                                ( KTm
                                    ( TyApp
                                        (TyLam KMultMany (KCon LHere) (TyVar EHere) (fTyTCon Zero))
                                        (TyVarTR EHere)
                                    )
                                    Refl
                                )
                                TRKType
                            )
                            (scopedField (I.TApp (I.TCon (Succ Zero)) (I.TTm (I.EApp (I.ELam ModeP I.TMultMany (I.TCon Zero) (I.EVar FZ)) (I.EVar FZ))) :: I.Ty (I.Bounds (Succ Zero) (Succ Zero))))
                            WfSlotsNil
                        )
                    )
                    WfConsNil
                )
                WfDeclsNil
            )
        )

-- | A required binder lowers an unused outer variable.
requiredFresh :: mkRetFun ModeP Required TMultMany TMatchability (TVar (Succ Zero)) :~: TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability (TVar Zero)
requiredFresh = Refl

-- | A free term occurrence keeps the required binder.
requiredDependent :: mkRetFun ModeP Required TMultMany TMatchability (TTm (EVar Zero)) :~: TPi ModeP Required TMultMany TMatchability (TTm (EVar Zero))
requiredDependent = Refl

-- | A specified binder preserves a vacuous codomain.
specifiedFresh :: mkRetFun ModeP Specified TMultMany TMatchability TMatchability :~: TPi ModeP Specified TMultMany TMatchability TMatchability
specifiedFresh = Refl

-- | An inferred binder preserves a vacuous codomain.
inferredFresh :: mkRetFun ModeP Inferred TMultMany TMatchability TMatchability :~: TPi ModeP Inferred TMultMany TMatchability TMatchability
inferredFresh = Refl

-- | An inner binder can shadow the retained binder.
nestedBound :: mkRetFun ModeP Required TMultMany TMatchability (TAll ModeP (TTm (EMatch Unmatchable)) KType (TVar Zero)) :~: TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability (TAll ModeP (TTm (EMatch Unmatchable)) KType (TVar Zero))
nestedBound = Refl

{- | A substitution keeps the constructor of an environment entry. The type
entry stays a type entry, so the coercion variable reads the same junk
before and after the substitution. With a list of types as the environment
and a coercion wrapper as a coercion entry, this law failed: the substitution
turned the type entry into a coercion wrapper, and the read of the coercion
variable changed. See Note [Parameter environment entries] in
"DHCore.Dep.Syntax".
-}
substKeepsEntry ::
    foreach (co :: Co) (k :: RArg) ->
    substCo Zero (cohEvidence k (ETy (TCApp (TCon Zero) co))) (substParamsCoD Zero [ArgTy (TVar Zero)] (CoVar Zero))
        :~: substParamsCoD Zero (substArgs Zero (cohEvidence k (ETy (TCApp (TCon Zero) co))) [ArgTy (TVar Zero)]) (CoVar Zero)
substKeepsEntry _ _ = Refl

-- | A coercion variable at or above the local depth reads its coercion entry.
coVarReadsEntry :: foreach (co :: Co) -> substParamsCoD Zero [ArgTy (TVar Zero), ArgCo co] (CoVar (Succ Zero)) :~: co
coVarReadsEntry _ = Refl

-- | A coercion variable below the local depth stays bound.
coVarBelowBound :: foreach (co :: Co) -> substParamsCoD (Succ Zero) [ArgCo co] (CoVar Zero) :~: CoVar Zero
coVarBelowBound _ = Refl

-- | Entering a binder shifts a coercion entry so a coercion variable at depth 1 reads the shifted coercion.
coVarReadsShifted ::
    foreach (co :: Co) ->
    substParamsD Zero [ArgCo co] (TCoArr TMatchability TMatchability (TTm (ECast (EVar Zero) (CoVar (Succ Zero)))))
        :~: TCoArr TMatchability TMatchability (TTm (ECast (EVar Zero) (shiftCo Zero co)))
coVarReadsShifted _ = Refl

-- | A representational coercion variable below the local depth stays bound.
rcoVarBelowBound :: foreach (co :: Co) -> substParamsRCoD (Succ Zero) [ArgCo co] (RCoVar Zero) :~: RCoVar Zero
rcoVarBelowBound _ = Refl

-- | A representational coercion variable at a nominal coercion entry reads 'RCoSub' of that coercion.
rcoVarAtNomEntry :: foreach (co :: Co) -> substParamsRCoD Zero [ArgCo co] (RCoVar Zero) :~: RCoSub co
rcoVarAtNomEntry _ = Refl

-- | A representational coercion variable at a type entry reads 'RCoSub' of coercion junk.
rcoVarAtTyEntry :: foreach (t :: Ty) -> substParamsRCoD Zero [ArgTy t] (RCoVar Zero) :~: RCoSub (CoRefl unitBody)
rcoVarAtTyEntry _ = Refl

-- | A type variable at a coercion entry reads type junk.
tyVarAtCoEntry :: foreach (co :: Co) -> substParamsD Zero [ArgCo co] (TVar Zero) :~: unitBody
tyVarAtCoEntry _ = Refl

-- | A coercion variable at a type entry reads coercion junk.
coVarAtTyEntry :: foreach (t :: Ty) -> substParamsCoD Zero [ArgTy t] (CoVar Zero) :~: CoRefl unitBody
coVarAtTyEntry _ = Refl

-- | Takahashi complete development reduces an erased beta redex in types.
depDevRBeta ::
    devR (RApp (RLam (RVar Zero)) (RCon Zero (Succ Zero) [] []))
        :~: RCon Zero (Succ Zero) [] []
depDevRBeta = Refl

-- | Two-way call-by-need adequacy witness checked at compile time.
depNeedAdequateId ::
    NeedAdequate (RApp (RLam (RVar Zero)) (RCon Zero (Succ Zero) [] []))
depNeedAdequateId = needAdequate (RApp (RLam (RVar Zero)) (RCon Zero (Succ Zero) [] []))

-- | Compile-time check of the untyped Theorem C.83 counterexample step.
depC83UntypedStep :: Step [] [] c83BadExpr c83BadExpr'
depC83UntypedStep = c83UntypedStep

-- | Compile-time check that the untyped C.83 counterexample cannot match in erased reduction.
depC83EraseNotStepsTo :: RStepsTo (eraseTerm c83BadExpr) (eraseTerm c83BadExpr') -> Absurd
depC83EraseNotStepsTo = c83EraseNotStepsTo

-- | Compile-time check of C.11 strengthening past an uninhabited nominal coercion binder.
depStrengthenUninhabited :: HasType ageSig [] (EMatch Matchable) TMatchability
depStrengthenUninhabited =
    tyStrengthenShiftEq
        ageSig
        Zero
        []
        (EMatch Matchable)
        TMatchability
        (InsZ :: Insert Zero (ECoer TMatchability (TCon Zero)) [] [ECoer TMatchability (TCon Zero)])
        TyMatch

-- | Compile-time check of C.78 open progress in a non-empty irrelevant-only context.
depOpenProgressIrrel ::
    OpenStepProgress
        ageSig
        [EType KType]
        (ETApp (ETLam ModeP KType (EMatch Matchable)) (TVar Zero))
depOpenProgressIrrel =
    openProgress
        ageSig
        [EType KType]
        wfAgeSig
        (IOType IONil)
        (ETApp (ETLam ModeP KType (EMatch Matchable)) (TVar Zero))
        (TyTApp (TyTLam WfKType KMatchability TyMatch) (KVarT EHere))

-- | Compile-time check of C.86 open converse erasure in a non-empty irrelevant-only context.
depOpenReflectIrrel ::
    OpenReflectSteps
        ageSig
        [EType KType]
        (ETApp (ETLam ModeP KType (EMatch Matchable)) (TVar Zero))
        (eraseTerm (EMatch Matchable))
depOpenReflectIrrel =
    openReflectSteps
        ageSig
        [EType KType]
        wfAgeSig
        (IOType IONil)
        (ETApp (ETLam ModeP KType (EMatch Matchable)) (TVar Zero))
        (TyTApp (TyTLam WfKType KMatchability TyMatch) (KVarT EHere))
        (StarStep RSUnbox StarRefl)

-- | Compile-time check of C.20 part 1 typing determinacy on the polymorphic identity.
depTyUniqueId ::
    TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))
        :~: TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))
depTyUniqueId =
    tyUnique
        (depDerivId :: HasType [] [] (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
        depDerivId

{- | Unconditional preservation ('preserveOpen', Theorem C.46) holds in an
inconsistent context with a bogus nominal coercion assumption @Nat ~ Age@.
-}
depPreserveInconsistent ::
    HasType
        ageSig
        [ECoer (TCon Zero) (TCon (Succ Zero))]
        (ECon Zero Zero [] [] [] [] [])
        (TCon Zero)
depPreserveInconsistent =
    preserveOpen
        ageSig
        [ECoer (TCon Zero) (TCon (Succ Zero))]
        wfAgeSig
        (ECast (ECon Zero Zero [] [] [] [] []) (CoTrans (CoVar Zero) (CoSym (CoVar Zero))))
        (TyCast (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil) (CTrans (CVar EHere) (CSym (CVar EHere))) (KCon LHere))
        (SPush (lookupAlgInd LHere) LHere ReadyEnd (CTrans (CVar EHere) (CSym (CVar EHere))) Refl)

{- | Unconditional preservation ('preserveOpen', Theorem C.46) also holds for
'SPushRCon' in an inconsistent representational context @Nat ~R Matchability@.
-}
depPreserveInconsistentR ::
    HasType
        ageSig
        [ECoerR (TCon Zero) TMatchability]
        (ECon Zero Zero [] [] [] [] [])
        (TCon Zero)
depPreserveInconsistentR =
    preserveOpen
        ageSig
        [ECoerR (TCon Zero) TMatchability]
        wfAgeSig
        (ECastR (ECon Zero Zero [] [] [] [] []) (RCoTrans (RCoVar Zero) (RCoSym (RCoVar Zero))))
        (TyCastR (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil) (RCTrans (RCVar EHere) (RCSym (RCVar EHere))) (KCon LHere))
        (SPushRCon ReadyEnd (RCTrans (RCVar EHere) (RCSym (RCVar EHere))) Refl)

-- | Compile-time check of C.7 subcontext lookup on a dependent index kind.
depSubctxLookup :: SubctxTypeVar ageSig [EType (KTy (TVar Zero)), EType KType] Zero (KTy (TVar (Succ Zero)))
depSubctxLookup =
    lookupTypeVarSubctx
        ageSig
        [EType (KTy (TVar Zero)), EType KType]
        Zero
        (ExtendCtx (TypeEntry (WfKTy (KVarT EHere))) (ExtendCtx (TypeEntry WfKType) EmptyCtx))
        EHere

-- | Keep the projection of a scoped kind in a telescope proof.
scopedKind :: forall {d :: Nat} {n :: Nat}. foreach (k :: I.Kind (I.Bounds d n)) -> ScopedK d n (I.forgetK k)
scopedKind k = I.ImageK (Is k) Refl

-- | Compile-time check of C.39 identity telescope typing on a dependent two-parameter telescope.
depIdTelescope ::
    KArgs
        ageSig
        [EType (KTy (TVar Zero)), EType KType]
        [TVar (Succ Zero), TVar Zero]
        [KType, KTy (TVar Zero)]
        []
depIdTelescope =
    idTelescopeKArgs
        ageSig
        [KType, KTy (TVar Zero)]
        ( WfKindsCons
            WfKType
            (scopedKind I.KType)
            (WfKindsCons (WfKTy (KVarT EHere)) (scopedKind (I.KTy (I.TVar FZ))) WfKindsNil)
        )

-- | Compile-time check of C.32 heterogeneous telescope instantiation across TAll, TPi, and TCoArr.
depTeleInstCo ::
    CoHas
        ageSig
        [ECoer (TCon Zero) TMatchability]
        ( CoCoInst
            (CoInstR (CoInst (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TPi ModeP Specified TMultMany (TVar Zero) (TCoArr (TVar (Succ Zero)) (TVar (Succ Zero)) (TVar (Succ (Succ Zero))))))) (CoVar Zero)) (CoGRefl (TPro Zero Zero [] []) (CoVar Zero)))
            (CoRefl (TCon Zero))
            (CoRefl TMatchability)
        )
        (TCon Zero)
        TMatchability
depTeleInstCo =
    teleInstCo
        ageSig
        [ECoer (TCon Zero) TMatchability]
        (CoRefl (teleTy [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))] (TVar (Succ (Succ Zero)))))
        [TCInst (CoVar Zero), TCInstR (CoGRefl (TPro Zero Zero [] []) (CoVar Zero)), TCCoInst (CoRefl (TCon Zero)) (CoRefl TMatchability)]
        [TVTy (TCon Zero), TVTy (TPro Zero Zero [] []), TVCo (CoRefl (TCon Zero))]
        [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
        (TVar (Succ (Succ Zero)))
        [TVTy TMatchability, TVTy (TTm (ECast (ECon Zero Zero [] [] [] [] []) (CoVar Zero))), TVCo (CoRefl TMatchability)]
        [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
        (TVar (Succ (Succ Zero)))
        (CRefl (KAll (KTm TyMatch Refl) WfKType (KPi Refl KMultMany (KVarT EHere) (KCoArr (KVarT (EThere EHere)) (KVarT (EThere EHere)) (KVarT (EThere (EThere EHere)))))))
        ( TCVAll
            (CVar EHere)
            (KCon LHere)
            KMatchability
            ( TCVPi
                (CGRefl (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil) (CVar EHere) (KTm (TyCast (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil) (CVar EHere) KMatchability) Refl))
                (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil)
                (KTm (TyCast (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil) (CVar EHere) KMatchability) Refl)
                (TCVCoer (CRefl (KCon LHere)) (CRefl KMatchability) TCVNil)
            )
        )

-- | Compile-time check of C.76 bare value typing on the polymorphic identity.
depBareValueType :: ValueTy [] (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
depBareValueType =
    bareValueType
        []
        []
        (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero)))
        BVTLam
        depDerivId

-- | Compile-time check of C.90 nominal congruence lifting under a universal quantifier.
depLiftCo ::
    LiftedCo
        ageSig
        [ECoer (TCon Zero) TMatchability]
        (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon Zero) (TVar Zero)))
        (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability (TVar Zero)))
depLiftCo =
    liftCoZero
        ageSig
        [ECoer (TCon Zero) TMatchability]
        KType
        (TCon Zero)
        TMatchability
        (CoVar Zero)
        (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar (Succ Zero)) (TVar Zero)))
        (KCon LHere)
        KMatchability
        (CVar EHere)
        ( LTAll
            (KTm TyMatch Refl)
            (fTyTTm (fEEMatch Unmatchable))
            WfKType
            fKKType
            (LTArr (KTm TyMatch Refl) (fTyTTm (fEEMatch Unmatchable)) (LTClosed fTyTMultMany KMultMany) LTVarHit (LTClosed (fTyVar Zero (NeqGt ltZeroSucc)) (KVarT EHere)))
        )

-- | Compile-time check of the surface bridge forward erasure theorem.
depSurfaceEraseId ::
    RStepsTo
        (eraseTerm (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] [])))
        (eraseTerm (ECon Zero Zero [] [] [] [] []))
depSurfaceEraseId =
    surfaceEraseSteps
        ageSig
        wfAgeSig
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (TyApp (TyTApp depDerivId (KCon LHere)) (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil))
        depTraceIdApp

-- | Compile-time check of the surface bridge converse erasure reflection theorem.
depSurfaceReflectId ::
    ReflectSteps
        ageSig
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (eraseTerm (ECon Zero Zero [] [] [] [] []))
depSurfaceReflectId =
    surfaceReflectSteps
        ageSig
        wfAgeSig
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (TyApp (TyTApp depDerivId (KCon LHere)) (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil))
        depErasedIdApp

-- | Compile-time check of C.27 Vec/Cev conversion on a heterogeneous three-binder vector.
depTeleVecCev ::
    TeleCevOk
        []
        []
        [TVTy TMatchability, TVTy (TTm (EMatch Matchable)), TVCo (CoRefl TMatchability)]
        [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
depTeleVecCev =
    teleVecToCev
        []
        []
        [TVTy TMatchability, TVTy (TTm (EMatch Matchable)), TVCo (CoRefl TMatchability)]
        [TeleAll ModeP (TTm (EMatch Unmatchable)) KType, TelePi ModeP Specified TMultMany (TVar Zero), TeleCo (TVar (Succ Zero)) (TVar (Succ Zero))]
        (TVAll KMatchability (TVPi (KTm TyMatch Refl) (TVCoer (CRefl KMatchability) TVNil)))

-- | Compile-time check of C.31 unified telescope application on a mixed two-binder spine.
depExprTeleApp ::
    HasType
        []
        [ETerm (exprTeleTy [ETeleAll ModeP (TTm (EMatch Unmatchable)) KType, ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero)] (TVar Zero))]
        (applyExprSpine (EVar Zero) [EATy TMatchability, EATM (EMatch Matchable)])
        TMatchability
depExprTeleApp =
    exprTeleApp
        []
        [ETerm (exprTeleTy [ETeleAll ModeP (TTm (EMatch Unmatchable)) KType, ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero)] (TVar Zero))]
        (EVar Zero)
        [ETeleAll ModeP (TTm (EMatch Unmatchable)) KType, ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero)]
        (TVar Zero)
        [EATy TMatchability, EATM (EMatch Matchable)]
        (TyVar EHere)
        (ETVAll KMatchability (ETVArr TyMatch ETVNil))

-- | Compile-time check of C.30 known-telescope application inversion.
depAppSpineInvertKnown ::
    AppSpineKnownInv
        []
        [ETerm (exprTeleTy [ETeleAll ModeP (TTm (EMatch Unmatchable)) KType, ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero)] (TVar Zero))]
        [EATy TMatchability, EATM (EMatch Matchable)]
        [ETeleAll ModeP (TTm (EMatch Unmatchable)) KType, ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero)]
        (TVar Zero)
        TMatchability
depAppSpineInvertKnown =
    appSpineInvertKnown
        []
        [ETerm (exprTeleTy [ETeleAll ModeP (TTm (EMatch Unmatchable)) KType, ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero)] (TVar Zero))]
        (EVar Zero)
        []
        [EATy TMatchability, EATM (EMatch Matchable)]
        [ETeleAll ModeP (TTm (EMatch Unmatchable)) KType, ETeleArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero)]
        (TVar Zero)
        depExprTeleApp
        (TyVar EHere)
        Refl

-- | Compile-time check of the machine-checked disproof of unrestricted thesis Lemma C.30.
depC30UnrestrictedFalse :: AppSpineUnrestrictedInv [] c30Ctx c30Head [] c30Args TMatchability -> Absurd
depC30UnrestrictedFalse = c30UnrestrictedFalse

-- | Compile-time check of C.37 vector substitution on 'HasType' with a non-empty suffix context.
depVecSubstType :: HasType [] [ETerm TMatchability] (ECast (EVar Zero) (CoRefl TMatchability)) TMatchability
depVecSubstType =
    vecSubstType
        []
        []
        [ETerm (TVar (Succ Zero))]
        [ MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (ETy TMatchability)
        , MkSubItem (RANom (CoRefl TMatchability)) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
        ]
        [EType KType, ECoer (TVar Zero) (TVar Zero)]
        (ECast (EVar Zero) (CoVar (Succ Zero)))
        ( VSCons
            (Is (EType KType))
            (HitType (Is TMatchability) KMatchability)
            (VSCons (Is (ECoer TMatchability TMatchability)) (HitCoer (Is (CoRefl TMatchability)) (CRefl KMatchability)) VSNil)
        )
        (TyCast (TyVar EHere) (CVar (EThere EHere)) (KVarT (EThere (EThere EHere))))

-- | Scott-encoded @Z@ of @AgeSig@ compiles directly to MicroHs @K@ at compile time.
depCompileMhsZero :: compileMhs AgeSig (ECon Zero Zero [] [] [] [] []) :~: CComb CK
depCompileMhsZero = Refl

-- | Compiled Barker Iota output for @Z@ satisfies 'PureIota' at compile time.
depCompileIotaZeroPure :: PureIota (compileIota ageSig (ECon Zero Zero [] [] [] [] []))
depCompileIotaZeroPure = compileIotaPure ageSig (ECon Zero Zero [] [] [] [] [])

-- | 14-pass CakeML adequacy witness on @K4@ checked at compile time.
depLowerK4Adequacy ::
    Iff
        (CombHeadStepsTo (appProbesC (CComb CK4) (Succ (Succ (Succ (Succ (Succ Zero)))))) (CProbe Zero))
        (CombHeadStepsTo (lowerToSKIBCY (appProbesC (CComb CK4) (Succ (Succ (Succ (Succ (Succ Zero))))))) (CProbe Zero))
depLowerK4Adequacy = lowerToSKIBCYAdequacy (appProbesC (CComb CK4) (Succ (Succ (Succ (Succ (Succ Zero))))))

-- | End-to-end typed Core -> MicroHs head reduction on @(/\a. \(x :: a). x) \@Nat Z@ checked at compile time.
depTypedToMhsIdApp ::
    CombHeadStepsTo
        (appProbesC (compileMhs ageSig (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))) (Succ (Succ Zero)))
        (CProbe Zero)
depTypedToMhsIdApp =
    typedToMhsCon
        ageSig
        wfAgeSig
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (ECon Zero Zero [] [] [] [] [])
        (Succ Zero)
        Zero
        (Succ Zero)
        (TyApp (TyTApp depDerivId (KCon LHere)) (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil))
        (PRTApp (PRTUnbox (PRTBox (PRTLam PRTVar))) (PRTCon PSEnd))
        depTraceIdApp
        Refl
        Refl
        (LESucc LEZero)

-- | End-to-end typed Core -> deterministic 1-rule Barker Iota head reduction checked at compile time.
depTypedToIotaIdApp ::
    IotaHeadStepsTo
        (appProbesI (compileIota ageSig (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))) (Succ (Succ Zero)))
        (IProbe Zero)
depTypedToIotaIdApp =
    typedToIotaCon
        ageSig
        wfAgeSig
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (ECon Zero Zero [] [] [] [] [])
        (Succ Zero)
        Zero
        (Succ Zero)
        (TyApp (TyTApp depDerivId (KCon LHere)) (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil))
        (PRTApp (PRTUnbox (PRTBox (PRTLam PRTVar))) (PRTCon PSEnd))
        depTraceIdApp
        Refl
        Refl
        (LESucc LEZero)

-- | End-to-end two-way Barker Iota readback 'Iff' checked at compile time.
depIotaBoolIffIdApp ::
    Iff
        (Zero :~: Zero)
        (IotaStepsTo (appProbesI (compileIota ageSig (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))) (Succ (Succ Zero))) (IProbe Zero))
depIotaBoolIffIdApp =
    iotaBoolIff
        ageSig
        wfAgeSig
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (ECon Zero Zero [] [] [] [] [])
        (Succ Zero)
        Zero
        (TyApp (TyTApp depDerivId (KCon LHere)) (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil))
        (PRTApp (PRTUnbox (PRTBox (PRTLam PRTVar))) (PRTCon PSEnd))
        depTraceIdApp
        Refl
        Refl
        (LESucc LEZero)

-- | @iotaOmega@ satisfies 'ClosedPureIota' at compile time.
depIotaOmegaClosedPure :: ClosedPureIota (IApp (iotaSIIOf CS) (iotaSIIOf CS))
depIotaOmegaClosedPure = iotaOmegaClosedPure

-- | Halt-wrapped compiled Barker Iota output for @Z@ satisfies 'ClosedPureIota' at compile time.
depCompileIotaHaltZeroClosedPure :: ClosedPureIota (compileIotaHalt ageSig (ECon Zero Zero [] [] [] [] []))
depCompileIotaHaltZeroClosedPure = compileIotaHaltClosedPure ageSig (ECon Zero Zero [] [] [] [] [])

-- | Single-@ι@ halt head reduction on @EMatch Unmatchable@ (tag 1 of 2) checked at compile time.
depTypedToIotaHaltTrueHead ::
    IotaHeadStepsTo (compileIotaHalt ageSig (EMatch Unmatchable)) IIota
depTypedToIotaHaltTrueHead =
    typedToIotaHaltTrueHead
        ageSig
        wfAgeSig
        (EMatch Unmatchable)
        (EMatch Unmatchable)
        Zero
        TyMatch
        (PRTCon PSEnd)
        StarRefl
        Refl
        Refl

-- | Single-@ι@ halt 'Iff' on @(/\a. \(x :: a). x) \@Nat Z@ checked at compile time.
depTypedToIotaHaltIff ::
    Iff
        (Zero :~: Succ Zero)
        (IotaStepsTo (compileIotaHalt ageSig (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))) IIota)
depTypedToIotaHaltIff =
    typedToIotaHaltIff
        ageSig
        wfAgeSig
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (ECon Zero Zero [] [] [] [] [])
        (Succ Zero)
        Zero
        (TyApp (TyTApp depDerivId (KCon LHere)) (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil))
        (PRTApp (PRTUnbox (PRTBox (PRTLam PRTVar))) (PRTCon PSEnd))
        depTraceIdApp
        Refl
        Refl
        (LESucc LEZero)

-- | Total two-normal-form Barker Iota wrapper 'Iff' checked at compile time.
depTypedToIotaTotalIff ::
    Tuple2
        (Iff (Zero :~: Succ Zero) (IotaStepsTo (compileIotaTotal ageSig (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))) IIota))
        (Iff (Zero :~: Zero) (IotaStepsTo (compileIotaTotal ageSig (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))) IK))
depTypedToIotaTotalIff =
    typedToIotaTotalIff
        ageSig
        wfAgeSig
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (ECon Zero Zero [] [] [] [] [])
        (Succ Zero)
        Zero
        (TyApp (TyTApp depDerivId (KCon LHere)) (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil))
        (PRTApp (PRTUnbox (PRTBox (PRTLam PRTVar))) (PRTCon PSEnd))
        depTraceIdApp
        Refl
        Refl
        (LESucc LEZero)

-- | Verified 'CheckedDefs Complete' compilation to MicroHs checked at compile time.
depCompileCheckedMhs :: VerifiedMhs ageSig
depCompileCheckedMhs =
    compileCheckedMhs
        ageSig
        [ETerm (TCon Zero)]
        ( DefChecked
            (Is (TCon Zero))
            (Is (ECon Zero Zero [] [] [] [] []))
            (LiftedResult (KCon LHere))
            (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil)
            DefsEmpty
        )
        (EVar Zero)
        (TCon Zero)
        (TyVar EHere)

-- | Verified 'CheckedDefs Complete' compilation to single-@ι@ halt-wrapped Barker Iota checked at compile time.
depCompileCheckedIotaHalt :: VerifiedIotaHalt ageSig
depCompileCheckedIotaHalt =
    compileCheckedIotaHalt
        ageSig
        [ETerm (TCon Zero)]
        ( DefChecked
            (Is (TCon Zero))
            (Is (ECon Zero Zero [] [] [] [] []))
            (LiftedResult (KCon LHere))
            (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil)
            DefsEmpty
        )
        (EVar Zero)
        (TCon Zero)
        (TyVar EHere)

-- | Direct named 'SurfaceStep' beta reduction simulates in 'RStepsTo' at compile time.
depSurfaceNamedBetaSim ::
    SurfaceSimR
        (MkSigEnv (MkRawSigTable [] []) [])
        (SEMatch Matchable)
        (RApp (RLam (RVar Zero)) (RCon Zero Zero [] []))
depSurfaceNamedBetaSim =
    surfaceStepToRSteps
        (MkSigEnv (MkRawSigTable [] []) [])
        (SEApp (SELam STMultMany (MkName []) STMatchability (SEVar (MkName []))) (SEMatch Matchable))
        (SEMatch Matchable)
        (RApp (RLam (RVar Zero)) (RCon Zero Zero [] []))
        Refl
        SSBeta

-- | End-to-end Surface-to-MicroHs Boolean readback checked at compile time.
depSurfaceClosedMhsIff ::
    Iff
        (Zero :~: Zero)
        (CombHeadStepsTo (appProbesC (compileMhs ageSig (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))) (Succ (Succ Zero))) (CProbe Zero))
depSurfaceClosedMhsIff =
    verifiedSurfaceClosedMhsIff
        ageSig
        wfAgeSig
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (ECon Zero Zero [] [] [] [] [])
        (Succ Zero)
        Zero
        (TyApp (TyTApp depDerivId (KCon LHere)) (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil))
        (PRTApp (PRTUnbox (PRTBox (PRTLam PRTVar))) (PRTCon PSEnd))
        depTraceIdApp
        Refl
        Refl
        (LESucc LEZero)

-- | End-to-end Surface-to-Iota single-@ι@ halt adequacy checked at compile time.
depSurfaceClosedIotaHaltIff ::
    Iff
        (Zero :~: Succ Zero)
        (IotaStepsTo (compileIotaHalt ageSig (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))) IIota)
depSurfaceClosedIotaHaltIff =
    verifiedSurfaceClosedIotaHaltIff
        ageSig
        wfAgeSig
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (ECon Zero Zero [] [] [] [] [])
        (Succ Zero)
        Zero
        (TyApp (TyTApp depDerivId (KCon LHere)) (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil))
        (PRTApp (PRTUnbox (PRTBox (PRTLam PRTVar))) (PRTCon PSEnd))
        depTraceIdApp
        Refl
        Refl
        (LESucc LEZero)

-- | End-to-end Surface-to-Iota total two-normal-form adequacy checked at compile time.
depSurfaceClosedIotaTotalIff ::
    Tuple2
        (Iff (Zero :~: Succ Zero) (IotaStepsTo (compileIotaTotal ageSig (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))) IIota))
        (Iff (Zero :~: Zero) (IotaStepsTo (compileIotaTotal ageSig (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))) IK))
depSurfaceClosedIotaTotalIff =
    verifiedSurfaceClosedIotaTotalIff
        ageSig
        wfAgeSig
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TCon Zero)) (ECon Zero Zero [] [] [] [] []))
        (ECon Zero Zero [] [] [] [] [])
        (Succ Zero)
        Zero
        (TyApp (TyTApp depDerivId (KCon LHere)) (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil))
        (PRTApp (PRTUnbox (PRTBox (PRTLam PRTVar))) (PRTCon PSEnd))
        depTraceIdApp
        Refl
        Refl
        (LESucc LEZero)

-- | Formation of a nominal coercion-abstraction kind 'KCoFun' (Slice 9b item 2).
depDerivWfKCoFun :: WfKind AgeSig g (KCoFun (TCon Zero) (TCon Zero) KType)
depDerivWfKCoFun = WfKCoFun (KCon LHere) (KCon LHere) WfKType TRKType

-- | Coercion application in types 'KCApp' (Pico @Ty_CApp@, Slice 9b item 2).
depDerivKCApp ::
    HasKind
        AgeSig
        [EType (KCoFun (TCon Zero) (TCon Zero) KType)]
        (TCApp (TVar Zero) (CoRefl (TCon Zero)))
        KType
depDerivKCApp = KCApp (KVarT EHere) (CRefl (KCon LHere)) TRKType

-- | Regularity 'cappKindWf' on a dependent 'KCoFun' whose result kind mentions @CoVar Zero@ inside 'TCApp' (Pico Lemma C.43).
depDerivCappKindWf ::
    WfKind
        ageSig
        (relCtx [EType (KCoFun (TCon Zero) (TCon Zero) KType)])
        ( substKind
            Zero
            (coerRepl (CoRefl (TCon Zero)))
            (KFun (TTm (EMatch Unmatchable)) (KTy (TCApp (TVar (Succ Zero)) (CoVar Zero))) KType)
        )
depDerivCappKindWf =
    cappKindWf
        ageSig
        [EType (KCoFun (TCon Zero) (TCon Zero) KType)]
        (TCon Zero)
        (TCon Zero)
        (KFun (TTm (EMatch Unmatchable)) (KTy (TCApp (TVar (Succ Zero)) (CoVar Zero))) KType)
        (CoRefl (TCon Zero))
        ( WfKCoFun
            (KCon LHere)
            (KCon LHere)
            ( WfKFun
                (KTm TyMatch Refl)
                (WfKTy (KCApp (KVarT (EThere EHere)) (CVar EHere) TRKType))
                WfKType
                TRKType
            )
            TRKFun
        )
        (CRefl (KCon LHere))

-- | Congruence of coercion application 'CCApp' equating distinct coercion arguments (Pico @Co_CApp@).
depDerivCoCApp ::
    CoHas
        AgeSig
        [EType (KCoFun (TCon Zero) (TCon Zero) KType)]
        (CoCApp (CoRefl (TVar Zero)) (CoRefl (TCon Zero)) (CoSym (CoRefl (TCon Zero))))
        (TCApp (TVar Zero) (CoRefl (TCon Zero)))
        (TCApp (TVar Zero) (CoSym (CoRefl (TCon Zero))))
depDerivCoCApp =
    CCApp
        (CRefl (KVarT EHere))
        (KCApp (KVarT EHere) (CRefl (KCon LHere)) TRKType)
        (KCApp (KVarT EHere) (CSym (CRefl (KCon LHere))) TRKType)

-- | Coercion arrow congruence 'CCoArr' with an almost-devoid body mentioning @CoVar Zero@ inside a type argument (Pico @Co_PiCo@).
depDerivCoCoArr ::
    CoHas
        AgeSig
        [EType (KCoFun (TCon Zero) (TCon Zero) KType)]
        (CoCoArr (CoRefl (TCon Zero)) (CoRefl (TCon Zero)) (CoRefl (TCApp (TVar (Succ Zero)) (CoVar Zero))))
        (TCoArr (TCon Zero) (TCon Zero) (TCApp (TVar (Succ Zero)) (CoVar Zero)))
        ( TCoArr
            (TCon Zero)
            (TCon Zero)
            ( instCo
                (shiftTy (Succ Zero) (TCApp (TVar (Succ Zero)) (CoVar Zero)))
                (CoTrans (CoTrans (shiftCo Zero (CoRefl (TCon Zero))) (CoVar Zero)) (CoSym (shiftCo Zero (CoRefl (TCon Zero)))))
            )
        )
depDerivCoCoArr =
    CCoArr
        (KCon LHere)
        (KCon LHere)
        (KCon LHere)
        (KCon LHere)
        (KCApp (KVarT (EThere EHere)) (CVar EHere) TRKType)
        (KCApp (KVarT (EThere EHere)) (CVar EHere) TRKType)
        (CRefl (KCon LHere))
        (CRefl (KCon LHere))
        (CRefl (KCApp (KVarT (EThere EHere)) (CVar EHere) TRKType))
        DCRefl

-- | Preservation for 'SPushRTAppArr' at 'SHKCoFun' (type-level push across a 'KCoFun' binder).
depPreservePushCoFun ::
    HasType
        ageSig
        [EType (KCoFun (TCon Zero) (TCon Zero) KType)]
        ( ECastR
            ( ETApp
                (ETLam ModeP (KCoFun (TCon Zero) (TCon Zero) KType) (ECon Zero Zero [] [] [] [] []))
                (TCast (TVar Zero) (KCoSym (KCoAllDom (RCoRefl (TAll ModeP (TTm (EMatch Unmatchable)) (KCoFun (TCon Zero) (TCon Zero) KType) (TCon Zero))))))
            )
            (RCoInstArr (RCoRefl (TAll ModeP (TTm (EMatch Unmatchable)) (KCoFun (TCon Zero) (TCon Zero) KType) (TCon Zero))) (TVar Zero))
        )
        (TCon Zero)
depPreservePushCoFun =
    preserveOpen
        ageSig
        [EType (KCoFun (TCon Zero) (TCon Zero) KType)]
        wfAgeSig
        ( ETApp
            ( ECastR
                (ETLam ModeP (KCoFun (TCon Zero) (TCon Zero) KType) (ECon Zero Zero [] [] [] [] []))
                (RCoRefl (TAll ModeP (TTm (EMatch Unmatchable)) (KCoFun (TCon Zero) (TCon Zero) KType) (TCon Zero)))
            )
            (TVar Zero)
        )
        ( TyTApp
            ( TyCastR
                (TyTLam depDerivWfKCoFun (KCon LHere) (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil))
                (RCRefl (KAll (KTm TyMatch Refl) (WfKCoFun (KCon LHere) (KCon LHere) WfKType TRKType) (KCon LHere)))
                (KAll (KTm TyMatch Refl) depDerivWfKCoFun (KCon LHere))
            )
            (KVarT EHere)
        )
        (SPushRTAppArr SHKCoFun (RCRefl (KAll (KTm TyMatch Refl) (WfKCoFun (KCon LHere) (KCon LHere) WfKType TRKType) (KCon LHere))))

-- | Nested same-datatype representational casts fuse via 'SCastRTrans' before 'SPushRCon'.
depStepCastRTransCon ::
    Step
        AgeSig
        []
        (ECastR (ECastR (ECon Zero Zero [] [] [] [] []) (RCoRefl (TCon Zero))) (RCoRefl (TCon Zero)))
        (ECastR (ECon Zero Zero [] [] [] [] []) (RCoTrans (RCoRefl (TCon Zero)) (RCoRefl (TCon Zero))))
depStepCastRTransCon = SCastRTrans

-- | Nested nominal casts fuse via 'SCastTrans' before 'SPush'.
depStepCastTransCon ::
    Step
        AgeSig
        []
        (ECast (ECast (ECon Zero Zero [] [] [] [] []) (CoRefl (TCon Zero))) (CoRefl (TCon Zero)))
        (ECast (ECon Zero Zero [] [] [] [] []) (CoTrans (CoRefl (TCon Zero)) (CoRefl (TCon Zero))))
depStepCastTransCon = SCastTrans

-- | Outer nominal cast over inner representational cast fuses via 'SCastNomR' before push.
depStepCastNomRCon ::
    Step
        AgeSig
        []
        (ECast (ECastR (ECon Zero Zero [] [] [] [] []) (RCoRefl (TCon Zero))) (CoRefl (TCon Zero)))
        (ECastR (ECon Zero Zero [] [] [] [] []) (RCoTrans (RCoRefl (TCon Zero)) (RCoSub (CoRefl (TCon Zero)))))
depStepCastNomRCon = SCastNomR

-- | Outer representational cast over inner nominal cast fuses via 'SCastRNom' before push.
depStepCastRNomCon ::
    Step
        AgeSig
        []
        (ECastR (ECast (ECon Zero Zero [] [] [] [] []) (CoRefl (TCon Zero))) (RCoRefl (TCon Zero)))
        (ECastR (ECon Zero Zero [] [] [] [] []) (RCoTrans (RCoSub (CoRefl (TCon Zero))) (RCoRefl (TCon Zero))))
depStepCastRNomCon = SCastRNom

-- | Slice 10a-1 logical consistency checked at compile time on 'VoidSig'.
depLogicalConsistent ::
    forall lvl a.
    foreach (e :: Expr) ->
    LogicalWfSig VoidSig ->
    LogicalHasType VoidSig [] lvl e (TCon Zero) ->
    a
depLogicalConsistent e lws d = logicalConsistent [MkDecl [] []] Zero e lws LHere d

-- | Slice 10a-1 Level-1 polymorphic identity normalization witness checked at compile time.
depLogicalIdNorm ::
    LogicalWfSig VoidSig ->
    NormalizesTo
        VoidSig
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) TMatchability) (EMatch Matchable))
depLogicalIdNorm lws =
    logicalNormalize
        [MkDecl [] []]
        (EApp (ETApp (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) TMatchability) (EMatch Matchable))
        TMatchability
        lws
        ( LTyApp
            ( LTyTAppType
                ( LTyTLamType
                    (LK0To1 (LKArr (KTm TyMatch Refl) KMultMany (LKVarT EHere) (LKVarT EHere)))
                    ( LTyLam
                        KMultMany
                        (LKVarT EHere)
                        (LTyVar EHere (LLiftedResult (LK0To1 (LKVarT (EThere EHere)))))
                        (fTyVar (Succ Zero) (NeqLt ltZeroSucc))
                    )
                )
                LKMatchability
            )
            LTyMatch
        )

-- | Necessity counterexample 1 checked at compile time: 'EFix' inhabits @Void@.
depEfixVoid :: HasType VoidSig [] EFixVoidExpr (TCon Zero)
depEfixVoid = efixInhabitsVoid

-- | Necessity counterexample 2 checked at compile time: a negative newtype inhabits @Void@ without 'EFix'.
depNegNewtypeVoid :: HasType NegNewtypeSig [] NegNewtypeVoidExpr (TCon Zero)
depNegNewtypeVoid = negNewtypeInhabitsVoid

-- | Necessity counterexample 3 checked at compile time: a negative datatype inhabits @Void@ without 'EFix' or newtypes.
depNegDataVoid :: HasType NegDataSig [] NegDataVoidExpr (TCon Zero)
depNegDataVoid = negDataInhabitsVoid

-- | Compile-time Slice 9f refutation: duplicating a @MOne@ variable is uninhabited.
depLinearDupRejected :: UsageOk LinTestSig [] dupExpr (LArr MOne (LCon dNat) (LCon dPair)) [] -> Void
depLinearDupRejected = dupNotLinear

-- | Compile-time Slice 9f refutation: dropping a @MOne@ variable is uninhabited.
depLinearDropRejected :: UsageOk LinTestSig [] dropExpr (LArr MOne (LCon dNat) (LCon dUnit)) [] -> Void
depLinearDropRejected = dropNotLinear

-- | Compile-time Slice 9f refutation: branch-asymmetric drop at @MOne@ is uninhabited.
depLinearBranchDropRejected :: UsageOk LinTestSig [] branchDropExpr (LArr MOne (LCon dBool) (LArr MOne (LCon dNat) (LCon dNat))) [] -> Void
depLinearBranchDropRejected = branchDropNotLinear

-- | Compile-time Slice 9f refutation: empty case on a duplicated linear scrutinee is uninhabited.
depLinearAbsurdDupRejected ::
    UsageOk
        LinTestSig
        [LETerm (LArr MOne (LCon dPair) (LCon dEmpty))]
        absurdDupExpr
        (LArr MOne (LCon dNat) (LCon dNat))
        delta ->
    Void
depLinearAbsurdDupRejected = absurdWithDupNotLinear

-- | Compile-time Slice 9f witness: empty case absorbs an untouched linear variable.
depLinearAbsurdUntouchedOk ::
    UsageOk LinTestSig [] absurdUntouchedExpr (LArr MOne (LCon dEmpty) (LArr MOne (LCon dNat) (LCon dNat))) []
depLinearAbsurdUntouchedOk = absurdUntouchedLinearOk

-- | Compile-time Slice 9f refutation: @(\_ %Many -> MkUnit) EAbsurd@ cannot absorb a linear variable.
depLinearLazyManyAbsurdRejected :: UsageOk LinTestSig [] lazyManyAbsurdDropExpr (LArr MOne (LCon dNat) (LCon dUnit)) [] -> Void
depLinearLazyManyAbsurdRejected = lazyManyAbsurdDropNotLinear

-- | Compile-time Slice 9f necessity: symmetry on 'SubMult' would make 'dupExpr' linear.
depLinearSymBreaks :: SubMult MMany MOne -> UsageOk LinTestSig [] dupExpr (LArr MOne (LCon dNat) (LCon dPair)) []
depLinearSymBreaks = symSubMultBreaksLinearity

-- | Compile-time Slice 9f @CORE.md@ §3.2 refutation: linear 'ELet' cannot occur as @TermVarTy@.
depLinearLetTermVarRejected :: LetTermVarOk MOne linLetTermVarBody -> Void
depLinearLetTermVarRejected = linLetTermVarRejected

-- | Compile-time Slice 9f witness: dependent @foreach (n %1 :: Nat) -> Tag n %1 -> LPair@.
depLinearForEachOk :: UsageOk LinTestSig [] ForEachLinearExpr (LArr MOne (LCon dNat) (LArr MOne (LCon dTag) (LCon dPair))) []
depLinearForEachOk = forEachLinearTermVarOk

-- | Compile-time Slice 9f end-to-end call-by-need single-use trace.
depLinearSingleUseNeed :: SingleUseTrace
depLinearSingleUseNeed = singleUseLinearThunk

-- | Heterogeneous nominal coercion arrow @Nat ~ 'Z => Nat@ (Pico @Prop_Equality@).
depDerivHetCoArr :: HasKind AgeSig [] (TCoArr (TCon Zero) (TPro Zero Zero [] []) (TCon Zero)) KType
depDerivHetCoArr = KCoArr (KCon LHere) (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil) (KCon LHere)

-- | Heterogeneous coercion abstraction kind @KCoFun (Nat ~ 'Z) => Type@.
depDerivHetKCoFun :: WfKind AgeSig [] (KCoFun (TCon Zero) (TPro Zero Zero [] []) KType)
depDerivHetKCoFun = WfKCoFun (KCon LHere) (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil) WfKType TRKType

-- | Kind coercion 'KCoTy' projected back to a nominal coercion via 'CoKindDom'.
depDerivKCoTyKindDom :: CoHas AgeSig [] (CoKindDom (KCoTy (CoRefl (TCon Zero)))) (TCon Zero) (TCon Zero)
depDerivKCoTyKindDom = CKindDom (KCTy (WfKTy (KCon LHere)) (WfKTy (KCon LHere)) (CRefl (KCon LHere)))

-- | Coercion-abstraction kind congruence 'KCCoFun' with 'DevoidKCo'.
depDerivKCoCoFun ::
    KCoHas
        AgeSig
        []
        (KCoCoFun (CoRefl (TCon Zero)) (CoRefl (TPro Zero Zero [] [])) (KCoRefl KType))
        (KCoFun (TCon Zero) (TPro Zero Zero [] []) KType)
        (KCoFun (TCon Zero) (TPro Zero Zero [] []) KType)
depDerivKCoCoFun =
    KCCoFun
        (KCon LHere)
        (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil)
        (KCon LHere)
        (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil)
        WfKType
        WfKType
        TRKType
        TRKType
        (CRefl (KCon LHere))
        (CRefl (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil))
        (KCRefl WfKType)
        DKCRefl

-- | Unified nominal 'CoAllD' with 'KCoRefl' keeping the body unchanged definitionally.
depDerivCoAllD ::
    CoHas
        AgeSig
        []
        (CoAllD ModeP (CoRefl (TTm (EMatch Unmatchable))) (KCoRefl (KTy (TCon Zero))) (CoRefl (TCon Zero)))
        (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (TCon Zero)) (TCon Zero))
        (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (TCon Zero)) (TCon Zero))
depDerivCoAllD =
    CAllD
        SKTy
        (CRefl (KTm TyMatch Refl))
        (KTm TyMatch Refl)
        (KTm TyMatch Refl)
        (KCRefl (WfKTy (KCon LHere)))
        (WfKTy (KCon LHere))
        (WfKTy (KCon LHere))
        (KCon LHere)
        (KCon LHere)
        (CRefl (KCon LHere))

-- | Unified representational 'RCoAllD' over a newtype body coercion.
depDerivRCoAllD ::
    RCoHas
        AgeSig
        []
        (RCoAllD ModeP (CoRefl (TTm (EMatch Unmatchable))) (KCoRefl KType) (RCoNew (Succ Zero) []))
        (TAll ModeP (TTm (EMatch Unmatchable)) KType (TCon (Succ Zero)))
        (TAll ModeP (TTm (EMatch Unmatchable)) KType (TCon Zero))
depDerivRCoAllD =
    RCAllD
        SKType
        (CRefl (KTm TyMatch Refl))
        (KTm TyMatch Refl)
        (KTm TyMatch Refl)
        (KCRefl WfKType)
        WfKType
        WfKType
        (KCon (LThere LHere))
        (KCon LHere)
        (RCNew (LThere LHere) KArgsNil)

-- | Slice 9b item 4: ordinary lambda congruence 'CLam'.
depDerivCoLam ::
    CoHas
        AgeSig
        []
        (CoLam ModeP TMultMany (CoRefl (TCon Zero)) (CoRefl (TVar Zero)))
        (TTm (ELam ModeP TMultMany (TCon Zero) (EVar Zero)))
        (TTm (ELam ModeP TMultMany (TCon Zero) (adjustLamBody (CoRefl (TCon Zero)) (EVar Zero))))
depDerivCoLam =
    CLam
        KMultMany
        (CRefl (KCon LHere))
        (KCon LHere)
        (KCon LHere)
        (CRefl (KVarO EHere))
        (TyVar EHere)
        (fTyTCon Zero)
        (TyVar EHere)
        (fTyTCon Zero)

-- | Slice 9b item 4: retained lambda congruence 'CLamR' across specified and inferred visibility.
depDerivCoLamR ::
    CoHas
        AgeSig
        []
        (CoLamR ModeP Specified Inferred TMultMany (CoRefl (TCon Zero)) (CoRefl (TVar Zero)))
        (TTm (ELamR ModeP Specified TMultMany (TCon Zero) (EVar Zero)))
        (TTm (ELamR ModeP Inferred TMultMany (TCon Zero) (adjustLamBody (CoRefl (TCon Zero)) (EVar Zero))))
depDerivCoLamR =
    CLamR
        SpecifiedInferred
        KMultMany
        (CRefl (KCon LHere))
        (KCon LHere)
        (KCon LHere)
        (CRefl (KVarR EHere))
        (KCon LHere)
        (TyVarR EHere)
        (KCon LHere)
        (TyVarR EHere)

-- | Slice 9b item 4: type abstraction congruence 'CTLam' with reflexive kind coercion.
depDerivCoTLam ::
    CoHas
        AgeSig
        []
        (CoTLam ModeP (KCoRefl KType) (CoRefl (TTm (EMatch Matchable))))
        (TTm (ETLam ModeP KType (EMatch Matchable)))
        (TTm (ETLam ModeP KType (adjustTLamBody KType (KCoRefl KType) (EMatch Matchable))))
depDerivCoTLam =
    CTLam
        SKType
        (KCRefl WfKType)
        WfKType
        WfKType
        (CRefl (KTm TyMatch Refl))
        KMatchability
        TyMatch
        KMatchability
        TyMatch

-- | Slice 9b item 4: coercion abstraction congruence 'CCoLam' with heterogeneous endpoints and 'DevoidCo'.
depDerivCoCoLam ::
    CoHas
        AgeSig
        []
        (CoCoLam (CoRefl (TCon Zero)) (CoRefl (TPro Zero Zero [] [])) (CoRefl (TPro Zero Zero [] [])))
        (TTm (ECoLam (TCon Zero) (TPro Zero Zero [] []) (ECon Zero Zero [] [] [] [] [])))
        (TTm (ECoLam (TCon Zero) (TPro Zero Zero [] []) (adjustCoLamBody (CoRefl (TCon Zero)) (CoRefl (TPro Zero Zero [] [])) (ECon Zero Zero [] [] [] [] []))))
depDerivCoCoLam =
    CCoLam
        (KCon LHere)
        (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil)
        (KCon LHere)
        (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil)
        (CRefl (KCon LHere))
        (CRefl (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil))
        (CRefl (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil))
        DCRefl
        (KCon LHere)
        (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil)
        (KCon LHere)
        (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil)

-- | Slice 9b item 4: fixpoint congruence 'CFix' with outer cast in 'adjustFixBody'.
depDerivCoFix ::
    CoHas
        AgeSig
        []
        (CoFix (CoRefl (TCon Zero)) (CoRefl (TVar Zero)))
        (TTm (EFix (TCon Zero) (EVar Zero)))
        (TTm (EFix (TCon Zero) (adjustFixBody (CoRefl (TCon Zero)) (EVar Zero))))
depDerivCoFix =
    CFix
        (CRefl (KCon LHere))
        (KCon LHere)
        (KCon LHere)
        (CRefl (KVarO EHere))
        (TyVar EHere)
        (TyVar EHere)

-- | Slice 9b item 4: let congruence 'CLet'.
depDerivCoLet ::
    CoHas
        AgeSig
        []
        (CoLet TMultMany (CoRefl (TCon Zero)) (CoRefl (TPro Zero Zero [] [])) (CoRefl (TVar Zero)))
        (TTm (ELet TMultMany (TCon Zero) (ECon Zero Zero [] [] [] [] []) (EVar Zero)))
        (TTm (ELet TMultMany (TCon Zero) (ECon Zero Zero [] [] [] [] []) (adjustLamBody (CoRefl (TCon Zero)) (EVar Zero))))
depDerivCoLet =
    CLet
        KMultMany
        (CRefl (KCon LHere))
        (KCon LHere)
        (KCon LHere)
        (CRefl (KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil))
        (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil)
        (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil)
        (CRefl (KVarO EHere))
        (TyVar EHere)
        (fTyTCon Zero)
        LetIndexMany
        (TyVar EHere)
        (fTyTCon Zero)
        LetIndexMany

-- | Slice 9b item 4: absurd congruence 'CAbsurd' under an apart nominal assumption.
depDerivCoAbsurd ::
    CoHas
        AgeSig
        [ECoer (TCon Zero) (TCon (Succ Zero))]
        (CoAbsurd (CoRefl (TCon Zero)) (CoVar Zero) (CoVar Zero))
        (TTm (EAbsurd (TCon Zero) (CoVar Zero)))
        (TTm (EAbsurd (TCon Zero) (CoVar Zero)))
depDerivCoAbsurd =
    CAbsurd
        (CRefl (KCon LHere))
        (KCon LHere)
        (KCon LHere)
        (CVar EHere)
        (ApartCon (NeqLt ltZeroSucc))
        (CVar EHere)
        (ApartCon (NeqLt ltZeroSucc))

-- | Slice 9b item 4: congruence lifting through 'EAbsurd' ('LTAbsurd').
depLiftTAbsurd ::
    LiftedCo
        AgeSig
        [ECoer (TCon Zero) (TCon (Succ Zero))]
        (TTm (EAbsurd (TCon Zero) (CoVar Zero)))
        (TTm (EAbsurd (TCon (Succ Zero)) (CoVar Zero)))
depLiftTAbsurd =
    liftCoZero
        ageSig
        [ECoer (TCon Zero) (TCon (Succ Zero))]
        KType
        (TCon Zero)
        (TCon (Succ Zero))
        (CoVar Zero)
        (TTm (EAbsurd (TVar Zero) (CoVar (Succ Zero))))
        (KCon LHere)
        (KCon (LThere LHere))
        (CVar EHere)
        (LTAbsurd (Is (TVar Zero)) (Is (CoVar (Succ Zero))) (KVarT EHere) (CVar (EThere EHere)) (ApartCon (NeqLt ltZeroSucc)) LTVarHit)

-- | Slice 9b item 4: congruence lifting under 'ETLam' ('LTTLam') combined with 'LTAbsurd'.
depLiftTTLam ::
    LiftedCo
        AgeSig
        [ECoer (TCon Zero) (TCon (Succ Zero))]
        (TTm (ETLam ModeP KType (EAbsurd (TCon Zero) (CoVar (Succ Zero)))))
        (TTm (ETLam ModeP KType (EAbsurd (TCon (Succ Zero)) (CoVar (Succ Zero)))))
depLiftTTLam =
    liftCoZero
        ageSig
        [ECoer (TCon Zero) (TCon (Succ Zero))]
        KType
        (TCon Zero)
        (TCon (Succ Zero))
        (CoVar Zero)
        (TTm (ETLam ModeP KType (EAbsurd (TVar (Succ Zero)) (CoVar (Succ (Succ Zero))))))
        (KCon LHere)
        (KCon (LThere LHere))
        (CVar EHere)
        ( LTTLam
            (Is KType)
            (Is (TTm (EAbsurd (TVar (Succ Zero)) (CoVar (Succ (Succ Zero))))))
            (Is (TVar (Succ Zero)))
            WfKType
            fKKType
            (KVarT (EThere EHere))
            (TyAbsurd (CVar (EThere (EThere EHere))) (ApartCon (NeqLt ltZeroSucc)) (KVarT (EThere EHere)))
            (LTAbsurd (Is (TVar (Succ Zero))) (Is (CoVar (Succ (Succ Zero)))) (KVarT (EThere EHere)) (CVar (EThere (EThere EHere))) (ApartCon (NeqLt ltZeroSucc)) LTVarHit)
        )

-- | Compile-time pure-beta derivation of @B = zeta zeta@.
depZetaBRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisZeta) (basisCombTree BC_Zeta_B)) (combPTerm CN_B)
depZetaBRed = zetaBRed

-- | Compile-time pure-beta derivation of @C@ in @kappa@.
depKappaCRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisKappa) (basisCombTree BC_Kappa_C)) (combPTerm CN_C)
depKappaCRed = kappaCRed

-- | Compile-time pure-beta derivation of @W@ in Rosser's @rho@.
depRhoWRed :: PBetaStepsTo (expandBetaTree (basisLeaf BasisRho) (basisCombTree BC_Rho_W)) (combPTerm CN_W)
depRhoWRed = rhoWRed

-- | Compile-time untypability witness for Barker's @iota iota@ in intuitionistic ND.
depIotaIotaUntypable ::
    foreach (b :: Form) ->
    forall (a :: Form).
    HasNDSK [] (basisLeaf BasisIota) (FArr b a) ->
    HasNDSK [] (basisLeaf BasisIota) b ->
    Void
depIotaIotaUntypable = iotaIotaUntypable

-- | Compile-time proof that Tromp's fixed-point combinator @Y_Tromp@ is 25 bits.
depYTrompBitLen ::
    blcBitLen (elimYLam LY)
        :~: Succ
                ( Succ
                    ( Succ
                        ( Succ
                            ( Succ
                                ( Succ
                                    ( Succ
                                        ( Succ
                                            ( Succ
                                                ( Succ
                                                    ( Succ
                                                        ( Succ
                                                            ( Succ
                                                                ( Succ
                                                                    ( Succ
                                                                        ( Succ
                                                                            ( Succ
                                                                                ( Succ
                                                                                    ( Succ
                                                                                        ( Succ
                                                                                            ( Succ
                                                                                                ( Succ
                                                                                                    ( Succ
                                                                                                        ( Succ
                                                                                                            (Succ Zero)
                                                                                                        )
                                                                                                    )
                                                                                                )
                                                                                            )
                                                                                        )
                                                                                    )
                                                                                )
                                                                            )
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
depYTrompBitLen = yTrompBitLen

-- | Compile-time BLC round-trip proof on @Y_Tromp@.
depBLCRoundTripYTromp :: decodeBLC (encodeBLC (elimYLam LY)) :~: Just (elimYLam LY)
depBLCRoundTripYTromp = blcRoundTrip (elimYLam LY) yTrompPure

-- | Slice 10a-2 compile-time check: logical consistency of 'sizedVoidSig' (inductive).
depSizedConsistent ::
    foreach (lvl :: Sz.SLevel) (s :: Sz.ExtSizeExpr) (e :: Sz.SExpr) ->
    Sz.SHasType Sz.sizedVoidSig [] Zero [] lvl e (Sz.STMu Zero s []) ->
    a
depSizedConsistent lvl s e deriv =
    Sz.sizedConsistent
        Sz.sizedVoidSig
        lvl
        Zero
        s
        e
        (Sz.MkWfSizedSig (Sz.WfSDeclsCons (Sz.WfSDecl Sz.WfSConsNil) Sz.WfSDeclsNil))
        LHere
        deriv

-- | Minimal signature containing only an empty coinductive type at index 0.
emptyCoindSig :: Sz.SSig
emptyCoindSig = Sz.MkSDecl Sz.CoinductiveDecl Zero [] : []

-- | Slice 10a-2 compile-time check: coinductive logical consistency.
depSizedConsistentCoind ::
    foreach (lvl :: Sz.SLevel) (s :: Sz.ExtSizeExpr) (e :: Sz.SExpr) ->
    Sz.SHasType emptyCoindSig [] Zero [] lvl e (Sz.STNu Zero s []) ->
    a
depSizedConsistentCoind lvl s e deriv =
    Sz.sizedConsistentCoind
        emptyCoindSig
        lvl
        Zero
        s
        e
        (Sz.MkWfSizedSig (Sz.WfSDeclsCons (Sz.WfSDecl Sz.WfSConsNil) Sz.WfSDeclsNil))
        LHere
        deriv

-- | Slice 10a-2 compile-time check: Agda #1946 contravariant inductive signature is rejected.
depAgda1946Rejected :: Sz.WfSizedSig Sz.agda1946Sig -> a
depAgda1946Rejected = Sz.agda1946Rejected

-- | Slice 10a-2 compile-time check: size evaluation of @SizeUp Size0@.
depSizedEvalUp :: Sz.evalExtSize [] (Sz.EFin (Sz.SizeUp Sz.Size0)) :~: Sz.FinNat (Succ Zero)
depSizedEvalUp = Refl

-- | Slice 10a-2 compile-time check: proof-producing strict-size solver witness.
depSizedCheckLt :: Maybe (Sz.SizeLt [] Sz.Size0 (Sz.EFin (Sz.SizeUp Sz.Size0)))
depSizedCheckLt = Sz.checkSizeLt [] Sz.Size0 (Sz.EFin (Sz.SizeUp Sz.Size0))

-- | Slice 10a-2 compile-time check: necessity counterexample 1 (Wall 1, @Infty <# Infty@).
depBadInftyVoid :: Sz.BadInftyHasType Sz.sizedVoidSig [] Zero [] Sz.badInftyTerm (Sz.STMu Zero Sz.EInfty [])
depBadInftyVoid = Sz.badInftyInhabitsVoid

-- | Slice 10a-2 compile-time check: necessity counterexample 2 (Wall 3, Agda #1946).
depBadAgda1946Void :: Sz.BadAgda1946HasType Sz.sizedVoidSig [] [] Sz.badAgda1946Term (Sz.STMu Zero Sz.EInfty [])
depBadAgda1946Void = Sz.badAgda1946InhabitsVoid

-- | Slice 10a-2 compile-time check: necessity counterexample 3 (Wall 6, symmetric 'SizeSub').
depBadSymSubVoid :: Sz.BadSymHasType Sz.sizedVoidSig [] [] Sz.badSymSubTerm (Sz.STMu Zero Sz.EInfty [])
depBadSymSubVoid = Sz.badSymmetricSubInhabitsVoid

-- | Slice 10b (System DE): closed logical consistency ('DVoid' uninhabited).
depSystemDEConsistent :: DHasType [] SDE.ModeL e DVoid -> Void
depSystemDEConsistent = systemDEConsistent

-- | Slice 10b (System DE): no closed logical proof of @0 ~_L 1@.
depSystemDENoFalseEq :: DHasType [] SDE.ModeL e (DEq SDE.ModeL DZero (DSucc DZero)) -> Void
depSystemDENoFalseEq = noFalseEqL

-- | Slice 10b (System DE): no closed logical proof of @Leaf ~_L Fork Leaf Leaf@.
depSystemDENoFalseTreeEq :: DHasType [] SDE.ModeL e (DEq SDE.ModeL DLeaf (DFork DLeaf DLeaf)) -> Void
depSystemDENoFalseTreeEq = noFalseTreeEqL

-- | Slice 10b (System DE): @Type : Type@ is uninhabited in 'SDE.ModeL'.
depSystemDENoTypeInTypeL :: DHasType [] SDE.ModeL DType DType -> Void
depSystemDENoTypeInTypeL = noTypeInTypeL

-- | Slice 10b (System DE): Variant A stratification rejects @Type0 : Type0@ in 'SDE.ModeL'.
depSystemDENoType0InType0L :: DHasType [] SDE.ModeL DType0 DType0 -> Void
depSystemDENoType0InType0L = noType0InType0L

-- | Slice 10b (System DE): Rank-1 @forall (a : L0). b@ cannot inhabit @Type0@.
depSystemDEImpredRejected :: DHasType [] SDE.ModeL (DAllL0 b) DType0 -> Void
depSystemDEImpredRejected = impredAllL0NotInType0

-- | Slice 10b (System DE): programmatic mode 'SDE.ModeP' retains @Type : Type@.
depSystemDETypeInTypeP :: DHasType [] SDE.ModeP DType DType
depSystemDETypeInTypeP = typeInTypeAllowedP

-- | Slice 10b (System DE): branching tree induction proof @size (mirror t) ~_L size t@.
depSystemDEMirrorSize :: ClosedProof mirrorSizeProofTy
depSystemDEMirrorSize = mirrorSizeProof

-- | Slice 10b (System DE): addition commutativity proof @add m n ~_L add n m@.
depSystemDEAddComm :: ClosedProof addCommTy
depSystemDEAddComm = addCommProof

-- | Slice 10b (System DE): reflecting a programmatic equality from a logical witness.
depSystemDEProgReflLogic :: DNormalizes (DAbs (MkDelta RRel SDE.ModeP) DNat (DAbs (MkDelta RRel SDE.ModeP) DNat (DAbs (MkDelta RRel SDE.ModeL) (DEq SDE.ModeP (DVar (Succ Zero)) (DVar Zero)) (DReify SDE.ModeP (DCoSym (DCoReflect (DVar Zero)))))))
depSystemDEProgReflLogic = logicalWeakNorm progReflLogicTyped

-- | Slice 10b (System DE): Rank-1 Variant A polymorphic identity instantiated at 'DNat'.
depSystemDEIdL0AtNat ::
    DHasType [] SDE.ModeL (DTAppL0 idL0Tm DNat) (DPi (MkDelta RRel SDE.ModeL) DNat DNat)
depSystemDEIdL0AtNat = idL0AtNatTyped

-- | Slice 10b (System DE): call-by-need adequacy witness on @copyTree (Fork Leaf (Fork Leaf Leaf))@.
depSystemDECopyTreeNeed :: DNeedNormalizes (DApp copyTreeTm (MkDelta RRel SDE.ModeL) (DFork DLeaf (DFork DLeaf DLeaf)))
depSystemDECopyTreeNeed = copyTreeNeedNorm

-- | Slice 10b (System DE): mode separation witness (@Type:Type@ in 'SDE.ModeP', stratified in 'SDE.ModeL').
depSystemDEModeSep :: ModeSepWitness
depSystemDEModeSep = typeInTypeModeSeparation

-- | Slice 10b (System DE): progress witness on closed 'natAddTm'.
depSystemDEProgressNatAdd :: DProgress SDE.ModeL natAddTm
depSystemDEProgressNatAdd = progressClosed SDE.ModeL natAddTyped

-- | Slice 10b (System DE): weak normalization witness on closed 'copyTreeTm'.
depSystemDEWeakNormCopyTree :: DNormalizes copyTreeTm
depSystemDEWeakNormCopyTree = logicalWeakNorm copyTreeTyped

-- | Combined call-by-need normalization and graded-usage preservation witness.
data LinearNeedNorm (lsig :: LinSig) (r :: RTerm) (la :: LTy) where
    MkLinearNeedNorm ::
        foreach (ans :: RTerm) (dFin :: UsageCtx) ->
        NeedStepsTo r ans ->
        Answer ans ->
        NeedUsageOk lsig [] ans la dFin ->
        SubCtx dFin [] ->
        LinearNeedNorm lsig r la

-- | Cross-subsystem composition: 'DHCore.Dep.Logical' + 'DHCore.Dep.Linear' over shared 'RTerm' call-by-need.
depLogicalLinearNeedCompose ::
    forall lvl.
    foreach (sig :: Sig) (lsig :: LinSig) (e :: Expr) (a :: Ty) (la :: LTy) ->
    LogicalWfSig sig ->
    LogicalHasType sig [] lvl e a ->
    UsageOk lsig [] e la [] ->
    LinearNeedNorm (eraseLinSig lsig) (eraseTerm e) (eraseLTy la)
depLogicalLinearNeedCompose sig lsig e a _ lws logD linD =
    case eraseUsageOk lsig e linD of
        EraseUsageResult _ nu0 sub0 ->
            case logicalNormalizeNeed sig e a lws logD of
                NeedNormalizes _ _ _ (NeedCompleteResult (Is ans) steps isAns _) ->
                    case needUsagePreserveStar (eraseTerm e) nu0 steps of
                        NeedStepResult d1 nu1 sub1 ->
                            MkLinearNeedNorm ans d1 steps isAns nu1 (subCtxTrans sub1 sub0)

-- | Cross-subsystem composition: 'DHCore.Dep.Sized' + 'DHCore.Dep.Linear' over shared 'RTerm' call-by-need.
depSizedLinearNeedCompose ::
    foreach (sig :: Sz.SSig) (lsig :: LinSig) (lvl :: Sz.SLevel) (e :: Sz.SExpr) (a :: Sz.STy) (la :: LTy) ->
    Sz.WfSizedSig sig ->
    Sz.SHasType sig [] Zero [] lvl e a ->
    NeedUsageOk lsig [] (Sz.eraseSExpr e) la [] ->
    LinearNeedNorm lsig (Sz.eraseSExpr e) la
depSizedLinearNeedCompose sig _ lvl e a _ ws sizedD nu0 =
    case Sz.sizedNormalizeNeed sig lvl e a ws sizedD of
        Sz.MkSNeedNormalizes _ _ _ (NeedCompleteResult (Is ans) steps isAns _) ->
            case needUsagePreserveStar (Sz.eraseSExpr e) nu0 steps of
                NeedStepResult d1 nu1 sub1 ->
                    MkLinearNeedNorm ans d1 steps isAns nu1 sub1

-- | Cross-subsystem composition: 'DHCore.Dep.SystemDE' + 'DHCore.Dep.Linear' over shared 'RTerm' call-by-need.
depSystemDELinearNeedCompose ::
    forall ty.
    foreach (lsig :: LinSig) (e :: DTm) (la :: LTy) ->
    DHasType [] SDE.ModeL e ty ->
    NeedUsageOk lsig [] (eraseToRTerm e) la [] ->
    LinearNeedNorm lsig (eraseToRTerm e) la
depSystemDELinearNeedCompose _ e _ deD nu0 =
    case systemDENeedNorm deD of
        MkDNeedNormalizes _ Refl _ _ _ _ (NeedCompleteResult (Is ans) steps isAns _) ->
            case needUsagePreserveStar (eraseToRTerm e) nu0 steps of
                NeedStepResult d1 nu1 sub1 ->
                    MkLinearNeedNorm ans d1 steps isAns nu1 sub1

-- | Compile-time fuel-free Tait operational strong normalization for a closed System T 'TRec' term.
depSysTNormalizesRec ::
    HaltsNat (BS.TApp (BS.TApp (BS.TApp BS.TRec BS.TZ) (BS.TApp BS.TK BS.TSucc)) (BS.TApp BS.TSucc BS.TZ))
depSysTNormalizesRec =
    sysTNormalizes
        (BS.TApp (BS.TApp (BS.TApp BS.TRec BS.TZ) (BS.TApp BS.TK BS.TSucc)) (BS.TApp BS.TSucc BS.TZ))
        ( HTApp
            (Is BS.TNat)
            ( HTApp
                (Is (BS.TArr BS.TNat (BS.TArr BS.TNat BS.TNat)))
                (HTApp (Is BS.TNat) (HTRec (Is BS.TNat)) HTZ)
                (HTApp (Is (BS.TArr BS.TNat BS.TNat)) (HTK (Is (BS.TArr BS.TNat BS.TNat)) (Is BS.TNat)) HTSucc)
            )
            (HTApp (Is BS.TNat) HTSucc HTZ)
        )

-- | Compile-time type check of Girard-Urciuoli full strong normalization on a closed 'TRec' term.
depSysTStronglyNormalizesRec ::
    SNT (BS.TApp (BS.TApp (BS.TApp BS.TRec BS.TZ) (BS.TApp BS.TK BS.TSucc)) (BS.TApp BS.TSucc BS.TZ))
depSysTStronglyNormalizesRec =
    sysTStronglyNormalizes
        (BS.TApp (BS.TApp (BS.TApp BS.TRec BS.TZ) (BS.TApp BS.TK BS.TSucc)) (BS.TApp BS.TSucc BS.TZ))
        BS.TNat
        ( HTApp
            (Is BS.TNat)
            ( HTApp
                (Is (BS.TArr BS.TNat (BS.TArr BS.TNat BS.TNat)))
                (HTApp (Is BS.TNat) (HTRec (Is BS.TNat)) HTZ)
                (HTApp (Is (BS.TArr BS.TNat BS.TNat)) (HTK (Is (BS.TArr BS.TNat BS.TNat)) (Is BS.TNat)) HTSucc)
            )
            (HTApp (Is BS.TNat) HTSucc HTZ)
        )

-- | Compile-time type check of open combinator strong normalization under simultaneous substitution.
depOpenSysTStronglyNormalizes ::
    SNTOpen (TOApp (TOApp TOK (TOVar Zero)) TOZ)
depOpenSysTStronglyNormalizes =
    openSysTStronglyNormalizes
        [BS.TNat]
        (TOApp (TOApp TOK (TOVar Zero)) TOZ)
        BS.TNat
        ( HTOApp
            (Is BS.TNat)
            (Is BS.TNat)
            (HTOApp (Is BS.TNat) (Is (BS.TArr BS.TNat BS.TNat)) (HTOK (Is BS.TNat) (Is BS.TNat)) (HTOVar (Is BS.TNat) LHere))
            HTOZ
        )

-- | Compile-time type check of the weak-head to full reduction embedding.
depWhnfToFullSteps :: TWhnfStep a b -> FullTSteps a b
depWhnfToFullSteps = whnfStepToFullSteps

-- | Compile-time type check of Layer-1 'compileSystemT' and 'compileSystemTToIota'.
depCompileSystemTType ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalHasType sig [] L0 e ty ->
    SystemTFragment sig [] e ty ->
    Tuple2 (CompiledSysT sig e ty) (Maybe (CompiledIotaResult sig e ty))
depCompileSystemTType sig e ty dl frag =
    (compileSystemT sig e ty dl frag, compileSystemTToIota sig e ty dl frag)

-- | Compile-time type check of Layer-1 'compileSystemTSN'.
depCompileSystemTSNType ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalHasType sig [] L0 e ty ->
    SystemTFragment sig [] e ty ->
    CompiledSN sig e ty
depCompileSystemTSNType = compileSystemTSN

-- | Compile-time type check of Layer-2 'compileSystemTExt' and 'compileSystemTExtToIota'.
depCompileSystemTExtType ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    HasType sig [] e ty ->
    SystemTExtFragment sig [] e ty ->
    Tuple2 (CompiledSysT sig e ty) (Maybe (CompiledIotaResult sig e ty))
depCompileSystemTExtType sig e ty dh frag =
    (compileSystemTExt sig e ty dh frag, compileSystemTExtToIota sig e ty dh frag)

-- | Compile-time type check of Layer-2 'compileSystemTExtSN'.
depCompileSystemTExtSNType ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    HasType sig [] e ty ->
    SystemTExtFragment sig [] e ty ->
    CompiledSN sig e ty
depCompileSystemTExtSNType = compileSystemTExtSN

-- | Logic-agnostic flat DAG LF soundness bridge into declarative 'HasLFType'.
depLFDagToLF ::
    foreach (sig :: LFSig) (dag :: LFDag) (target :: LFFam) ->
    checkLFDag sig dag target :~: True ->
    HasLFType sig [] (unfoldDag dag) target
depLFDagToLF = checkLFDagToLF

-- | Exact bijective-base-2 prefix bit round-trip theorem for every flat 'LFDag'.
depLFDagBitsRoundTrip ::
    foreach (dag :: LFDag) ->
    decodeLFDagBits (encodeLFDagBits dag) :~: Just dag
depLFDagBitsRoundTrip = lfDagBitsRoundTrip

-- | Linear single-pass flat DAG LF reflection into Dependent Core judgments.
depReflectLFDag ::
    foreach (sig :: Sig) (dag :: LFDag) (j :: CoreJudgment) ->
    checkLFDag (coreSig sig) dag (encodeJudgment j) :~: True ->
    ValidCoreJudgment sig j
depReflectLFDag = reflectLFDag

-- | Flat DAG LF reflection corollary for 'HasType'.
depReflectLFDagHasType ::
    foreach (sig :: Sig) (dag :: LFDag) (g :: List Entry) (e :: Expr) (a :: Ty) ->
    checkLFDag (coreSig sig) dag (encodeJudgment (CJHasType g e a)) :~: True ->
    HasType sig g e a
depReflectLFDagHasType = reflectLFDagHasType

-- | Flat DAG LF reflection corollary for 'HasKind'.
depReflectLFDagHasKind ::
    foreach (sig :: Sig) (dag :: LFDag) (g :: List Entry) (t :: Ty) (k :: Kind) ->
    checkLFDag (coreSig sig) dag (encodeJudgment (CJHasKind g t k)) :~: True ->
    HasKind sig g t k
depReflectLFDagHasKind = reflectLFDagHasKind

-- | Flat DAG LF reflection corollary for 'CoHas'.
depReflectLFDagCoHas ::
    foreach (sig :: Sig) (dag :: LFDag) (g :: List Entry) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    checkLFDag (coreSig sig) dag (encodeJudgment (CJCoHas g co t1 t2)) :~: True ->
    CoHas sig g co t1 t2
depReflectLFDagCoHas = reflectLFDagCoHas

-- | Flat DAG LF reflection corollary for 'RCoHas'.
depReflectLFDagRCoHas ::
    foreach (sig :: Sig) (dag :: LFDag) (g :: List Entry) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    checkLFDag (coreSig sig) dag (encodeJudgment (CJRCoHas g rco t1 t2)) :~: True ->
    RCoHas sig g rco t1 t2
depReflectLFDagRCoHas = reflectLFDagRCoHas

-- | Slice 9f Phase 1: directional sub-multiplicity weakening 'TySubMult' via 'SMCoOne'.
depDerivESubMult ::
    HasType
        AgeSig
        []
        (ESubMult (ELam ModeP TMultOne (TCon Zero) (EVar Zero)) (SMCoOne ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon Zero) (TCon Zero)))
        (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon Zero) (TCon Zero))
depDerivESubMult =
    TySubMult
        (TyLam KMultOne (KCon LHere) (TyVar EHere) (fTyTCon Zero))
        (SMOne (KTm TyMatch Refl) KMultMany (KCon LHere) (LiftedResult (KCon LHere)))

-- | Slice 9f Phase 1: 'ESubMult' erases in zero steps to its underlying term.
depEraseESubMultZero ::
    foreach (e :: Expr) (sc :: SubMultCo) ->
    eraseTerm (ESubMult e sc) :~: eraseTerm e
depEraseESubMultZero _ _ = Refl

-- | Slice 9f Phase 1: equational nominal multiplicity projection 'CSelMult'.
depDerivCoSelMult ::
    CoHas
        AgeSig
        []
        (CoSelMult (CoArr ModeP (TTm (EMatch Unmatchable)) (CoRefl TMultOne) (CoRefl (TCon Zero)) (CoRefl (TCon Zero))))
        TMultOne
        TMultOne
depDerivCoSelMult =
    CSelMult
        OrdinaryFun
        OrdinaryFun
        (CArr (KTm TyMatch Refl) (CRefl KMultOne) (CRefl (KCon LHere)) (CRefl (KCon LHere)))

-- | Slice 9f Phase 1: equational representational multiplicity projection 'CSelMultR'.
depDerivCoSelMultR ::
    RCoHas
        AgeSig
        []
        (RCoArr ModeP (TTm (EMatch Unmatchable)) (CoRefl TMultOne) (RCoRefl (TCon Zero)) (RCoNew (Succ Zero) []))
        (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TCon Zero) (TCon (Succ Zero)))
        (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TCon Zero) (TCon Zero)) ->
    CoHas
        AgeSig
        []
        (CoSelMultR (RCoArr ModeP (TTm (EMatch Unmatchable)) (CoRefl TMultOne) (RCoRefl (TCon Zero)) (RCoNew (Succ Zero) [])))
        TMultOne
        TMultOne
depDerivCoSelMultR r = CSelMultR OrdinaryFun OrdinaryFun r

-- | Slice 9f Phase 1: equational multiplicity multiplication congruence 'CMultMul'.
depDerivCoMultMul ::
    CoHas
        AgeSig
        []
        (CoMultMul (CoRefl TMultOne) (CoRefl TMultMany))
        (TMultMul TMultOne TMultMany)
        (TMultMul TMultOne TMultMany)
depDerivCoMultMul = CMultMul (CRefl KMultOne) (CRefl KMultMany)

-- | Slice 9f Phase 1: syntactic bridge round-trip law 'tyToMultMultToTy'.
depTyToMultMultToTy :: foreach (m :: Mult) -> tyToMult (multToTy m) :~: Just m
depTyToMultMultToTy = tyToMultMultToTy

-- | Pass A: GADT 'Apart' constructor branch unreachability.
depSuperoptApartUnreachable ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    HasApartEqSlot slots env ->
    SlotsOk sig [] slots xs kos es env ->
    Void
depSuperoptApartUnreachable = apartBranchUnreachable

-- | Pass A (Guardrail #1): scoped dead-branch lowering is always well-scoped at depth @d@.
depSuperoptDeadBranchScoped :: foreach (d :: Nat) -> varsBelowL d (deadBranchTerm d) :~: True
depSuperoptDeadBranchScoped = deadBranchTermScoped

-- | Pass D1: exact 'BetaStep' joinability for stripping dead refinement coercions from 'ECaseR'.
depSuperoptStripCaseRJoin ::
    foreach (n' :: Nat) (j :: Nat) (args :: List LTerm) (ars :: List Nat) (alts :: List LTerm) (alts' :: List LTerm) (alt :: LTerm) (alt' :: LTerm) ->
    Len alts (Succ n') ->
    Len alts' (Succ n') ->
    Lookup ars j (listLenNat args) ->
    Lookup alts j alt ->
    Lookup alts' j alt' ->
    stripCaseRAlts ars alts :~: Just alts' ->
    Join BetaStep (LApp (appList (scottCon (Succ n') j args) alts) lId) (appList (scottCon (Succ n') j args) alts')
depSuperoptStripCaseRJoin = stripCaseRConJoin

-- | Pass D2: generalized CSE 'applyHoistPlan' backward beta-reduction soundness.
depSuperoptApplyHoistPlanSound ::
    foreach (plan :: HoistPlan) (t :: LTerm) ->
    BetaStepsTo (applyHoistPlan plan t) t
depSuperoptApplyHoistPlanSound = applyHoistPlanSound

-- | Pass D2: generalized CSE 'applyHoistPlan' bit-length monotonicity.
depSuperoptApplyHoistPlanMono ::
    foreach (plan :: HoistPlan) (t :: LTerm) ->
    LE (blcBitLen (applyHoistPlan plan t)) (blcBitLen t)
depSuperoptApplyHoistPlanMono = applyHoistPlanMono

-- | End-to-end BLC superoptimization never increases bit length over standard 'BLC-opt'.
depSuperoptBLCMono ::
    foreach (plan :: HoistPlan) (t :: LTerm) ->
    LE
        (blcBitLen (superoptBLCWithPlan plan t))
        (blcBitLen (hoistDup (optLamIter (Succ (Succ (Succ (Succ Zero)))) (elimYLam t))))
depSuperoptBLCMono = superoptBLCWithPlanMono

-- | End-to-end BLC superoptimization prefix-codec round-trip.
depSuperoptBLCRoundTrip ::
    foreach (plan :: HoistPlan) (t :: LTerm) ->
    NoProbeLam t ->
    decodeBLC (encodeBLC (superoptBLCWithPlan plan t)) :~: Just (superoptBLCWithPlan plan t)
depSuperoptBLCRoundTrip = superoptBLCWithPlanRoundTrip

-- | End-to-end Dependent Core -> superoptimized BLC operational adequacy.
depSuperoptTypedStepsToBLC ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (plan :: HoistPlan) (e :: Expr) (e' :: Expr) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig [] e e' ->
    Join BetaStep (superoptBLCWithPlan plan (rtermToLam sig (eraseTerm e))) (elimYLam (rtermToLam sig (eraseTerm e')))
depSuperoptTypedStepsToBLC = typedStepsToSuperoptBLC

-- | Pass A operational WHNF equivalence for 'Apart'-pruned GADT branches.
depSuperoptPruneDeadCaseEquiv ::
    forall ks cs.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (q :: Ty) (scr :: Expr) (d :: Nat) (ts :: List Ty) (r :: Ty) (alts1 :: List Expr) (alts2 :: List Expr) ->
    HasType sig [] scr (tConApp d ts) ->
    LookupAlg sig d ks cs ->
    PrunedAltsRel cs ts alts1 alts2 ->
    CoreWhnfEquiv sig (ECase q scr r alts1) (ECase q scr r alts2)
depSuperoptPruneDeadCaseEquiv = pruneDeadCaseEquiv

-- | Pass B2 (Guardrail #2): deterministic contextual case reuse WHNF equivalence.
depSuperoptContextualCaseReuseEquiv ::
    foreach (sig :: Sig) (q :: Ty) (e :: Expr) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (r :: Ty) (alts :: List Expr) (alt :: Expr) ->
    StepsTo sig [] e (ECon d i ts ord xs kos es) ->
    FieldsReady ELit ord es ->
    Lookup alts i alt ->
    CoreWhnfEquiv sig (ECase q e r alts) (applyOrd ord alt xs kos es)
depSuperoptContextualCaseReuseEquiv = contextualCaseReuseEquiv

-- | Pass C1 counterexample: scrutinizing a divergent equality proof diverges.
depSuperoptEfixReflDiverges ::
    foreach (v :: Expr) ->
    StepsTo efixReflSig [] efixReflCaseExpr v ->
    Value efixReflSig [] v ->
    Void
depSuperoptEfixReflDiverges = efixReflDiverges

-- | Pass C2 counterexample: scrutinizing a divergent retained index diverges.
depSuperoptKeepBottomDiverges ::
    foreach (v :: Expr) ->
    StepsTo keepBotSig [] keepBotCaseExpr v ->
    Value keepBotSig [] v ->
    Void
depSuperoptKeepBottomDiverges = keepBottomDiverges

-- | Unified Core + Lower + BLC proof-carrying superoptimization entry point.
depSuperoptToBLCWithPlan ::
    forall ty.
    foreach (sig :: Sig) ->
    WfSig sig ->
    Nat ->
    HoistPlan ->
    foreach (e :: Expr) ->
    HasType sig [] e ty ->
    SuperoptBLCResult sig ty
depSuperoptToBLCWithPlan = superoptToBLCWithPlan
