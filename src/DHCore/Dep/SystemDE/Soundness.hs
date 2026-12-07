{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -freduction-depth=2000 #-}

{- | Top-level metatheory, progress, erasure simulation, call-by-need adequacy,
executable fail-closed Variant A @-XLogicalTypes@ checker, flagship verified
programs, and formal necessity counterexamples for Slice 10b (System DE).

Design authority: Yiyun Liu and Stephanie Weirich, "Dependently-Typed
Programming with Logical Equality Reflection" (ICFP 2023, Sections 3--5 and
Appendices A--C), together with Variant A @L0@/@L1@ universe stratification.

See Note [Progress via coercion-value flattening] and
Note [Fail-closed Variant A logical type checker].
-}
module DHCore.Dep.SystemDE.Soundness (
    -- * Mode separation and universe stratification
    typeInTypeAllowedP,
    noTypeInTypeL,
    noType0InType0L,
    noType1InType1L,
    noType1InType0L,
    impredAllL0NotInType0,
    modeSubsumptionClosed,

    -- * Weak normalization, canonical forms, and consistency
    logicalWeakNorm,
    canonicalNatL,
    canonicalTreeL,
    canonicalEqL,
    canonicalPiL,
    canonicalAllL0L,
    systemDEConsistent,
    noFalseEqL,
    noFalseTreeEqL,
    noFalseFunNatEqL,

    -- * Progress for both ModeL and ModeP (ICFP 2023, Theorem 4.16)
    DProgress (..),
    progressClosed,

    -- * Erasure simulation (ICFP 2023, Lemmas 3.8 and 3.9)
    DEStep (..),
    DESteps (..),
    desTrans,
    coStepErasureEq,
    coStepsErasureEq,
    redErasureSim,
    redsErasureSim,

    -- * Runtime RTerm simulation and call-by-need adequacy
    DNeedNormalizes (..),
    coStepEraseToRTerm,
    coStepsEraseToRTerm,
    coValEraseToRValue,
    rSimReds,
    systemDENeedNorm,

    -- * Executable fail-closed Variant A -XLogicalTypes checker
    LFlag (..),
    LTyExpr (..),
    LEqConstraint (..),
    LCon (..),
    LDecl (..),
    LSig,
    CheckError (..),
    CheckResult (..),
    checkLogicalSig (..),
    checkLogicalTy (..),
    sigNatTreeListVec (..),
    sigBypass1OpBad (..),
    sigBypass2BadTheta (..),
    sigBypass3ImpredTheta (..),
    sigBypass4BadOpenFam (..),
    sigOpenFOnly (..),
    sigTrustedBypass (..),
    sigTerminatingBypass (..),
    sigDirectNegMu (..),

    -- * Flagship verified System DE terms
    ClosedProof (..),
    ReflectedMirrorSize (..),
    natAddTm (..),
    natAddTy (..),
    natAddTyped,
    addZeroRTy (..),
    addZeroRProof,
    addSuccRTy (..),
    addSuccRProof,
    addCommTy (..),
    addCommProof,
    treeSizeTm (..),
    treeSizeTy (..),
    treeSizeTyped,
    treeMirrorTm (..),
    treeMirrorTy (..),
    treeMirrorTyped,
    mirrorSizeProofTy (..),
    mirrorSizeProof,
    reflectEqMirrorSize,
    progReflLogicTm (..),
    progReflLogicTy (..),
    progReflLogicTyped,
    idL0Tm (..),
    idL0Ty (..),
    idL0Typed,
    idL0AtNatTyped,
    idL0AtTreeTyped,
    constL0Tm (..),
    constL0Ty (..),
    constL0Typed,
    copyTreeTm (..),
    copyTreeTy (..),
    copyTreeTyped,
    copyTreeNeedNorm,

    -- * Five formal necessity counterexamples
    ModeSepWitness (..),
    unscopedReflectNoFalseEq,
    modePWitnessNoFalseEq,
    typeInTypeModeSeparation,
) where

import DHCore.Arith (LE (..), leSuccR, leTrans)
import DHCore.Dep.EraseThm.CallByNeed.Adequacy (NeedCompleteResult (..), needCompleteDirect)
import DHCore.Dep.EraseThm.Runtime (RTerm (..), shiftRTerm (..), shiftRTerms (..), substRTerm (..), substRTerms (..))
import DHCore.Dep.EraseThm.RuntimeLemmas (shiftShiftRTerm, shiftSubstRTerm, substShiftRTerm, substSubstRTerm)
import DHCore.Dep.EraseThm.Step (RStep (..), RStepsTo, RValue (..))
import DHCore.Dep.Sig (Lookup (..))
import DHCore.Dep.StrictFields (FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax (SlotTag (..))
import DHCore.Dep.SystemDE.LogicalRel (
    DCanonicalAllL0 (..),
    DCanonicalEq (..),
    DCanonicalPi (..),
    DCoWrap (..),
    DDefEqExists (..),
    DNormalizes (..),
    DTmWrap (..),
    SNatComp (..),
    STreeComp (..),
    coOfDefEq,
    coStepsToDefEq,
    logicalCanonicalAllL0,
    logicalCanonicalEq,
    logicalCanonicalNat,
    logicalCanonicalPi,
    logicalCanonicalTree,
    logicalConsistent,
    logicalDefEqSound,
    logicalNormalize,
    natMotStepCo,
    redToDefEq,
    termOfTyping,
    treeMotStepCo,
    typeOfTyping,
 )
import DHCore.Dep.SystemDE.Par (joinsConsistent)
import DHCore.Dep.SystemDE.Syntax (
    DCo (..),
    DCtx,
    DCtxEntry (..),
    DErased (..),
    DTm (..),
    Delta (..),
    Mode (..),
    ModeLe (..),
    Rel (..),
    eraseDTm (..),
    eraseDTmShift,
    eraseDTmSubst,
    eraseDTmSubst2,
    eraseToRTerm (..),
    eraseToRTermShift,
    eraseToRTermSubst,
    meetCtxRelIdem,
    shiftDCo (..),
    shiftDErased (..),
    shiftDTm (..),
    substDEVar (..),
    substDErased (..),
    substDErased2 (..),
    substDTm (..),
    substDTm2 (..),
    substShiftDTm,
 )
import DHCore.Dep.SystemDE.Typing (
    DABeta (..),
    DCHasType (..),
    DCoStep (..),
    DCoSteps (..),
    DCoValue (..),
    DCtxIns (..),
    DCtxOk (..),
    DDefEq (..),
    DHasType (..),
    DIsDomL0 (..),
    DIsPolyBody (..),
    DIsTypeAt (..),
    DRed (..),
    DReds (..),
    DValue (..),
    LookupDCtx (..),
    NatStepCod,
    coRedsTrans,
    ctxOkMeetRel,
    noType0InType0L,
    noType1InType1L,
    noTypeInTypeL,
    preserveABeta,
    preserveCoReds,
    preserveRed,
    rebindCo (..),
    subModeTyping,
    substTypingZero,
    treeStepTy (..),
    typingCtxOk,
    weakenTyping,
 )
import DHCore.Type (shiftVar (..), thick (..))
import Data.Bool.Dependent (Bool (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

leRefl :: foreach (n :: Nat) -> LE n n
leRefl Zero = LEZero
leRefl (Succ n) = LESucc (leRefl n)

--------------------------------------------------------------------------------
-- Section 1: Mode separation and universe stratification
--------------------------------------------------------------------------------

-- | Programmatic mode admits @Type : Type@ (ICFP 2023, Figure 2).
typeInTypeAllowedP :: DHasType [] ModeP DType DType
typeInTypeAllowedP = T_TypeP CtxNil

-- | Variant A stratification: @Type1@ cannot inhabit @Type0@.
noType1InType0L :: DHasType [] ModeL DType1 DType0 -> Void
noType1InType0L d = case d of {}

-- | Variant A predicativity: Rank-1 @forall (a : L0). b@ lives in @Type1@, never in @Type0@.
impredAllL0NotInType0 :: DHasType [] ModeL (DAllL0 b) DType0 -> Void
impredAllL0NotInType0 d = case d of {}

-- | Every closed logical term embeds into programmatic mode.
modeSubsumptionClosed :: DHasType [] ModeL a ty -> DHasType [] ModeP a ty
modeSubsumptionClosed = subModeTyping ModeLeLP

--------------------------------------------------------------------------------
-- Section 2: Weak normalization, canonical forms, and consistency
--------------------------------------------------------------------------------

-- | Weak normalization for closed logical terms (ICFP 2023, Corollary 4.15).
logicalWeakNorm :: DHasType [] ModeL e ty -> DNormalizes e
logicalWeakNorm = logicalNormalize

-- | Canonical forms for closed logical natural numbers.
canonicalNatL :: DHasType [] ModeL e DNat -> SNatComp e
canonicalNatL = logicalCanonicalNat

-- | Canonical forms for closed logical binary trees.
canonicalTreeL :: DHasType [] ModeL e DTree -> STreeComp e
canonicalTreeL = logicalCanonicalTree

-- | Canonical forms for closed logical equality proofs.
canonicalEqL :: DHasType [] ModeL e (DEq m a b) -> DCanonicalEq m a b e
canonicalEqL = logicalCanonicalEq

-- | Canonical forms for closed logical functions.
canonicalPiL :: DHasType [] ModeL e (DPi (MkDelta r m0) a b) -> DCanonicalPi r m0 a b e
canonicalPiL = logicalCanonicalPi

-- | Canonical forms for closed logical Rank-1 polymorphic functions.
canonicalAllL0L :: DHasType [] ModeL e (DAllL0 b) -> DCanonicalAllL0 b e
canonicalAllL0L = logicalCanonicalAllL0

-- | Logical consistency: @Void@ is uninhabited in 'ModeL'.
systemDEConsistent :: DHasType [] ModeL e DVoid -> Void
systemDEConsistent = logicalConsistent

-- | No closed logical term proves @0 ~ Succ n@ at either mode.
noFalseEqL :: DHasType [] ModeL e (DEq m DZero (DSucc n)) -> Void
noFalseEqL d = case logicalCanonicalEq d of
    MkDCanonicalEq _ _ _ j -> case joinsConsistent j Refl Refl of {}

-- | No closed logical term proves @Leaf ~ Fork l r@ at either mode.
noFalseTreeEqL :: DHasType [] ModeL e (DEq m DLeaf (DFork l r)) -> Void
noFalseTreeEqL d = case logicalCanonicalEq d of
    MkDCanonicalEq _ _ _ j -> case joinsConsistent j Refl Refl of {}

-- | No closed logical term proves @Nat ~ (Pi x:a. b)@ at either mode.
noFalseFunNatEqL :: DHasType [] ModeL e (DEq m DNat (DPi d a b)) -> Void
noFalseFunNatEqL d = case logicalCanonicalEq d of
    MkDCanonicalEq _ _ _ j -> case joinsConsistent j Refl Refl of {}

--------------------------------------------------------------------------------
-- Section 3: Progress for both ModeL and ModeP (ICFP 2023, Theorem 4.16)
--------------------------------------------------------------------------------

{- Note [Progress via coercion-value flattening]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every closed coercion-wrapped value 'DCoValue' flattens by structural recursion
into either a bare value 'DValue' or a single cast around a bare value via
'CR_ConvCong' and 'CR_Combine'. Because 'logicalDefEqSound' holds at both
'ModeL' and 'ModeP', 'joinsConsistent' refutes every mismatched bare value and
recovers the exact 'DCoSteps' needed by 'R_AppAbs', 'R_TAppL0Beta',
'R_IndZero', 'R_IndSucc', 'R_TreeIndLeaf', and 'R_TreeIndFork'.
-}

-- | Progress outcome for a closed term at mode @m@.
data DProgress (m :: Mode) (a :: DTm) where
    ProgVal :: DCoValue a -> DProgress m a
    ProgStep :: forall m a b. DTmWrap b -> DRed [] m a b -> DProgress m a

coStepsConvCongAny ::
    forall g m a b co.
    foreach (co' :: DCo) ->
    co' :~: co ->
    DCoSteps g m a b ->
    DCoSteps g m (DConv a co) (DConv b co)
coStepsConvCongAny _ Refl CRs_Refl = CRs_Refl
coStepsConvCongAny co' Refl (CRs_Step mid st rest) =
    CRs_Step (DConv mid co') (CR_ConvCong st) (coStepsConvCongAny co' Refl rest)

data FlatCoVal (m :: Mode) (ty :: DTm) (v :: DTm) where
    FCV_Val :: DValue v -> DHasType [] m v ty -> FlatCoVal m ty v
    FCV_Single ::
        forall m ty v v0 ty0 co.
        DTmWrap v0 ->
        DValue v0 ->
        DHasType [] m v0 ty0 ->
        DDefEq [] [] m co ty0 ty ->
        DCoSteps [] m v (DConv v0 co) ->
        FlatCoVal m ty v

flattenCoVal :: DCoValue v -> DHasType [] m v ty -> FlatCoVal m ty v
flattenCoVal (CV_Val val) d = FCV_Val val d
flattenCoVal (CV_Cast cv0) (T_Conv d0 _ dco) =
    case flattenCoVal cv0 d0 of
        FCV_Val val0 d0' -> case termOfTyping d0' of
            MkDTmWrap v0 -> FCV_Single (MkDTmWrap v0) val0 d0' dco CRs_Refl
        FCV_Single (MkDTmWrap v0) val0 d00 dco1 cs1 ->
            case coOfDefEq dco1 of
                MkDCoWrap co1 -> case coOfDefEq dco of
                    MkDCoWrap co2 ->
                        FCV_Single
                            (MkDTmWrap v0)
                            val0
                            d00
                            (E_Trans dco1 dco)
                            (coRedsTrans (coStepsConvCongAny co2 Refl cs1) (CRs_Step (DConv v0 (DCoTrans co1 co2)) CR_Combine CRs_Refl))

data UnwrappedPi (m :: Mode) (r :: Rel) (m0 :: Mode) (a :: DTm) (b :: DTm) (v :: DTm) where
    MkUnwrappedPi ::
        forall m r m0 a b v ty body.
        DTmWrap ty ->
        DTmWrap body ->
        DCoSteps [] m v (DAbs (MkDelta r m0) ty body) ->
        UnwrappedPi m r m0 a b v

unwrapCoValPi ::
    foreach (m :: Mode) ->
    DCoValue v ->
    DHasType [] m v (DPi (MkDelta r m0) a b) ->
    UnwrappedPi m r m0 a b v
unwrapCoValPi m cv d = case flattenCoVal cv d of
    FCV_Val val d0 -> case val of
        V_Abs -> case d0 of
            T_Abs _ _ ty _ body -> case termOfTyping body of
                MkDTmWrap bTm -> MkUnwrappedPi (MkDTmWrap ty) (MkDTmWrap bTm) CRs_Refl
        V_Type -> case d0 of {}
        V_Type0 -> case d0 of {}
        V_Type1 -> case d0 of {}
        V_Pi -> case d0 of {}
        V_AllL0 -> case d0 of {}
        V_TLamL0 -> case d0 of {}
        V_Eq -> case d0 of {}
        V_Reify -> case d0 of {}
        V_Void -> case d0 of {}
        V_Nat -> case d0 of {}
        V_Zero -> case d0 of {}
        V_Succ -> case d0 of {}
        V_Tree -> case d0 of {}
        V_Leaf -> case d0 of {}
        V_Fork -> case d0 of {}
    FCV_Single _ val0 d00 dco cs ->
        case logicalDefEqSound dco of
            j -> case val0 of
                V_Abs -> case d00 of
                    T_Abs r1 m1 ty1 _ body1 -> case joinsConsistent j Refl Refl of
                        Refl -> case typeOfTyping d of
                            MkDTmWrap (DPi _ ty2 b2) -> case typeOfTyping d00 of
                                MkDTmWrap (DPi _ _ b1) -> case termOfTyping body1 of
                                    MkDTmWrap a1 -> case coOfDefEq dco of
                                        MkDCoWrap co ->
                                            case preserveCoReds [] d cs of
                                                dConvAbs ->
                                                    case CR_AbsPush r1 m1 m co ty1 ty2 b1 b2 a1 dConvAbs ModeLeRefl dco of
                                                        crPush ->
                                                            MkUnwrappedPi
                                                                (MkDTmWrap ty2)
                                                                (MkDTmWrap (DConv (substDTm Zero (DConv (DVar Zero) (DCoSym (shiftDCo Zero (DCoPiFst m co)))) (shiftDTm (Succ Zero) a1)) (rebindCo co m (DCoPiFst m co))))
                                                                (coRedsTrans cs (CRs_Step (DAbs (MkDelta r1 m1) ty2 (DConv (substDTm Zero (DConv (DVar Zero) (DCoSym (shiftDCo Zero (DCoPiFst m co)))) (shiftDTm (Succ Zero) a1)) (rebindCo co m (DCoPiFst m co)))) crPush CRs_Refl))
                V_Type -> case d00 of
                    T_TypeP _ -> case joinsConsistent j Refl Refl of {}
                V_Type0 -> case d00 of
                    T_Type0 _ -> case joinsConsistent j Refl Refl of {}
                V_Type1 -> case d00 of {}
                V_Pi -> case d00 of
                    T_PiL0 _ _ _ _ _ -> case joinsConsistent j Refl Refl of {}
                    T_PiP _ _ _ _ _ -> case joinsConsistent j Refl Refl of {}
                V_AllL0 -> case d00 of
                    T_AllL0 _ -> case joinsConsistent j Refl Refl of {}
                V_TLamL0 -> case d00 of
                    T_TLamL0 _ _ -> case joinsConsistent j Refl Refl of {}
                V_Eq -> case d00 of
                    T_Eq _ _ _ -> case joinsConsistent j Refl Refl of {}
                V_Reify -> case d00 of
                    T_Reify _ _ _ -> case joinsConsistent j Refl Refl of {}
                V_Void -> case d00 of
                    T_Void _ -> case joinsConsistent j Refl Refl of {}
                V_Nat -> case d00 of
                    T_Nat _ -> case joinsConsistent j Refl Refl of {}
                V_Zero -> case d00 of
                    T_Zero _ -> case joinsConsistent j Refl Refl of {}
                V_Succ -> case d00 of
                    T_Succ _ -> case joinsConsistent j Refl Refl of {}
                V_Tree -> case d00 of
                    T_Tree _ -> case joinsConsistent j Refl Refl of {}
                V_Leaf -> case d00 of
                    T_Leaf _ -> case joinsConsistent j Refl Refl of {}
                V_Fork -> case d00 of
                    T_Fork _ _ -> case joinsConsistent j Refl Refl of {}

data UnwrappedAllL0 (m :: Mode) (b :: DTm) (v :: DTm) where
    MkUnwrappedAllL0 ::
        forall m b v body.
        DTmWrap body ->
        DCoSteps [] m v (DTLamL0 body) ->
        UnwrappedAllL0 m b v

unwrapCoValAllL0 ::
    DCoValue v ->
    DHasType [] m v (DAllL0 b) ->
    UnwrappedAllL0 m b v
unwrapCoValAllL0 cv d = case flattenCoVal cv d of
    FCV_Val val d0 -> case val of
        V_TLamL0 -> case d0 of
            T_TLamL0 _ body -> case termOfTyping body of
                MkDTmWrap bTm -> MkUnwrappedAllL0 (MkDTmWrap bTm) CRs_Refl
        V_Type -> case d0 of {}
        V_Type0 -> case d0 of {}
        V_Type1 -> case d0 of {}
        V_Pi -> case d0 of {}
        V_Abs -> case d0 of {}
        V_AllL0 -> case d0 of {}
        V_Eq -> case d0 of {}
        V_Reify -> case d0 of {}
        V_Void -> case d0 of {}
        V_Nat -> case d0 of {}
        V_Zero -> case d0 of {}
        V_Succ -> case d0 of {}
        V_Tree -> case d0 of {}
        V_Leaf -> case d0 of {}
        V_Fork -> case d0 of {}
    FCV_Single _ val0 d00 dco cs ->
        case logicalDefEqSound dco of
            j -> case val0 of
                V_TLamL0 -> case d00 of
                    T_TLamL0 _ body1 -> case typeOfTyping d of
                        MkDTmWrap (DAllL0 ty2) -> case typeOfTyping d00 of
                            MkDTmWrap (DAllL0 ty1) -> case termOfTyping body1 of
                                MkDTmWrap b1 -> case coOfDefEq dco of
                                    MkDCoWrap co ->
                                        case preserveCoReds [] d cs of
                                            dConvTLam ->
                                                case CR_TLamL0Push co ty1 ty2 dConvTLam ModeLeRefl dco of
                                                    crPush ->
                                                        MkUnwrappedAllL0
                                                            (MkDTmWrap (DConv b1 (DCoAllL0Inst (shiftDCo Zero co) (DVar Zero))))
                                                            (coRedsTrans cs (CRs_Step (DTLamL0 (DConv b1 (DCoAllL0Inst (shiftDCo Zero co) (DVar Zero)))) crPush CRs_Refl))
                V_Type -> case d00 of
                    T_TypeP _ -> case joinsConsistent j Refl Refl of {}
                V_Type0 -> case d00 of
                    T_Type0 _ -> case joinsConsistent j Refl Refl of {}
                V_Type1 -> case d00 of {}
                V_Pi -> case d00 of
                    T_PiL0 _ _ _ _ _ -> case joinsConsistent j Refl Refl of {}
                    T_PiP _ _ _ _ _ -> case joinsConsistent j Refl Refl of {}
                V_Abs -> case d00 of
                    T_Abs _ _ _ _ _ -> case joinsConsistent j Refl Refl of {}
                V_AllL0 -> case d00 of
                    T_AllL0 _ -> case joinsConsistent j Refl Refl of {}
                V_Eq -> case d00 of
                    T_Eq _ _ _ -> case joinsConsistent j Refl Refl of {}
                V_Reify -> case d00 of
                    T_Reify _ _ _ -> case joinsConsistent j Refl Refl of {}
                V_Void -> case d00 of
                    T_Void _ -> case joinsConsistent j Refl Refl of {}
                V_Nat -> case d00 of
                    T_Nat _ -> case joinsConsistent j Refl Refl of {}
                V_Zero -> case d00 of
                    T_Zero _ -> case joinsConsistent j Refl Refl of {}
                V_Succ -> case d00 of
                    T_Succ _ -> case joinsConsistent j Refl Refl of {}
                V_Tree -> case d00 of
                    T_Tree _ -> case joinsConsistent j Refl Refl of {}
                V_Leaf -> case d00 of
                    T_Leaf _ -> case joinsConsistent j Refl Refl of {}
                V_Fork -> case d00 of
                    T_Fork _ _ -> case joinsConsistent j Refl Refl of {}

data UnwrappedNat (v :: DTm) where
    UN_Zero :: DCoSteps [] ModeL v DZero -> UnwrappedNat v
    UN_Succ :: forall v n. DTmWrap n -> DHasType [] ModeL n DNat -> DCoSteps [] ModeL v (DSucc n) -> UnwrappedNat v

unwrapCoValNat ::
    DCoValue v ->
    DHasType [] ModeL v DNat ->
    UnwrappedNat v
unwrapCoValNat cv d = case flattenCoVal cv d of
    FCV_Val val d0 -> case val of
        V_Zero -> UN_Zero CRs_Refl
        V_Succ -> case d0 of
            T_Succ dn -> case termOfTyping dn of
                MkDTmWrap n -> UN_Succ (MkDTmWrap n) dn CRs_Refl
        V_Type -> case d0 of {}
        V_Type0 -> case d0 of {}
        V_Type1 -> case d0 of {}
        V_Pi -> case d0 of {}
        V_Abs -> case d0 of {}
        V_AllL0 -> case d0 of {}
        V_TLamL0 -> case d0 of {}
        V_Eq -> case d0 of {}
        V_Reify -> case d0 of {}
        V_Void -> case d0 of {}
        V_Nat -> case d0 of {}
        V_Tree -> case d0 of {}
        V_Leaf -> case d0 of {}
        V_Fork -> case d0 of {}
    FCV_Single _ val0 d00 dco cs ->
        case logicalDefEqSound dco of
            j -> case val0 of
                V_Zero -> case d00 of
                    T_Zero _ -> UN_Zero (coRedsTrans cs (CRs_Step DZero (CR_ConvRefl dco) CRs_Refl))
                V_Succ -> case d00 of
                    T_Succ dn -> case termOfTyping dn of
                        MkDTmWrap n -> UN_Succ (MkDTmWrap n) dn (coRedsTrans cs (CRs_Step (DSucc n) (CR_ConvRefl dco) CRs_Refl))
                V_Type -> case d00 of {}
                V_Type0 -> case d00 of
                    T_Type0 _ -> case joinsConsistent j Refl Refl of {}
                V_Type1 -> case d00 of {}
                V_Pi -> case d00 of
                    T_PiL0 _ _ _ _ _ -> case joinsConsistent j Refl Refl of {}
                V_Abs -> case d00 of
                    T_Abs _ _ _ _ _ -> case joinsConsistent j Refl Refl of {}
                V_AllL0 -> case d00 of
                    T_AllL0 _ -> case joinsConsistent j Refl Refl of {}
                V_TLamL0 -> case d00 of
                    T_TLamL0 _ _ -> case joinsConsistent j Refl Refl of {}
                V_Eq -> case d00 of
                    T_Eq _ _ _ -> case joinsConsistent j Refl Refl of {}
                V_Reify -> case d00 of
                    T_Reify _ _ _ -> case joinsConsistent j Refl Refl of {}
                V_Void -> case d00 of
                    T_Void _ -> case joinsConsistent j Refl Refl of {}
                V_Nat -> case d00 of
                    T_Nat _ -> case joinsConsistent j Refl Refl of {}
                V_Tree -> case d00 of
                    T_Tree _ -> case joinsConsistent j Refl Refl of {}
                V_Leaf -> case d00 of
                    T_Leaf _ -> case joinsConsistent j Refl Refl of {}
                V_Fork -> case d00 of
                    T_Fork _ _ -> case joinsConsistent j Refl Refl of {}

data UnwrappedTree (v :: DTm) where
    UT_Leaf :: DCoSteps [] ModeL v DLeaf -> UnwrappedTree v
    UT_Fork ::
        forall v l r.
        DTmWrap l ->
        DTmWrap r ->
        DHasType [] ModeL l DTree ->
        DHasType [] ModeL r DTree ->
        DCoSteps [] ModeL v (DFork l r) ->
        UnwrappedTree v

unwrapCoValTree ::
    DCoValue v ->
    DHasType [] ModeL v DTree ->
    UnwrappedTree v
unwrapCoValTree cv d = case flattenCoVal cv d of
    FCV_Val val d0 -> case val of
        V_Leaf -> UT_Leaf CRs_Refl
        V_Fork -> case d0 of
            T_Fork dl dr -> case termOfTyping dl of
                MkDTmWrap l -> case termOfTyping dr of
                    MkDTmWrap r -> UT_Fork (MkDTmWrap l) (MkDTmWrap r) dl dr CRs_Refl
        V_Type -> case d0 of {}
        V_Type0 -> case d0 of {}
        V_Type1 -> case d0 of {}
        V_Pi -> case d0 of {}
        V_Abs -> case d0 of {}
        V_AllL0 -> case d0 of {}
        V_TLamL0 -> case d0 of {}
        V_Eq -> case d0 of {}
        V_Reify -> case d0 of {}
        V_Void -> case d0 of {}
        V_Nat -> case d0 of {}
        V_Zero -> case d0 of {}
        V_Succ -> case d0 of {}
        V_Tree -> case d0 of {}
    FCV_Single _ val0 d00 dco cs ->
        case logicalDefEqSound dco of
            j -> case val0 of
                V_Leaf -> case d00 of
                    T_Leaf _ -> UT_Leaf (coRedsTrans cs (CRs_Step DLeaf (CR_ConvRefl dco) CRs_Refl))
                V_Fork -> case d00 of
                    T_Fork dl dr -> case termOfTyping dl of
                        MkDTmWrap l -> case termOfTyping dr of
                            MkDTmWrap r -> UT_Fork (MkDTmWrap l) (MkDTmWrap r) dl dr (coRedsTrans cs (CRs_Step (DFork l r) (CR_ConvRefl dco) CRs_Refl))
                V_Type -> case d00 of {}
                V_Type0 -> case d00 of
                    T_Type0 _ -> case joinsConsistent j Refl Refl of {}
                V_Type1 -> case d00 of {}
                V_Pi -> case d00 of
                    T_PiL0 _ _ _ _ _ -> case joinsConsistent j Refl Refl of {}
                V_Abs -> case d00 of
                    T_Abs _ _ _ _ _ -> case joinsConsistent j Refl Refl of {}
                V_AllL0 -> case d00 of
                    T_AllL0 _ -> case joinsConsistent j Refl Refl of {}
                V_TLamL0 -> case d00 of
                    T_TLamL0 _ _ -> case joinsConsistent j Refl Refl of {}
                V_Eq -> case d00 of
                    T_Eq _ _ _ -> case joinsConsistent j Refl Refl of {}
                V_Reify -> case d00 of
                    T_Reify _ _ _ -> case joinsConsistent j Refl Refl of {}
                V_Void -> case d00 of
                    T_Void _ -> case joinsConsistent j Refl Refl of {}
                V_Nat -> case d00 of
                    T_Nat _ -> case joinsConsistent j Refl Refl of {}
                V_Zero -> case d00 of
                    T_Zero _ -> case joinsConsistent j Refl Refl of {}
                V_Succ -> case d00 of
                    T_Succ _ -> case joinsConsistent j Refl Refl of {}
                V_Tree -> case d00 of
                    T_Tree _ -> case joinsConsistent j Refl Refl of {}

-- | Progress for closed System DE terms at both 'ModeL' and 'ModeP' (ICFP 2023, Theorem 4.16).
progressClosed ::
    foreach (m :: Mode) ->
    DHasType [] m a ty ->
    DProgress m a
progressClosed _ (T_Var _ _ _ lk) = case lk of {}
progressClosed _ (T_TypeP _) = ProgVal (CV_Val V_Type)
progressClosed _ (T_Type0 _) = ProgVal (CV_Val V_Type0)
progressClosed _ (T_PiL0 _ _ _ _ _) = ProgVal (CV_Val V_Pi)
progressClosed _ (T_PiP _ _ _ _ _) = ProgVal (CV_Val V_Pi)
progressClosed _ (T_Abs _ _ _ _ _) = ProgVal (CV_Val V_Abs)
progressClosed m (T_App r0 m0 arg _ df _) = case progressClosed m df of
    ProgStep (MkDTmWrap f') rStep -> ProgStep (MkDTmWrap (DApp f' (MkDelta r0 m0) arg)) (R_App rStep)
    ProgVal cv -> case unwrapCoValPi m cv df of
        MkUnwrappedPi _ (MkDTmWrap body) cs ->
            ProgStep (MkDTmWrap (substDTm Zero arg body)) (R_AppAbs r0 m0 arg body cv cs)
progressClosed _ (T_AllL0 _) = ProgVal (CV_Val V_AllL0)
progressClosed _ (T_TLamL0 _ _) = ProgVal (CV_Val V_TLamL0)
progressClosed m (T_TAppL0 tA _ df _) = case progressClosed m df of
    ProgStep (MkDTmWrap f') rStep -> ProgStep (MkDTmWrap (DTAppL0 f' tA)) (R_TAppL0 rStep)
    ProgVal cv -> case unwrapCoValAllL0 cv df of
        MkUnwrappedAllL0 (MkDTmWrap body) cs ->
            ProgStep (MkDTmWrap (substDTm Zero tA body)) (R_TAppL0Beta tA body cv cs)
progressClosed _ (T_Eq _ _ _) = ProgVal (CV_Val V_Eq)
progressClosed _ (T_Reify _ _ _) = ProgVal (CV_Val V_Reify)
progressClosed m (T_Conv d _ dco) = case progressClosed m d of
    ProgVal cv -> ProgVal (CV_Cast cv)
    ProgStep (MkDTmWrap a') rStep -> case coOfDefEq dco of
        MkDCoWrap co -> ProgStep (MkDTmWrap (DConv a' co)) (R_Conv rStep)
progressClosed _ (T_Void _) = ProgVal (CV_Val V_Void)
progressClosed _ (T_Nat _) = ProgVal (CV_Val V_Nat)
progressClosed _ (T_Zero _) = ProgVal (CV_Val V_Zero)
progressClosed _ (T_Succ _) = ProgVal (CV_Val V_Succ)
progressClosed _ dInd@(T_Ind a1 motBody le dMot d1 d2 d3) =
    case termOfTyping d2 of
        MkDTmWrap a2 -> case termOfTyping d3 of
            MkDTmWrap a3 -> case progressClosed ModeL d1 of
                ProgStep (MkDTmWrap b1) rStep ->
                    case preserveRed [] d1 rStep of
                        db1 -> case redToDefEq [] rStep d1 of
                            MkDDefEqExists _ eq1 ->
                                case natMotStepCo [] b1 a1 motBody Refl Refl Refl Refl le dMot (E_Sym eq1) db1 d1 of
                                    MkDDefEqExists co eqMot ->
                                        case T_Ind b1 motBody le dMot db1 d2 d3 of
                                            dIndB ->
                                                ProgStep
                                                    (MkDTmWrap (DConv (DInd b1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) co))
                                                    (R_Ind rStep dInd dIndB eqMot)
                ProgVal cv -> case unwrapCoValNat cv d1 of
                    UN_Zero cs ->
                        case coStepsToDefEq [] cs d1 of
                            MkDDefEqExists _ eq1 ->
                                case T_Zero CtxNil of
                                    dZ -> case natMotStepCo [] DZero a1 motBody Refl Refl Refl Refl le dMot (E_Sym eq1) dZ d1 of
                                        MkDDefEqExists co eqMot ->
                                            case T_Ind DZero motBody le dMot dZ d2 d3 of
                                                dIndZ -> ProgStep (MkDTmWrap (DConv a2 co)) (R_IndZero cv cs dInd dIndZ eqMot)
                    UN_Succ (MkDTmWrap n) dn cs ->
                        case coStepsToDefEq [] cs d1 of
                            MkDDefEqExists _ eq1 ->
                                case T_Succ dn of
                                    dS -> case natMotStepCo [] (DSucc n) a1 motBody Refl Refl Refl Refl le dMot (E_Sym eq1) dS d1 of
                                        MkDDefEqExists co eqMot ->
                                            case T_Ind (DSucc n) motBody le dMot dS d2 d3 of
                                                dIndS ->
                                                    ProgStep
                                                        (MkDTmWrap (DConv (DApp (substDTm Zero n a3) (MkDelta RRel ModeL) (DInd n a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody))) co))
                                                        (R_IndSucc n a2 a3 cv cs dInd dIndS eqMot)
progressClosed _ (T_Tree _) = ProgVal (CV_Val V_Tree)
progressClosed _ (T_Leaf _) = ProgVal (CV_Val V_Leaf)
progressClosed _ (T_Fork _ _) = ProgVal (CV_Val V_Fork)
progressClosed _ dTInd@(T_TreeInd t motBody le dMot dt db ds) =
    case termOfTyping db of
        MkDTmWrap b -> case termOfTyping ds of
            MkDTmWrap step -> case progressClosed ModeL dt of
                ProgStep (MkDTmWrap t') rStep ->
                    case preserveRed [] dt rStep of
                        dt' -> case redToDefEq [] rStep dt of
                            MkDDefEqExists _ eq1 ->
                                case treeMotStepCo [] t' t motBody Refl Refl Refl Refl le dMot (E_Sym eq1) dt' dt of
                                    MkDDefEqExists co eqMot ->
                                        case T_TreeInd t' motBody le dMot dt' db ds of
                                            dTInd' ->
                                                ProgStep
                                                    (MkDTmWrap (DConv (DTreeInd t' b step (DPi (MkDelta RRel ModeL) DTree motBody)) co))
                                                    (R_TreeInd rStep dTInd dTInd' eqMot)
                ProgVal cv -> case unwrapCoValTree cv dt of
                    UT_Leaf cs ->
                        case coStepsToDefEq [] cs dt of
                            MkDDefEqExists _ eq1 ->
                                case T_Leaf CtxNil of
                                    dL -> case treeMotStepCo [] DLeaf t motBody Refl Refl Refl Refl le dMot (E_Sym eq1) dL dt of
                                        MkDDefEqExists co eqMot ->
                                            case T_TreeInd DLeaf motBody le dMot dL db ds of
                                                dTIndL -> ProgStep (MkDTmWrap (DConv b co)) (R_TreeIndLeaf cv cs dTInd dTIndL eqMot)
                    UT_Fork (MkDTmWrap l) (MkDTmWrap r) dl dr cs ->
                        case coStepsToDefEq [] cs dt of
                            MkDDefEqExists _ eq1 ->
                                case T_Fork dl dr of
                                    dF -> case treeMotStepCo [] (DFork l r) t motBody Refl Refl Refl Refl le dMot (E_Sym eq1) dF dt of
                                        MkDDefEqExists co eqMot ->
                                            case T_TreeInd (DFork l r) motBody le dMot dF db ds of
                                                dTIndF ->
                                                    ProgStep
                                                        (MkDTmWrap (DConv (DApp (DApp (substDTm2 l r step) (MkDelta RRel ModeL) (DTreeInd l b step (DPi (MkDelta RRel ModeL) DTree motBody))) (MkDelta RRel ModeL) (DTreeInd r b step (DPi (MkDelta RRel ModeL) DTree motBody))) co))
                                                        (R_TreeIndFork l r b step cv cs dTInd dTIndF eqMot)

--------------------------------------------------------------------------------
-- Section 4: Erasure simulation (ICFP 2023, Lemmas 3.8 & 3.9) and Call-by-Need
--------------------------------------------------------------------------------

-- | Small-step operational semantics on erased terms 'DErased'.
data DEStep (a :: DErased) (b :: DErased) where
    DES_Beta :: DEStep (DEApp (DEAbs body) arg) (substDErased Zero arg body)
    DES_App :: DEStep f f' -> DEStep (DEApp f arg) (DEApp f' arg)
    DES_IndZero :: DEStep (DEInd DEZero b s) b
    DES_IndSucc :: DEStep (DEInd (DESucc n) b s) (DEApp (substDErased Zero n s) (DEInd n b s))
    DES_Ind :: DEStep a1 b1 -> DEStep (DEInd a1 b s) (DEInd b1 b s)
    DES_TreeIndLeaf :: DEStep (DETreeInd DELeaf b s) b
    DES_TreeIndFork :: DEStep (DETreeInd (DEFork l r) b s) (DEApp (DEApp (substDErased2 l r s) (DETreeInd l b s)) (DETreeInd r b s))
    DES_TreeInd :: DEStep t1 t2 -> DEStep (DETreeInd t1 b s) (DETreeInd t2 b s)

-- | Multi-step reduction on erased terms 'DErased'.
data DESteps (a :: DErased) (b :: DErased) where
    DESs_Refl :: DESteps a a
    DESs_Step :: forall a c. foreach (b :: DErased) -> DEStep a b -> DESteps b c -> DESteps a c

-- | Transitivity of multi-step erased reduction.
desTrans :: DESteps a b -> DESteps b c -> DESteps a c
desTrans DESs_Refl rest = rest
desTrans (DESs_Step mid st s1) s2 = DESs_Step mid st (desTrans s1 s2)

-- | Evidence that index @c@ of context @g@ is bound irrelevantly ('RIrrel').
data IrrelAt (g :: DCtx) (c :: Nat) where
    IrrelHere :: IrrelAt (MkDCtxEntry (MkDelta RIrrel m0) ty : g) Zero
    IrrelThere :: IrrelAt g c -> IrrelAt (e : g) (Succ c)

-- | Evidence that @thick c x@ produces @Just y@ for some @y@.
data ThickJust (c :: Nat) (x :: Nat) where
    MkThickJust :: foreach (y :: Nat) -> thick c x :~: Just y -> ThickJust c x

thickIrrelJust ::
    foreach (c :: Nat) (x :: Nat) ->
    IrrelAt g c ->
    LookupDCtx g x (MkDelta RRel m) ty ->
    ThickJust c x
thickIrrelJust Zero Zero IrrelHere lk = case lk of {}
thickIrrelJust Zero (Succ x) IrrelHere _ = MkThickJust x Refl
thickIrrelJust (Succ _) Zero (IrrelThere _) _ = MkThickJust Zero Refl
thickIrrelJust (Succ c) (Succ x) (IrrelThere ir) (LDThere _ lk) =
    case thickIrrelJust c x ir lk of
        MkThickJust y Refl -> MkThickJust (Succ y) Refl

irrelNotRelLookup ::
    foreach (c :: Nat) (x :: Nat) ->
    IrrelAt g c ->
    LookupDCtx g x (MkDelta RRel m) ty ->
    foreach (s1 :: DErased) (s2 :: DErased) ->
    substDErased c s1 (DEVar x) :~: substDErased c s2 (DEVar x)
irrelNotRelLookup c x ir lk _ _ = case thickIrrelJust c x ir lk of
    MkThickJust _ Refl -> Refl

irrelNotRelLookupR ::
    foreach (c :: Nat) (x :: Nat) ->
    IrrelAt g c ->
    LookupDCtx g x (MkDelta RRel m) ty ->
    foreach (s1 :: RTerm) (s2 :: RTerm) ->
    substRTerm c s1 (RVar x) :~: substRTerm c s2 (RVar x)
irrelNotRelLookupR c x ir lk _ _ = case thickIrrelJust c x ir lk of
    MkThickJust _ Refl -> Refl

irrelVarUnusedDE ::
    foreach (c :: Nat) (s1 :: DErased) (s2 :: DErased) ->
    IrrelAt g c ->
    DHasType g m e ty ->
    substDErased c s1 (eraseDTm e) :~: substDErased c s2 (eraseDTm e)
irrelVarUnusedDE c s1 s2 ir (T_Var x _ _ lk) = irrelNotRelLookup c x ir lk s1 s2
irrelVarUnusedDE _ _ _ _ (T_TypeP _) = Refl
irrelVarUnusedDE _ _ _ _ (T_Type0 _) = Refl
irrelVarUnusedDE _ _ _ _ (T_PiL0 _ _ _ _ _) = Refl
irrelVarUnusedDE _ _ _ _ (T_PiP _ _ _ _ _) = Refl
irrelVarUnusedDE c s1 s2 ir (T_Abs _ _ _ _ dBody) =
    case irrelVarUnusedDE (Succ c) (shiftDErased Zero s1) (shiftDErased Zero s2) (IrrelThere ir) dBody of
        Refl -> Refl
irrelVarUnusedDE c s1 s2 ir (T_App RRel _ _ _ df (CT_Rel da)) =
    case irrelVarUnusedDE c s1 s2 ir df of
        Refl -> case irrelVarUnusedDE c s1 s2 ir da of Refl -> Refl
irrelVarUnusedDE c s1 s2 ir (T_App RIrrel _ _ _ df (CT_Irrel _)) =
    case irrelVarUnusedDE c s1 s2 ir df of Refl -> Refl
irrelVarUnusedDE _ _ _ _ (T_AllL0 _) = Refl
irrelVarUnusedDE c s1 s2 ir (T_TLamL0 _ dBody) =
    case irrelVarUnusedDE (Succ c) (shiftDErased Zero s1) (shiftDErased Zero s2) (IrrelThere ir) dBody of
        Refl -> Refl
irrelVarUnusedDE c s1 s2 ir (T_TAppL0 _ _ df _) =
    case irrelVarUnusedDE c s1 s2 ir df of Refl -> Refl
irrelVarUnusedDE _ _ _ _ (T_Eq _ _ _) = Refl
irrelVarUnusedDE _ _ _ _ (T_Reify _ _ _) = Refl
irrelVarUnusedDE c s1 s2 ir (T_Conv d _ _) = irrelVarUnusedDE c s1 s2 ir d
irrelVarUnusedDE _ _ _ _ (T_Void _) = Refl
irrelVarUnusedDE _ _ _ _ (T_Nat _) = Refl
irrelVarUnusedDE _ _ _ _ (T_Zero _) = Refl
irrelVarUnusedDE c s1 s2 ir (T_Succ d) = case irrelVarUnusedDE c s1 s2 ir d of Refl -> Refl
irrelVarUnusedDE c s1 s2 ir (T_Ind _ _ _ _ d1 d2 d3) =
    case irrelVarUnusedDE c s1 s2 ir d1 of
        Refl -> case irrelVarUnusedDE c s1 s2 ir d2 of
            Refl -> case irrelVarUnusedDE (Succ c) (shiftDErased Zero s1) (shiftDErased Zero s2) (IrrelThere ir) d3 of
                Refl -> Refl
irrelVarUnusedDE _ _ _ _ (T_Tree _) = Refl
irrelVarUnusedDE _ _ _ _ (T_Leaf _) = Refl
irrelVarUnusedDE c s1 s2 ir (T_Fork d1 d2) =
    case irrelVarUnusedDE c s1 s2 ir d1 of
        Refl -> case irrelVarUnusedDE c s1 s2 ir d2 of Refl -> Refl
irrelVarUnusedDE c s1 s2 ir (T_TreeInd _ _ _ _ dt db ds) =
    case irrelVarUnusedDE c s1 s2 ir dt of
        Refl -> case irrelVarUnusedDE c s1 s2 ir db of
            Refl -> case irrelVarUnusedDE (Succ (Succ c)) (shiftDErased Zero (shiftDErased Zero s1)) (shiftDErased Zero (shiftDErased Zero s2)) (IrrelThere (IrrelThere ir)) ds of
                Refl -> Refl

irrelVarUnusedR ::
    foreach (c :: Nat) (s1 :: RTerm) (s2 :: RTerm) ->
    IrrelAt g c ->
    DHasType g m e ty ->
    substRTerm c s1 (eraseToRTerm e) :~: substRTerm c s2 (eraseToRTerm e)
irrelVarUnusedR c s1 s2 ir (T_Var x _ _ lk) = irrelNotRelLookupR c x ir lk s1 s2
irrelVarUnusedR _ _ _ _ (T_TypeP _) = Refl
irrelVarUnusedR _ _ _ _ (T_Type0 _) = Refl
irrelVarUnusedR _ _ _ _ (T_PiL0 _ _ _ _ _) = Refl
irrelVarUnusedR _ _ _ _ (T_PiP _ _ _ _ _) = Refl
irrelVarUnusedR c s1 s2 ir (T_Abs _ _ _ _ dBody) =
    case irrelVarUnusedR (Succ c) (shiftRTerm Zero s1) (shiftRTerm Zero s2) (IrrelThere ir) dBody of
        Refl -> Refl
irrelVarUnusedR c s1 s2 ir (T_App RRel _ _ _ df (CT_Rel da)) =
    case irrelVarUnusedR c s1 s2 ir df of
        Refl -> case irrelVarUnusedR c s1 s2 ir da of Refl -> Refl
irrelVarUnusedR c s1 s2 ir (T_App RIrrel _ _ _ df (CT_Irrel _)) =
    case irrelVarUnusedR c s1 s2 ir df of Refl -> Refl
irrelVarUnusedR _ _ _ _ (T_AllL0 _) = Refl
irrelVarUnusedR c s1 s2 ir (T_TLamL0 _ dBody) =
    case irrelVarUnusedR (Succ c) (shiftRTerm Zero s1) (shiftRTerm Zero s2) (IrrelThere ir) dBody of
        Refl -> Refl
irrelVarUnusedR c s1 s2 ir (T_TAppL0 _ _ df _) =
    case irrelVarUnusedR c s1 s2 ir df of Refl -> Refl
irrelVarUnusedR _ _ _ _ (T_Eq _ _ _) = Refl
irrelVarUnusedR _ _ _ _ (T_Reify _ _ _) = Refl
irrelVarUnusedR c s1 s2 ir (T_Conv d _ _) = irrelVarUnusedR c s1 s2 ir d
irrelVarUnusedR _ _ _ _ (T_Void _) = Refl
irrelVarUnusedR _ _ _ _ (T_Nat _) = Refl
irrelVarUnusedR _ _ _ _ (T_Zero _) = Refl
irrelVarUnusedR c s1 s2 ir (T_Succ d) = case irrelVarUnusedR c s1 s2 ir d of Refl -> Refl
irrelVarUnusedR c s1 s2 ir (T_Ind _ _ _ _ d1 d2 d3) =
    case termOfTyping d2 of
        MkDTmWrap a2 -> case termOfTyping d3 of
            MkDTmWrap a3 ->
                case irrelVarUnusedR c s1 s2 ir d1 of
                    Refl -> case irrelVarUnusedR c s1 s2 ir d2 of
                        Refl -> case shiftSubstRTerm Zero c LEZero s1 (eraseToRTerm a2) of
                            Refl -> case shiftSubstRTerm Zero c LEZero s2 (eraseToRTerm a2) of
                                Refl -> case shiftSubstRTerm Zero (Succ c) LEZero (shiftRTerm Zero s1) (shiftRTerm Zero (eraseToRTerm a2)) of
                                    Refl -> case shiftSubstRTerm Zero (Succ c) LEZero (shiftRTerm Zero s2) (shiftRTerm Zero (eraseToRTerm a2)) of
                                        Refl -> case irrelVarUnusedR (Succ c) (shiftRTerm Zero s1) (shiftRTerm Zero s2) (IrrelThere ir) d3 of
                                            Refl -> case shiftSubstRTerm (Succ Zero) (Succ c) (LESucc LEZero) (shiftRTerm Zero s1) (eraseToRTerm a3) of
                                                Refl -> case shiftSubstRTerm (Succ Zero) (Succ c) (LESucc LEZero) (shiftRTerm Zero s2) (eraseToRTerm a3) of
                                                    Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) s1 of
                                                        Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) s2 of
                                                            Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) (shiftRTerm Zero s1) of
                                                                Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) (shiftRTerm Zero s2) of
                                                                    Refl -> case shiftSubstRTerm (Succ Zero) (Succ (Succ c)) (LESucc LEZero) (shiftRTerm Zero (shiftRTerm Zero s1)) (shiftRTerm (Succ Zero) (eraseToRTerm a3)) of
                                                                        Refl -> case shiftSubstRTerm (Succ Zero) (Succ (Succ c)) (LESucc LEZero) (shiftRTerm Zero (shiftRTerm Zero s2)) (shiftRTerm (Succ Zero) (eraseToRTerm a3)) of
                                                                            Refl -> Refl
irrelVarUnusedR _ _ _ _ (T_Tree _) = Refl
irrelVarUnusedR _ _ _ _ (T_Leaf _) = Refl
irrelVarUnusedR c s1 s2 ir (T_Fork d1 d2) =
    case irrelVarUnusedR c s1 s2 ir d1 of
        Refl -> case irrelVarUnusedR c s1 s2 ir d2 of Refl -> Refl
irrelVarUnusedR c s1 s2 ir (T_TreeInd _ _ _ _ dt db ds) =
    case termOfTyping db of
        MkDTmWrap b -> case termOfTyping ds of
            MkDTmWrap step ->
                case irrelVarUnusedR c s1 s2 ir dt of
                    Refl -> case irrelVarUnusedR c s1 s2 ir db of
                        Refl -> case shiftSubstRTerm Zero c LEZero s1 (eraseToRTerm b) of
                            Refl -> case shiftSubstRTerm Zero c LEZero s2 (eraseToRTerm b) of
                                Refl -> case shiftSubstRTerm Zero (Succ c) LEZero (shiftRTerm Zero s1) (shiftRTerm Zero (eraseToRTerm b)) of
                                    Refl -> case shiftSubstRTerm Zero (Succ c) LEZero (shiftRTerm Zero s2) (shiftRTerm Zero (eraseToRTerm b)) of
                                        Refl -> case irrelVarUnusedR (Succ (Succ c)) (shiftRTerm Zero (shiftRTerm Zero s1)) (shiftRTerm Zero (shiftRTerm Zero s2)) (IrrelThere (IrrelThere ir)) ds of
                                            Refl -> case shiftSubstRTerm (Succ (Succ Zero)) (Succ (Succ c)) (LESucc (LESucc LEZero)) (shiftRTerm Zero (shiftRTerm Zero s1)) (eraseToRTerm step) of
                                                Refl -> case shiftSubstRTerm (Succ (Succ Zero)) (Succ (Succ c)) (LESucc (LESucc LEZero)) (shiftRTerm Zero (shiftRTerm Zero s2)) (eraseToRTerm step) of
                                                    Refl -> case shiftShiftRTerm (LEZero :: LE Zero (Succ Zero)) (shiftRTerm Zero s1) of
                                                        Refl -> case shiftShiftRTerm (LEZero :: LE Zero (Succ Zero)) (shiftRTerm Zero s2) of
                                                            Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) s1 of
                                                                Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) s2 of
                                                                    Refl -> case shiftShiftRTerm (LEZero :: LE Zero (Succ Zero)) (shiftRTerm Zero (shiftRTerm Zero s1)) of
                                                                        Refl -> case shiftShiftRTerm (LEZero :: LE Zero (Succ Zero)) (shiftRTerm Zero (shiftRTerm Zero s2)) of
                                                                            Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) (shiftRTerm Zero s1) of
                                                                                Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) (shiftRTerm Zero s2) of
                                                                                    Refl -> case shiftSubstRTerm (Succ (Succ Zero)) (Succ (Succ (Succ c))) (LESucc (LESucc LEZero)) (shiftRTerm Zero (shiftRTerm Zero (shiftRTerm Zero s1))) (shiftRTerm (Succ (Succ Zero)) (eraseToRTerm step)) of
                                                                                        Refl -> case shiftSubstRTerm (Succ (Succ Zero)) (Succ (Succ (Succ c))) (LESucc (LESucc LEZero)) (shiftRTerm Zero (shiftRTerm Zero (shiftRTerm Zero s2))) (shiftRTerm (Succ (Succ Zero)) (eraseToRTerm step)) of
                                                                                            Refl -> Refl

-- | Case split for @thick k (shiftVar (Succ k) y)@ avoiding dependent case on promoted functions.
data ThickShiftSpec (k :: Nat) (y :: Nat) where
    TSS_Eq :: k :~: y -> thick k (shiftVar (Succ k) y) :~: Nothing -> ThickShiftSpec k y
    TSS_Neq :: thick k (shiftVar (Succ k) y) :~: Just y -> ThickShiftSpec k y

thickShiftSpec :: foreach (k :: Nat) (y :: Nat) -> ThickShiftSpec k y
thickShiftSpec Zero Zero = TSS_Eq Refl Refl
thickShiftSpec Zero (Succ _) = TSS_Neq Refl
thickShiftSpec (Succ _) Zero = TSS_Neq Refl
thickShiftSpec (Succ k) (Succ y) = case thickShiftSpec k y of
    TSS_Eq Refl eq -> case eq of Refl -> TSS_Eq Refl Refl
    TSS_Neq eq -> case eq of Refl -> TSS_Neq Refl

substDEVarZeroShiftOne :: foreach (c :: Nat) (e :: DErased) -> substDErased c (DEVar c) (shiftDErased (Succ c) e) :~: e
substDEVarZeroShiftOne c (DEVar x) = case thickShiftSpec c x of
    TSS_Eq Refl eq -> case eq of Refl -> Refl
    TSS_Neq eq -> case eq of Refl -> Refl
substDEVarZeroShiftOne c (DEAbs b) = case substDEVarZeroShiftOne (Succ c) b of Refl -> Refl
substDEVarZeroShiftOne c (DEApp f a) = case substDEVarZeroShiftOne c f of
    Refl -> case substDEVarZeroShiftOne c a of Refl -> Refl
substDEVarZeroShiftOne _ DEZero = Refl
substDEVarZeroShiftOne c (DESucc a) = case substDEVarZeroShiftOne c a of Refl -> Refl
substDEVarZeroShiftOne c (DEInd a1 a2 a3) = case substDEVarZeroShiftOne c a1 of
    Refl -> case substDEVarZeroShiftOne c a2 of
        Refl -> case substDEVarZeroShiftOne (Succ c) a3 of Refl -> Refl
substDEVarZeroShiftOne _ DELeaf = Refl
substDEVarZeroShiftOne c (DEFork l r) = case substDEVarZeroShiftOne c l of
    Refl -> case substDEVarZeroShiftOne c r of Refl -> Refl
substDEVarZeroShiftOne c (DETreeInd t b s) = case substDEVarZeroShiftOne c t of
    Refl -> case substDEVarZeroShiftOne c b of
        Refl -> case substDEVarZeroShiftOne (Succ (Succ c)) s of Refl -> Refl
substDEVarZeroShiftOne _ DEHole = Refl

substRVarZeroShiftOne :: foreach (c :: Nat) (e :: RTerm) -> substRTerm c (RVar c) (shiftRTerm (Succ c) e) :~: e
substRVarZeroShiftOne c e = go c e
  where
    go :: foreach (k :: Nat) (t :: RTerm) -> substRTerm k (RVar k) (shiftRTerm (Succ k) t) :~: t
    go k (RVar x) = case thickShiftSpec k x of
        TSS_Eq Refl eq -> case eq of Refl -> Refl
        TSS_Neq eq -> case eq of Refl -> Refl
    go k (RLam b) = case go (Succ k) b of Refl -> Refl
    go k (RApp f a) = case go k f of
        Refl -> case go k a of Refl -> Refl
    go k (RBox b) = case go (Succ k) b of Refl -> Refl
    go k (RUnbox a) = case go k a of Refl -> Refl
    go k (RCoLam b) = case go (Succ k) b of Refl -> Refl
    go k (RCoApp a) = case go k a of Refl -> Refl
    go k (RCon _ _ _ es) = case goList k es of Refl -> Refl
    go k (RCase sc alts) = case go k sc of
        Refl -> case goList k alts of Refl -> Refl
    go k (RCaseR sc alts) = case go k sc of
        Refl -> case goList k alts of Refl -> Refl
    go k (RLet a b) = case go k a of
        Refl -> case go (Succ k) b of Refl -> Refl
    go k (RFix b) = case go (Succ k) b of Refl -> Refl
    go k (RCaseLit sc _ arms def) = case go k sc of
        Refl -> case goList (Succ k) arms of
            Refl -> case go (Succ k) def of Refl -> Refl
    go _ (RLit _) = Refl
    go _ RAbsurd = Refl

    goList :: foreach (k :: Nat) (ts :: List RTerm) -> substRTerms k (RVar k) (shiftRTerms (Succ k) ts) :~: ts
    goList _ [] = Refl
    goList k (x : xs) = case go k x of
        Refl -> case goList k xs of Refl -> Refl

-- | Lemma 3.8 (ICFP 2023): coercion reduction steps are completely erased.
coStepErasureEq :: DCoStep g m a b -> eraseDTm a :~: eraseDTm b
coStepErasureEq (CR_ConvRefl _) = Refl
coStepErasureEq CR_Combine = Refl
coStepErasureEq (CR_AbsPush _ _ m0 co _ _ _ _ a1 _ _ _) =
    case eraseDTmSubst Zero (DConv (DVar Zero) (DCoSym (shiftDCo Zero (DCoPiFst m0 co)))) (shiftDTm (Succ Zero) a1) of
        Refl -> case eraseDTmShift (Succ Zero) a1 of
            Refl -> case substDEVarZeroShiftOne Zero (eraseDTm a1) of
                Refl -> Refl
coStepErasureEq (CR_TLamL0Push _ _ _ _ _ _) = Refl
coStepErasureEq (CR_ConvCong st) = coStepErasureEq st

-- | Multi-step coercion reduction preserves 'eraseDTm' identically.
coStepsErasureEq :: DCoSteps g m a b -> eraseDTm a :~: eraseDTm b
coStepsErasureEq CRs_Refl = Refl
coStepsErasureEq (CRs_Step _ st rest) = case coStepErasureEq st of
    Refl -> coStepsErasureEq rest

-- | Lemma 3.9 (ICFP 2023): every typed head reduction step simulates in one erased step.
redErasureSim ::
    foreach (g :: DCtx) ->
    DHasType g m a ty ->
    DRed g m a b ->
    DEStep (eraseDTm a) (eraseDTm b)
redErasureSim g d rStep = case rStep of
    R_AppAbs RRel _ arg body _ cs ->
        case coStepsErasureEq cs of
            Refl -> case eraseDTmSubst Zero arg body of
                Refl -> DES_Beta
    R_AppAbs RIrrel _ arg body _ cs -> case d of
        T_App RIrrel _ _ _ df _ ->
            case preserveCoReds g df cs of
                T_Abs RIrrel _ _ _ dBody ->
                    case coStepsErasureEq cs of
                        Refl -> case eraseDTmSubst Zero arg body of
                            Refl -> case irrelVarUnusedDE Zero (eraseDTm arg) DEHole IrrelHere dBody of
                                Refl -> DES_Beta
    R_App rSub -> case d of
        T_App RRel _ _ _ df _ -> DES_App (redErasureSim g df rSub)
        T_App RIrrel _ _ _ df _ -> DES_App (redErasureSim g df rSub)
    R_TAppL0Beta tA body _ cs -> case d of
        T_TAppL0 _ _ df _ ->
            case preserveCoReds g df cs of
                T_TLamL0 _ dBody ->
                    case coStepsErasureEq cs of
                        Refl -> case eraseDTmSubst Zero tA body of
                            Refl -> case irrelVarUnusedDE Zero (eraseDTm tA) DEHole IrrelHere dBody of
                                Refl -> DES_Beta
    R_TAppL0 rSub -> case d of
        T_TAppL0 _ _ df _ -> DES_App (redErasureSim g df rSub)
    R_Conv rSub -> case d of
        T_Conv dInner _ _ -> redErasureSim g dInner rSub
    R_IndZero _ cs _ _ _ -> case coStepsErasureEq cs of Refl -> DES_IndZero
    R_IndSucc n _ a3 _ cs _ _ _ ->
        case coStepsErasureEq cs of
            Refl -> case eraseDTmSubst Zero n a3 of Refl -> DES_IndSucc
    R_Ind rSub _ _ _ -> case d of
        T_Ind _ _ _ _ d1 _ _ -> DES_Ind (redErasureSim g d1 rSub)
    R_TreeIndLeaf _ cs _ _ _ -> case coStepsErasureEq cs of Refl -> DES_TreeIndLeaf
    R_TreeIndFork l r _ step _ cs _ _ _ ->
        case coStepsErasureEq cs of
            Refl -> case eraseDTmSubst2 l r step of Refl -> DES_TreeIndFork
    R_TreeInd rSub _ _ _ -> case d of
        T_TreeInd _ _ _ _ dt _ _ -> DES_TreeInd (redErasureSim g dt rSub)

-- | Multi-step erasure simulation on 'DErased'.
redsErasureSim ::
    foreach (g :: DCtx) ->
    DHasType g m a ty ->
    DReds g m a b ->
    DESteps (eraseDTm a) (eraseDTm b)
redsErasureSim _ _ Rs_Refl = DESs_Refl
redsErasureSim g d (Rs_Step b rStep rest) =
    DESs_Step (eraseDTm b) (redErasureSim g d rStep) (redsErasureSim g (preserveRed g d rStep) rest)

-- | Coercion reduction steps preserve runtime erasure 'eraseToRTerm' identically.
coStepEraseToRTerm :: DCoStep g m a b -> eraseToRTerm a :~: eraseToRTerm b
coStepEraseToRTerm (CR_ConvRefl _) = Refl
coStepEraseToRTerm CR_Combine = Refl
coStepEraseToRTerm (CR_AbsPush _ _ m0 co _ _ _ _ a1 _ _ _) =
    case eraseToRTermSubst Zero (DConv (DVar Zero) (DCoSym (shiftDCo Zero (DCoPiFst m0 co)))) (shiftDTm (Succ Zero) a1) of
        Refl -> case eraseToRTermShift (Succ Zero) a1 of
            Refl -> case substRVarZeroShiftOne Zero (eraseToRTerm a1) of
                Refl -> Refl
coStepEraseToRTerm (CR_TLamL0Push _ _ _ _ _ _) = Refl
coStepEraseToRTerm (CR_ConvCong st) = coStepEraseToRTerm st

-- | Multi-step coercion reduction preserves runtime erasure 'eraseToRTerm'.
coStepsEraseToRTerm :: DCoSteps g m a b -> eraseToRTerm a :~: eraseToRTerm b
coStepsEraseToRTerm CRs_Refl = Refl
coStepsEraseToRTerm (CRs_Step _ st rest) = case coStepEraseToRTerm st of
    Refl -> coStepsEraseToRTerm rest

-- | Every coercion-wrapped value erases to a runtime 'RValue'.
coValEraseToRValue :: DCoValue v -> RValue (eraseToRTerm v)
coValEraseToRValue (CV_Cast cv) = coValEraseToRValue cv
coValEraseToRValue (CV_Val V_Type) = RVCon ReadyEnd
coValEraseToRValue (CV_Val V_Type0) = RVCon ReadyEnd
coValEraseToRValue (CV_Val V_Type1) = RVCon ReadyEnd
coValEraseToRValue (CV_Val V_Pi) = RVCon ReadyEnd
coValEraseToRValue (CV_Val V_Abs) = RVLam
coValEraseToRValue (CV_Val V_AllL0) = RVCon ReadyEnd
coValEraseToRValue (CV_Val V_TLamL0) = RVLam
coValEraseToRValue (CV_Val V_Eq) = RVCon ReadyEnd
coValEraseToRValue (CV_Val V_Reify) = RVCon ReadyEnd
coValEraseToRValue (CV_Val V_Void) = RVCon ReadyEnd
coValEraseToRValue (CV_Val V_Nat) = RVCon ReadyEnd
coValEraseToRValue (CV_Val V_Zero) = RVCon ReadyEnd
coValEraseToRValue (CV_Val V_Succ) = RVCon (ReadyLazy LazyTm ReadyEnd)
coValEraseToRValue (CV_Val V_Tree) = RVCon ReadyEnd
coValEraseToRValue (CV_Val V_Leaf) = RVCon ReadyEnd
coValEraseToRValue (CV_Val V_Fork) = RVCon (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd))

-- Runtime RTerm helpers for multi-step congruence and induction unfolding

rStepsAppL :: RStepsTo f f' -> RStepsTo (RApp f arg) (RApp f' arg)
rStepsAppL StarRefl = StarRefl
rStepsAppL (StarStep st rest) = StarStep (RSAppL st) (rStepsAppL rest)

rStepsCaseScrut :: RStepsTo e e' -> RStepsTo (RCase e alts) (RCase e' alts)
rStepsCaseScrut StarRefl = StarRefl
rStepsCaseScrut (StarStep st rest) = StarStep (RSCaseScrut st) (rStepsCaseScrut rest)

rIndFixOf :: RTerm -> RTerm -> RTerm
rIndFixOf r2 r3 =
    RFix
        ( RLam
            ( RCase
                (RVar Zero)
                ( shiftRTerm Zero (shiftRTerm Zero r2)
                    : RLam
                        ( RApp
                            (shiftRTerm (Succ Zero) (shiftRTerm (Succ Zero) r3))
                            (RApp (RVar (Succ (Succ Zero))) (RVar Zero))
                        )
                    : []
                )
            )
        )

rIndUnfold ::
    foreach (r1 :: RTerm) (r2 :: RTerm) (r3 :: RTerm) ->
    RStepsTo
        (RApp (rIndFixOf r2 r3) r1)
        (RCase r1 (r2 : RLam (RApp r3 (RApp (shiftRTerm Zero (rIndFixOf r2 r3)) (RVar Zero))) : []))
rIndUnfold r1 r2 r3 =
    case shiftShiftRTerm (LEZero :: LE Zero Zero) r2 of
        Refl -> case substShiftRTerm (Succ Zero) (shiftRTerm Zero (rIndFixOf r2 r3)) (shiftRTerm Zero r2) of
            Refl -> case shiftShiftRTerm (LESucc (LEZero :: LE Zero Zero)) r3 of
                Refl -> case substShiftRTerm (Succ (Succ Zero)) (shiftRTerm Zero (shiftRTerm Zero (rIndFixOf r2 r3))) (shiftRTerm (Succ Zero) r3) of
                    Refl -> case substShiftRTerm Zero r1 r2 of
                        Refl -> case substShiftRTerm (Succ Zero) (shiftRTerm Zero r1) r3 of
                            Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) (rIndFixOf r2 r3) of
                                Refl -> case substShiftRTerm (Succ Zero) (shiftRTerm Zero r1) (shiftRTerm Zero (rIndFixOf r2 r3)) of
                                    Refl -> StarStep (RSAppL RSFix) (StarStep RSBeta StarRefl)

rTreeIndFixOf :: RTerm -> RTerm -> RTerm
rTreeIndFixOf rB rStep =
    RFix
        ( RLam
            ( RCase
                (RVar Zero)
                ( shiftRTerm Zero (shiftRTerm Zero rB)
                    : RLam
                        ( RLam
                            ( RApp
                                ( RApp
                                    (shiftRTerm (Succ (Succ Zero)) (shiftRTerm (Succ (Succ Zero)) rStep))
                                    (RApp (RVar (Succ (Succ (Succ Zero)))) (RVar (Succ Zero)))
                                )
                                (RApp (RVar (Succ (Succ (Succ Zero)))) (RVar Zero))
                            )
                        )
                    : []
                )
            )
        )

rTreeIndUnfold ::
    foreach (rT :: RTerm) (rB :: RTerm) (rStep :: RTerm) ->
    RStepsTo
        (RApp (rTreeIndFixOf rB rStep) rT)
        ( RCase
            rT
            ( rB
                : RLam
                    ( RLam
                        ( RApp
                            (RApp rStep (RApp (shiftRTerm Zero (shiftRTerm Zero (rTreeIndFixOf rB rStep))) (RVar (Succ Zero))))
                            (RApp (shiftRTerm Zero (shiftRTerm Zero (rTreeIndFixOf rB rStep))) (RVar Zero))
                        )
                    )
                : []
            )
        )
rTreeIndUnfold rT rB rStep =
    case shiftShiftRTerm (LEZero :: LE Zero Zero) rB of
        Refl -> case substShiftRTerm (Succ Zero) (shiftRTerm Zero (rTreeIndFixOf rB rStep)) (shiftRTerm Zero rB) of
            Refl -> case shiftShiftRTerm (LESucc (LESucc (LEZero :: LE Zero Zero))) rStep of
                Refl -> case substShiftRTerm (Succ (Succ (Succ Zero))) (shiftRTerm Zero (shiftRTerm Zero (shiftRTerm Zero (rTreeIndFixOf rB rStep)))) (shiftRTerm (Succ (Succ Zero)) rStep) of
                    Refl -> case substShiftRTerm Zero rT rB of
                        Refl -> case substShiftRTerm (Succ (Succ Zero)) (shiftRTerm Zero (shiftRTerm Zero rT)) rStep of
                            Refl -> case shiftShiftRTerm (LEZero :: LE Zero (Succ Zero)) (shiftRTerm Zero (rTreeIndFixOf rB rStep)) of
                                Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) (rTreeIndFixOf rB rStep) of
                                    Refl -> case substShiftRTerm (Succ (Succ Zero)) (shiftRTerm Zero (shiftRTerm Zero rT)) (shiftRTerm Zero (shiftRTerm Zero (rTreeIndFixOf rB rStep))) of
                                        Refl -> StarStep (RSAppL RSFix) (StarStep RSBeta StarRefl)

-- Length-indexed closed reduction for structural RTerm simulation

data DRedsN (n :: Nat) (a :: DTm) (b :: DTm) where
    RN_Refl :: DRedsN Zero a a
    RN_Step :: DRed [] ModeL a b -> DRedsN n b c -> DRedsN (Succ n) a c

data SomeDRedsN (a :: DTm) (b :: DTm) where
    MkSomeDRedsN :: foreach (n :: Nat) -> DRedsN n a b -> SomeDRedsN a b

toDRedsN :: DReds [] ModeL a b -> SomeDRedsN a b
toDRedsN Rs_Refl = MkSomeDRedsN Zero RN_Refl
toDRedsN (Rs_Step _ rStep rest) = case toDRedsN rest of
    MkSomeDRedsN n rn -> MkSomeDRedsN (Succ n) (RN_Step rStep rn)

data SplitConv (n :: Nat) (a :: DTm) (co :: DCo) (v :: DTm) where
    MkSplitConv ::
        forall n a co v v0.
        v :~: DConv v0 co ->
        DCoValue v0 ->
        DRedsN n a v0 ->
        SplitConv n a co v

splitConvReds ::
    DRedsN n (DConv a co) v ->
    DCoValue v ->
    SplitConv n a co v
splitConvReds RN_Refl (CV_Cast cv0) = MkSplitConv Refl cv0 RN_Refl
splitConvReds RN_Refl (CV_Val v) = case v of {}
splitConvReds (RN_Step (R_Conv rSub) rest) cv = case splitConvReds rest cv of
    MkSplitConv Refl cv0 rn -> MkSplitConv Refl cv0 (RN_Step rSub rn)

data SplitApp (n :: Nat) (f :: DTm) (r :: Rel) (m0 :: Mode) (arg :: DTm) (v :: DTm) where
    MkSplitApp ::
        forall n f r m0 arg v fv ty body k m.
        foreach (k' :: Nat) (m' :: Nat) ->
        k' :~: k ->
        m' :~: m ->
        LE k n ->
        LE m n ->
        DCoValue fv ->
        DCoSteps [] ModeL fv (DAbs (MkDelta r m0) ty body) ->
        DRedsN k f fv ->
        DRedsN m (substDTm Zero arg body) v ->
        SplitApp n f r m0 arg v

splitAppReds ::
    foreach (n :: Nat) ->
    DRedsN (Succ n) (DApp f (MkDelta r m0) arg) v ->
    DCoValue v ->
    SplitApp n f r m0 arg v
splitAppReds n (RN_Step (R_AppAbs _ _ _ _ cvF csF) rest) _ =
    MkSplitApp Zero n Refl Refl LEZero (leRefl n) cvF csF RN_Refl rest
splitAppReds (Succ n') (RN_Step (R_App rSub) rest) cv =
    case splitAppReds n' rest cv of
        MkSplitApp k' m' Refl Refl leK leM cvF csF rnF rnRest ->
            MkSplitApp (Succ k') m' Refl Refl (LESucc leK) (leSuccR leM) cvF csF (RN_Step rSub rnF) rnRest
splitAppReds Zero (RN_Step (R_App _) RN_Refl) cv = case cv of
    CV_Val val -> case val of {}

data SplitTAppL0 (n :: Nat) (f :: DTm) (tA :: DTm) (v :: DTm) where
    MkSplitTAppL0 ::
        forall n f tA v fv body k m.
        foreach (k' :: Nat) (m' :: Nat) ->
        k' :~: k ->
        m' :~: m ->
        LE k n ->
        LE m n ->
        DCoValue fv ->
        DCoSteps [] ModeL fv (DTLamL0 body) ->
        DRedsN k f fv ->
        DRedsN m (substDTm Zero tA body) v ->
        SplitTAppL0 n f tA v

splitTAppL0Reds ::
    foreach (n :: Nat) ->
    DRedsN (Succ n) (DTAppL0 f tA) v ->
    DCoValue v ->
    SplitTAppL0 n f tA v
splitTAppL0Reds n (RN_Step (R_TAppL0Beta _ _ cvF csF) rest) _ =
    MkSplitTAppL0 Zero n Refl Refl LEZero (leRefl n) cvF csF RN_Refl rest
splitTAppL0Reds (Succ n') (RN_Step (R_TAppL0 rSub) rest) cv =
    case splitTAppL0Reds n' rest cv of
        MkSplitTAppL0 k' m' Refl Refl leK leM cvF csF rnF rnRest ->
            MkSplitTAppL0 (Succ k') m' Refl Refl (LESucc leK) (leSuccR leM) cvF csF (RN_Step rSub rnF) rnRest
splitTAppL0Reds Zero (RN_Step (R_TAppL0 _) RN_Refl) cv = case cv of
    CV_Val val -> case val of {}

data SplitInd (n :: Nat) (a1 :: DTm) (a2 :: DTm) (a3 :: DTm) (motBody :: DTm) (v :: DTm) where
    MkSplitIndZero ::
        forall n a1 a2 a3 motBody v w v0 ty0 k m.
        foreach (k' :: Nat) (m' :: Nat) ->
        k' :~: k ->
        m' :~: m ->
        LE k n ->
        LE m n ->
        eraseToRTerm v0 :~: eraseToRTerm v ->
        DCoValue w ->
        DCoSteps [] ModeL w DZero ->
        DRedsN k a1 w ->
        DHasType [] ModeL a2 ty0 ->
        DCoValue v0 ->
        DRedsN m a2 v0 ->
        SplitInd n a1 a2 a3 motBody v
    MkSplitIndSucc ::
        forall n a1 a2 a3 motBody v w predTm v0 ty0 k m.
        foreach (k' :: Nat) (m' :: Nat) ->
        k' :~: k ->
        m' :~: m ->
        LE k n ->
        LE m n ->
        eraseToRTerm v0 :~: eraseToRTerm v ->
        DTmWrap predTm ->
        DCoValue w ->
        DCoSteps [] ModeL w (DSucc predTm) ->
        DRedsN k a1 w ->
        DHasType [] ModeL (DApp (substDTm Zero predTm a3) (MkDelta RRel ModeL) (DInd predTm a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody))) ty0 ->
        DCoValue v0 ->
        DRedsN m (DApp (substDTm Zero predTm a3) (MkDelta RRel ModeL) (DInd predTm a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody))) v0 ->
        SplitInd n a1 a2 a3 motBody v

splitIndReds ::
    foreach (n :: Nat) ->
    DRedsN (Succ n) (DInd a1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) v ->
    DCoValue v ->
    SplitInd n a1 a2 a3 motBody v
splitIndReds n (RN_Step (R_IndZero cvW csW _ dIndZ _) rest) cv =
    case splitConvReds rest cv of
        MkSplitConv Refl cv0 rnRest ->
            MkSplitIndZero Zero n Refl Refl LEZero (leRefl n) Refl cvW csW RN_Refl (preserveABeta [] dIndZ (AB_IndZero dIndZ)) cv0 rnRest
splitIndReds n (RN_Step (R_IndSucc predTm a2 a3 cvW csW _ dIndS _) rest) cv =
    case splitConvReds rest cv of
        MkSplitConv Refl cv0 rnRest ->
            MkSplitIndSucc Zero n Refl Refl LEZero (leRefl n) Refl (MkDTmWrap predTm) cvW csW RN_Refl (preserveABeta [] dIndS (AB_IndSucc predTm a2 a3 dIndS)) cv0 rnRest
splitIndReds (Succ n') (RN_Step (R_Ind rSub _ _ _) rest) cv =
    case splitConvReds rest cv of
        MkSplitConv Refl cvInner rnInner ->
            case splitIndReds n' rnInner cvInner of
                MkSplitIndZero k' m' Refl Refl leK leM eqV cvW csW rn1 dRhs cv0 rn2 ->
                    MkSplitIndZero (Succ k') m' Refl Refl (LESucc leK) (leSuccR leM) eqV cvW csW (RN_Step rSub rn1) dRhs cv0 rn2
                MkSplitIndSucc k' m' Refl Refl leK leM eqV wPred cvW csW rn1 dRhs cv0 rn2 ->
                    MkSplitIndSucc (Succ k') m' Refl Refl (LESucc leK) (leSuccR leM) eqV wPred cvW csW (RN_Step rSub rn1) dRhs cv0 rn2
splitIndReds Zero (RN_Step (R_Ind _ _ _ _) rest) cv =
    case splitConvReds rest cv of
        MkSplitConv Refl cvInner RN_Refl -> case cvInner of
            CV_Val val -> case val of {}

data SplitTreeInd (n :: Nat) (t :: DTm) (b :: DTm) (step :: DTm) (motBody :: DTm) (v :: DTm) where
    MkSplitTreeIndLeaf ::
        forall n t b step motBody v w v0 ty0 k m.
        foreach (k' :: Nat) (m' :: Nat) ->
        k' :~: k ->
        m' :~: m ->
        LE k n ->
        LE m n ->
        eraseToRTerm v0 :~: eraseToRTerm v ->
        DCoValue w ->
        DCoSteps [] ModeL w DLeaf ->
        DRedsN k t w ->
        DHasType [] ModeL b ty0 ->
        DCoValue v0 ->
        DRedsN m b v0 ->
        SplitTreeInd n t b step motBody v
    MkSplitTreeIndFork ::
        forall n t b step motBody v w l r v0 ty0 k m.
        foreach (k' :: Nat) (m' :: Nat) ->
        k' :~: k ->
        m' :~: m ->
        LE k n ->
        LE m n ->
        eraseToRTerm v0 :~: eraseToRTerm v ->
        DTmWrap l ->
        DTmWrap r ->
        DCoValue w ->
        DCoSteps [] ModeL w (DFork l r) ->
        DRedsN k t w ->
        DHasType [] ModeL (DApp (DApp (substDTm2 l r step) (MkDelta RRel ModeL) (DTreeInd l b step (DPi (MkDelta RRel ModeL) DTree motBody))) (MkDelta RRel ModeL) (DTreeInd r b step (DPi (MkDelta RRel ModeL) DTree motBody))) ty0 ->
        DCoValue v0 ->
        DRedsN m (DApp (DApp (substDTm2 l r step) (MkDelta RRel ModeL) (DTreeInd l b step (DPi (MkDelta RRel ModeL) DTree motBody))) (MkDelta RRel ModeL) (DTreeInd r b step (DPi (MkDelta RRel ModeL) DTree motBody))) v0 ->
        SplitTreeInd n t b step motBody v

splitTreeIndReds ::
    foreach (n :: Nat) ->
    DRedsN (Succ n) (DTreeInd t b step (DPi (MkDelta RRel ModeL) DTree motBody)) v ->
    DCoValue v ->
    SplitTreeInd n t b step motBody v
splitTreeIndReds n (RN_Step (R_TreeIndLeaf cvW csW _ dIndL _) rest) cv =
    case splitConvReds rest cv of
        MkSplitConv Refl cv0 rnRest ->
            MkSplitTreeIndLeaf Zero n Refl Refl LEZero (leRefl n) Refl cvW csW RN_Refl (preserveABeta [] dIndL (AB_TreeIndLeaf dIndL)) cv0 rnRest
splitTreeIndReds n (RN_Step (R_TreeIndFork l r b step cvW csW _ dIndF _) rest) cv =
    case splitConvReds rest cv of
        MkSplitConv Refl cv0 rnRest ->
            MkSplitTreeIndFork Zero n Refl Refl LEZero (leRefl n) Refl (MkDTmWrap l) (MkDTmWrap r) cvW csW RN_Refl (preserveABeta [] dIndF (AB_TreeIndFork l r b step dIndF)) cv0 rnRest
splitTreeIndReds (Succ n') (RN_Step (R_TreeInd rSub _ _ _) rest) cv =
    case splitConvReds rest cv of
        MkSplitConv Refl cvInner rnInner ->
            case splitTreeIndReds n' rnInner cvInner of
                MkSplitTreeIndLeaf k' m' Refl Refl leK leM eqV cvW csW rn1 dRhs cv0 rn2 ->
                    MkSplitTreeIndLeaf (Succ k') m' Refl Refl (LESucc leK) (leSuccR leM) eqV cvW csW (RN_Step rSub rn1) dRhs cv0 rn2
                MkSplitTreeIndFork k' m' Refl Refl leK leM eqV wL wR cvW csW rn1 dRhs cv0 rn2 ->
                    MkSplitTreeIndFork (Succ k') m' Refl Refl (LESucc leK) (leSuccR leM) eqV wL wR cvW csW (RN_Step rSub rn1) dRhs cv0 rn2
splitTreeIndReds Zero (RN_Step (R_TreeInd _ _ _ _) rest) cv =
    case splitConvReds rest cv of
        MkSplitConv Refl cvInner RN_Refl -> case cvInner of
            CV_Val val -> case val of {}

preserveRedsN :: DHasType [] ModeL a ty -> DRedsN n a b -> DHasType [] ModeL b ty
preserveRedsN d RN_Refl = d
preserveRedsN d (RN_Step rStep rest) = preserveRedsN (preserveRed [] d rStep) rest

data RedexStrip (n :: Nat) (ra :: RTerm) (rv :: RTerm) where
    RS_App ::
        forall n ra rv f r0 m0 arg aTy bTy v0.
        eraseToRTerm (DApp f (MkDelta r0 m0) arg) :~: ra ->
        eraseToRTerm v0 :~: rv ->
        foreach (r0' :: Rel) (m0' :: Mode) (arg' :: DTm) (bTy' :: DTm) ->
        r0' :~: r0 ->
        m0' :~: m0 ->
        arg' :~: arg ->
        bTy' :~: bTy ->
        DHasType [] ModeL f (DPi (MkDelta r0 m0) aTy bTy) ->
        DCHasType [] (MkDelta r0 m0) arg aTy ->
        DRedsN (Succ n) (DApp f (MkDelta r0 m0) arg) v0 ->
        DCoValue v0 ->
        RedexStrip n ra rv
    RS_TAppL0 ::
        forall n ra rv f tA bTy v0.
        eraseToRTerm (DTAppL0 f tA) :~: ra ->
        eraseToRTerm v0 :~: rv ->
        foreach (tA' :: DTm) (bTy' :: DTm) ->
        tA' :~: tA ->
        bTy' :~: bTy ->
        DHasType [] ModeL f (DAllL0 bTy) ->
        DHasType [] ModeL tA DType0 ->
        DRedsN (Succ n) (DTAppL0 f tA) v0 ->
        DCoValue v0 ->
        RedexStrip n ra rv
    RS_Ind ::
        forall n ra rv a1 a2 a3 motBody v0.
        eraseToRTerm (DInd a1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) :~: ra ->
        eraseToRTerm v0 :~: rv ->
        DHasType [] ModeL a1 DNat ->
        DHasType [] ModeL a2 (substDTm Zero DZero motBody) ->
        DHasType [MkDCtxEntry (MkDelta RRel ModeL) DNat] ModeL a3 (DPi (MkDelta RRel ModeL) motBody (NatStepCod motBody)) ->
        DRedsN (Succ n) (DInd a1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) v0 ->
        DCoValue v0 ->
        RedexStrip n ra rv
    RS_TreeInd ::
        forall n ra rv t b step motBody v0.
        eraseToRTerm (DTreeInd t b step (DPi (MkDelta RRel ModeL) DTree motBody)) :~: ra ->
        eraseToRTerm v0 :~: rv ->
        DHasType [] ModeL t DTree ->
        DHasType [] ModeL b (substDTm Zero DLeaf motBody) ->
        DHasType [MkDCtxEntry (MkDelta RRel ModeL) DTree, MkDCtxEntry (MkDelta RRel ModeL) DTree] ModeL step (treeStepTy motBody) ->
        DRedsN (Succ n) (DTreeInd t b step (DPi (MkDelta RRel ModeL) DTree motBody)) v0 ->
        DCoValue v0 ->
        RedexStrip n ra rv

stripOuterConvStep ::
    DHasType [] ModeL a ty ->
    DRedsN (Succ n) a v ->
    DCoValue v ->
    RedexStrip n (eraseToRTerm a) (eraseToRTerm v)
stripOuterConvStep (T_Conv dInner _ _) rn cv =
    case splitConvReds rn cv of
        MkSplitConv Refl cv0 rnInner -> stripOuterConvStep dInner rnInner cv0
stripOuterConvStep (T_App r0 m0 arg bTy df dx) rn cv =
    RS_App Refl Refl r0 m0 arg bTy Refl Refl Refl Refl df dx rn cv
stripOuterConvStep (T_TAppL0 tA bTy df dtA) rn cv =
    RS_TAppL0 Refl Refl tA bTy Refl Refl df dtA rn cv
stripOuterConvStep (T_Ind _ _ _ _ d1 d2 d3) rn cv =
    RS_Ind Refl Refl d1 d2 d3 rn cv
stripOuterConvStep (T_TreeInd _ _ _ _ dt db ds) rn cv =
    RS_TreeInd Refl Refl dt db ds rn cv
stripOuterConvStep (T_Var _ _ _ lk) _ _ = case lk of {}
stripOuterConvStep (T_Type0 _) (RN_Step rSt _) _ = case rSt of {}
stripOuterConvStep (T_PiL0 _ _ _ _ _) (RN_Step rSt _) _ = case rSt of {}
stripOuterConvStep (T_Abs _ _ _ _ _) (RN_Step rSt _) _ = case rSt of {}
stripOuterConvStep (T_AllL0 _) (RN_Step rSt _) _ = case rSt of {}
stripOuterConvStep (T_TLamL0 _ _) (RN_Step rSt _) _ = case rSt of {}
stripOuterConvStep (T_Eq _ _ _) (RN_Step rSt _) _ = case rSt of {}
stripOuterConvStep (T_Reify _ _ _) (RN_Step rSt _) _ = case rSt of {}
stripOuterConvStep (T_Void _) (RN_Step rSt _) _ = case rSt of {}
stripOuterConvStep (T_Nat _) (RN_Step rSt _) _ = case rSt of {}
stripOuterConvStep (T_Zero _) (RN_Step rSt _) _ = case rSt of {}
stripOuterConvStep (T_Succ _) (RN_Step rSt _) _ = case rSt of {}
stripOuterConvStep (T_Tree _) (RN_Step rSt _) _ = case rSt of {}
stripOuterConvStep (T_Leaf _) (RN_Step rSt _) _ = case rSt of {}
stripOuterConvStep (T_Fork _ _) (RN_Step rSt _) _ = case rSt of {}

rSimRedsN ::
    forall n a v ty.
    foreach (k :: Nat) (n' :: Nat) ->
    n' :~: n ->
    LE n k ->
    DHasType [] ModeL a ty ->
    DRedsN n a v ->
    DCoValue v ->
    RStepsTo (eraseToRTerm a) (eraseToRTerm v)
rSimRedsN _ Zero Refl _ _ RN_Refl _ = StarRefl
rSimRedsN Zero (Succ _) Refl le _ _ _ = case le of {}
rSimRedsN (Succ k') (Succ n') Refl (LESucc leN) d rn cv =
    case stripOuterConvStep d rn cv of
        RS_App eqA eqV r0 m0 arg bTy Refl Refl Refl Refl df dx rn0 cv0 ->
            case eqA of
                Refl -> case eqV of
                    Refl -> case r0 of
                        RRel ->
                            case splitAppReds n' rn0 cv0 of
                                MkSplitApp kF kR Refl Refl leK leM cvF csF rnF rnRest ->
                                    case preserveRedsN df rnF of
                                        dFv -> case preserveCoReds [] dFv csF of
                                            T_Abs _ _ _ _ dBody ->
                                                case termOfTyping dBody of
                                                    MkDTmWrap body ->
                                                        case rSimRedsN k' kF Refl (leTrans leK leN) df rnF cvF of
                                                            stepsF ->
                                                                case coStepsEraseToRTerm csF of
                                                                    Refl -> case eraseToRTermSubst Zero arg body of
                                                                        Refl ->
                                                                            case preserveRed [] (T_App RRel m0 arg bTy dFv dx) (R_AppAbs RRel m0 arg body cvF csF) of
                                                                                dSub ->
                                                                                    case rSimRedsN k' kR Refl (leTrans leM leN) dSub rnRest cv0 of
                                                                                        stepsRest ->
                                                                                            starTrans (rStepsAppL stepsF) (StarStep RSBeta stepsRest)
                        RIrrel ->
                            case splitAppReds n' rn0 cv0 of
                                MkSplitApp kF kR Refl Refl leK leM cvF csF rnF rnRest ->
                                    case preserveRedsN df rnF of
                                        dFv -> case preserveCoReds [] dFv csF of
                                            T_Abs RIrrel _ _ _ dBody ->
                                                case termOfTyping dBody of
                                                    MkDTmWrap body ->
                                                        case rSimRedsN k' kF Refl (leTrans leK leN) df rnF cvF of
                                                            stepsF ->
                                                                case coStepsEraseToRTerm csF of
                                                                    Refl -> case eraseToRTermSubst Zero arg body of
                                                                        Refl -> case irrelVarUnusedR Zero (eraseToRTerm arg) (RCon (Succ (Succ Zero)) Zero [] []) IrrelHere dBody of
                                                                            Refl ->
                                                                                case preserveRed [] (T_App RIrrel m0 arg bTy dFv dx) (R_AppAbs RIrrel m0 arg body cvF csF) of
                                                                                    dSub ->
                                                                                        case rSimRedsN k' kR Refl (leTrans leM leN) dSub rnRest cv0 of
                                                                                            stepsRest ->
                                                                                                starTrans (rStepsAppL stepsF) (StarStep RSBeta stepsRest)
        RS_TAppL0 eqA eqV tA bTy Refl Refl df dtA rn0 cv0 ->
            case eqA of
                Refl -> case eqV of
                    Refl ->
                        case splitTAppL0Reds n' rn0 cv0 of
                            MkSplitTAppL0 kF kR Refl Refl leK leM cvF csF rnF rnRest ->
                                case preserveRedsN df rnF of
                                    dFv -> case preserveCoReds [] dFv csF of
                                        T_TLamL0 _ dBody ->
                                            case termOfTyping dBody of
                                                MkDTmWrap body ->
                                                    case rSimRedsN k' kF Refl (leTrans leK leN) df rnF cvF of
                                                        stepsF ->
                                                            case coStepsEraseToRTerm csF of
                                                                Refl -> case eraseToRTermSubst Zero tA body of
                                                                    Refl -> case irrelVarUnusedR Zero (eraseToRTerm tA) (RCon (Succ (Succ Zero)) Zero [] []) IrrelHere dBody of
                                                                        Refl ->
                                                                            case preserveRed [] (T_TAppL0 tA bTy dFv dtA) (R_TAppL0Beta tA body cvF csF) of
                                                                                dSub ->
                                                                                    case rSimRedsN k' kR Refl (leTrans leM leN) dSub rnRest cv0 of
                                                                                        stepsRest ->
                                                                                            starTrans (rStepsAppL stepsF) (StarStep RSBeta stepsRest)
        RS_Ind eqA eqV d1 d2 d3 rn0 cv0 ->
            case eqA of
                Refl -> case eqV of
                    Refl -> case termOfTyping d1 of
                        MkDTmWrap a1 -> case termOfTyping d2 of
                            MkDTmWrap a2 -> case termOfTyping d3 of
                                MkDTmWrap a3 ->
                                    case splitIndReds n' rn0 cv0 of
                                        MkSplitIndZero k1 k2 Refl Refl leK leM eqV2 cvW csW rn1 dRhs cv2 rn2 ->
                                            case eqV2 of
                                                Refl ->
                                                    case rSimRedsN k' k1 Refl (leTrans leK leN) d1 rn1 cvW of
                                                        steps1 -> case coStepsEraseToRTerm csW of
                                                            Refl -> case rSimRedsN k' k2 Refl (leTrans leM leN) dRhs rn2 cv2 of
                                                                steps2 ->
                                                                    starTrans
                                                                        (rIndUnfold (eraseToRTerm a1) (eraseToRTerm a2) (eraseToRTerm a3))
                                                                        (starTrans (rStepsCaseScrut steps1) (StarStep (RSCase ReadyEnd LHere) steps2))
                                        MkSplitIndSucc k1 k2 Refl Refl leK leM eqV2 (MkDTmWrap predTm) cvW csW rn1 dRhs cv2 rn2 ->
                                            case eqV2 of
                                                Refl ->
                                                    case rSimRedsN k' k1 Refl (leTrans leK leN) d1 rn1 cvW of
                                                        steps1 -> case coStepsEraseToRTerm csW of
                                                            Refl -> case eraseToRTermSubst Zero predTm a3 of
                                                                Refl -> case substShiftRTerm Zero (eraseToRTerm predTm) (rIndFixOf (eraseToRTerm a2) (eraseToRTerm a3)) of
                                                                    Refl -> case rSimRedsN k' k2 Refl (leTrans leM leN) dRhs rn2 cv2 of
                                                                        steps2 ->
                                                                            starTrans
                                                                                (rIndUnfold (eraseToRTerm a1) (eraseToRTerm a2) (eraseToRTerm a3))
                                                                                ( starTrans
                                                                                    (rStepsCaseScrut steps1)
                                                                                    (StarStep (RSCase (ReadyLazy LazyTm ReadyEnd) (LThere LHere)) (StarStep RSBeta steps2))
                                                                                )
        RS_TreeInd eqA eqV dt db ds rn0 cv0 ->
            case eqA of
                Refl -> case eqV of
                    Refl -> case termOfTyping dt of
                        MkDTmWrap t -> case termOfTyping db of
                            MkDTmWrap b -> case termOfTyping ds of
                                MkDTmWrap step ->
                                    case splitTreeIndReds n' rn0 cv0 of
                                        MkSplitTreeIndLeaf k1 k2 Refl Refl leK leM eqV2 cvW csW rn1 dRhs cv2 rn2 ->
                                            case eqV2 of
                                                Refl ->
                                                    case rSimRedsN k' k1 Refl (leTrans leK leN) dt rn1 cvW of
                                                        steps1 -> case coStepsEraseToRTerm csW of
                                                            Refl -> case rSimRedsN k' k2 Refl (leTrans leM leN) dRhs rn2 cv2 of
                                                                steps2 ->
                                                                    starTrans
                                                                        (rTreeIndUnfold (eraseToRTerm t) (eraseToRTerm b) (eraseToRTerm step))
                                                                        (starTrans (rStepsCaseScrut steps1) (StarStep (RSCase ReadyEnd LHere) steps2))
                                        MkSplitTreeIndFork k1 k2 Refl Refl leK leM eqV2 (MkDTmWrap l) (MkDTmWrap r) cvW csW rn1 dRhs cv2 rn2 ->
                                            case eqV2 of
                                                Refl ->
                                                    case rSimRedsN k' k1 Refl (leTrans leK leN) dt rn1 cvW of
                                                        steps1 -> case coStepsEraseToRTerm csW of
                                                            Refl ->
                                                                case shiftShiftRTerm (LEZero :: LE Zero Zero) (rTreeIndFixOf (eraseToRTerm b) (eraseToRTerm step)) of
                                                                    Refl -> case substShiftRTerm (Succ Zero) (shiftRTerm Zero (eraseToRTerm l)) (shiftRTerm Zero (rTreeIndFixOf (eraseToRTerm b) (eraseToRTerm step))) of
                                                                        Refl -> case substShiftRTerm Zero (eraseToRTerm r) (rTreeIndFixOf (eraseToRTerm b) (eraseToRTerm step)) of
                                                                            Refl -> case substShiftRTerm Zero (eraseToRTerm r) (eraseToRTerm l) of
                                                                                Refl -> case substSubstRTerm Zero Zero LEZero (eraseToRTerm l) (shiftRTerm Zero (eraseToRTerm r)) (eraseToRTerm step) of
                                                                                    Refl -> case substShiftRTerm Zero (eraseToRTerm l) (eraseToRTerm r) of
                                                                                        Refl -> case eraseToRTermSubst Zero l (substDTm Zero (shiftDTm Zero r) step) of
                                                                                            Refl -> case eraseToRTermSubst Zero (shiftDTm Zero r) step of
                                                                                                Refl -> case eraseToRTermShift Zero r of
                                                                                                    Refl -> case rSimRedsN k' k2 Refl (leTrans leM leN) dRhs rn2 cv2 of
                                                                                                        steps2 ->
                                                                                                            starTrans
                                                                                                                (rTreeIndUnfold (eraseToRTerm t) (eraseToRTerm b) (eraseToRTerm step))
                                                                                                                ( starTrans
                                                                                                                    (rStepsCaseScrut steps1)
                                                                                                                    ( StarStep
                                                                                                                        (RSCase (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd)) (LThere LHere))
                                                                                                                        (StarStep (RSAppL RSBeta) (StarStep RSBeta steps2))
                                                                                                                    )
                                                                                                                )

-- | Closed logical reduction to a coercion-wrapped value simulates directly in 'RStepsTo'.
rSimReds ::
    DHasType [] ModeL e ty ->
    DReds [] ModeL e v ->
    DCoValue v ->
    RStepsTo (eraseToRTerm e) (eraseToRTerm v)
rSimReds d reds cv = case toDRedsN reds of
    MkSomeDRedsN n rn -> rSimRedsN n n Refl (leRefl n) d rn cv

-- | Call-by-need normalization pack for a closed logical System DE term.
data DNeedNormalizes (e :: DTm) where
    MkDNeedNormalizes ::
        forall e v.
        foreach (v' :: DTm) ->
        v' :~: v ->
        DReds [] ModeL e v ->
        DCoValue v ->
        RStepsTo (eraseToRTerm e) (eraseToRTerm v) ->
        RValue (eraseToRTerm v) ->
        NeedCompleteResult (eraseToRTerm e) (eraseToRTerm v) ->
        DNeedNormalizes e

{- | Every closed logical System DE term normalizes under call-by-need evaluation
of its erased runtime term (via 'needCompleteDirect').
-}
systemDENeedNorm :: DHasType [] ModeL e ty -> DNeedNormalizes e
systemDENeedNorm d = case termOfTyping d of
    MkDTmWrap e -> case logicalNormalize d of
        MkDNormalizes v reds cv ->
            case rSimReds d reds cv of
                rSteps -> case coValEraseToRValue cv of
                    rVal ->
                        MkDNeedNormalizes
                            v
                            Refl
                            reds
                            cv
                            rSteps
                            rVal
                            (needCompleteDirect (eraseToRTerm e) (eraseToRTerm v) rSteps rVal)

--------------------------------------------------------------------------------
-- Section 5: Executable fail-closed Variant A -XLogicalTypes checker
--------------------------------------------------------------------------------

{- Note [Fail-closed Variant A logical type checker]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This first-order executable checker formalizes the fail-closed Variant A
@-XLogicalTypes@ domain check over Haskell-style datatype declarations
(including GADT equality specifications, GADT theta constraints, wrapper
TyCons, open type families, and @TRUSTED@/@TERMINATING@ pragmas).

It explicitly closes all four soundness bypasses found during cross-checking
against the compiler:
  1. Non-positive non-regular GADTs through contravariant wrapper TyCons
     (@Op@ + @Bad 'False ()@ -> 'ErrNonPositiveWrapper').
  2. Non-positive recursion inside GADT constraints (@BadTheta@ ->
     'ErrNonPositiveTheta').
  3. Impredicative @L1@ types inside GADT constraints (@ImpredTheta@ ->
     'ErrImpredicativeTheta').
  4. Open or unexpanded type families (@BadOpenFam@ and @OpenF Int@ ->
     'ErrOpenTypeFamily').
-}

-- | Declaration kind/pragma flags for the Variant A checker.
data LFlag
    = FNormal
    | FNewtype
    | FOpenFamily
    | FTrusted
    | FTerminating
    deriving (Eq, Show)

-- | First-order type expressions checked by the Variant A domain checker.
data LTyExpr
    = LTType0
    | LTType1
    | LTVar Nat
    | LTFun LTyExpr LTyExpr
    | LTForallL0 LTyExpr
    | LTCon Nat (List LTyExpr)
    | LTEq LTyExpr LTyExpr
    deriving (Eq, Show)

-- | A GADT equality specification @lhs ~ rhs@.
data LEqConstraint = MkLEqConstraint LTyExpr LTyExpr
    deriving (Eq, Show)

{- | A datatype constructor with universal count, existential count,
equality specs, theta constraints, and field types.
-}
data LCon = MkLCon Nat Nat (List LEqConstraint) (List LTyExpr) (List LTyExpr)
    deriving (Eq, Show)

{- | A top-level datatype or type-family declaration with numeric identifier,
flag, parameter arity, and constructors.
-}
data LDecl = MkLDecl Nat LFlag Nat (List LCon)
    deriving (Eq, Show)

-- | A closed signature of declarations.
type LSig = List LDecl

-- | Failure reasons returned by the fail-closed Variant A checker.
data CheckError
    = ErrUnknownCon
    | ErrOpenTypeFamily
    | ErrTrustedOrTerminating
    | ErrTypeInType
    | ErrNonPositiveDirect
    | ErrNonPositiveWrapper
    | ErrNonPositiveTheta
    | ErrImpredicativeTheta
    | ErrImpredicativeArg
    deriving (Eq, Show)

-- | Result of the Variant A logical-domain checker.
data CheckResult
    = CheckOk
    | CheckFail CheckError
    deriving (Eq, Show)

isZeroNat :: Nat -> Bool
isZeroNat Zero = True
isZeroNat (Succ _) = False

natEqSucc :: Nat -> Nat -> Bool
natEqSucc _ Zero = False
natEqSucc a (Succ b) = natEq a b

natEq :: Nat -> Nat -> Bool
natEq Zero m = isZeroNat m
natEq (Succ a) m = natEqSucc a m

elemNat :: Nat -> List Nat -> Bool
elemNat _ [] = False
elemNat x (y : ys) = orBool (natEq x y) (elemNat x ys)

orBool :: Bool -> Bool -> Bool
orBool True _ = True
orBool False b = b

andRes :: CheckResult -> CheckResult -> CheckResult
andRes CheckOk r = r
andRes (CheckFail e) _ = CheckFail e

sigLen :: LSig -> Nat
sigLen [] = Zero
sigLen (_ : xs) = Succ (sigLen xs)

lookupLDeclStep :: Bool -> LDecl -> LSig -> Nat -> Maybe LDecl
lookupLDeclStep True d _ _ = Just d
lookupLDeclStep False _ rest target = lookupLDecl rest target

lookupLDeclMatch :: LDecl -> LSig -> Nat -> Maybe LDecl
lookupLDeclMatch (MkLDecl cid fl ar cs) rest target =
    lookupLDeclStep (natEq cid target) (MkLDecl cid fl ar cs) rest target

lookupLDecl :: LSig -> Nat -> Maybe LDecl
lookupLDecl [] _ = Nothing
lookupLDecl (d : rest) target = lookupLDeclMatch d rest target

flagIsOpenFam :: LFlag -> Bool
flagIsOpenFam FNormal = False
flagIsOpenFam FNewtype = False
flagIsOpenFam FOpenFamily = True
flagIsOpenFam FTrusted = False
flagIsOpenFam FTerminating = False

declIsOpenFam :: LDecl -> Bool
declIsOpenFam (MkLDecl _ fl _ _) = flagIsOpenFam fl

mbDeclIsOpenFam :: Maybe LDecl -> Bool
mbDeclIsOpenFam Nothing = False
mbDeclIsOpenFam (Just d) = declIsOpenFam d

tyHasOpenFam :: LSig -> LTyExpr -> Bool
tyHasOpenFam _ LTType0 = False
tyHasOpenFam _ LTType1 = False
tyHasOpenFam _ (LTVar _) = False
tyHasOpenFam sig (LTFun a b) = orBool (tyHasOpenFam sig a) (tyHasOpenFam sig b)
tyHasOpenFam sig (LTForallL0 b) = tyHasOpenFam sig b
tyHasOpenFam sig (LTEq a b) = orBool (tyHasOpenFam sig a) (tyHasOpenFam sig b)
tyHasOpenFam sig (LTCon cid args) =
    orBool (mbDeclIsOpenFam (lookupLDecl sig cid)) (tyListHasOpenFam sig args)

tyListHasOpenFam :: LSig -> List LTyExpr -> Bool
tyListHasOpenFam _ [] = False
tyListHasOpenFam sig (t : ts) = orBool (tyHasOpenFam sig t) (tyListHasOpenFam sig ts)

tyHasImpred :: LTyExpr -> Bool
tyHasImpred LTType0 = True
tyHasImpred LTType1 = True
tyHasImpred (LTVar _) = False
tyHasImpred (LTFun a b) = orBool (tyHasImpred a) (tyHasImpred b)
tyHasImpred (LTForallL0 _) = True
tyHasImpred (LTEq a b) = orBool (tyHasImpred a) (tyHasImpred b)
tyHasImpred (LTCon _ args) = tyListHasImpred args

tyListHasImpred :: List LTyExpr -> Bool
tyListHasImpred [] = False
tyListHasImpred (t : ts) = orBool (tyHasImpred t) (tyListHasImpred ts)

tyMentionsCon :: Nat -> LTyExpr -> Bool
tyMentionsCon _ LTType0 = False
tyMentionsCon _ LTType1 = False
tyMentionsCon _ (LTVar _) = False
tyMentionsCon target (LTFun a b) = orBool (tyMentionsCon target a) (tyMentionsCon target b)
tyMentionsCon target (LTForallL0 b) = tyMentionsCon target b
tyMentionsCon target (LTEq a b) = orBool (tyMentionsCon target a) (tyMentionsCon target b)
tyMentionsCon target (LTCon cid args) = orBool (natEq cid target) (tyListMentionsCon target args)

tyListMentionsCon :: Nat -> List LTyExpr -> Bool
tyListMentionsCon _ [] = False
tyListMentionsCon target (t : ts) = orBool (tyMentionsCon target t) (tyListMentionsCon target ts)

tyMentionsVar :: Nat -> LTyExpr -> Bool
tyMentionsVar _ LTType0 = False
tyMentionsVar _ LTType1 = False
tyMentionsVar p (LTVar x) = natEq p x
tyMentionsVar p (LTFun a b) = orBool (tyMentionsVar p a) (tyMentionsVar p b)
tyMentionsVar p (LTForallL0 b) = tyMentionsVar (Succ p) b
tyMentionsVar p (LTEq a b) = orBool (tyMentionsVar p a) (tyMentionsVar p b)
tyMentionsVar p (LTCon _ args) = tyListMentionsVar p args

tyListMentionsVar :: Nat -> List LTyExpr -> Bool
tyListMentionsVar _ [] = False
tyListMentionsVar p (t : ts) = orBool (tyMentionsVar p t) (tyListMentionsVar p ts)

{- | Fuel-bounded contravariant parameter check through arbitrary wrapper TyCons.
Fail-closed on fuel exhaustion or unknown TyCons, tracking visited TyCons so
strictly positive recursive wrappers terminate cleanly.
-}
varOccursNegInTy :: LSig -> Nat -> List Nat -> Nat -> LTyExpr -> Bool
varOccursNegInTy _ Zero _ _ _ = True
varOccursNegInTy sig (Succ fuel) visited p ty = varOccursNegBody sig fuel visited p ty

varOccursNegBody :: LSig -> Nat -> List Nat -> Nat -> LTyExpr -> Bool
varOccursNegBody _ _ _ _ LTType0 = False
varOccursNegBody _ _ _ _ LTType1 = False
varOccursNegBody _ _ _ _ (LTVar _) = False
varOccursNegBody sig fuel visited p (LTFun a b) =
    orBool (tyMentionsVar p a) (varOccursNegInTy sig fuel visited p b)
varOccursNegBody sig fuel visited p (LTForallL0 b) =
    varOccursNegInTy sig fuel visited (Succ p) b
varOccursNegBody _ _ _ p (LTEq a b) =
    orBool (tyMentionsVar p a) (tyMentionsVar p b)
varOccursNegBody sig fuel visited p (LTCon cid args) =
    argsVarNeg sig fuel visited cid p Zero args

argsVarNegStep :: Bool -> LSig -> Nat -> List Nat -> Nat -> Nat -> Nat -> LTyExpr -> List LTyExpr -> Bool
argsVarNegStep True sig fuel visited cid p idx _ as =
    orBool (paramOccursNeg sig fuel visited cid idx) (argsVarNeg sig fuel visited cid p (Succ idx) as)
argsVarNegStep False sig fuel visited cid p idx a as =
    orBool (varOccursNegInTy sig fuel visited p a) (argsVarNeg sig fuel visited cid p (Succ idx) as)

argsVarNeg :: LSig -> Nat -> List Nat -> Nat -> Nat -> Nat -> List LTyExpr -> Bool
argsVarNeg _ _ _ _ _ _ [] = False
argsVarNeg sig fuel visited cid p idx (a : as) =
    argsVarNegStep (tyMentionsVar p a) sig fuel visited cid p idx a as

paramOccursNegFlag :: LFlag -> LSig -> Nat -> List Nat -> Nat -> Nat -> List LCon -> Bool
paramOccursNegFlag FNormal sig fuel visited cid p cons = consParamNeg sig fuel (cid : visited) p cons
paramOccursNegFlag FNewtype sig fuel visited cid p cons = consParamNeg sig fuel (cid : visited) p cons
paramOccursNegFlag FOpenFamily _ _ _ _ _ _ = True
paramOccursNegFlag FTrusted _ _ _ _ _ _ = True
paramOccursNegFlag FTerminating _ _ _ _ _ _ = True

paramOccursNegDecl :: LSig -> Nat -> List Nat -> Nat -> Nat -> LDecl -> Bool
paramOccursNegDecl sig fuel visited cid p (MkLDecl _ fl _ cons) =
    paramOccursNegFlag fl sig fuel visited cid p cons

paramOccursNegMb :: LSig -> Nat -> List Nat -> Nat -> Nat -> Maybe LDecl -> Bool
paramOccursNegMb _ _ _ _ _ Nothing = True
paramOccursNegMb sig fuel visited cid p (Just d) = paramOccursNegDecl sig fuel visited cid p d

paramOccursNegVisited :: Bool -> LSig -> Nat -> List Nat -> Nat -> Nat -> Bool
paramOccursNegVisited True _ _ _ _ _ = False
paramOccursNegVisited False sig fuel visited cid p =
    paramOccursNegMb sig fuel visited cid p (lookupLDecl sig cid)

paramOccursNeg :: LSig -> Nat -> List Nat -> Nat -> Nat -> Bool
paramOccursNeg _ Zero _ _ _ = True
paramOccursNeg sig (Succ fuel) visited cid p =
    paramOccursNegVisited (elemNat cid visited) sig fuel visited cid p

consParamNeg :: LSig -> Nat -> List Nat -> Nat -> List LCon -> Bool
consParamNeg _ _ _ _ [] = False
consParamNeg sig fuel visited p (c : rest) =
    orBool (conParamNeg sig fuel visited p c) (consParamNeg sig fuel visited p rest)

conParamNeg :: LSig -> Nat -> List Nat -> Nat -> LCon -> Bool
conParamNeg sig fuel visited p (MkLCon _ _ eqs theta args) =
    orBool (eqsVarNeg p eqs) (orBool (tyListMentionsVar p theta) (tyListVarNeg sig fuel visited p args))

eqsVarNeg :: Nat -> List LEqConstraint -> Bool
eqsVarNeg _ [] = False
eqsVarNeg p (c : rest) = orBool (eqVarNeg p c) (eqsVarNeg p rest)

eqVarNeg :: Nat -> LEqConstraint -> Bool
eqVarNeg p (MkLEqConstraint l r) = orBool (tyMentionsVar p l) (tyMentionsVar p r)

tyListVarNeg :: LSig -> Nat -> List Nat -> Nat -> List LTyExpr -> Bool
tyListVarNeg _ _ _ _ [] = False
tyListVarNeg sig fuel visited p (t : ts) =
    orBool (varOccursNegInTy sig fuel visited p t) (tyListVarNeg sig fuel visited p ts)

-- | Check that a type expression is a valid closed-world L0 type.
checkL0Flag :: LFlag -> LSig -> List LTyExpr -> CheckResult
checkL0Flag FNormal sig args = checkL0TyList sig args
checkL0Flag FNewtype sig args = checkL0TyList sig args
checkL0Flag FOpenFamily _ _ = CheckFail ErrOpenTypeFamily
checkL0Flag FTrusted _ _ = CheckFail ErrTrustedOrTerminating
checkL0Flag FTerminating _ _ = CheckFail ErrTrustedOrTerminating

checkL0Decl :: LSig -> List LTyExpr -> LDecl -> CheckResult
checkL0Decl sig args (MkLDecl _ fl _ _) = checkL0Flag fl sig args

checkL0Mb :: LSig -> List LTyExpr -> Maybe LDecl -> CheckResult
checkL0Mb _ _ Nothing = CheckFail ErrUnknownCon
checkL0Mb sig args (Just d) = checkL0Decl sig args d

checkL0TyExpr :: LSig -> LTyExpr -> CheckResult
checkL0TyExpr _ LTType0 = CheckFail ErrTypeInType
checkL0TyExpr _ LTType1 = CheckFail ErrTypeInType
checkL0TyExpr _ (LTVar _) = CheckOk
checkL0TyExpr _ (LTForallL0 _) = CheckFail ErrImpredicativeArg
checkL0TyExpr sig (LTFun a b) = andRes (checkL0TyExpr sig a) (checkL0TyExpr sig b)
checkL0TyExpr sig (LTEq a b) = andRes (checkL0TyExpr sig a) (checkL0TyExpr sig b)
checkL0TyExpr sig (LTCon cid args) = checkL0Mb sig args (lookupLDecl sig cid)

checkL0TyList :: LSig -> List LTyExpr -> CheckResult
checkL0TyList _ [] = CheckOk
checkL0TyList sig (t : ts) = andRes (checkL0TyExpr sig t) (checkL0TyList sig ts)

-- | Check strict positivity of target TyCon inside one field type.
checkStrictPosFun :: Bool -> LSig -> Nat -> Nat -> LTyExpr -> LTyExpr -> CheckResult
checkStrictPosFun True _ _ _ _ _ = CheckFail ErrNonPositiveDirect
checkStrictPosFun False sig fuel target a b =
    andRes (checkL0TyExpr sig a) (checkStrictPosField sig fuel target b)

checkStrictPosEq :: Bool -> LSig -> LTyExpr -> LTyExpr -> CheckResult
checkStrictPosEq True _ _ _ = CheckFail ErrNonPositiveTheta
checkStrictPosEq False sig a b = andRes (checkL0TyExpr sig a) (checkL0TyExpr sig b)

checkStrictPosFlag :: LFlag -> LSig -> Nat -> Nat -> Nat -> List LTyExpr -> CheckResult
checkStrictPosFlag FNormal sig fuel target cid args = checkWrapperArgs sig fuel target cid Zero args
checkStrictPosFlag FNewtype sig fuel target cid args = checkWrapperArgs sig fuel target cid Zero args
checkStrictPosFlag FOpenFamily _ _ _ _ _ = CheckFail ErrOpenTypeFamily
checkStrictPosFlag FTrusted _ _ _ _ _ = CheckFail ErrTrustedOrTerminating
checkStrictPosFlag FTerminating _ _ _ _ _ = CheckFail ErrTrustedOrTerminating

checkStrictPosDecl :: LSig -> Nat -> Nat -> Nat -> List LTyExpr -> LDecl -> CheckResult
checkStrictPosDecl sig fuel target cid args (MkLDecl _ fl _ _) =
    checkStrictPosFlag fl sig fuel target cid args

checkStrictPosMb :: LSig -> Nat -> Nat -> Nat -> List LTyExpr -> Maybe LDecl -> CheckResult
checkStrictPosMb _ _ _ _ _ Nothing = CheckFail ErrUnknownCon
checkStrictPosMb sig fuel target cid args (Just d) =
    checkStrictPosDecl sig fuel target cid args d

checkStrictPosField :: LSig -> Nat -> Nat -> LTyExpr -> CheckResult
checkStrictPosField _ _ _ LTType0 = CheckFail ErrTypeInType
checkStrictPosField _ _ _ LTType1 = CheckFail ErrTypeInType
checkStrictPosField _ _ _ (LTVar _) = CheckOk
checkStrictPosField _ _ _ (LTForallL0 _) = CheckFail ErrImpredicativeArg
checkStrictPosField sig fuel target (LTFun a b) =
    checkStrictPosFun (tyMentionsCon target a) sig fuel target a b
checkStrictPosField sig _ target (LTEq a b) =
    checkStrictPosEq (orBool (tyMentionsCon target a) (tyMentionsCon target b)) sig a b
checkStrictPosField sig fuel target (LTCon cid args) =
    checkStrictPosMb sig fuel target cid args (lookupLDecl sig cid)

checkWrapperNegStep :: Bool -> LSig -> Nat -> Nat -> Nat -> Nat -> LTyExpr -> List LTyExpr -> CheckResult
checkWrapperNegStep True _ _ _ _ _ _ _ = CheckFail ErrNonPositiveWrapper
checkWrapperNegStep False sig fuel target cid idx a as =
    andRes (checkStrictPosField sig fuel target a) (checkWrapperArgs sig fuel target cid (Succ idx) as)

checkWrapperArgStep :: Bool -> LSig -> Nat -> Nat -> Nat -> Nat -> LTyExpr -> List LTyExpr -> CheckResult
checkWrapperArgStep True sig fuel target cid idx a as =
    checkWrapperNegStep (paramOccursNeg sig fuel [] cid idx) sig fuel target cid idx a as
checkWrapperArgStep False sig fuel target cid idx a as =
    andRes (checkL0TyExpr sig a) (checkWrapperArgs sig fuel target cid (Succ idx) as)

checkWrapperArgs :: LSig -> Nat -> Nat -> Nat -> Nat -> List LTyExpr -> CheckResult
checkWrapperArgs _ _ _ _ _ [] = CheckOk
checkWrapperArgs sig fuel target cid idx (a : as) =
    checkWrapperArgStep (tyMentionsCon target a) sig fuel target cid idx a as

checkEqStep3 :: Bool -> LSig -> Nat -> LTyExpr -> LTyExpr -> List LEqConstraint -> CheckResult
checkEqStep3 True _ _ _ _ _ = CheckFail ErrNonPositiveTheta
checkEqStep3 False sig target l r rest =
    andRes (andRes (checkL0TyExpr sig l) (checkL0TyExpr sig r)) (checkEqSpecs sig target rest)

checkEqStep2 :: Bool -> LSig -> Nat -> LTyExpr -> LTyExpr -> List LEqConstraint -> CheckResult
checkEqStep2 True _ _ _ _ _ = CheckFail ErrOpenTypeFamily
checkEqStep2 False sig target l r rest =
    checkEqStep3 (orBool (tyMentionsCon target l) (tyMentionsCon target r)) sig target l r rest

checkEqStep1 :: Bool -> LSig -> Nat -> LTyExpr -> LTyExpr -> List LEqConstraint -> CheckResult
checkEqStep1 True _ _ _ _ _ = CheckFail ErrImpredicativeTheta
checkEqStep1 False sig target l r rest =
    checkEqStep2 (orBool (tyHasOpenFam sig l) (tyHasOpenFam sig r)) sig target l r rest

checkEqOne :: LSig -> Nat -> LEqConstraint -> List LEqConstraint -> CheckResult
checkEqOne sig target (MkLEqConstraint l r) rest =
    checkEqStep1 (orBool (tyHasImpred l) (tyHasImpred r)) sig target l r rest

checkEqSpecs :: LSig -> Nat -> List LEqConstraint -> CheckResult
checkEqSpecs _ _ [] = CheckOk
checkEqSpecs sig target (c : rest) = checkEqOne sig target c rest

checkThetaStep3 :: Bool -> LSig -> Nat -> LTyExpr -> List LTyExpr -> CheckResult
checkThetaStep3 True _ _ _ _ = CheckFail ErrNonPositiveTheta
checkThetaStep3 False sig target t ts = andRes (checkL0TyExpr sig t) (checkTheta sig target ts)

checkThetaStep2 :: Bool -> LSig -> Nat -> LTyExpr -> List LTyExpr -> CheckResult
checkThetaStep2 True _ _ _ _ = CheckFail ErrOpenTypeFamily
checkThetaStep2 False sig target t ts =
    checkThetaStep3 (tyMentionsCon target t) sig target t ts

checkThetaStep1 :: Bool -> LSig -> Nat -> LTyExpr -> List LTyExpr -> CheckResult
checkThetaStep1 True _ _ _ _ = CheckFail ErrImpredicativeTheta
checkThetaStep1 False sig target t ts =
    checkThetaStep2 (tyHasOpenFam sig t) sig target t ts

checkTheta :: LSig -> Nat -> List LTyExpr -> CheckResult
checkTheta _ _ [] = CheckOk
checkTheta sig target (t : ts) = checkThetaStep1 (tyHasImpred t) sig target t ts

checkFieldList :: LSig -> Nat -> Nat -> List LTyExpr -> CheckResult
checkFieldList _ _ _ [] = CheckOk
checkFieldList sig fuel target (t : ts) =
    andRes (checkStrictPosField sig fuel target t) (checkFieldList sig fuel target ts)

checkCon :: LSig -> Nat -> Nat -> LCon -> CheckResult
checkCon sig fuel target (MkLCon _ _ eqs theta args) =
    andRes (checkEqSpecs sig target eqs) (andRes (checkTheta sig target theta) (checkFieldList sig fuel target args))

checkCons :: LSig -> Nat -> Nat -> List LCon -> CheckResult
checkCons _ _ _ [] = CheckOk
checkCons sig fuel target (c : cs) = andRes (checkCon sig fuel target c) (checkCons sig fuel target cs)

checkDeclFlag :: LFlag -> LSig -> Nat -> Nat -> List LCon -> CheckResult
checkDeclFlag FNormal sig fuel cid cons = checkCons sig fuel cid cons
checkDeclFlag FNewtype sig fuel cid cons = checkCons sig fuel cid cons
checkDeclFlag FOpenFamily _ _ _ _ = CheckFail ErrOpenTypeFamily
checkDeclFlag FTrusted _ _ _ _ = CheckFail ErrTrustedOrTerminating
checkDeclFlag FTerminating _ _ _ _ = CheckFail ErrTrustedOrTerminating

checkDecl :: LSig -> Nat -> LDecl -> CheckResult
checkDecl sig fuel (MkLDecl cid fl _ cons) = checkDeclFlag fl sig fuel cid cons

checkAllDeclsStep :: CheckResult -> LSig -> Nat -> LSig -> CheckResult
checkAllDeclsStep CheckOk sig fuel ds = checkAllDecls sig fuel ds
checkAllDeclsStep (CheckFail e) _ _ _ = CheckFail e

checkAllDecls :: LSig -> Nat -> LSig -> CheckResult
checkAllDecls _ _ [] = CheckOk
checkAllDecls sig fuel (d : ds) = checkAllDeclsStep (checkDecl sig fuel d) sig fuel ds

-- | Fail-closed Variant A signature checker.
checkLogicalSig :: LSig -> CheckResult
checkLogicalSig sig = checkAllDecls sig (Succ (Succ (sigLen sig))) sig

{- | Fail-closed Variant A logical type checker: checks the target type and
every declaration in the closed signature.
-}
checkLogicalTy :: LSig -> LTyExpr -> CheckResult
checkLogicalTy sig ty = andRes (checkL0TyExpr sig ty) (checkLogicalSig sig)

-- Numeric IDs for concrete signatures:
-- 0 = Void, 1 = Unit, 2 = Bool, 3 = Nat, 4 = Tree, 5 = List, 6 = Vec,
-- 7 = Op / BadTheta / ImpredTheta / OpenF / TrustedT / Mu, 8 = Bad / BadOpenFam

n0 :: Nat
n0 = Zero

n1 :: Nat
n1 = Succ Zero

n2 :: Nat
n2 = Succ n1

n3 :: Nat
n3 = Succ n2

n4 :: Nat
n4 = Succ n3

n5 :: Nat
n5 = Succ n4

n6 :: Nat
n6 = Succ n5

n7 :: Nat
n7 = Succ n6

n8 :: Nat
n8 = Succ n7

declVoid :: LDecl
declVoid = MkLDecl n0 FNormal Zero []

declUnit :: LDecl
declUnit = MkLDecl n1 FNormal Zero [MkLCon Zero Zero [] [] []]

declBool :: LDecl
declBool = MkLDecl n2 FNormal Zero [MkLCon Zero Zero [] [] [], MkLCon Zero Zero [] [] []]

-- | Positive reference signature containing Void, Unit, Bool, Nat, Tree, List, and Vec.
sigNatTreeListVec :: LSig
sigNatTreeListVec =
    [ declVoid
    , declUnit
    , declBool
    , MkLDecl n3 FNormal Zero [MkLCon Zero Zero [] [] [], MkLCon Zero Zero [] [] [LTCon n3 []]]
    , MkLDecl n4 FNormal Zero [MkLCon Zero Zero [] [] [], MkLCon Zero Zero [] [] [LTCon n4 [], LTCon n4 []]]
    , MkLDecl n5 FNormal n1 [MkLCon n1 Zero [] [] [], MkLCon n1 Zero [] [] [LTVar Zero, LTCon n5 [LTVar Zero]]]
    , MkLDecl n6 FNormal n2 [MkLCon n2 Zero [] [] [], MkLCon n2 n1 [] [] [LTVar Zero, LTCon n6 [LTVar Zero, LTVar n1]]]
    ]

{- | Bypass 1: contravariant wrapper @data Op a = Op (a -> Void)@ with
non-regular GADT @MkOp :: Op a -> Bad True a; MkRec :: Bad True (Bad False ()) -> Bad False ()@.
-}
sigBypass1OpBad :: LSig
sigBypass1OpBad =
    [ declVoid
    , declUnit
    , declBool
    , MkLDecl n7 FNormal n1 [MkLCon n1 Zero [] [] [LTFun (LTVar Zero) (LTCon n0 [])]]
    , MkLDecl
        n8
        FNormal
        n2
        [ MkLCon n2 Zero [] [] [LTCon n7 [LTVar n1]]
        , MkLCon Zero Zero [] [] [LTCon n8 [LTCon n2 [], LTCon n8 [LTCon n2 [], LTCon n1 []]]]
        ]
    ]

{- | Bypass 2: non-positive recursion hidden in GADT constraint
@data BadTheta a where MkBT :: (a ~ (BadTheta a -> Void)) => a -> BadTheta a@.
-}
sigBypass2BadTheta :: LSig
sigBypass2BadTheta =
    [ declVoid
    , MkLDecl
        n7
        FNormal
        n1
        [MkLCon n1 Zero [] [LTEq (LTVar Zero) (LTFun (LTCon n7 [LTVar Zero]) (LTCon n0 []))] [LTVar Zero]]
    ]

{- | Bypass 3: impredicative @L1@ type hidden in GADT constraint
@data ImpredTheta a where MkImp :: (a ~ (forall b. b -> b)) => a -> ImpredTheta a@.
-}
sigBypass3ImpredTheta :: LSig
sigBypass3ImpredTheta =
    [ MkLDecl
        n7
        FNormal
        n1
        [MkLCon n1 Zero [] [LTEq (LTVar Zero) (LTForallL0 (LTFun (LTVar Zero) (LTVar Zero)))] [LTVar Zero]]
    ]

{- | Bypass 4a: open type family inside a datatype
@type family OpenF a; data BadOpenFam = MkBadOpenFam (OpenF BadOpenFam)@.
-}
sigBypass4BadOpenFam :: LSig
sigBypass4BadOpenFam =
    [ declUnit
    , MkLDecl n7 FOpenFamily n1 []
    , MkLDecl n8 FNormal Zero [MkLCon Zero Zero [] [] [LTCon n7 [LTCon n8 []]]]
    ]

-- | Bypass 4b: standalone open type family signature for testing @OpenF ()@.
sigOpenFOnly :: LSig
sigOpenFOnly = [declUnit, MkLDecl n7 FOpenFamily n1 []]

-- | Trusted pragma bypass rejected by fail-closed Variant A checking.
sigTrustedBypass :: LSig
sigTrustedBypass = [MkLDecl n7 FTrusted Zero []]

-- | Terminating pragma bypass rejected by fail-closed Variant A checking.
sigTerminatingBypass :: LSig
sigTerminatingBypass = [MkLDecl n7 FTerminating Zero []]

-- | Direct negative recursive datatype @data Mu = MkMu (Mu -> Void)@.
sigDirectNegMu :: LSig
sigDirectNegMu =
    [ declVoid
    , MkLDecl n7 FNormal Zero [MkLCon Zero Zero [] [] [LTFun (LTCon n7 []) (LTCon n0 [])]]
    ]

--------------------------------------------------------------------------------
-- Section 6: Flagship verified System DE terms
--------------------------------------------------------------------------------

-- | Existential pack for a closed logical proof term of a given type.
data ClosedProof (ty :: DTm) where
    MkClosedProof ::
        forall ty tm.
        DTmWrap tm ->
        DHasType [] ModeL tm ty ->
        ClosedProof ty

{- | Existential pack for transporting a term across @size (mirror t) ~_L size t@
with zero-cost erasure witnesses on both 'DErased' and 'RTerm'.
-}
data ReflectedMirrorSize (x :: DTm) (t :: DTm) (motBody :: DTm) where
    MkReflectedMirrorSize ::
        forall x t motBody co.
        DHasType [] ModeL (DConv x co) (substDTm Zero (appL treeSizeTm t) motBody) ->
        eraseDTm (DConv x co) :~: eraseDTm x ->
        eraseToRTerm (DConv x co) :~: eraseToRTerm x ->
        ReflectedMirrorSize x t motBody

-- Compact local typing helpers for building System DE derivations

arrL :: DTm -> DTm -> DTm
arrL a b = DPi (MkDelta RRel ModeL) a b

appL :: DTm -> DTm -> DTm
appL f x = DApp f (MkDelta RRel ModeL) x

absL :: DTm -> DTm -> DTm
absL a body = DAbs (MkDelta RRel ModeL) a body

betaAppEq ::
    forall g a b ty arg.
    foreach (g' :: DCtx) (arg' :: DTm) (b' :: DTm) ->
    g' :~: g ->
    arg' :~: arg ->
    b' :~: b ->
    DHasType g ModeL (appL (absL a b) arg) ty ->
    DDefEq g [] ModeL (DCoRed (appL (absL a b) arg) (substDTm Zero arg b)) (appL (absL a b) arg) (substDTm Zero arg b)
betaAppEq g' arg' b' Refl Refl Refl dApp = E_Red (AB_AppAbs arg' b' dApp) (preserveABeta g' dApp (AB_AppAbs arg' b' dApp))

-- Helper for non-dependent logical application congruence when codomain is closed DNat or DTree
appCongNat ::
    forall g g1 g2 f1 f2 x1 x2.
    foreach (g' :: DCtx) ->
    g' :~: g ->
    DDefEq g [] ModeL g1 f1 f2 ->
    DDefEq g [] ModeL g2 x1 x2 ->
    DHasType g ModeL (appL f1 x1) DNat ->
    DHasType g ModeL (appL f2 x2) DNat ->
    DDefEqExists g ModeL (appL f1 x1) (appL f2 x2)
appCongNat g' Refl eqF eqX d1 d2 =
    case T_Nat (ctxOkMeetRel g' (typingCtxOk d1)) of
        dNat -> case E_Refl dNat of
            dRefl ->
                case E_Trans (E_Sym (E_Red (AB_ConvRefl (T_Conv d1 (IsTyPoly (PolyBase dNat)) dRefl) dRefl) d1)) (E_AppCong ModeL eqF eqX d1 d2 dRefl) of
                    eqOut -> case coOfDefEq eqOut of MkDCoWrap coOut -> MkDDefEqExists coOut eqOut

appCongTree ::
    forall g g1 g2 f1 f2 x1 x2.
    foreach (g' :: DCtx) ->
    g' :~: g ->
    DDefEq g [] ModeL g1 f1 f2 ->
    DDefEq g [] ModeL g2 x1 x2 ->
    DHasType g ModeL (appL f1 x1) DTree ->
    DHasType g ModeL (appL f2 x2) DTree ->
    DDefEqExists g ModeL (appL f1 x1) (appL f2 x2)
appCongTree g' Refl eqF eqX d1 d2 =
    case T_Tree (ctxOkMeetRel g' (typingCtxOk d1)) of
        dTree -> case E_Refl dTree of
            dRefl ->
                case E_Trans (E_Sym (E_Red (AB_ConvRefl (T_Conv d1 (IsTyPoly (PolyBase dTree)) dRefl) dRefl) d1)) (E_AppCong ModeL eqF eqX d1 d2 dRefl) of
                    eqOut -> case coOfDefEq eqOut of MkDCoWrap coOut -> MkDDefEqExists coOut eqOut

appCongNatFn ::
    forall g g1 g2 f1 f2 x1 x2.
    foreach (g' :: DCtx) ->
    g' :~: g ->
    DDefEq g [] ModeL g1 f1 f2 ->
    DDefEq g [] ModeL g2 x1 x2 ->
    DHasType g ModeL (appL f1 x1) (arrL DNat DNat) ->
    DHasType g ModeL (appL f2 x2) (arrL DNat DNat) ->
    DDefEqExists g ModeL (appL f1 x1) (appL f2 x2)
appCongNatFn g' Refl eqF eqX d1 d2 =
    case meetCtxRelIdem g' of
        Refl ->
            case ctxOkMeetRel g' (typingCtxOk d1) of
                ok -> case T_Nat ok of
                    dNat -> case T_PiL0 RRel ModeL DNat (DomL0 dNat) (T_Nat (CtxCons ok (IsTyPoly (PolyBase dNat)))) of
                        dArr -> case E_Refl dArr of
                            dRefl ->
                                case E_Trans (E_Sym (E_Red (AB_ConvRefl (T_Conv d1 (IsTyPoly (PolyBase dArr)) dRefl) dRefl) d1)) (E_AppCong ModeL eqF eqX d1 d2 dRefl) of
                                    eqOut -> case coOfDefEq eqOut of MkDCoWrap coOut -> MkDDefEqExists coOut eqOut

-- | Natural-number addition term in System DE via 'DInd'.
natAddTm :: DTm
natAddTm =
    absL
        DNat
        ( absL
            DNat
            ( DInd
                (DVar (Succ Zero))
                (DVar Zero)
                (absL DNat (DSucc (DVar Zero)))
                (arrL DNat DNat)
            )
        )

-- | Type of natural-number addition: @Nat -> Nat -> Nat@.
natAddTy :: DTm
natAddTy = arrL DNat (arrL DNat DNat)

-- | Closed logical typing derivation for 'natAddTm'.
natAddTyped :: DHasType [] ModeL natAddTm natAddTy
natAddTyped =
    let ok0 = CtxNil
        dNat0 = T_Nat ok0
        ok1 = CtxCons ok0 (IsTyPoly (PolyBase dNat0))
        dNat1 = T_Nat ok1
        ok2 = CtxCons ok1 (IsTyPoly (PolyBase dNat1))
        dNat2 = T_Nat ok2
        ok3 = CtxCons ok2 (IsTyPoly (PolyBase dNat2))
        dNat3 = T_Nat ok3
        ok4 = CtxCons ok3 (IsTyPoly (PolyBase dNat3))
        dNat4 = T_Nat ok4
        dPi1 = T_PiL0 RRel ModeL DNat (DomL0 dNat1) dNat2
        dPi0 = T_PiL0 RRel ModeL DNat (DomL0 dNat0) dPi1
        dStepPi = T_PiL0 RRel ModeL DNat (DomL0 dNat3) dNat4
        dStep = T_Abs RRel ModeL DNat (IsTyPoly (PolyBase dStepPi)) (T_Succ (T_Var Zero ModeLeRefl ok4 (LDHere DNat)))
        dInd =
            T_Ind
                (DVar (Succ Zero))
                DNat
                ModeLeRefl
                dNat3
                (T_Var (Succ Zero) ModeLeRefl ok2 (LDThere DNat (LDHere DNat)))
                (T_Var Zero ModeLeRefl ok2 (LDHere DNat))
                dStep
     in T_Abs RRel ModeL DNat (IsTyPoly (PolyBase dPi0)) (T_Abs RRel ModeL DNat (IsTyPoly (PolyBase dPi1)) dInd)

isTypeAtTm :: DIsTypeAt g m a -> DTmWrap a
isTypeAtTm (IsTyPoly (PolyBase d)) = termOfTyping d
isTypeAtTm (IsTyPoly (PolyAll d)) = case isTypeAtTm (IsTyPoly d) of
    MkDTmWrap b -> MkDTmWrap (DAllL0 b)
isTypeAtTm (IsTyProg d) = termOfTyping d

ctxOkHeadTm :: DCtxOk (MkDCtxEntry (MkDelta RRel ModeL) a : g) -> DTmWrap a
ctxOkHeadTm (CtxCons _ dt) = isTypeAtTm dt
ctxOkHeadTm (CtxConsL0Var _) = MkDTmWrap DType0

ctxOkTail :: DCtxOk (e : g) -> DCtxOk g
ctxOkTail (CtxCons ok _) = ok
ctxOkTail (CtxConsL0Var ok) = ok

weakenClosed1 ::
    forall a1 a ty.
    DCtxOk [MkDCtxEntry (MkDelta RRel ModeL) a1] ->
    DHasType [] ModeL a ty ->
    DHasType [MkDCtxEntry (MkDelta RRel ModeL) a1] ModeL (shiftDTm Zero a) (shiftDTm Zero ty)
weakenClosed1 ok d = case ctxOkHeadTm ok of
    MkDTmWrap a1 -> weakenTyping Zero [MkDCtxEntry (MkDelta RRel ModeL) a1] DCInsZ ok d

weakenClosed2 ::
    forall a2 a1 a ty.
    DCtxOk [MkDCtxEntry (MkDelta RRel ModeL) a2, MkDCtxEntry (MkDelta RRel ModeL) a1] ->
    DHasType [] ModeL a ty ->
    DHasType [MkDCtxEntry (MkDelta RRel ModeL) a2, MkDCtxEntry (MkDelta RRel ModeL) a1] ModeL (shiftDTm Zero (shiftDTm Zero a)) (shiftDTm Zero (shiftDTm Zero ty))
weakenClosed2 ok d =
    case ctxOkTail ok of
        ok1 -> case ctxOkHeadTm ok1 of
            MkDTmWrap a1 -> case ctxOkHeadTm ok of
                MkDTmWrap a2 ->
                    weakenTyping
                        Zero
                        [MkDCtxEntry (MkDelta RRel ModeL) a2, MkDCtxEntry (MkDelta RRel ModeL) a1]
                        DCInsZ
                        ok
                        (weakenClosed1 ok1 d)

weakenClosed3 ::
    forall a3 a2 a1 a ty.
    DCtxOk [MkDCtxEntry (MkDelta RRel ModeL) a3, MkDCtxEntry (MkDelta RRel ModeL) a2, MkDCtxEntry (MkDelta RRel ModeL) a1] ->
    DHasType [] ModeL a ty ->
    DHasType
        [MkDCtxEntry (MkDelta RRel ModeL) a3, MkDCtxEntry (MkDelta RRel ModeL) a2, MkDCtxEntry (MkDelta RRel ModeL) a1]
        ModeL
        (shiftDTm Zero (shiftDTm Zero (shiftDTm Zero a)))
        (shiftDTm Zero (shiftDTm Zero (shiftDTm Zero ty)))
weakenClosed3 ok d =
    case ctxOkTail ok of
        ok2 -> case ctxOkTail ok2 of
            ok1 -> case ctxOkHeadTm ok1 of
                MkDTmWrap a1 -> case ctxOkHeadTm ok2 of
                    MkDTmWrap a2 -> case ctxOkHeadTm ok of
                        MkDTmWrap a3 ->
                            weakenTyping
                                Zero
                                [MkDCtxEntry (MkDelta RRel ModeL) a3, MkDCtxEntry (MkDelta RRel ModeL) a2, MkDCtxEntry (MkDelta RRel ModeL) a1]
                                DCInsZ
                                ok
                                (weakenClosed2 ok2 d)

weakenClosed4 ::
    forall a4 a3 a2 a1 a ty.
    DCtxOk [MkDCtxEntry (MkDelta RRel ModeL) a4, MkDCtxEntry (MkDelta RRel ModeL) a3, MkDCtxEntry (MkDelta RRel ModeL) a2, MkDCtxEntry (MkDelta RRel ModeL) a1] ->
    DHasType [] ModeL a ty ->
    DHasType
        [MkDCtxEntry (MkDelta RRel ModeL) a4, MkDCtxEntry (MkDelta RRel ModeL) a3, MkDCtxEntry (MkDelta RRel ModeL) a2, MkDCtxEntry (MkDelta RRel ModeL) a1]
        ModeL
        (shiftDTm Zero (shiftDTm Zero (shiftDTm Zero (shiftDTm Zero a))))
        (shiftDTm Zero (shiftDTm Zero (shiftDTm Zero (shiftDTm Zero ty))))
weakenClosed4 ok d =
    case ctxOkTail ok of
        ok3 -> case ctxOkTail ok3 of
            ok2 -> case ctxOkTail ok2 of
                ok1 -> case ctxOkHeadTm ok1 of
                    MkDTmWrap a1 -> case ctxOkHeadTm ok2 of
                        MkDTmWrap a2 -> case ctxOkHeadTm ok3 of
                            MkDTmWrap a3 -> case ctxOkHeadTm ok of
                                MkDTmWrap a4 ->
                                    weakenTyping
                                        Zero
                                        [MkDCtxEntry (MkDelta RRel ModeL) a4, MkDCtxEntry (MkDelta RRel ModeL) a3, MkDCtxEntry (MkDelta RRel ModeL) a2, MkDCtxEntry (MkDelta RRel ModeL) a1]
                                        DCInsZ
                                        ok
                                        (weakenClosed3 ok3 d)

weakenClosed5 ::
    forall a5 a4 a3 a2 a1 a ty.
    DCtxOk [MkDCtxEntry (MkDelta RRel ModeL) a5, MkDCtxEntry (MkDelta RRel ModeL) a4, MkDCtxEntry (MkDelta RRel ModeL) a3, MkDCtxEntry (MkDelta RRel ModeL) a2, MkDCtxEntry (MkDelta RRel ModeL) a1] ->
    DHasType [] ModeL a ty ->
    DHasType
        [MkDCtxEntry (MkDelta RRel ModeL) a5, MkDCtxEntry (MkDelta RRel ModeL) a4, MkDCtxEntry (MkDelta RRel ModeL) a3, MkDCtxEntry (MkDelta RRel ModeL) a2, MkDCtxEntry (MkDelta RRel ModeL) a1]
        ModeL
        (shiftDTm Zero (shiftDTm Zero (shiftDTm Zero (shiftDTm Zero (shiftDTm Zero a)))))
        (shiftDTm Zero (shiftDTm Zero (shiftDTm Zero (shiftDTm Zero (shiftDTm Zero ty)))))
weakenClosed5 ok d =
    case ctxOkTail ok of
        ok4 -> case ctxOkTail ok4 of
            ok3 -> case ctxOkTail ok3 of
                ok2 -> case ctxOkTail ok2 of
                    ok1 -> case ctxOkHeadTm ok1 of
                        MkDTmWrap a1 -> case ctxOkHeadTm ok2 of
                            MkDTmWrap a2 -> case ctxOkHeadTm ok3 of
                                MkDTmWrap a3 -> case ctxOkHeadTm ok4 of
                                    MkDTmWrap a4 -> case ctxOkHeadTm ok of
                                        MkDTmWrap a5 ->
                                            weakenTyping
                                                Zero
                                                [MkDCtxEntry (MkDelta RRel ModeL) a5, MkDCtxEntry (MkDelta RRel ModeL) a4, MkDCtxEntry (MkDelta RRel ModeL) a3, MkDCtxEntry (MkDelta RRel ModeL) a2, MkDCtxEntry (MkDelta RRel ModeL) a1]
                                                DCInsZ
                                                ok
                                                (weakenClosed4 ok4 d)

-- Helper: prove @add 0 n ~_L n@ in any context where @add@ and @n@ are typed.
eqAddZeroL ::
    forall g n.
    foreach (g' :: DCtx) ->
    g' :~: g ->
    DHasType g ModeL natAddTm natAddTy ->
    DHasType g ModeL n DNat ->
    DDefEqExists g ModeL (appL (appL natAddTm DZero) n) n
eqAddZeroL g' Refl dAdd dN =
    case termOfTyping dN of
        MkDTmWrap n ->
            case typingCtxOk dN of
                ok ->
                    case T_Zero ok of
                        dZ ->
                            case T_App RRel ModeL DZero (arrL DNat DNat) dAdd (CT_Rel dZ) of
                                dApp1 ->
                                    case betaAppEq g' DZero (absL DNat (DInd (DVar (Succ Zero)) (DVar Zero) (absL DNat (DSucc (DVar Zero))) (arrL DNat DNat))) Refl Refl Refl dApp1 of
                                        eq1 ->
                                            case preserveABeta g' dApp1 (AB_AppAbs DZero (absL DNat (DInd (DVar (Succ Zero)) (DVar Zero) (absL DNat (DSucc (DVar Zero))) (arrL DNat DNat))) dApp1) of
                                                dMid ->
                                                    case T_App RRel ModeL n DNat dApp1 (CT_Rel dN) of
                                                        dApp2 ->
                                                            case T_App RRel ModeL n DNat dMid (CT_Rel dN) of
                                                                dApp2Mid ->
                                                                    case appCongNat g' Refl eq1 (E_Refl dN) dApp2 dApp2Mid of
                                                                        MkDDefEqExists _ eqCong ->
                                                                            case betaAppEq g' n (DInd DZero (DVar Zero) (absL DNat (DSucc (DVar Zero))) (arrL DNat DNat)) Refl Refl Refl dApp2Mid of
                                                                                eq2 ->
                                                                                    case preserveABeta g' dApp2Mid (AB_AppAbs n (DInd DZero (DVar Zero) (absL DNat (DSucc (DVar Zero))) (arrL DNat DNat)) dApp2Mid) of
                                                                                        dIndZ ->
                                                                                            case E_Red (AB_IndZero dIndZ) dN of
                                                                                                eq3 -> case E_Trans eqCong (E_Trans eq2 eq3) of
                                                                                                    eqAll -> case coOfDefEq eqAll of MkDCoWrap cAll -> MkDDefEqExists cAll eqAll

-- Helper: prove @add (S k) n ~_L S (add k n)@ in any context where @add@, @k@, @n@ are typed.
eqAddSuccL ::
    forall g k n.
    foreach (g' :: DCtx) ->
    g' :~: g ->
    DHasType g ModeL natAddTm natAddTy ->
    DHasType g ModeL k DNat ->
    DHasType g ModeL n DNat ->
    DDefEqExists g ModeL (appL (appL natAddTm (DSucc k)) n) (DSucc (appL (appL natAddTm k) n))
eqAddSuccL g' Refl dAdd dK dN =
    case termOfTyping dK of
        MkDTmWrap k -> case termOfTyping dN of
            MkDTmWrap n ->
                case substShiftDTm Zero n k of
                    Refl ->
                        case T_Succ dK of
                            dSK ->
                                case T_App RRel ModeL (DSucc k) (arrL DNat DNat) dAdd (CT_Rel dSK) of
                                    dApp1S ->
                                        case betaAppEq g' (DSucc k) (absL DNat (DInd (DVar (Succ Zero)) (DVar Zero) (absL DNat (DSucc (DVar Zero))) (arrL DNat DNat))) Refl Refl Refl dApp1S of
                                            eq1S ->
                                                case preserveABeta g' dApp1S (AB_AppAbs (DSucc k) (absL DNat (DInd (DVar (Succ Zero)) (DVar Zero) (absL DNat (DSucc (DVar Zero))) (arrL DNat DNat))) dApp1S) of
                                                    dMidS ->
                                                        case T_App RRel ModeL n DNat dApp1S (CT_Rel dN) of
                                                            dApp2S ->
                                                                case T_App RRel ModeL n DNat dMidS (CT_Rel dN) of
                                                                    dApp2MidS ->
                                                                        case appCongNat g' Refl eq1S (E_Refl dN) dApp2S dApp2MidS of
                                                                            MkDDefEqExists _ eqCongS ->
                                                                                case betaAppEq g' n (DInd (DSucc (shiftDTm Zero k)) (DVar Zero) (absL DNat (DSucc (DVar Zero))) (arrL DNat DNat)) Refl Refl Refl dApp2MidS of
                                                                                    eq2S ->
                                                                                        case preserveABeta g' dApp2MidS (AB_AppAbs n (DInd (DSucc (shiftDTm Zero k)) (DVar Zero) (absL DNat (DSucc (DVar Zero))) (arrL DNat DNat)) dApp2MidS) of
                                                                                            dIndS ->
                                                                                                case AB_IndSucc k n (absL DNat (DSucc (DVar Zero))) dIndS of
                                                                                                    abS ->
                                                                                                        case preserveABeta g' dIndS abS of
                                                                                                            dStepApp ->
                                                                                                                case E_Red abS dStepApp of
                                                                                                                    eq3S ->
                                                                                                                        case betaAppEq g' (DInd k n (absL DNat (DSucc (DVar Zero))) (arrL DNat DNat)) (DSucc (DVar Zero)) Refl Refl Refl dStepApp of
                                                                                                                            eq4S ->
                                                                                                                                case T_App RRel ModeL k (arrL DNat DNat) dAdd (CT_Rel dK) of
                                                                                                                                    dApp1K ->
                                                                                                                                        case betaAppEq g' k (absL DNat (DInd (DVar (Succ Zero)) (DVar Zero) (absL DNat (DSucc (DVar Zero))) (arrL DNat DNat))) Refl Refl Refl dApp1K of
                                                                                                                                            eq1K ->
                                                                                                                                                case preserveABeta g' dApp1K (AB_AppAbs k (absL DNat (DInd (DVar (Succ Zero)) (DVar Zero) (absL DNat (DSucc (DVar Zero))) (arrL DNat DNat))) dApp1K) of
                                                                                                                                                    dMidK ->
                                                                                                                                                        case T_App RRel ModeL n DNat dApp1K (CT_Rel dN) of
                                                                                                                                                            dApp2K ->
                                                                                                                                                                case T_App RRel ModeL n DNat dMidK (CT_Rel dN) of
                                                                                                                                                                    dApp2MidK ->
                                                                                                                                                                        case appCongNat g' Refl eq1K (E_Refl dN) dApp2K dApp2MidK of
                                                                                                                                                                            MkDDefEqExists _ eqCongK ->
                                                                                                                                                                                case betaAppEq g' n (DInd (shiftDTm Zero k) (DVar Zero) (absL DNat (DSucc (DVar Zero))) (arrL DNat DNat)) Refl Refl Refl dApp2MidK of
                                                                                                                                                                                    eq2K ->
                                                                                                                                                                                        case E_SuccCong (E_Sym (E_Trans eqCongK eq2K)) (preserveABeta g' dApp2MidK (AB_AppAbs n (DInd (shiftDTm Zero k) (DVar Zero) (absL DNat (DSucc (DVar Zero))) (arrL DNat DNat)) dApp2MidK)) of
                                                                                                                                                                                            eqBack ->
                                                                                                                                                                                                case E_Trans eqCongS (E_Trans eq2S (E_Trans eq3S (E_Trans eq4S eqBack))) of
                                                                                                                                                                                                    eqAll -> case coOfDefEq eqAll of MkDCoWrap cAll -> MkDDefEqExists cAll eqAll

-- | Type of right-identity for addition: @forall (m : %L Nat). add m 0 ~_L m@.
addZeroRTy :: DTm
addZeroRTy = arrL DNat (DEq ModeL (appL (appL natAddTm (DVar Zero)) DZero) (DVar Zero))

-- | Closed logical proof of @forall (m : %L Nat). add m 0 ~_L m@ via 'DInd' and 'E_Reflect'.
addZeroRProof :: ClosedProof addZeroRTy
addZeroRProof =
    let ok0 = CtxNil
        dNat0 = T_Nat ok0
        ok1 = CtxCons ok0 (IsTyPoly (PolyBase dNat0))
        dNat1 = T_Nat ok1
        dAdd1 = weakenClosed1 ok1 natAddTyped
        dM1 = T_Var Zero ModeLeRefl ok1 (LDHere DNat)
        dZ1 = T_Zero ok1
        dAddMZ1 = T_App RRel ModeL DZero DNat (T_App RRel ModeL (DVar Zero) (arrL DNat DNat) dAdd1 (CT_Rel dM1)) (CT_Rel dZ1)
        dMot1 = T_Eq ModeL dAddMZ1 dM1
        dPi0 = T_PiL0 RRel ModeL DNat (DomL0 dNat0) dMot1
        ok2 = CtxCons ok1 (IsTyPoly (PolyBase dNat1))
        dAdd2 = weakenClosed2 ok2 natAddTyped
        dK2 = T_Var Zero ModeLeRefl ok2 (LDHere DNat)
        dZ2 = T_Zero ok2
        dAddKZ2 = T_App RRel ModeL DZero DNat (T_App RRel ModeL (DVar Zero) (arrL DNat DNat) dAdd2 (CT_Rel dK2)) (CT_Rel dZ2)
        dMot2 = T_Eq ModeL dAddKZ2 dK2
        ok3 = CtxCons ok2 (IsTyPoly (PolyBase dMot2))
        dAdd3 = weakenClosed3 ok3 natAddTyped
        dK3 = T_Var (Succ Zero) ModeLeRefl ok3 (LDThere DNat (LDHere DNat))
        dZ3 = T_Zero ok3
        dAddKZ3 = T_App RRel ModeL DZero DNat (T_App RRel ModeL (DVar (Succ Zero)) (arrL DNat DNat) dAdd3 (CT_Rel dK3)) (CT_Rel dZ3)
        dAddSKZ3 = T_App RRel ModeL DZero DNat (T_App RRel ModeL (DSucc (DVar (Succ Zero))) (arrL DNat DNat) dAdd3 (CT_Rel (T_Succ dK3))) (CT_Rel dZ3)
        dMotS3 = T_Eq ModeL dAddSKZ3 (T_Succ dK3)
        dStepPi2 = T_PiL0 RRel ModeL (DEq ModeL (appL (appL natAddTm (DVar Zero)) DZero) (DVar Zero)) (DomL0 dMot2) dMotS3
        dIH = T_Var Zero ModeLeRefl ok3 (LDHere (DEq ModeL (appL (appL natAddTm (DVar Zero)) DZero) (DVar Zero)))
     in case eqAddZeroL [MkDCtxEntry (MkDelta RRel ModeL) DNat] Refl dAdd1 dZ1 of
            MkDDefEqExists _ eqB ->
                case eqAddSuccL [MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL (appL natAddTm (DVar Zero)) DZero) (DVar Zero)), MkDCtxEntry (MkDelta RRel ModeL) DNat, MkDCtxEntry (MkDelta RRel ModeL) DNat] Refl dAdd3 dK3 dZ3 of
                    MkDDefEqExists _ eq1 ->
                        case E_Reflect [] (DVar Zero) (appL (appL natAddTm (DVar (Succ Zero))) DZero) (DVar (Succ Zero)) ModeLeRefl ok3 dIH dAddKZ3 dK3 of
                            eqIH ->
                                case T_Reify ModeL (IsTyPoly (PolyBase (T_Eq ModeL (T_App RRel ModeL DZero DNat (T_App RRel ModeL DZero (arrL DNat DNat) dAdd1 (CT_Rel dZ1)) (CT_Rel dZ1)) dZ1))) eqB of
                                    dBase ->
                                        case T_Abs RRel ModeL (DEq ModeL (appL (appL natAddTm (DVar Zero)) DZero) (DVar Zero)) (IsTyPoly (PolyBase dStepPi2)) (T_Reify ModeL (IsTyPoly (PolyBase dMotS3)) (E_Trans eq1 (E_SuccCong eqIH dAddKZ3))) of
                                            dStep ->
                                                case T_Abs RRel ModeL DNat (IsTyPoly (PolyBase dPi0)) (T_Ind (DVar Zero) (DEq ModeL (appL (appL natAddTm (DVar Zero)) DZero) (DVar Zero)) ModeLeRefl dMot2 dM1 dBase dStep) of
                                                    dProof -> MkClosedProof (termOfTyping dProof) dProof

-- | Type of right-successor law for addition: @forall (m n : %L Nat). add m (S n) ~_L S (add m n)@.
addSuccRTy :: DTm
addSuccRTy = arrL DNat (arrL DNat (DEq ModeL (appL (appL natAddTm (DVar (Succ Zero))) (DSucc (DVar Zero))) (DSucc (appL (appL natAddTm (DVar (Succ Zero))) (DVar Zero)))))

-- | Closed logical proof of @forall (m n : %L Nat). add m (S n) ~_L S (add m n)@ via 'DInd' and 'E_Reflect'.
addSuccRProof :: ClosedProof addSuccRTy
addSuccRProof =
    let ok0 = CtxNil
        dNat0 = T_Nat ok0
        ok1 = CtxCons ok0 (IsTyPoly (PolyBase dNat0))
        dNat1 = T_Nat ok1
        ok2 = CtxCons ok1 (IsTyPoly (PolyBase dNat1))
        dNat2 = T_Nat ok2
        dAdd2 = weakenClosed2 ok2 natAddTyped
        dM2 = T_Var (Succ Zero) ModeLeRefl ok2 (LDThere DNat (LDHere DNat))
        dN2 = T_Var Zero ModeLeRefl ok2 (LDHere DNat)
        dEqMN2 = T_Eq ModeL (T_App RRel ModeL (DSucc (DVar Zero)) DNat (T_App RRel ModeL (DVar (Succ Zero)) (arrL DNat DNat) dAdd2 (CT_Rel dM2)) (CT_Rel (T_Succ dN2))) (T_Succ (T_App RRel ModeL (DVar Zero) DNat (T_App RRel ModeL (DVar (Succ Zero)) (arrL DNat DNat) dAdd2 (CT_Rel dM2)) (CT_Rel dN2)))
        dPi1 = T_PiL0 RRel ModeL DNat (DomL0 dNat1) dEqMN2
        dPi0 = T_PiL0 RRel ModeL DNat (DomL0 dNat0) dPi1
        ok3 = CtxCons ok2 (IsTyPoly (PolyBase dNat2))
        dAdd3 = weakenClosed3 ok3 natAddTyped
        dK3 = T_Var Zero ModeLeRefl ok3 (LDHere DNat)
        dN3 = T_Var (Succ Zero) ModeLeRefl ok3 (LDThere DNat (LDHere DNat))
        dMot3 = T_Eq ModeL (T_App RRel ModeL (DSucc (DVar (Succ Zero))) DNat (T_App RRel ModeL (DVar Zero) (arrL DNat DNat) dAdd3 (CT_Rel dK3)) (CT_Rel (T_Succ dN3))) (T_Succ (T_App RRel ModeL (DVar (Succ Zero)) DNat (T_App RRel ModeL (DVar Zero) (arrL DNat DNat) dAdd3 (CT_Rel dK3)) (CT_Rel dN3)))
        ok4 = CtxCons ok3 (IsTyPoly (PolyBase dMot3))
        dAdd4 = weakenClosed4 ok4 natAddTyped
        dK4 = T_Var (Succ Zero) ModeLeRefl ok4 (LDThere DNat (LDHere DNat))
        dN4 = T_Var (Succ (Succ Zero)) ModeLeRefl ok4 (LDThere DNat (LDThere DNat (LDHere DNat)))
        dL4 = T_App RRel ModeL (DSucc (DVar (Succ (Succ Zero)))) DNat (T_App RRel ModeL (DVar (Succ Zero)) (arrL DNat DNat) dAdd4 (CT_Rel dK4)) (CT_Rel (T_Succ dN4))
        dR4 = T_Succ (T_App RRel ModeL (DVar (Succ (Succ Zero))) DNat (T_App RRel ModeL (DVar (Succ Zero)) (arrL DNat DNat) dAdd4 (CT_Rel dK4)) (CT_Rel dN4))
        dMotS4 = T_Eq ModeL (T_App RRel ModeL (DSucc (DVar (Succ (Succ Zero)))) DNat (T_App RRel ModeL (DSucc (DVar (Succ Zero))) (arrL DNat DNat) dAdd4 (CT_Rel (T_Succ dK4))) (CT_Rel (T_Succ dN4))) (T_Succ (T_App RRel ModeL (DVar (Succ (Succ Zero))) DNat (T_App RRel ModeL (DSucc (DVar (Succ Zero))) (arrL DNat DNat) dAdd4 (CT_Rel (T_Succ dK4))) (CT_Rel dN4)))
        dStepPi3 = T_PiL0 RRel ModeL (DEq ModeL (appL (appL natAddTm (DVar Zero)) (DSucc (DVar (Succ Zero)))) (DSucc (appL (appL natAddTm (DVar Zero)) (DVar (Succ Zero))))) (DomL0 dMot3) dMotS4
        dIH = T_Var Zero ModeLeRefl ok4 (LDHere (DEq ModeL (appL (appL natAddTm (DVar Zero)) (DSucc (DVar (Succ Zero)))) (DSucc (appL (appL natAddTm (DVar Zero)) (DVar (Succ Zero))))))
     in case eqAddZeroL [MkDCtxEntry (MkDelta RRel ModeL) DNat, MkDCtxEntry (MkDelta RRel ModeL) DNat] Refl dAdd2 (T_Succ dN2) of
            MkDDefEqExists _ eqBL -> case eqAddZeroL [MkDCtxEntry (MkDelta RRel ModeL) DNat, MkDCtxEntry (MkDelta RRel ModeL) DNat] Refl dAdd2 dN2 of
                MkDDefEqExists _ eqBR ->
                    case eqAddSuccL [MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL (appL natAddTm (DVar Zero)) (DSucc (DVar (Succ Zero)))) (DSucc (appL (appL natAddTm (DVar Zero)) (DVar (Succ Zero))))), MkDCtxEntry (MkDelta RRel ModeL) DNat, MkDCtxEntry (MkDelta RRel ModeL) DNat, MkDCtxEntry (MkDelta RRel ModeL) DNat] Refl dAdd4 dK4 (T_Succ dN4) of
                        MkDDefEqExists _ eq1 ->
                            case E_Reflect [] (DVar Zero) (appL (appL natAddTm (DVar (Succ Zero))) (DSucc (DVar (Succ (Succ Zero))))) (DSucc (appL (appL natAddTm (DVar (Succ Zero))) (DVar (Succ (Succ Zero))))) ModeLeRefl ok4 dIH dL4 dR4 of
                                eqIH ->
                                    case eqAddSuccL [MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL (appL natAddTm (DVar Zero)) (DSucc (DVar (Succ Zero)))) (DSucc (appL (appL natAddTm (DVar Zero)) (DVar (Succ Zero))))), MkDCtxEntry (MkDelta RRel ModeL) DNat, MkDCtxEntry (MkDelta RRel ModeL) DNat, MkDCtxEntry (MkDelta RRel ModeL) DNat] Refl dAdd4 dK4 dN4 of
                                        MkDDefEqExists _ eq3 ->
                                            case T_Reify ModeL (IsTyPoly (PolyBase (T_Eq ModeL (T_App RRel ModeL (DSucc (DVar Zero)) DNat (T_App RRel ModeL DZero (arrL DNat DNat) dAdd2 (CT_Rel (T_Zero ok2))) (CT_Rel (T_Succ dN2))) (T_Succ (T_App RRel ModeL (DVar Zero) DNat (T_App RRel ModeL DZero (arrL DNat DNat) dAdd2 (CT_Rel (T_Zero ok2))) (CT_Rel dN2)))))) (E_Trans eqBL (E_Sym (E_SuccCong eqBR (T_App RRel ModeL (DVar Zero) DNat (T_App RRel ModeL DZero (arrL DNat DNat) dAdd2 (CT_Rel (T_Zero ok2))) (CT_Rel dN2))))) of
                                                dBase ->
                                                    case T_Abs RRel ModeL (DEq ModeL (appL (appL natAddTm (DVar Zero)) (DSucc (DVar (Succ Zero)))) (DSucc (appL (appL natAddTm (DVar Zero)) (DVar (Succ Zero))))) (IsTyPoly (PolyBase dStepPi3)) (T_Reify ModeL (IsTyPoly (PolyBase dMotS4)) (E_Trans eq1 (E_Trans (E_SuccCong eqIH dL4) (E_Sym (E_SuccCong eq3 (T_App RRel ModeL (DVar (Succ (Succ Zero))) DNat (T_App RRel ModeL (DSucc (DVar (Succ Zero))) (arrL DNat DNat) dAdd4 (CT_Rel (T_Succ dK4))) (CT_Rel dN4))))))) of
                                                        dStep ->
                                                            case T_Abs RRel ModeL DNat (IsTyPoly (PolyBase dPi0)) (T_Abs RRel ModeL DNat (IsTyPoly (PolyBase dPi1)) (T_Ind (DVar (Succ Zero)) (DEq ModeL (appL (appL natAddTm (DVar Zero)) (DSucc (DVar (Succ Zero)))) (DSucc (appL (appL natAddTm (DVar Zero)) (DVar (Succ Zero))))) ModeLeRefl dMot3 dM2 dBase dStep)) of
                                                                dProof -> MkClosedProof (termOfTyping dProof) dProof

-- | Type of addition commutativity: @forall (m n : %L Nat). add m n ~_L add n m@.
addCommTy :: DTm
addCommTy = arrL DNat (arrL DNat (DEq ModeL (appL (appL natAddTm (DVar (Succ Zero))) (DVar Zero)) (appL (appL natAddTm (DVar Zero)) (DVar (Succ Zero)))))

-- | Closed logical proof of @forall (m n : %L Nat). add m n ~_L add n m@ via 'DInd' and 'E_Reflect'.
addCommProof :: ClosedProof addCommTy
addCommProof =
    let ok0 = CtxNil
        dNat0 = T_Nat ok0
        ok1 = CtxCons ok0 (IsTyPoly (PolyBase dNat0))
        dNat1 = T_Nat ok1
        ok2 = CtxCons ok1 (IsTyPoly (PolyBase dNat1))
        dNat2 = T_Nat ok2
        dAdd2 = weakenClosed2 ok2 natAddTyped
        dM2 = T_Var (Succ Zero) ModeLeRefl ok2 (LDThere DNat (LDHere DNat))
        dN2 = T_Var Zero ModeLeRefl ok2 (LDHere DNat)
        dEqMN2 = T_Eq ModeL (T_App RRel ModeL (DVar Zero) DNat (T_App RRel ModeL (DVar (Succ Zero)) (arrL DNat DNat) dAdd2 (CT_Rel dM2)) (CT_Rel dN2)) (T_App RRel ModeL (DVar (Succ Zero)) DNat (T_App RRel ModeL (DVar Zero) (arrL DNat DNat) dAdd2 (CT_Rel dN2)) (CT_Rel dM2))
        dPi1 = T_PiL0 RRel ModeL DNat (DomL0 dNat1) dEqMN2
        dPi0 = T_PiL0 RRel ModeL DNat (DomL0 dNat0) dPi1
        ok3 = CtxCons ok2 (IsTyPoly (PolyBase dNat2))
        dAdd3 = weakenClosed3 ok3 natAddTyped
        dK3 = T_Var Zero ModeLeRefl ok3 (LDHere DNat)
        dN3 = T_Var (Succ Zero) ModeLeRefl ok3 (LDThere DNat (LDHere DNat))
        dMot3 = T_Eq ModeL (T_App RRel ModeL (DVar (Succ Zero)) DNat (T_App RRel ModeL (DVar Zero) (arrL DNat DNat) dAdd3 (CT_Rel dK3)) (CT_Rel dN3)) (T_App RRel ModeL (DVar Zero) DNat (T_App RRel ModeL (DVar (Succ Zero)) (arrL DNat DNat) dAdd3 (CT_Rel dN3)) (CT_Rel dK3))
        ok4 = CtxCons ok3 (IsTyPoly (PolyBase dMot3))
        dAdd4 = weakenClosed4 ok4 natAddTyped
        dK4 = T_Var (Succ Zero) ModeLeRefl ok4 (LDThere DNat (LDHere DNat))
        dN4 = T_Var (Succ (Succ Zero)) ModeLeRefl ok4 (LDThere DNat (LDThere DNat (LDHere DNat)))
        dKN4 = T_App RRel ModeL (DVar (Succ (Succ Zero))) DNat (T_App RRel ModeL (DVar (Succ Zero)) (arrL DNat DNat) dAdd4 (CT_Rel dK4)) (CT_Rel dN4)
        dNK4 = T_App RRel ModeL (DVar (Succ Zero)) DNat (T_App RRel ModeL (DVar (Succ (Succ Zero))) (arrL DNat DNat) dAdd4 (CT_Rel dN4)) (CT_Rel dK4)
        dNSK4 = T_App RRel ModeL (DSucc (DVar (Succ Zero))) DNat (T_App RRel ModeL (DVar (Succ (Succ Zero))) (arrL DNat DNat) dAdd4 (CT_Rel dN4)) (CT_Rel (T_Succ dK4))
        dMotS4 = T_Eq ModeL (T_App RRel ModeL (DVar (Succ (Succ Zero))) DNat (T_App RRel ModeL (DSucc (DVar (Succ Zero))) (arrL DNat DNat) dAdd4 (CT_Rel (T_Succ dK4))) (CT_Rel dN4)) dNSK4
        dStepPi3 = T_PiL0 RRel ModeL (DEq ModeL (appL (appL natAddTm (DVar Zero)) (DVar (Succ Zero))) (appL (appL natAddTm (DVar (Succ Zero))) (DVar Zero))) (DomL0 dMot3) dMotS4
        dIH = T_Var Zero ModeLeRefl ok4 (LDHere (DEq ModeL (appL (appL natAddTm (DVar Zero)) (DVar (Succ Zero))) (appL (appL natAddTm (DVar (Succ Zero))) (DVar Zero))))
     in case addZeroRProof of
            MkClosedProof _ dAZ -> case addSuccRProof of
                MkClosedProof _ dAS ->
                    case weakenClosed2 ok2 dAZ of
                        dAZ2 -> case weakenClosed4 ok4 dAS of
                            dAS4 ->
                                case T_App RRel ModeL (DVar Zero) (DEq ModeL (appL (appL natAddTm (DVar Zero)) DZero) (DVar Zero)) dAZ2 (CT_Rel dN2) of
                                    dProofNZ ->
                                        case T_App RRel ModeL DZero DNat (T_App RRel ModeL (DVar Zero) (arrL DNat DNat) dAdd2 (CT_Rel dN2)) (CT_Rel (T_Zero ok2)) of
                                            dAddNZ2 ->
                                                case eqAddZeroL [MkDCtxEntry (MkDelta RRel ModeL) DNat, MkDCtxEntry (MkDelta RRel ModeL) DNat] Refl dAdd2 dN2 of
                                                    MkDDefEqExists _ eqBL -> case termOfTyping dProofNZ of
                                                        MkDTmWrap pNZ ->
                                                            case E_Reflect [] pNZ (appL (appL natAddTm (DVar Zero)) DZero) (DVar Zero) ModeLeRefl ok2 dProofNZ dAddNZ2 dN2 of
                                                                eqBR ->
                                                                    case eqAddSuccL [MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL (appL natAddTm (DVar Zero)) (DVar (Succ Zero))) (appL (appL natAddTm (DVar (Succ Zero))) (DVar Zero))), MkDCtxEntry (MkDelta RRel ModeL) DNat, MkDCtxEntry (MkDelta RRel ModeL) DNat, MkDCtxEntry (MkDelta RRel ModeL) DNat] Refl dAdd4 dK4 dN4 of
                                                                        MkDDefEqExists _ eq1 ->
                                                                            case E_Reflect [] (DVar Zero) (appL (appL natAddTm (DVar (Succ Zero))) (DVar (Succ (Succ Zero)))) (appL (appL natAddTm (DVar (Succ (Succ Zero)))) (DVar (Succ Zero))) ModeLeRefl ok4 dIH dKN4 dNK4 of
                                                                                eqIH ->
                                                                                    case T_App RRel ModeL (DVar (Succ Zero)) (DEq ModeL (appL (appL natAddTm (DVar (Succ (Succ (Succ Zero))))) (DSucc (DVar Zero))) (DSucc (appL (appL natAddTm (DVar (Succ (Succ (Succ Zero))))) (DVar Zero)))) (T_App RRel ModeL (DVar (Succ (Succ Zero))) (arrL DNat (DEq ModeL (appL (appL natAddTm (DVar (Succ Zero))) (DSucc (DVar Zero))) (DSucc (appL (appL natAddTm (DVar (Succ Zero))) (DVar Zero))))) dAS4 (CT_Rel dN4)) (CT_Rel dK4) of
                                                                                        dProofAS -> case termOfTyping dProofAS of
                                                                                            MkDTmWrap pAS ->
                                                                                                case E_Reflect [] pAS (appL (appL natAddTm (DVar (Succ (Succ Zero)))) (DSucc (DVar (Succ Zero)))) (DSucc (appL (appL natAddTm (DVar (Succ (Succ Zero)))) (DVar (Succ Zero)))) ModeLeRefl ok4 dProofAS dNSK4 (T_Succ dNK4) of
                                                                                                    eq3 ->
                                                                                                        case T_Reify ModeL (IsTyPoly (PolyBase (T_Eq ModeL (T_App RRel ModeL (DVar Zero) DNat (T_App RRel ModeL DZero (arrL DNat DNat) dAdd2 (CT_Rel (T_Zero ok2))) (CT_Rel dN2)) dAddNZ2))) (E_Trans eqBL (E_Sym eqBR)) of
                                                                                                            dBase ->
                                                                                                                case T_Abs RRel ModeL (DEq ModeL (appL (appL natAddTm (DVar Zero)) (DVar (Succ Zero))) (appL (appL natAddTm (DVar (Succ Zero))) (DVar Zero))) (IsTyPoly (PolyBase dStepPi3)) (T_Reify ModeL (IsTyPoly (PolyBase dMotS4)) (E_Trans eq1 (E_Trans (E_SuccCong eqIH dKN4) (E_Sym eq3)))) of
                                                                                                                    dStep ->
                                                                                                                        case T_Abs RRel ModeL DNat (IsTyPoly (PolyBase dPi0)) (T_Abs RRel ModeL DNat (IsTyPoly (PolyBase dPi1)) (T_Ind (DVar (Succ Zero)) (DEq ModeL (appL (appL natAddTm (DVar Zero)) (DVar (Succ Zero))) (appL (appL natAddTm (DVar (Succ Zero))) (DVar Zero))) ModeLeRefl dMot3 dM2 dBase dStep)) of
                                                                                                                            dProof -> MkClosedProof (termOfTyping dProof) dProof

treeSizeStepTm :: DTm
treeSizeStepTm = absL DNat (absL DNat (DSucc (appL (appL natAddTm (DVar (Succ Zero))) (DVar Zero))))

treeSizeBodyTm :: DTm
treeSizeBodyTm = DTreeInd (DVar Zero) (DSucc DZero) treeSizeStepTm (arrL DTree DNat)

-- | Binary-tree size function via 'DTreeInd': @size Leaf = 1@, @size (Fork l r) = S (add (size l) (size r))@.
treeSizeTm :: DTm
treeSizeTm = absL DTree treeSizeBodyTm

-- | Type of binary-tree size: @Tree -> Nat@.
treeSizeTy :: DTm
treeSizeTy = arrL DTree DNat

-- | Closed logical typing derivation for 'treeSizeTm'.
treeSizeTyped :: DHasType [] ModeL treeSizeTm treeSizeTy
treeSizeTyped =
    let ok0 = CtxNil
        dTree0 = T_Tree ok0
        ok1 = CtxCons ok0 (IsTyPoly (PolyBase dTree0))
        dTree1 = T_Tree ok1
        dNat1 = T_Nat ok1
        dPi0 = T_PiL0 RRel ModeL DTree (DomL0 dTree0) dNat1
        ok2 = CtxCons ok1 (IsTyPoly (PolyBase dTree1))
        dTree2 = T_Tree ok2
        dNat2 = T_Nat ok2
        ok3 = CtxCons ok2 (IsTyPoly (PolyBase dTree2))
        dNat3 = T_Nat ok3
        ok4 = CtxCons ok3 (IsTyPoly (PolyBase dNat3))
        dNat4 = T_Nat ok4
        ok5 = CtxCons ok4 (IsTyPoly (PolyBase dNat4))
        dNat5 = T_Nat ok5
        dAdd5 = weakenClosed5 ok5 natAddTyped
        dSl = T_Var (Succ Zero) ModeLeRefl ok5 (LDThere DNat (LDHere DNat))
        dSr = T_Var Zero ModeLeRefl ok5 (LDHere DNat)
        dBody = T_Succ (T_App RRel ModeL (DVar Zero) DNat (T_App RRel ModeL (DVar (Succ Zero)) (arrL DNat DNat) dAdd5 (CT_Rel dSl)) (CT_Rel dSr))
        dStepInnerPi = T_PiL0 RRel ModeL DNat (DomL0 dNat4) dNat5
        dStepOuterPi = T_PiL0 RRel ModeL DNat (DomL0 dNat3) dStepInnerPi
        dStep = T_Abs RRel ModeL DNat (IsTyPoly (PolyBase dStepOuterPi)) (T_Abs RRel ModeL DNat (IsTyPoly (PolyBase dStepInnerPi)) dBody)
        dInd = T_TreeInd (DVar Zero) DNat ModeLeRefl dNat2 (T_Var Zero ModeLeRefl ok1 (LDHere DTree)) (T_Succ (T_Zero ok1)) dStep
     in T_Abs RRel ModeL DTree (IsTyPoly (PolyBase dPi0)) dInd

treeMirrorStepTm :: DTm
treeMirrorStepTm = absL DTree (absL DTree (DFork (DVar Zero) (DVar (Succ Zero))))

treeMirrorBodyTm :: DTm
treeMirrorBodyTm = DTreeInd (DVar Zero) DLeaf treeMirrorStepTm (arrL DTree DTree)

-- | Binary-tree mirror function via 'DTreeInd': @mirror Leaf = Leaf@, @mirror (Fork l r) = Fork (mirror r) (mirror l)@.
treeMirrorTm :: DTm
treeMirrorTm = absL DTree treeMirrorBodyTm

-- | Type of binary-tree mirror: @Tree -> Tree@.
treeMirrorTy :: DTm
treeMirrorTy = arrL DTree DTree

-- | Closed logical typing derivation for 'treeMirrorTm'.
treeMirrorTyped :: DHasType [] ModeL treeMirrorTm treeMirrorTy
treeMirrorTyped =
    let ok0 = CtxNil
        dTree0 = T_Tree ok0
        ok1 = CtxCons ok0 (IsTyPoly (PolyBase dTree0))
        dTree1 = T_Tree ok1
        dPi0 = T_PiL0 RRel ModeL DTree (DomL0 dTree0) dTree1
        ok2 = CtxCons ok1 (IsTyPoly (PolyBase dTree1))
        dTree2 = T_Tree ok2
        ok3 = CtxCons ok2 (IsTyPoly (PolyBase dTree2))
        dTree3 = T_Tree ok3
        ok4 = CtxCons ok3 (IsTyPoly (PolyBase dTree3))
        dTree4 = T_Tree ok4
        ok5 = CtxCons ok4 (IsTyPoly (PolyBase dTree4))
        dTree5 = T_Tree ok5
        dMl = T_Var (Succ Zero) ModeLeRefl ok5 (LDThere DTree (LDHere DTree))
        dMr = T_Var Zero ModeLeRefl ok5 (LDHere DTree)
        dStepInnerPi = T_PiL0 RRel ModeL DTree (DomL0 dTree4) dTree5
        dStepOuterPi = T_PiL0 RRel ModeL DTree (DomL0 dTree3) dStepInnerPi
        dStep = T_Abs RRel ModeL DTree (IsTyPoly (PolyBase dStepOuterPi)) (T_Abs RRel ModeL DTree (IsTyPoly (PolyBase dStepInnerPi)) (T_Fork dMr dMl))
        dInd = T_TreeInd (DVar Zero) DTree ModeLeRefl dTree2 (T_Var Zero ModeLeRefl ok1 (LDHere DTree)) (T_Leaf ok1) dStep
     in T_Abs RRel ModeL DTree (IsTyPoly (PolyBase dPi0)) dInd

treeMirrorStepTyped ::
    forall g.
    foreach (g' :: DCtx) ->
    g' :~: g ->
    DCtxOk g ->
    DHasType g ModeL treeMirrorStepTm (arrL DTree (arrL DTree DTree))
treeMirrorStepTyped g' Refl ok =
    let okM0 = ctxOkMeetRel g' ok
        dTreeM0 = T_Tree okM0
        ok1 = CtxCons ok (IsTyPoly (PolyBase dTreeM0))
        okM1 = ctxOkMeetRel (MkDCtxEntry (MkDelta RRel ModeL) DTree : g') ok1
        dTreeM1 = T_Tree okM1
        ok2 = CtxCons ok1 (IsTyPoly (PolyBase dTreeM1))
        okM2 = ctxOkMeetRel (MkDCtxEntry (MkDelta RRel ModeL) DTree : MkDCtxEntry (MkDelta RRel ModeL) DTree : g') ok2
        dTreeM2 = T_Tree okM2
        dInnerPi = T_PiL0 RRel ModeL DTree (DomL0 dTreeM1) dTreeM2
        dOuterPi = T_PiL0 RRel ModeL DTree (DomL0 dTreeM0) dInnerPi
        dMl = T_Var (Succ Zero) ModeLeRefl ok2 (LDThere DTree (LDHere DTree))
        dMr = T_Var Zero ModeLeRefl ok2 (LDHere DTree)
     in T_Abs RRel ModeL DTree (IsTyPoly (PolyBase dOuterPi)) (T_Abs RRel ModeL DTree (IsTyPoly (PolyBase dInnerPi)) (T_Fork dMr dMl))

treeSizeStepTyped ::
    forall g.
    foreach (g' :: DCtx) ->
    g' :~: g ->
    DCtxOk g ->
    DHasType g ModeL natAddTm natAddTy ->
    DHasType g ModeL treeSizeStepTm (arrL DNat (arrL DNat DNat))
treeSizeStepTyped g' Refl ok dAdd =
    let okM0 = ctxOkMeetRel g' ok
        dNatM0 = T_Nat okM0
        ok1 = CtxCons ok (IsTyPoly (PolyBase dNatM0))
        okM1 = ctxOkMeetRel (MkDCtxEntry (MkDelta RRel ModeL) DNat : g') ok1
        dNatM1 = T_Nat okM1
        ok2 = CtxCons ok1 (IsTyPoly (PolyBase dNatM1))
        okM2 = ctxOkMeetRel (MkDCtxEntry (MkDelta RRel ModeL) DNat : MkDCtxEntry (MkDelta RRel ModeL) DNat : g') ok2
        dNatM2 = T_Nat okM2
        dAdd1 = weakenTyping Zero (MkDCtxEntry (MkDelta RRel ModeL) DNat : g') DCInsZ ok1 dAdd
        dAdd2 = weakenTyping Zero (MkDCtxEntry (MkDelta RRel ModeL) DNat : MkDCtxEntry (MkDelta RRel ModeL) DNat : g') DCInsZ ok2 dAdd1
        dInnerPi = T_PiL0 RRel ModeL DNat (DomL0 dNatM1) dNatM2
        dOuterPi = T_PiL0 RRel ModeL DNat (DomL0 dNatM0) dInnerPi
        dSl = T_Var (Succ Zero) ModeLeRefl ok2 (LDThere DNat (LDHere DNat))
        dSr = T_Var Zero ModeLeRefl ok2 (LDHere DNat)
        dBody = T_Succ (T_App RRel ModeL (DVar Zero) DNat (T_App RRel ModeL (DVar (Succ Zero)) (arrL DNat DNat) dAdd2 (CT_Rel dSl)) (CT_Rel dSr))
     in T_Abs RRel ModeL DNat (IsTyPoly (PolyBase dOuterPi)) (T_Abs RRel ModeL DNat (IsTyPoly (PolyBase dInnerPi)) dBody)

-- Helper: prove @mirror Leaf ~_L Leaf@ and @mirror (Fork l r) ~_L Fork (mirror r) (mirror l)@.
eqMirrorLeaf ::
    forall g.
    foreach (g' :: DCtx) ->
    g' :~: g ->
    DHasType g ModeL treeMirrorTm treeMirrorTy ->
    DDefEqExists g ModeL (appL treeMirrorTm DLeaf) DLeaf
eqMirrorLeaf g' Refl dMir =
    case typingCtxOk dMir of
        ok -> case T_Leaf ok of
            dL -> case T_App RRel ModeL DLeaf DTree dMir (CT_Rel dL) of
                dApp -> case betaAppEq g' DLeaf treeMirrorBodyTm Refl Refl Refl dApp of
                    eq1 -> case preserveABeta g' dApp (AB_AppAbs DLeaf treeMirrorBodyTm dApp) of
                        dIndL -> case E_Trans eq1 (E_Red (AB_TreeIndLeaf dIndL) dL) of
                            eqAll -> case coOfDefEq eqAll of MkDCoWrap cAll -> MkDDefEqExists cAll eqAll

eqMirrorFork ::
    forall g l r.
    foreach (g' :: DCtx) ->
    g' :~: g ->
    DHasType g ModeL treeMirrorTm treeMirrorTy ->
    DHasType g ModeL l DTree ->
    DHasType g ModeL r DTree ->
    DDefEqExists g ModeL (appL treeMirrorTm (DFork l r)) (DFork (appL treeMirrorTm r) (appL treeMirrorTm l))
eqMirrorFork g' Refl dMir dL dR =
    case termOfTyping dL of
        MkDTmWrap l -> case termOfTyping dR of
            MkDTmWrap r ->
                case typingCtxOk dL of
                    ok ->
                        case T_App RRel ModeL l DTree dMir (CT_Rel dL) of
                            dMirL -> case betaAppEq g' l treeMirrorBodyTm Refl Refl Refl dMirL of
                                eqMirL -> case preserveABeta g' dMirL (AB_AppAbs l treeMirrorBodyTm dMirL) of
                                    dIndL -> case T_App RRel ModeL r DTree dMir (CT_Rel dR) of
                                        dMirR -> case betaAppEq g' r treeMirrorBodyTm Refl Refl Refl dMirR of
                                            eqMirR -> case preserveABeta g' dMirR (AB_AppAbs r treeMirrorBodyTm dMirR) of
                                                dIndR -> case T_App RRel ModeL (DFork l r) DTree dMir (CT_Rel (T_Fork dL dR)) of
                                                    dAppF -> case betaAppEq g' (DFork l r) treeMirrorBodyTm Refl Refl Refl dAppF of
                                                        eq1 -> case preserveABeta g' dAppF (AB_AppAbs (DFork l r) treeMirrorBodyTm dAppF) of
                                                            dIndF -> case AB_TreeIndFork l r DLeaf treeMirrorStepTm dIndF of
                                                                abF -> case T_App RRel ModeL (DTreeInd l DLeaf treeMirrorStepTm (arrL DTree DTree)) (arrL DTree DTree) (treeMirrorStepTyped g' Refl ok) (CT_Rel dIndL) of
                                                                    dStep1 -> case T_App RRel ModeL (DTreeInd r DLeaf treeMirrorStepTm (arrL DTree DTree)) DTree dStep1 (CT_Rel dIndR) of
                                                                        dStep2 -> case E_Red abF dStep2 of
                                                                            eq2 -> case betaAppEq g' (DTreeInd l DLeaf treeMirrorStepTm (arrL DTree DTree)) (absL DTree (DFork (DVar Zero) (DVar (Succ Zero)))) Refl Refl Refl dStep1 of
                                                                                eq3 -> case preserveABeta g' dStep1 (AB_AppAbs (DTreeInd l DLeaf treeMirrorStepTm (arrL DTree DTree)) (absL DTree (DFork (DVar Zero) (DVar (Succ Zero)))) dStep1) of
                                                                                    dStep1Red -> case T_App RRel ModeL (DTreeInd r DLeaf treeMirrorStepTm (arrL DTree DTree)) DTree dStep1Red (CT_Rel dIndR) of
                                                                                        dApp2Red -> case appCongTree g' Refl eq3 (E_Refl dIndR) dStep2 dApp2Red of
                                                                                            MkDDefEqExists _ eq3Lift ->
                                                                                                case substShiftDTm Zero (DTreeInd r DLeaf treeMirrorStepTm (arrL DTree DTree)) (DTreeInd l DLeaf treeMirrorStepTm (arrL DTree DTree)) of
                                                                                                    Refl -> case betaAppEq g' (DTreeInd r DLeaf treeMirrorStepTm (arrL DTree DTree)) (DFork (DVar Zero) (shiftDTm Zero (DTreeInd l DLeaf treeMirrorStepTm (arrL DTree DTree)))) Refl Refl Refl dApp2Red of
                                                                                                        eq4 -> case E_ForkCong (E_Sym eqMirR) (E_Sym eqMirL) dIndR dIndL of
                                                                                                            eqBack -> case E_Trans eq1 (E_Trans eq2 (E_Trans eq3Lift (E_Trans eq4 eqBack))) of
                                                                                                                eqAll -> case coOfDefEq eqAll of MkDCoWrap cAll -> MkDDefEqExists cAll eqAll

-- Helper: prove @size (Fork l r) ~_L S (add (size l) (size r))@.
eqSizeFork ::
    forall g l r.
    foreach (g' :: DCtx) ->
    g' :~: g ->
    DHasType g ModeL treeSizeTm treeSizeTy ->
    DHasType g ModeL natAddTm natAddTy ->
    DHasType g ModeL l DTree ->
    DHasType g ModeL r DTree ->
    DDefEqExists g ModeL (appL treeSizeTm (DFork l r)) (DSucc (appL (appL natAddTm (appL treeSizeTm l)) (appL treeSizeTm r)))
eqSizeFork g' Refl dSize dAdd dL dR =
    case termOfTyping dL of
        MkDTmWrap l -> case termOfTyping dR of
            MkDTmWrap r ->
                case typingCtxOk dL of
                    ok ->
                        case T_App RRel ModeL l DNat dSize (CT_Rel dL) of
                            dSzL -> case betaAppEq g' l treeSizeBodyTm Refl Refl Refl dSzL of
                                eqSzL -> case preserveABeta g' dSzL (AB_AppAbs l treeSizeBodyTm dSzL) of
                                    dIndL -> case T_App RRel ModeL r DNat dSize (CT_Rel dR) of
                                        dSzR -> case betaAppEq g' r treeSizeBodyTm Refl Refl Refl dSzR of
                                            eqSzR -> case preserveABeta g' dSzR (AB_AppAbs r treeSizeBodyTm dSzR) of
                                                dIndR -> case T_App RRel ModeL (DFork l r) DNat dSize (CT_Rel (T_Fork dL dR)) of
                                                    dAppF -> case betaAppEq g' (DFork l r) treeSizeBodyTm Refl Refl Refl dAppF of
                                                        eq1 -> case preserveABeta g' dAppF (AB_AppAbs (DFork l r) treeSizeBodyTm dAppF) of
                                                            dIndF -> case AB_TreeIndFork l r (DSucc DZero) treeSizeStepTm dIndF of
                                                                abF -> case T_App RRel ModeL (DTreeInd l (DSucc DZero) treeSizeStepTm (arrL DTree DNat)) (arrL DNat DNat) (treeSizeStepTyped g' Refl ok dAdd) (CT_Rel dIndL) of
                                                                    dStep1 -> case T_App RRel ModeL (DTreeInd r (DSucc DZero) treeSizeStepTm (arrL DTree DNat)) DNat dStep1 (CT_Rel dIndR) of
                                                                        dStep2 -> case E_Red abF dStep2 of
                                                                            eq2 -> case betaAppEq g' (DTreeInd l (DSucc DZero) treeSizeStepTm (arrL DTree DNat)) (absL DNat (DSucc (appL (appL natAddTm (DVar (Succ Zero))) (DVar Zero)))) Refl Refl Refl dStep1 of
                                                                                eq3 -> case preserveABeta g' dStep1 (AB_AppAbs (DTreeInd l (DSucc DZero) treeSizeStepTm (arrL DTree DNat)) (absL DNat (DSucc (appL (appL natAddTm (DVar (Succ Zero))) (DVar Zero)))) dStep1) of
                                                                                    dStep1Red -> case T_App RRel ModeL (DTreeInd r (DSucc DZero) treeSizeStepTm (arrL DTree DNat)) DNat dStep1Red (CT_Rel dIndR) of
                                                                                        dApp2Red -> case appCongNat g' Refl eq3 (E_Refl dIndR) dStep2 dApp2Red of
                                                                                            MkDDefEqExists _ eq3Lift ->
                                                                                                case substShiftDTm Zero (DTreeInd r (DSucc DZero) treeSizeStepTm (arrL DTree DNat)) (DTreeInd l (DSucc DZero) treeSizeStepTm (arrL DTree DNat)) of
                                                                                                    Refl -> case betaAppEq g' (DTreeInd r (DSucc DZero) treeSizeStepTm (arrL DTree DNat)) (DSucc (appL (appL natAddTm (shiftDTm Zero (DTreeInd l (DSucc DZero) treeSizeStepTm (arrL DTree DNat)))) (DVar Zero))) Refl Refl Refl dApp2Red of
                                                                                                        eq4 -> case T_App RRel ModeL (DTreeInd l (DSucc DZero) treeSizeStepTm (arrL DTree DNat)) (arrL DNat DNat) dAdd (CT_Rel dIndL) of
                                                                                                            dAddIndL -> case T_App RRel ModeL (DTreeInd r (DSucc DZero) treeSizeStepTm (arrL DTree DNat)) DNat dAddIndL (CT_Rel dIndR) of
                                                                                                                dAddInds -> case T_App RRel ModeL (appL treeSizeTm l) (arrL DNat DNat) dAdd (CT_Rel dSzL) of
                                                                                                                    dAddSzL -> case appCongNatFn g' Refl (E_Refl dAdd) (E_Sym eqSzL) dAddIndL dAddSzL of
                                                                                                                        MkDDefEqExists _ eqAddL -> case T_App RRel ModeL (appL treeSizeTm r) DNat dAddSzL (CT_Rel dSzR) of
                                                                                                                            dAddSzLR -> case appCongNat g' Refl eqAddL (E_Sym eqSzR) dAddInds dAddSzLR of
                                                                                                                                MkDDefEqExists _ eqAddLR -> case E_Trans eq1 (E_Trans eq2 (E_Trans eq3Lift (E_Trans eq4 (E_SuccCong eqAddLR dAddInds)))) of
                                                                                                                                    eqAll -> case coOfDefEq eqAll of MkDCoWrap cAll -> MkDDefEqExists cAll eqAll

-- | Type of the flagship theorem: @forall (t : %L Tree). size (mirror t) ~_L size t@.
mirrorSizeProofTy :: DTm
mirrorSizeProofTy = arrL DTree (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar Zero))) (appL treeSizeTm (DVar Zero)))

{- | Closed logical proof of @forall (t : %L Tree). size (mirror t) ~_L size t@
via branching 'DTreeInd', 'E_Reflect', and 'addCommProof'.
-}
mirrorSizeProof :: ClosedProof mirrorSizeProofTy
mirrorSizeProof =
    let ok0 = CtxNil
        dTree0 = T_Tree ok0
        ok1 = CtxCons ok0 (IsTyPoly (PolyBase dTree0))
        dTree1 = T_Tree ok1
        dSz1 = weakenClosed1 ok1 treeSizeTyped
        dMir1 = weakenClosed1 ok1 treeMirrorTyped
        dT1 = T_Var Zero ModeLeRefl ok1 (LDHere DTree)
        dMot1 = T_Eq ModeL (T_App RRel ModeL (appL treeMirrorTm (DVar Zero)) DNat dSz1 (CT_Rel (T_App RRel ModeL (DVar Zero) DTree dMir1 (CT_Rel dT1)))) (T_App RRel ModeL (DVar Zero) DNat dSz1 (CT_Rel dT1))
        dPi0 = T_PiL0 RRel ModeL DTree (DomL0 dTree0) dMot1
        ok2 = CtxCons ok1 (IsTyPoly (PolyBase dTree1))
        dTree2 = T_Tree ok2
        dSz2 = weakenClosed2 ok2 treeSizeTyped
        dMir2 = weakenClosed2 ok2 treeMirrorTyped
        dT2 = T_Var Zero ModeLeRefl ok2 (LDHere DTree)
        dMot2 = T_Eq ModeL (T_App RRel ModeL (appL treeMirrorTm (DVar Zero)) DNat dSz2 (CT_Rel (T_App RRel ModeL (DVar Zero) DTree dMir2 (CT_Rel dT2)))) (T_App RRel ModeL (DVar Zero) DNat dSz2 (CT_Rel dT2))
        ok3 = CtxCons ok2 (IsTyPoly (PolyBase dTree2))
        dSz3 = weakenClosed3 ok3 treeSizeTyped
        dMir3 = weakenClosed3 ok3 treeMirrorTyped
        dL3 = T_Var (Succ Zero) ModeLeRefl ok3 (LDThere DTree (LDHere DTree))
        dR3 = T_Var Zero ModeLeRefl ok3 (LDHere DTree)
        dIHTyL3 = T_Eq ModeL (T_App RRel ModeL (appL treeMirrorTm (DVar (Succ Zero))) DNat dSz3 (CT_Rel (T_App RRel ModeL (DVar (Succ Zero)) DTree dMir3 (CT_Rel dL3)))) (T_App RRel ModeL (DVar (Succ Zero)) DNat dSz3 (CT_Rel dL3))
        ok4 = CtxCons ok3 (IsTyPoly (PolyBase dIHTyL3))
        dSz4 = weakenClosed4 ok4 treeSizeTyped
        dMir4 = weakenClosed4 ok4 treeMirrorTyped
        dR4 = T_Var (Succ Zero) ModeLeRefl ok4 (LDThere DTree (LDHere DTree))
        dIHTyR4 = T_Eq ModeL (T_App RRel ModeL (appL treeMirrorTm (DVar (Succ Zero))) DNat dSz4 (CT_Rel (T_App RRel ModeL (DVar (Succ Zero)) DTree dMir4 (CT_Rel dR4)))) (T_App RRel ModeL (DVar (Succ Zero)) DNat dSz4 (CT_Rel dR4))
        ok5 = CtxCons ok4 (IsTyPoly (PolyBase dIHTyR4))
        dSz5 = weakenClosed5 ok5 treeSizeTyped
        dMir5 = weakenClosed5 ok5 treeMirrorTyped
        dAdd5 = weakenClosed5 ok5 natAddTyped
        dL5 = T_Var (Succ (Succ (Succ Zero))) ModeLeRefl ok5 (LDThere DTree (LDThere DTree (LDThere DTree (LDHere DTree))))
        dR5 = T_Var (Succ (Succ Zero)) ModeLeRefl ok5 (LDThere DTree (LDThere DTree (LDHere DTree)))
        dMirL5 = T_App RRel ModeL (DVar (Succ (Succ (Succ Zero)))) DTree dMir5 (CT_Rel dL5)
        dMirR5 = T_App RRel ModeL (DVar (Succ (Succ Zero))) DTree dMir5 (CT_Rel dR5)
        dSzMirL5 = T_App RRel ModeL (appL treeMirrorTm (DVar (Succ (Succ (Succ Zero))))) DNat dSz5 (CT_Rel dMirL5)
        dSzMirR5 = T_App RRel ModeL (appL treeMirrorTm (DVar (Succ (Succ Zero)))) DNat dSz5 (CT_Rel dMirR5)
        dSzL5 = T_App RRel ModeL (DVar (Succ (Succ (Succ Zero)))) DNat dSz5 (CT_Rel dL5)
        dSzR5 = T_App RRel ModeL (DVar (Succ (Succ Zero))) DNat dSz5 (CT_Rel dR5)
        dIHL = T_Var (Succ Zero) ModeLeRefl ok5 (LDThere (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ (Succ Zero))))) (appL treeSizeTm (DVar (Succ (Succ Zero))))) (LDHere (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero))))))
        dIHR = T_Var Zero ModeLeRefl ok5 (LDHere (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))))
        dAddMirRL = T_App RRel ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ (Succ (Succ Zero)))))) DNat (T_App RRel ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ (Succ Zero))))) (arrL DNat DNat) dAdd5 (CT_Rel dSzMirR5)) (CT_Rel dSzMirL5)
        dAddRL = T_App RRel ModeL (appL treeSizeTm (DVar (Succ (Succ (Succ Zero))))) DNat (T_App RRel ModeL (appL treeSizeTm (DVar (Succ (Succ Zero)))) (arrL DNat DNat) dAdd5 (CT_Rel dSzR5)) (CT_Rel dSzL5)
        dAddLR = T_App RRel ModeL (appL treeSizeTm (DVar (Succ (Succ Zero)))) DNat (T_App RRel ModeL (appL treeSizeTm (DVar (Succ (Succ (Succ Zero))))) (arrL DNat DNat) dAdd5 (CT_Rel dSzL5)) (CT_Rel dSzR5)
        dMotF5 = T_Eq ModeL (T_App RRel ModeL (appL treeMirrorTm (DFork (DVar (Succ (Succ (Succ Zero)))) (DVar (Succ (Succ Zero))))) DNat dSz5 (CT_Rel (T_App RRel ModeL (DFork (DVar (Succ (Succ (Succ Zero)))) (DVar (Succ (Succ Zero)))) DTree dMir5 (CT_Rel (T_Fork dL5 dR5))))) (T_App RRel ModeL (DFork (DVar (Succ (Succ (Succ Zero)))) (DVar (Succ (Succ Zero)))) DNat dSz5 (CT_Rel (T_Fork dL5 dR5)))
        dStepInnerPi = T_PiL0 RRel ModeL (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))) (DomL0 dIHTyR4) dMotF5
        dStepOuterPi = T_PiL0 RRel ModeL (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))) (DomL0 dIHTyL3) dStepInnerPi
     in case addCommProof of
            MkClosedProof _ dComm ->
                case weakenClosed5 ok5 dComm of
                    dComm5 ->
                        case eqMirrorLeaf [MkDCtxEntry (MkDelta RRel ModeL) DTree] Refl dMir1 of
                            MkDDefEqExists _ eqMirL ->
                                case appCongNat [MkDCtxEntry (MkDelta RRel ModeL) DTree] Refl (E_Refl dSz1) eqMirL (T_App RRel ModeL (appL treeMirrorTm DLeaf) DNat dSz1 (CT_Rel (T_App RRel ModeL DLeaf DTree dMir1 (CT_Rel (T_Leaf ok1))))) (T_App RRel ModeL DLeaf DNat dSz1 (CT_Rel (T_Leaf ok1))) of
                                    MkDDefEqExists _ eqB ->
                                        case eqMirrorFork [MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))), MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))), MkDCtxEntry (MkDelta RRel ModeL) DTree, MkDCtxEntry (MkDelta RRel ModeL) DTree, MkDCtxEntry (MkDelta RRel ModeL) DTree] Refl dMir5 dL5 dR5 of
                                            MkDDefEqExists _ eqMirF ->
                                                case appCongNat [MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))), MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))), MkDCtxEntry (MkDelta RRel ModeL) DTree, MkDCtxEntry (MkDelta RRel ModeL) DTree, MkDCtxEntry (MkDelta RRel ModeL) DTree] Refl (E_Refl dSz5) eqMirF (T_App RRel ModeL (appL treeMirrorTm (DFork (DVar (Succ (Succ (Succ Zero)))) (DVar (Succ (Succ Zero))))) DNat dSz5 (CT_Rel (T_App RRel ModeL (DFork (DVar (Succ (Succ (Succ Zero)))) (DVar (Succ (Succ Zero)))) DTree dMir5 (CT_Rel (T_Fork dL5 dR5))))) (T_App RRel ModeL (DFork (appL treeMirrorTm (DVar (Succ (Succ Zero)))) (appL treeMirrorTm (DVar (Succ (Succ (Succ Zero)))))) DNat dSz5 (CT_Rel (T_Fork dMirR5 dMirL5))) of
                                                    MkDDefEqExists _ eq1 ->
                                                        case eqSizeFork [MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))), MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))), MkDCtxEntry (MkDelta RRel ModeL) DTree, MkDCtxEntry (MkDelta RRel ModeL) DTree, MkDCtxEntry (MkDelta RRel ModeL) DTree] Refl dSz5 dAdd5 dMirR5 dMirL5 of
                                                            MkDDefEqExists _ eq2 ->
                                                                case E_Reflect [] (DVar Zero) (appL treeSizeTm (appL treeMirrorTm (DVar (Succ (Succ Zero))))) (appL treeSizeTm (DVar (Succ (Succ Zero)))) ModeLeRefl ok5 dIHR dSzMirR5 dSzR5 of
                                                                    eqR ->
                                                                        case E_Reflect [] (DVar (Succ Zero)) (appL treeSizeTm (appL treeMirrorTm (DVar (Succ (Succ (Succ Zero)))))) (appL treeSizeTm (DVar (Succ (Succ (Succ Zero))))) ModeLeRefl ok5 dIHL dSzMirL5 dSzL5 of
                                                                            eqL ->
                                                                                case appCongNatFn [MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))), MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))), MkDCtxEntry (MkDelta RRel ModeL) DTree, MkDCtxEntry (MkDelta RRel ModeL) DTree, MkDCtxEntry (MkDelta RRel ModeL) DTree] Refl (E_Refl dAdd5) eqR (T_App RRel ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ (Succ Zero))))) (arrL DNat DNat) dAdd5 (CT_Rel dSzMirR5)) (T_App RRel ModeL (appL treeSizeTm (DVar (Succ (Succ Zero)))) (arrL DNat DNat) dAdd5 (CT_Rel dSzR5)) of
                                                                                    MkDDefEqExists _ eqAddR ->
                                                                                        case appCongNat [MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))), MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))), MkDCtxEntry (MkDelta RRel ModeL) DTree, MkDCtxEntry (MkDelta RRel ModeL) DTree, MkDCtxEntry (MkDelta RRel ModeL) DTree] Refl eqAddR eqL dAddMirRL dAddRL of
                                                                                            MkDDefEqExists _ eqAddRL ->
                                                                                                case T_App RRel ModeL (appL treeSizeTm (DVar (Succ (Succ (Succ Zero))))) (DEq ModeL (appL (appL natAddTm (appL treeSizeTm (DVar (Succ (Succ (Succ Zero)))))) (DVar Zero)) (appL (appL natAddTm (DVar Zero)) (appL treeSizeTm (DVar (Succ (Succ (Succ Zero))))))) (T_App RRel ModeL (appL treeSizeTm (DVar (Succ (Succ Zero)))) (arrL DNat (DEq ModeL (appL (appL natAddTm (DVar (Succ Zero))) (DVar Zero)) (appL (appL natAddTm (DVar Zero)) (DVar (Succ Zero))))) dComm5 (CT_Rel dSzR5)) (CT_Rel dSzL5) of
                                                                                                    dCommApp -> case termOfTyping dCommApp of
                                                                                                        MkDTmWrap commTm ->
                                                                                                            case E_Reflect [] commTm (appL (appL natAddTm (appL treeSizeTm (DVar (Succ (Succ Zero))))) (appL treeSizeTm (DVar (Succ (Succ (Succ Zero)))))) (appL (appL natAddTm (appL treeSizeTm (DVar (Succ (Succ (Succ Zero)))))) (appL treeSizeTm (DVar (Succ (Succ Zero))))) ModeLeRefl ok5 dCommApp dAddRL dAddLR of
                                                                                                                eqComm ->
                                                                                                                    case eqSizeFork [MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))), MkDCtxEntry (MkDelta RRel ModeL) (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))), MkDCtxEntry (MkDelta RRel ModeL) DTree, MkDCtxEntry (MkDelta RRel ModeL) DTree, MkDCtxEntry (MkDelta RRel ModeL) DTree] Refl dSz5 dAdd5 dL5 dR5 of
                                                                                                                        MkDDefEqExists _ eqSzF ->
                                                                                                                            case T_Reify ModeL (IsTyPoly (PolyBase (T_Eq ModeL (T_App RRel ModeL (appL treeMirrorTm DLeaf) DNat dSz1 (CT_Rel (T_App RRel ModeL DLeaf DTree dMir1 (CT_Rel (T_Leaf ok1))))) (T_App RRel ModeL DLeaf DNat dSz1 (CT_Rel (T_Leaf ok1)))))) eqB of
                                                                                                                                dBase ->
                                                                                                                                    case T_Abs RRel ModeL (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))) (IsTyPoly (PolyBase dStepOuterPi)) (T_Abs RRel ModeL (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar (Succ Zero)))) (appL treeSizeTm (DVar (Succ Zero)))) (IsTyPoly (PolyBase dStepInnerPi)) (T_Reify ModeL (IsTyPoly (PolyBase dMotF5)) (E_Trans eq1 (E_Trans eq2 (E_Trans (E_SuccCong eqAddRL dAddMirRL) (E_Trans (E_SuccCong eqComm dAddRL) (E_Sym eqSzF))))))) of
                                                                                                                                        dStep ->
                                                                                                                                            case T_Abs RRel ModeL DTree (IsTyPoly (PolyBase dPi0)) (T_TreeInd (DVar Zero) (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar Zero))) (appL treeSizeTm (DVar Zero))) ModeLeRefl dMot2 dT1 dBase dStep) of
                                                                                                                                                dProof -> MkClosedProof (termOfTyping dProof) dProof

{- | Transport a closed term across @size (mirror t) ~_L size t@ using reflected
equality ('E_Reflect' / 'DConv') with zero-cost erasure witnesses.
-}
reflectEqMirrorSize ::
    forall t x motBody.
    foreach (t' :: DTm) (motBody' :: DTm) ->
    t' :~: t ->
    motBody' :~: motBody ->
    DHasType [] ModeL t DTree ->
    DHasType [MkDCtxEntry (MkDelta RRel ModeL) DNat] ModeL motBody DType0 ->
    DHasType [] ModeL x (substDTm Zero (appL treeSizeTm (appL treeMirrorTm t)) motBody) ->
    ReflectedMirrorSize x t motBody
reflectEqMirrorSize t' motBody' Refl Refl dT dMot dX =
    case mirrorSizeProof of
        MkClosedProof _ dMS ->
            case T_App RRel ModeL t' (DEq ModeL (appL treeSizeTm (appL treeMirrorTm (DVar Zero))) (appL treeSizeTm (DVar Zero))) dMS (CT_Rel dT) of
                dEq -> case termOfTyping dEq of
                    MkDTmWrap eqTm ->
                        case T_App RRel ModeL (appL treeMirrorTm t') DNat treeSizeTyped (CT_Rel (T_App RRel ModeL t' DTree treeMirrorTyped (CT_Rel dT))) of
                            dL -> case T_App RRel ModeL t' DNat treeSizeTyped (CT_Rel dT) of
                                dR ->
                                    case E_Reflect [] eqTm (appL treeSizeTm (appL treeMirrorTm t')) (appL treeSizeTm t') ModeLeRefl CtxNil dEq dL dR of
                                        eqSz ->
                                            case natMotStepCo [] (appL treeSizeTm (appL treeMirrorTm t')) (appL treeSizeTm t') motBody' Refl Refl Refl Refl ModeLeRefl dMot eqSz dL dR of
                                                MkDDefEqExists _ eqMot ->
                                                    case substTypingZero [] (appL treeSizeTm t') Refl Refl (CT_Rel dR) dMot of
                                                        dTyTarget ->
                                                            MkReflectedMirrorSize (T_Conv dX (IsTyPoly (PolyBase dTyTarget)) eqMot) Refl Refl

{- | Flagship mixed-mode proof: reflect a programmatic equality @a ~_P b@ inside
logical mode to prove symmetry @forall (a b : %P Nat) (eq : %L (a ~_P b)). b ~_P a@.
-}
progReflLogicTm :: DTm
progReflLogicTm =
    DAbs
        (MkDelta RRel ModeP)
        DNat
        ( DAbs
            (MkDelta RRel ModeP)
            DNat
            ( DAbs
                (MkDelta RRel ModeL)
                (DEq ModeP (DVar (Succ Zero)) (DVar Zero))
                (DReify ModeP (DCoSym (DCoReflect (DVar Zero))))
            )
        )

-- | Type of 'progReflLogicTm'.
progReflLogicTy :: DTm
progReflLogicTy =
    DPi
        (MkDelta RRel ModeP)
        DNat
        ( DPi
            (MkDelta RRel ModeP)
            DNat
            ( DPi
                (MkDelta RRel ModeL)
                (DEq ModeP (DVar (Succ Zero)) (DVar Zero))
                (DEq ModeP (DVar (Succ Zero)) (DVar (Succ (Succ Zero))))
            )
        )

-- | Closed logical typing derivation for 'progReflLogicTm'.
progReflLogicTyped :: DHasType [] ModeL progReflLogicTm progReflLogicTy
progReflLogicTyped =
    let ok0 = CtxNil
        dNat0P = T_Nat ok0
        ok1 = CtxCons ok0 (IsTyPoly (PolyBase dNat0P))
        dNat1P = T_Nat ok1
        ok2 = CtxCons ok1 (IsTyPoly (PolyBase dNat1P))
        dA2 = T_Var (Succ Zero) ModeLeRefl ok2 (LDThere DNat (LDHere DNat))
        dB2 = T_Var Zero ModeLeRefl ok2 (LDHere DNat)
        dEqAB2 = T_Eq ModeP dA2 dB2
        ok3 = CtxCons ok2 (IsTyPoly (PolyBase dEqAB2))
        dA3 = T_Var (Succ (Succ Zero)) ModeLeRefl ok3 (LDThere DNat (LDThere DNat (LDHere DNat)))
        dB3 = T_Var (Succ Zero) ModeLeRefl ok3 (LDThere DNat (LDHere DNat))
        dEqBA3 = T_Eq ModeP dB3 dA3
        dPi2 = T_PiL0 RRel ModeL (DEq ModeP (DVar (Succ Zero)) (DVar Zero)) (DomL0 dEqAB2) dEqBA3
        dPi1 = T_PiL0 RRel ModeP DNat (DomP (IsTyPoly (PolyBase dNat1P))) dPi2
        dPi0 = T_PiL0 RRel ModeP DNat (DomP (IsTyPoly (PolyBase dNat0P))) dPi1
        dWitness = T_Var Zero ModeLeRefl ok3 (LDHere (DEq ModeP (DVar (Succ Zero)) (DVar Zero)))
        eqReflP = E_Reflect [] (DVar Zero) (DVar (Succ (Succ Zero))) (DVar (Succ Zero)) ModeLeRefl ok3 dWitness dA3 dB3
        dBody = T_Reify ModeP (IsTyPoly (PolyBase dEqBA3)) (E_Sym eqReflP)
     in T_Abs RRel ModeP DNat (IsTyPoly (PolyBase dPi0)) (T_Abs RRel ModeP DNat (IsTyPoly (PolyBase dPi1)) (T_Abs RRel ModeL (DEq ModeP (DVar (Succ Zero)) (DVar Zero)) (IsTyPoly (PolyBase dPi2)) dBody))

-- | Rank-1 Variant A polymorphic identity: @/\(a : L0). \(x : %L a). x@.
idL0Tm :: DTm
idL0Tm = DTLamL0 (absL (DVar Zero) (DVar Zero))

-- | Type of 'idL0Tm': @forall (a : L0). a -> a@.
idL0Ty :: DTm
idL0Ty = DAllL0 (arrL (DVar Zero) (DVar (Succ Zero)))

-- | Closed logical typing derivation for 'idL0Tm'.
idL0Typed :: DHasType [] ModeL idL0Tm idL0Ty
idL0Typed =
    let ok0 = CtxNil
        ok1 = CtxConsL0Var ok0
        dVarA1 = T_Var Zero ModeLeRefl ok1 (LDHere DType0)
        ok2 = CtxCons ok1 (IsTyPoly (PolyBase dVarA1))
        dVarA2 = T_Var (Succ Zero) ModeLeRefl ok2 (LDThere DType0 (LDHere DType0))
        dPi1 = T_PiL0 RRel ModeL (DVar Zero) (DomL0 dVarA1) dVarA2
        ok1Irrel = CtxConsL0Var ok0
        ok2Irrel = CtxCons ok1Irrel (IsTyPoly (PolyBase dVarA1))
     in T_TLamL0 (PolyBase dPi1) (T_Abs RRel ModeL (DVar Zero) (IsTyPoly (PolyBase dPi1)) (T_Var Zero ModeLeRefl ok2Irrel (LDHere (DVar Zero))))

-- | Instantiation of 'idL0Typed' at @DNat@ via 'T_TAppL0'.
idL0AtNatTyped :: DHasType [] ModeL (DTAppL0 idL0Tm DNat) (arrL DNat DNat)
idL0AtNatTyped = T_TAppL0 DNat (arrL (DVar Zero) (DVar (Succ Zero))) idL0Typed (T_Nat CtxNil)

-- | Instantiation of 'idL0Typed' at @DTree@ via 'T_TAppL0'.
idL0AtTreeTyped :: DHasType [] ModeL (DTAppL0 idL0Tm DTree) (arrL DTree DTree)
idL0AtTreeTyped = T_TAppL0 DTree (arrL (DVar Zero) (DVar (Succ Zero))) idL0Typed (T_Tree CtxNil)

-- | Rank-1 Variant A polymorphic constant function: @/\(a : L0). /\(b : L0). \(x : a). \(y : b). x@.
constL0Tm :: DTm
constL0Tm = DTLamL0 (DTLamL0 (absL (DVar (Succ Zero)) (absL (DVar (Succ Zero)) (DVar (Succ Zero)))))

-- | Type of 'constL0Tm': @forall (a : L0) (b : L0). a -> b -> a@.
constL0Ty :: DTm
constL0Ty = DAllL0 (DAllL0 (arrL (DVar (Succ Zero)) (arrL (DVar (Succ Zero)) (DVar (Succ (Succ (Succ Zero)))))))

-- | Closed logical typing derivation for 'constL0Tm'.
constL0Typed :: DHasType [] ModeL constL0Tm constL0Ty
constL0Typed =
    let ok0 = CtxNil
        ok1 = CtxConsL0Var ok0
        ok2 = CtxConsL0Var ok1
        dA2 = T_Var (Succ Zero) ModeLeRefl ok2 (LDThere DType0 (LDHere DType0))
        dB2 = T_Var Zero ModeLeRefl ok2 (LDHere DType0)
        ok3 = CtxCons ok2 (IsTyPoly (PolyBase dA2))
        dB3 = T_Var (Succ Zero) ModeLeRefl ok3 (LDThere DType0 (LDHere DType0))
        ok4 = CtxCons ok3 (IsTyPoly (PolyBase dB3))
        dA4 = T_Var (Succ (Succ (Succ Zero))) ModeLeRefl ok4 (LDThere DType0 (LDThere DType0 (LDThere DType0 (LDHere DType0))))
        dPiInner = T_PiL0 RRel ModeL (DVar (Succ Zero)) (DomL0 dB3) dA4
        dPiOuter = T_PiL0 RRel ModeL (DVar (Succ Zero)) (DomL0 dA2) dPiInner
        ok1I = CtxConsL0Var ok0
        ok2I = CtxConsL0Var ok1I
        ok3I = CtxCons ok2I (IsTyPoly (PolyBase dA2))
        ok4I = CtxCons ok3I (IsTyPoly (PolyBase dB3))
     in T_TLamL0
            (PolyAll (PolyBase dPiOuter))
            ( T_TLamL0
                (PolyBase dPiOuter)
                ( T_Abs
                    RRel
                    ModeL
                    (DVar (Succ Zero))
                    (IsTyPoly (PolyBase dPiOuter))
                    ( T_Abs
                        RRel
                        ModeL
                        (DVar (Succ Zero))
                        (IsTyPoly (PolyBase dPiInner))
                        (T_Var (Succ Zero) ModeLeRefl ok4I (LDThere (DVar (Succ (Succ Zero))) (LDHere (DVar (Succ Zero)))))
                    )
                )
            )

-- | Tree round-trip composition @\(t : %L Tree). mirror (mirror t)@.
copyTreeTm :: DTm
copyTreeTm = absL DTree (appL treeMirrorTm (appL treeMirrorTm (DVar Zero)))

-- | Type of 'copyTreeTm': @Tree -> Tree@.
copyTreeTy :: DTm
copyTreeTy = arrL DTree DTree

-- | Closed logical typing derivation for 'copyTreeTm'.
copyTreeTyped :: DHasType [] ModeL copyTreeTm copyTreeTy
copyTreeTyped =
    let ok0 = CtxNil
        dTree0 = T_Tree ok0
        ok1 = CtxCons ok0 (IsTyPoly (PolyBase dTree0))
        dTree1 = T_Tree ok1
        dPi0 = T_PiL0 RRel ModeL DTree (DomL0 dTree0) dTree1
        dMir1 = weakenClosed1 ok1 treeMirrorTyped
        dT1 = T_Var Zero ModeLeRefl ok1 (LDHere DTree)
     in T_Abs RRel ModeL DTree (IsTyPoly (PolyBase dPi0)) (T_App RRel ModeL (appL treeMirrorTm (DVar Zero)) DTree dMir1 (CT_Rel (T_App RRel ModeL (DVar Zero) DTree dMir1 (CT_Rel dT1))))

-- | Call-by-need normalization witness for applying 'copyTreeTm' to a non-trivial tree.
copyTreeNeedNorm :: DNeedNormalizes (appL copyTreeTm (DFork DLeaf (DFork DLeaf DLeaf)))
copyTreeNeedNorm =
    let ok0 = CtxNil
        dSample = T_Fork (T_Leaf ok0) (T_Fork (T_Leaf ok0) (T_Leaf ok0))
     in systemDENeedNorm (T_App RRel ModeL (DFork DLeaf (DFork DLeaf DLeaf)) DTree copyTreeTyped (CT_Rel dSample))

--------------------------------------------------------------------------------
-- Section 7: Five formal necessity counterexamples
--------------------------------------------------------------------------------

{- | Counterexample 1 (scoped 'E_Reflect'): reflecting open binders inside
'E_AbsCong' is forbidden by @g0@ scoping, preserving closed consistency
against false equations @0 ~_L 1@.
-}
unscopedReflectNoFalseEq :: DHasType [] ModeL e (DEq ModeL DZero (DSucc DZero)) -> Void
unscopedReflectNoFalseEq = noFalseEqL

{- | Counterexample 2 (mode separation in 'E_Reflect'): 'ModeP' admits
@Type : Type@ (and thus non-termination), so 'E_Reflect' statically requires
a 'ModeL' witness; no closed 'ModeL' proof of @0 ~_P 1@ exists.
-}
modePWitnessNoFalseEq :: DHasType [] ModeL e (DEq ModeP DZero (DSucc DZero)) -> Void
modePWitnessNoFalseEq = noFalseEqL

-- | Witness bundle for mode separation between @ModeP@ and @ModeL@ universes.
data ModeSepWitness where
    MkModeSepWitness ::
        DHasType [] ModeP DType DType ->
        (DHasType [] ModeL DType DType -> Void) ->
        (DHasType [] ModeL DType0 DType0 -> Void) ->
        (DHasType [] ModeL DType1 DType1 -> Void) ->
        ModeSepWitness

{- | Counterexample 3 (universe stratification in 'ModeL'): 'ModeP' admits
@Type : Type@, whereas 'ModeL' rejects @Type : Type@, @Type0 : Type0@,
and @Type1 : Type1@.
-}
typeInTypeModeSeparation :: ModeSepWitness
typeInTypeModeSeparation = MkModeSepWitness typeInTypeAllowedP noTypeInTypeL noType0InType0L noType1InType1L
