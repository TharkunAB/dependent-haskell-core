{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Stratified logical relation ('SN0'/'SN1'), fundamental theorem, logical
weak normalization, canonical forms, consistency, and definitional-equality
soundness for Slice 10b (System DE with Variant A @-XLogicalTypes@ universe
stratification).

Design authority: Yiyun Liu and Stephanie Weirich, "Dependently-Typed
Programming with Logical Equality Reflection" (ICFP 2023, Section 4.2 and
Appendix B) and @coq/sn_def.v@ / @coq/sn_proof.v@, extended with binary trees
('DTree') and Variant A predicative Rank-1 polymorphism ('DAllL0'/'DTAppL0').

See Note [Strictly positive stratified SN0/SN1] and
Note [First-order public boundary for TyVarTrap hygiene].
-}
module DHCore.Dep.SystemDE.LogicalRel (
    -- * First-order operational and canonical-form witnesses
    DNormalizes (..),
    SNatVal (..),
    SNatComp (..),
    STreeVal (..),
    STreeComp (..),
    DCanonicalEq (..),
    DCanonicalPi (..),
    DCanonicalAllL0 (..),

    -- * Reduction congruences and reflection helpers
    redsConv,
    redsApp,
    redsTAppL0,
    coStepsConvCong,
    DTmWrap (..),
    DCoWrap (..),
    termOfTyping,
    typeOfTyping,
    coOfDefEq,
    endpointsOfDefEq,
    DDefEqExists (..),
    coStepToDefEq,
    coStepsToDefEq,
    redToDefEq,
    redsToDefEq,
    natMotStepCo,
    treeMotStepCo,

    -- * Logical soundness theorems
    logicalNormalizeDE,
    logicalCanonicalNat,
    logicalCanonicalTree,
    logicalCanonicalEq,
    logicalCanonicalPi,
    logicalCanonicalAllL0,
    logicalConsistentDE,
    logicalDefEqSound,
) where

import DHCore.Arith (LE (..), leSuccR, leTrans)
import DHCore.Dep.SystemDE.Par (
    DCJoins (..),
    DCPar (..),
    DJoins,
    DPar (..),
    DParStar,
    ECtxApp (..),
    ECtxIns (..),
    JoinR (..),
    LookupECtx (..),
    StarR (..),
    joinsAbsCong,
    joinsAllL0Cong,
    joinsAllL0Inst,
    joinsAppCong,
    joinsConsistent,
    joinsConvL,
    joinsConvR,
    joinsEqCong,
    joinsEqProjL,
    joinsEqProjR,
    joinsForkCong,
    joinsIndCong,
    joinsPiCong,
    joinsPiFst,
    joinsPiSnd,
    joinsRefl,
    joinsShift,
    joinsSubst,
    joinsSubstValAt,
    joinsSuccCong,
    joinsSym,
    joinsTAppL0Cong,
    joinsTLamL0Cong,
    joinsTrans,
    joinsTreeIndCong,
    parShift,
    parSubstValAt,
    parSubstZero,
 )
import DHCore.Dep.SystemDE.Syntax (
    ClosedDTm,
    ClosedVal (..),
    DCo (..),
    DCtx,
    DCtxEntry (..),
    DTm (..),
    DVal,
    Delta (..),
    Mode (..),
    ModeLe (..),
    Rel (..),
    eraseCtx (..),
    meetCtxRel (..),
    meetCtxRelIdem,
    shiftClosedDTm,
    shiftDCo (..),
    shiftDTm (..),
    shiftDTmN (..),
    shiftSubstDTm,
    substClosedDTm,
    substDCo (..),
    substDTm (..),
    substDTm2 (..),
    substShiftDCoZero,
    substShiftDTm,
    substSubstDTm,
    substVal (..),
    substValAt (..),
    substValAtClosed,
    substValAtCons,
    substValAtCons2,
    substValAtNil,
    substValCo (..),
    substValCoAt (..),
    substValShiftZero,
    substValSubst2,
    substValSubstZero,
    substValSubstZeroAt,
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
    DTyFormL (..),
    DValue (..),
    IsL0Ty (..),
    IsL1Ty (..),
    LookupDCtx (..),
    LookupMask (..),
    MaskIns (..),
    NatStepCod,
    RebindCast,
    ValTyped (..),
    aBetaJoins,
    addNat (..),
    allL0Depth (..),
    appCtx (..),
    closedDTmOf,
    coRedsJoins,
    coRedsTrans,
    ctxOkMeetRel,
    ctxTyMask (..),
    dIsTypeAtPiCod,
    defEqCtxOk,
    defEqParGrade,
    defEqUnique,
    isL0DepthZero,
    isType0Entry (..),
    l0TyParStarPreserves,
    l0TySpecialForm,
    l0TySubstL0,
    l0TySubstTerm,
    l0TyWeaken,
    l1TySpecialForm,
    l1TySubstL0,
    l1TySubstTerm,
    l1TyWeaken,
    lenCtx (..),
    meetRelTyping,
    natStepCodInst,
    preserveABeta,
    preserveCoRed,
    preserveCoReds,
    preserveRed,
    preserveReds,
    rebindCo (..),
    redJoins,
    redsTrans,
    subModeDefEq,
    substPolyBodyZero,
    substTypingZero,
    substValDefEq,
    substValIsTypeAt,
    substValPolyBody,
    substValTyping,
    substVarZeroShiftOne,
    treeStepCodInst,
    treeStepDomLInst,
    treeStepDomRInst,
    treeStepTy (..),
    tyDepth (..),
    typingCtxOk,
    typingParGrade,
    typingRegL,
    typingUnique,
    valTypedClosed,
    valTypedPar,
    weakenPolyBody,
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), maxNat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void, absurd)
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Strictly positive stratified SN0/SN1]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Liu & Weirich (ICFP 2023, Section 4.2, @coq/sn_def.v@), the logical
relation interprets an open type @ty@ together with a closing valuation @xi@:

  * 'SN0' is a closed, saturated type family of kind
    @List (DTm -> Type) -> DTm -> (DVal -> DTm -> Type)@ defined by structural
    recursion on @ty@. Its value/computation wrappers ('SNVoid', 'SNNat',
    'STreeWrap', 'SNEq', 'SNPiL', 'SNPiP', 'LiftClosed') are non-recursive,
    strictly positive datatypes that never mention 'SN0'.
  * Because 'DPi' interprets its domain with @SN0 env a@ and its codomain with
    @SN0 (ConstVoid : env) b@ under the extended valuation @arg : xi@, 'SN0'
    descends strictly on syntactic subterms without type-level substitution.
  * 'SN1' is a strictly positive GADT layered strictly above 'SN0' for Rank-1
    predicative 'DAllL0' quantification. Instantiating 'DAllL0' at a closed
    @tA : DType0@ pushes @SN0 [] tA []@ onto @env@ and @tA@ onto @xi@.

Closing and unclosing are stratified into three acyclic layers so every
recursion is structurally total:

  1. 'sn0CloseTerm'/'sn0UncloseTerm' close all-'False' term-only environments
     by fuel recursion on 'tyDepth' (term substitution preserves 'tyDepth').
  2. 'sn0Close'/'sn0Unclose' close general 'EnvSync' environments by
     structural recursion on 'IsL0Ty', delegating only codomain term closing
     to layer 1.
  3. 'sn1Close'/'sn1Unclose' close 'SN1' by fuel recursion on 'allL0Depth'
     (substituting closed @L0@ types preserves 'allL0Depth'), delegating base
     types to layer 2.

Every datatype in this module is strictly positive and every proof is
structurally total under GHC's size-change termination checker.
-}

{- Note [First-order public boundary for TyVarTrap hygiene]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
All higher-order semantic predicates (@DVal -> DTm -> Type@), the closed type
family 'SN0', and the 'SN1' / 'ValSem' GADTs remain module-private. The module
exports only first-order operational witnesses ('DNormalizes', 'SNatVal',
'SNatComp', 'STreeVal', 'STreeComp', 'DCanonicalEq', 'DCanonicalPi',
'DCanonicalAllL0') and top-level theorems, preventing higher-kinded interface
unfoldings from leaking into client modules at @-O2@.
-}

--------------------------------------------------------------------------------
-- Section 1: Public operational witnesses and reduction congruences
--------------------------------------------------------------------------------

-- | Weak-head normalization witness to a coercion-wrapped value in 'ModeL'.
data DNormalizes (e :: DTm) where
    MkDNormalizes ::
        forall e.
        foreach (v :: DTm) ->
        DReds [] ModeL e v ->
        DCoValue v ->
        DNormalizes e

-- | Hereditary canonical natural-number value witness.
data SNatVal (w :: DTm) where
    SNV_Zero :: SNatVal DZero
    SNV_Succ :: forall n. SNatComp n -> SNatVal (DSucc n)

-- | Hereditary canonical natural-number computation witness.
data SNatComp (e :: DTm) where
    SNC_Run ::
        forall e.
        foreach (v :: DTm) (w :: DTm) ->
        DReds [] ModeL e v ->
        DCoValue v ->
        DCoSteps [] ModeL v w ->
        SNatVal w ->
        SNatComp e

-- | Hereditary canonical binary-tree value witness.
data STreeVal (w :: DTm) where
    STV_Leaf :: STreeVal DLeaf
    STV_Fork :: forall l r. STreeComp l -> STreeComp r -> STreeVal (DFork l r)

-- | Hereditary canonical binary-tree computation witness.
data STreeComp (e :: DTm) where
    STC_Run ::
        forall e.
        foreach (v :: DTm) (w :: DTm) ->
        DReds [] ModeL e v ->
        DCoValue v ->
        DCoSteps [] ModeL v w ->
        STreeVal w ->
        STreeComp e

-- | Canonical form witness for a closed logical propositional equality proof.
data DCanonicalEq (m :: Mode) (a :: DTm) (b :: DTm) (e :: DTm) where
    MkDCanonicalEq ::
        forall m a b e.
        foreach (v :: DTm) ->
        DReds [] ModeL e v ->
        DCoValue v ->
        DJoins [] a b ->
        DCanonicalEq m a b e

-- | Canonical form witness for a closed logical function.
data DCanonicalPi (r :: Rel) (m0 :: Mode) (a :: DTm) (b :: DTm) (e :: DTm) where
    MkDCanonicalPi ::
        forall r m0 a b e.
        foreach (v :: DTm) (ty :: DTm) (body :: DTm) ->
        DReds [] ModeL e v ->
        DCoValue v ->
        DCoSteps [] ModeL v (DAbs (MkDelta r m0) ty body) ->
        DCanonicalPi r m0 a b e

-- | Canonical form witness for a closed logical Rank-1 polymorphic term.
data DCanonicalAllL0 (b :: DTm) (e :: DTm) where
    MkDCanonicalAllL0 ::
        forall b e.
        foreach (v :: DTm) (body :: DTm) ->
        DReds [] ModeL e v ->
        DCoValue v ->
        DCoSteps [] ModeL v (DTLamL0 body) ->
        DCanonicalAllL0 b e

-- | Lift multi-step head reduction through a cast.
redsConv ::
    forall g m a b co.
    foreach (co' :: DCo) ->
    co' :~: co ->
    DReds g m a b ->
    DReds g m (DConv a co) (DConv b co)
redsConv _ Refl Rs_Refl = Rs_Refl
redsConv co' Refl (Rs_Step mid rStep rest) =
    Rs_Step (DConv mid co') (R_Conv rStep) (redsConv co' Refl rest)

-- | Lift multi-step head reduction through function application.
redsApp ::
    forall g m f1 f2 d arg.
    foreach (d' :: Delta) (arg' :: DTm) ->
    d' :~: d ->
    arg' :~: arg ->
    DReds g m f1 f2 ->
    DReds g m (DApp f1 d arg) (DApp f2 d arg)
redsApp _ _ Refl Refl Rs_Refl = Rs_Refl
redsApp d' arg' Refl Refl (Rs_Step mid rStep rest) =
    Rs_Step (DApp mid d' arg') (R_App rStep) (redsApp d' arg' Refl Refl rest)

-- | Lift multi-step head reduction through @L0@ type application.
redsTAppL0 ::
    forall g m f1 f2 tA.
    foreach (tA' :: DTm) ->
    tA' :~: tA ->
    DReds g m f1 f2 ->
    DReds g m (DTAppL0 f1 tA) (DTAppL0 f2 tA)
redsTAppL0 _ Refl Rs_Refl = Rs_Refl
redsTAppL0 tA' Refl (Rs_Step mid rStep rest) =
    Rs_Step (DTAppL0 mid tA') (R_TAppL0 rStep) (redsTAppL0 tA' Refl rest)

-- | Lift multi-step coercion reduction through an outer cast.
coStepsConvCong ::
    forall g m a b co.
    foreach (co' :: DCo) ->
    co' :~: co ->
    DCoSteps g m a b ->
    DCoSteps g m (DConv a co) (DConv b co)
coStepsConvCong _ Refl CRs_Refl = CRs_Refl
coStepsConvCong co' Refl (CRs_Step mid cr rest) =
    CRs_Step (DConv mid co') (CR_ConvCong cr) (coStepsConvCong co' Refl rest)

--------------------------------------------------------------------------------
-- Section 2: Reflection helpers and valuation/joinability utilities
--------------------------------------------------------------------------------

-- | Retained runtime witness for a term index.
data DTmWrap (t :: DTm) where
    MkDTmWrap :: foreach (t :: DTm) -> DTmWrap t

-- | Retained runtime witness for a coercion index.
data DCoWrap (co :: DCo) where
    MkDCoWrap :: foreach (co :: DCo) -> DCoWrap co

-- | Retained runtime witness for a valuation index.
data DValWrap (xi :: DVal) where
    MkDValWrap :: foreach (xi :: DVal) -> DValWrap xi

-- | Retained runtime witness for a context index.
data DCtxWrap (g :: DCtx) where
    MkDCtxWrap :: foreach (g :: DCtx) -> DCtxWrap g

leRefl :: foreach (n :: Nat) -> LE n n
leRefl Zero = LEZero
leRefl (Succ n) = LESucc (leRefl n)

leMaxL :: foreach (m :: Nat) (n :: Nat) -> LE m (maxNat m n)
leMaxL Zero _ = LEZero
leMaxL (Succ m) Zero = LESucc (leRefl m)
leMaxL (Succ m) (Succ n) = LESucc (leMaxL m n)

leMaxR :: foreach (m :: Nat) (n :: Nat) -> LE n (maxNat m n)
leMaxR Zero n = leRefl n
leMaxR (Succ _) Zero = LEZero
leMaxR (Succ m) (Succ n) = LESucc (leMaxR m n)

lookupDCtxTyWrap :: LookupDCtx g x d ty -> DTmWrap ty
lookupDCtxTyWrap (LDHere ty) = MkDTmWrap (shiftDTm Zero ty)
lookupDCtxTyWrap (LDThere ty _) = MkDTmWrap (shiftDTm Zero ty)

polyBodyTermWrap :: DIsPolyBody g m b -> DTmWrap b
polyBodyTermWrap (PolyBase d) = termOfTyping d
polyBodyTermWrap (PolyAll d) = case polyBodyTermWrap d of MkDTmWrap b -> MkDTmWrap (DAllL0 b)

isTypeAtTermWrap :: DIsTypeAt g m a -> DTmWrap a
isTypeAtTermWrap (IsTyPoly d) = polyBodyTermWrap d
isTypeAtTermWrap (IsTyProg d) = termOfTyping d

aBetaSrcWrap :: DABeta g m a b -> DTmWrap a
aBetaSrcWrap (AB_ConvRefl d _) = termOfTyping d
aBetaSrcWrap (AB_AppAbs _ _ d) = termOfTyping d
aBetaSrcWrap (AB_TAppL0Beta _ _ d) = termOfTyping d
aBetaSrcWrap (AB_Combine d) = termOfTyping d
aBetaSrcWrap (AB_AbsPush _ _ _ _ _ _ _ _ _ d _ _) = termOfTyping d
aBetaSrcWrap (AB_TLamL0Push _ _ _ d _ _) = termOfTyping d
aBetaSrcWrap (AB_IndZero d) = termOfTyping d
aBetaSrcWrap (AB_IndSucc _ _ _ d) = termOfTyping d
aBetaSrcWrap (AB_TreeIndLeaf d) = termOfTyping d
aBetaSrcWrap (AB_TreeIndFork _ _ _ _ d) = termOfTyping d

-- | Recover the subject term of any typing derivation at runtime.
termOfTyping :: DHasType g m a ty -> DTmWrap a
termOfTyping (T_Var x _ _ _) = MkDTmWrap (DVar x)
termOfTyping (T_TypeP _) = MkDTmWrap DType
termOfTyping (T_Type0 _) = MkDTmWrap DType0
termOfTyping (T_Void _) = MkDTmWrap DVoid
termOfTyping (T_Nat _) = MkDTmWrap DNat
termOfTyping (T_Tree _) = MkDTmWrap DTree
termOfTyping (T_Eq m0 d1 d2) = case termOfTyping d1 of
    MkDTmWrap a -> case termOfTyping d2 of
        MkDTmWrap b -> MkDTmWrap (DEq m0 a b)
termOfTyping (T_PiL0 r0 m0 a _ cod) = case termOfTyping cod of
    MkDTmWrap b -> MkDTmWrap (DPi (MkDelta r0 m0) a b)
termOfTyping (T_PiP r0 m0 a _ cod) = case termOfTyping cod of
    MkDTmWrap b -> MkDTmWrap (DPi (MkDelta r0 m0) a b)
termOfTyping (T_Abs r0 m0 a _ body) = case termOfTyping body of
    MkDTmWrap b -> MkDTmWrap (DAbs (MkDelta r0 m0) a b)
termOfTyping (T_App r0 m0 arg _ df _) = case termOfTyping df of
    MkDTmWrap f -> MkDTmWrap (DApp f (MkDelta r0 m0) arg)
termOfTyping (T_AllL0 d) = case polyBodyTermWrap d of
    MkDTmWrap b -> MkDTmWrap (DAllL0 b)
termOfTyping (T_TLamL0 _ body) = case termOfTyping body of
    MkDTmWrap b -> MkDTmWrap (DTLamL0 b)
termOfTyping (T_TAppL0 tA _ df _) = case termOfTyping df of
    MkDTmWrap f -> MkDTmWrap (DTAppL0 f tA)
termOfTyping (T_Reify m0 _ d) = case coOfDefEq d of
    MkDCoWrap co -> MkDTmWrap (DReify m0 co)
termOfTyping (T_Conv d _ co) = case termOfTyping d of
    MkDTmWrap a -> case coOfDefEq co of
        MkDCoWrap g0 -> MkDTmWrap (DConv a g0)
termOfTyping (T_Zero _) = MkDTmWrap DZero
termOfTyping (T_Succ d) = case termOfTyping d of
    MkDTmWrap a -> MkDTmWrap (DSucc a)
termOfTyping (T_Ind a1 motBody _ _ _ da2 da3) = case termOfTyping da2 of
    MkDTmWrap a2 -> case termOfTyping da3 of
        MkDTmWrap a3 -> MkDTmWrap (DInd a1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody))
termOfTyping (T_Leaf _) = MkDTmWrap DLeaf
termOfTyping (T_Fork d1 d2) = case termOfTyping d1 of
    MkDTmWrap l -> case termOfTyping d2 of
        MkDTmWrap r -> MkDTmWrap (DFork l r)
termOfTyping (T_TreeInd t motBody _ _ _ db ds) = case termOfTyping db of
    MkDTmWrap b -> case termOfTyping ds of
        MkDTmWrap s -> MkDTmWrap (DTreeInd t b s (DPi (MkDelta RRel ModeL) DTree motBody))

-- | Recover the classifier type of any typing derivation at runtime.
typeOfTyping :: DHasType g m a ty -> DTmWrap ty
typeOfTyping (T_Var _ _ _ lk) = lookupDCtxTyWrap lk
typeOfTyping (T_TypeP _) = MkDTmWrap DType
typeOfTyping (T_Type0 _) = MkDTmWrap DType1
typeOfTyping (T_Void _) = MkDTmWrap DType0
typeOfTyping (T_Nat _) = MkDTmWrap DType0
typeOfTyping (T_Tree _) = MkDTmWrap DType0
typeOfTyping (T_Eq _ _ _) = MkDTmWrap DType0
typeOfTyping (T_PiL0 _ _ _ _ _) = MkDTmWrap DType0
typeOfTyping (T_PiP _ _ _ _ _) = MkDTmWrap DType
typeOfTyping (T_Abs r0 m0 a _ body) = case typeOfTyping body of
    MkDTmWrap bTy -> MkDTmWrap (DPi (MkDelta r0 m0) a bTy)
typeOfTyping (T_App _ _ arg bTy _ _) = MkDTmWrap (substDTm Zero arg bTy)
typeOfTyping (T_AllL0 _) = MkDTmWrap DType1
typeOfTyping (T_TLamL0 _ body) = case typeOfTyping body of
    MkDTmWrap bTy -> MkDTmWrap (DAllL0 bTy)
typeOfTyping (T_TAppL0 tA bTy _ _) = MkDTmWrap (substDTm Zero tA bTy)
typeOfTyping (T_Reify m0 _ d) = case endpointsOfDefEq d of
    (MkDTmWrap a, MkDTmWrap b) -> MkDTmWrap (DEq m0 a b)
typeOfTyping (T_Conv _ ty2 _) = isTypeAtTermWrap ty2
typeOfTyping (T_Zero _) = MkDTmWrap DNat
typeOfTyping (T_Succ _) = MkDTmWrap DNat
typeOfTyping (T_Ind a1 motBody _ _ _ _ _) = MkDTmWrap (substDTm Zero a1 motBody)
typeOfTyping (T_Leaf _) = MkDTmWrap DTree
typeOfTyping (T_Fork _ _) = MkDTmWrap DTree
typeOfTyping (T_TreeInd t motBody _ _ _ _ _) = MkDTmWrap (substDTm Zero t motBody)

-- | Recover the coercion witness of any definitional equality derivation.
coOfDefEq :: DDefEq g g0 m co a b -> DCoWrap co
coOfDefEq (E_Reflect g0 a0 _ _ _ _ _ _ _) = MkDCoWrap (DCoReflect (shiftDTmN (lenCtx g0) Zero a0))
coOfDefEq (E_Refl d) = case termOfTyping d of MkDTmWrap a -> MkDCoWrap (DCoRefl a)
coOfDefEq (E_Sym d) = case coOfDefEq d of MkDCoWrap co -> MkDCoWrap (DCoSym co)
coOfDefEq (E_Trans d1 d2) = case coOfDefEq d1 of
    MkDCoWrap c1 -> case coOfDefEq d2 of
        MkDCoWrap c2 -> MkDCoWrap (DCoTrans c1 c2)
coOfDefEq (E_Red ab d) = case aBetaSrcWrap ab of
    MkDTmWrap a -> case termOfTyping d of
        MkDTmWrap b -> MkDCoWrap (DCoRed a b)
coOfDefEq (E_ConvCong d d1 d2) = case coOfDefEq d of
    MkDCoWrap co -> case d1 of
        T_Conv _ _ c1 -> case d2 of
            T_Conv _ _ c2 -> case coOfDefEq c1 of
                MkDCoWrap g1 -> case coOfDefEq c2 of
                    MkDCoWrap g2 -> MkDCoWrap (DCoConvCong co g1 g2)
coOfDefEq (E_EqCong m0 d1 d2 _) = case coOfDefEq d1 of
    MkDCoWrap g1 -> case coOfDefEq d2 of
        MkDCoWrap g2 -> MkDCoWrap (DCoEqCong m0 g1 g2)
coOfDefEq (E_ReifyCong m0 _ d1 d2) = case coOfDefEq d1 of
    MkDCoWrap g1 -> case coOfDefEq d2 of
        MkDCoWrap g2 -> MkDCoWrap (DCoReifyCong m0 g1 g2)
coOfDefEq (E_PiCong r0 m0 g1 _ _ _ d2 _ _) = case coOfDefEq d2 of
    MkDCoWrap g2 -> MkDCoWrap (DCoPiCong (MkDelta r0 m0) g1 g2)
coOfDefEq (E_AbsCong r0 m0 ty _ d _) = case coOfDefEq d of
    MkDCoWrap g2 -> MkDCoWrap (DCoAbsCong (MkDelta r0 m0) ty g2)
coOfDefEq (E_AppCong m0 d1 d2 _ _ d3) = case coOfDefEq d1 of
    MkDCoWrap g1 -> case coOfDefEq d2 of
        MkDCoWrap g2 -> case coOfDefEq d3 of
            MkDCoWrap g3 -> MkDCoWrap (DCoAppCong g1 m0 g2 g3)
coOfDefEq (E_AppCongIrrel m0 d1 b1 b2 _ _ d3) = case coOfDefEq d1 of
    MkDCoWrap g1 -> case termOfTyping b1 of
        MkDTmWrap tb1 -> case termOfTyping b2 of
            MkDTmWrap tb2 -> case coOfDefEq d3 of
                MkDCoWrap g3 -> MkDCoWrap (DCoAppCongIrrel g1 m0 tb1 tb2 g3)
coOfDefEq (E_AllL0Cong d _ _) = case coOfDefEq d of
    MkDCoWrap co -> MkDCoWrap (DCoAllL0Cong co)
coOfDefEq (E_TLamL0Cong d _) = case coOfDefEq d of
    MkDCoWrap co -> MkDCoWrap (DCoTLamL0Cong co)
coOfDefEq (E_TAppL0Cong d1 a1 a2 _ _ d3) = case coOfDefEq d1 of
    MkDCoWrap g1 -> case termOfTyping a1 of
        MkDTmWrap ta1 -> case termOfTyping a2 of
            MkDTmWrap ta2 -> case coOfDefEq d3 of
                MkDCoWrap g3 -> MkDCoWrap (DCoTAppL0Cong g1 ta1 ta2 g3)
coOfDefEq (E_PiFst m0 _ d) = case coOfDefEq d of
    MkDCoWrap co -> MkDCoWrap (DCoPiFst m0 co)
coOfDefEq (E_PiSnd m0 _ _ _ _ g2 _ d d1 _ _ _) = case coOfDefEq d of
    MkDCoWrap co -> case coOfDefEq d1 of
        MkDCoWrap g1 -> MkDCoWrap (DCoPiSnd co m0 g1 g2)
coOfDefEq (E_AllL0Inst a _ _ d _) = case coOfDefEq d of
    MkDCoWrap co -> MkDCoWrap (DCoAllL0Inst co a)
coOfDefEq (E_SuccCong d _) = case coOfDefEq d of
    MkDCoWrap co -> MkDCoWrap (DCoSuccCong co)
coOfDefEq (E_IndCong d1 d2 d3 t1 _ d4) = case coOfDefEq d1 of
    MkDCoWrap g1 -> case coOfDefEq d2 of
        MkDCoWrap g2 -> case coOfDefEq d3 of
            MkDCoWrap g3 -> case t1 of
                T_Ind _ motBody _ _ _ _ _ -> case coOfDefEq d4 of
                    MkDCoWrap g4 -> MkDCoWrap (DCoIndCong g1 g2 g3 (DPi (MkDelta RRel ModeL) DNat motBody) g4)
coOfDefEq (E_ForkCong d1 d2 _ _) = case coOfDefEq d1 of
    MkDCoWrap g1 -> case coOfDefEq d2 of
        MkDCoWrap g2 -> MkDCoWrap (DCoForkCong g1 g2)
coOfDefEq (E_TreeIndCong d1 d2 d3 t1 _ d4) = case coOfDefEq d1 of
    MkDCoWrap g1 -> case coOfDefEq d2 of
        MkDCoWrap g2 -> case coOfDefEq d3 of
            MkDCoWrap g3 -> case t1 of
                T_TreeInd _ motBody _ _ _ _ _ -> case coOfDefEq d4 of
                    MkDCoWrap g4 -> MkDCoWrap (DCoTreeIndCong g1 g2 g3 (DPi (MkDelta RRel ModeL) DTree motBody) g4)

-- | Recover the left and right endpoints of any definitional equality derivation.
endpointsOfDefEq :: DDefEq g g0 m co a b -> Tuple2 (DTmWrap a) (DTmWrap b)
endpointsOfDefEq (E_Reflect g0 _ a b _ _ _ _ _) =
    (MkDTmWrap (shiftDTmN (lenCtx g0) Zero a), MkDTmWrap (shiftDTmN (lenCtx g0) Zero b))
endpointsOfDefEq (E_Refl d) = case termOfTyping d of MkDTmWrap a -> (MkDTmWrap a, MkDTmWrap a)
endpointsOfDefEq (E_Sym d) = case endpointsOfDefEq d of (a, b) -> (b, a)
endpointsOfDefEq (E_Trans d1 d2) = case endpointsOfDefEq d1 of
    (a, _) -> case endpointsOfDefEq d2 of (_, b) -> (a, b)
endpointsOfDefEq (E_Red ab d) = (aBetaSrcWrap ab, termOfTyping d)
endpointsOfDefEq (E_ConvCong _ d1 d2) = (termOfTyping d1, termOfTyping d2)
endpointsOfDefEq (E_EqCong m0 d1 d2 _) = case endpointsOfDefEq d1 of
    (MkDTmWrap a1, MkDTmWrap a2) -> case endpointsOfDefEq d2 of
        (MkDTmWrap b1, MkDTmWrap b2) -> (MkDTmWrap (DEq m0 a1 b1), MkDTmWrap (DEq m0 a2 b2))
endpointsOfDefEq (E_ReifyCong m0 _ d1 d2) = case coOfDefEq d1 of
    MkDCoWrap g1 -> case coOfDefEq d2 of
        MkDCoWrap g2 -> (MkDTmWrap (DReify m0 g1), MkDTmWrap (DReify m0 g2))
endpointsOfDefEq (E_PiCong r0 m0 g1 _ b2 d1 _ t1 _) = case endpointsOfDefEq d1 of
    (_, MkDTmWrap a2) ->
        ( isTypeAtTermWrap t1
        , MkDTmWrap (DPi (MkDelta r0 m0) a2 (substDTm Zero (DConv (DVar Zero) (DCoSym (shiftDCo Zero g1))) (shiftDTm (Succ Zero) b2)))
        )
endpointsOfDefEq (E_AbsCong r0 m0 ty _ d _) = case endpointsOfDefEq d of
    (MkDTmWrap a1, MkDTmWrap a2) -> (MkDTmWrap (DAbs (MkDelta r0 m0) ty a1), MkDTmWrap (DAbs (MkDelta r0 m0) ty a2))
endpointsOfDefEq (E_AppCong _ _ _ t1 t2 d3) = case termOfTyping t1 of
    MkDTmWrap lhs -> case coOfDefEq d3 of
        MkDCoWrap g3 -> (MkDTmWrap (DConv lhs g3), termOfTyping t2)
endpointsOfDefEq (E_AppCongIrrel _ _ _ _ t1 t2 d3) = case termOfTyping t1 of
    MkDTmWrap lhs -> case coOfDefEq d3 of
        MkDCoWrap g3 -> (MkDTmWrap (DConv lhs g3), termOfTyping t2)
endpointsOfDefEq (E_AllL0Cong d _ _) = case endpointsOfDefEq d of
    (MkDTmWrap b1, MkDTmWrap b2) -> (MkDTmWrap (DAllL0 b1), MkDTmWrap (DAllL0 b2))
endpointsOfDefEq (E_TLamL0Cong d _) = case endpointsOfDefEq d of
    (MkDTmWrap b1, MkDTmWrap b2) -> (MkDTmWrap (DTLamL0 b1), MkDTmWrap (DTLamL0 b2))
endpointsOfDefEq (E_TAppL0Cong _ _ _ t1 t2 d3) = case termOfTyping t1 of
    MkDTmWrap lhs -> case coOfDefEq d3 of
        MkDCoWrap g3 -> (MkDTmWrap (DConv lhs g3), termOfTyping t2)
endpointsOfDefEq (E_PiFst _ _ d) = case endpointsOfDefEq d of
    (MkDTmWrap p1, MkDTmWrap p2) -> case p1 of
        DPi _ a1 _ -> case p2 of
            DPi _ a2 _ -> (MkDTmWrap a1, MkDTmWrap a2)
endpointsOfDefEq (E_PiSnd _ a1 a2 b1 b2 g2 _ _ _ _ _ _) =
    (MkDTmWrap (substDTm Zero (DConv a1 g2) b1), MkDTmWrap (substDTm Zero a2 b2))
endpointsOfDefEq (E_AllL0Inst a b1 b2 _ _) =
    (MkDTmWrap (substDTm Zero a b1), MkDTmWrap (substDTm Zero a b2))
endpointsOfDefEq (E_SuccCong d _) = case endpointsOfDefEq d of
    (MkDTmWrap a, MkDTmWrap b) -> (MkDTmWrap (DSucc a), MkDTmWrap (DSucc b))
endpointsOfDefEq (E_IndCong _ _ _ t1 t2 d4) = case termOfTyping t1 of
    MkDTmWrap lhs -> case coOfDefEq d4 of
        MkDCoWrap g4 -> (MkDTmWrap (DConv lhs g4), termOfTyping t2)
endpointsOfDefEq (E_ForkCong d1 d2 _ _) = case endpointsOfDefEq d1 of
    (MkDTmWrap l1, MkDTmWrap l2) -> case endpointsOfDefEq d2 of
        (MkDTmWrap r1, MkDTmWrap r2) -> (MkDTmWrap (DFork l1 r1), MkDTmWrap (DFork l2 r2))
endpointsOfDefEq (E_TreeIndCong _ _ _ t1 t2 d4) = case termOfTyping t1 of
    MkDTmWrap lhs -> case coOfDefEq d4 of
        MkDCoWrap g4 -> (MkDTmWrap (DConv lhs g4), termOfTyping t2)

eCtxAppOf ::
    forall g.
    foreach (g0 :: DCtx) ->
    ECtxApp (lenCtx g0) (eraseCtx g0) (eraseCtx g) (eraseCtx (appCtx g0 g))
eCtxAppOf [] = ECAppNil
eCtxAppOf (MkDCtxEntry (MkDelta _ _) _ : g0) = ECAppCons (eCtxAppOf @g g0)

joinsShiftN ::
    foreach (g0 :: DCtx) ->
    DJoins [] a b ->
    DJoins (eraseCtx g0) (shiftDTmN (lenCtx g0) Zero a) (shiftDTmN (lenCtx g0) Zero b)
joinsShiftN [] j = j
joinsShiftN (MkDCtxEntry (MkDelta _ _) _ : g0) j = joinsShift Zero ECInsZ (joinsShiftN g0 j)

substValAtShiftAt ::
    foreach (k :: Nat) (c :: Nat) (xi :: DVal) (t :: DTm) ->
    LE k c ->
    ClosedVal xi ->
    substValAt (Succ c) xi (shiftDTm k t) :~: shiftDTm k (substValAt c xi t)
substValAtShiftAt k c [] t _ ClosedValNil =
    case substValAtNil (Succ c) (shiftDTm k t) of
        Refl -> case substValAtNil c t of Refl -> Refl
substValAtShiftAt k c (v : xi) t le (ClosedValCons clV clXi) =
    case substValAtCons (Succ c) v xi (shiftDTm k t) clV of
        Refl -> case substValAtShiftAt k (Succ c) xi t (leSuccR le) clXi of
            Refl -> case shiftSubstDTm k c le v (substValAt (Succ c) xi t) of
                Refl -> case clV k of
                    Refl -> case substValAtCons c v xi t clV of Refl -> Refl

substValAtShiftN ::
    foreach (k :: Nat) (xi :: DVal) (t :: DTm) ->
    ClosedVal xi ->
    substValAt k xi (shiftDTmN k Zero t) :~: shiftDTmN k Zero (substVal xi t)
substValAtShiftN Zero _ _ _ = Refl
substValAtShiftN (Succ k) xi t clXi =
    case substValAtShiftAt Zero k xi (shiftDTmN k Zero t) LEZero clXi of
        Refl -> case substValAtShiftN k xi t clXi of Refl -> Refl

substValConsOneEq ::
    foreach (v :: DTm) (xi :: DVal) (b :: DTm) ->
    ClosedDTm v ->
    substVal (v : xi) b :~: substVal [v] (substValAt (Succ Zero) xi b)
substValConsOneEq v xi b clV =
    case substValAtCons Zero v xi b clV of
        Refl -> case substValAtCons Zero v [] (substValAt (Succ Zero) xi b) clV of
            Refl -> case substValAtNil (Succ Zero) (substValAt (Succ Zero) xi b) of Refl -> Refl

substValSubstZeroCons ::
    foreach (v :: DTm) (xi :: DVal) (b :: DTm) ->
    ClosedDTm (substVal xi v) ->
    ClosedVal xi ->
    substVal (substVal xi v : xi) b :~: substVal xi (substDTm Zero v b)
substValSubstZeroCons v xi b clV' clXi =
    case substValAtCons Zero (substVal xi v) xi b clV' of
        Refl -> case substValSubstZero xi v b clXi of Refl -> Refl

substRebindCast ::
    foreach (arg :: DTm) (g1 :: DCo) (body :: DTm) ->
    substDTm Zero arg (RebindCast g1 body) :~: substDTm Zero (DConv arg (DCoSym g1)) body
substRebindCast arg g1 body =
    case substSubstDTm Zero Zero LEZero arg (DConv (DVar Zero) (DCoSym (shiftDCo Zero g1))) (shiftDTm (Succ Zero) body) of
        Refl -> case substShiftDCoZero arg g1 of
            Refl -> case substShiftDTm (Succ Zero) (shiftDTm Zero arg) body of Refl -> Refl

substRebindCo ::
    foreach (arg :: DTm) (co :: DCo) (m0 :: Mode) (g1 :: DCo) ->
    substDCo Zero arg (rebindCo co m0 g1) :~: DCoPiSnd co m0 (DCoRefl arg) (DCoSym g1)
substRebindCo arg co _ g1 =
    case substShiftDCoZero arg co of
        Refl -> case substShiftDCoZero arg g1 of Refl -> Refl

--------------------------------------------------------------------------------
-- Section 3: Reduction-to-DefEq and motive coercion helpers
--------------------------------------------------------------------------------

-- | Existential wrapper for a closed-scope definitional equality derivation.
data DDefEqExists (g :: DCtx) (m :: Mode) (a :: DTm) (b :: DTm) where
    MkDDefEqExists ::
        forall g m a b.
        foreach (co :: DCo) ->
        DDefEq g [] m co a b ->
        DDefEqExists g m a b

-- | Every single coercion step induces a definitional equality derivation.
coStepToDefEq ::
    forall m a b ty.
    foreach (g :: DCtx) ->
    DCoStep g m a b ->
    DHasType g m a ty ->
    DDefEqExists g m a b
coStepToDefEq _ (CR_ConvRefl co) dAll@(T_Conv d _ dco) =
    case defEqUnique dco co of
        (Refl, Refl) -> case termOfTyping d of
            MkDTmWrap a0 -> case coOfDefEq co of
                MkDCoWrap c0 -> MkDDefEqExists (DCoRed (DConv a0 c0) a0) (E_Red (AB_ConvRefl dAll co) d)
coStepToDefEq g CR_Combine d =
    case preserveCoRed g d CR_Combine of
        d2 -> case termOfTyping d of
            MkDTmWrap a -> case termOfTyping d2 of
                MkDTmWrap b -> MkDDefEqExists (DCoRed a b) (E_Red (AB_Combine d) d2)
coStepToDefEq g cr@(CR_AbsPush r0 mDom m0 co ty1 ty2 b1 b2 a1 _ leM dco) d =
    case preserveCoRed g d cr of
        d2 -> case termOfTyping d of
            MkDTmWrap a -> case termOfTyping d2 of
                MkDTmWrap b ->
                    MkDDefEqExists
                        (DCoRed a b)
                        (E_Red (AB_AbsPush r0 mDom m0 co ty1 ty2 b1 b2 a1 d leM dco) d2)
coStepToDefEq g cr@(CR_TLamL0Push co ty1 ty2 _ leM dco) d =
    case preserveCoRed g d cr of
        d2 -> case termOfTyping d of
            MkDTmWrap a -> case termOfTyping d2 of
                MkDTmWrap b ->
                    MkDDefEqExists
                        (DCoRed a b)
                        (E_Red (AB_TLamL0Push co ty1 ty2 d leM dco) d2)
coStepToDefEq g (CR_ConvCong cr) d@(T_Conv d1 _ dco) =
    case coStepToDefEq g cr d1 of
        MkDDefEqExists gSub eqSub -> case coOfDefEq dco of
            MkDCoWrap c0 ->
                MkDDefEqExists
                    (DCoConvCong gSub c0 c0)
                    (E_ConvCong eqSub d (preserveCoRed g d (CR_ConvCong cr)))

-- | Every multi-step coercion reduction induces a definitional equality derivation.
coStepsToDefEq ::
    forall m a b ty.
    foreach (g :: DCtx) ->
    DCoSteps g m a b ->
    DHasType g m a ty ->
    DDefEqExists g m a b
coStepsToDefEq _ CRs_Refl d = case termOfTyping d of
    MkDTmWrap a -> MkDDefEqExists (DCoRefl a) (E_Refl d)
coStepsToDefEq g (CRs_Step _ cr rest) d =
    case coStepToDefEq g cr d of
        MkDDefEqExists c1 eq1 -> case coStepsToDefEq g rest (preserveCoRed g d cr) of
            MkDDefEqExists c2 eq2 -> MkDDefEqExists (DCoTrans c1 c2) (E_Trans eq1 eq2)

data DTyPolyL (g :: DCtx) (ty :: DTm) where
    TP_L1 :: DIsPolyBody (meetCtxRel g) ModeL ty -> DTyPolyL g ty
    TP_Type0 :: DTyPolyL g DType0
    TP_Type1 :: DTyPolyL g DType1

lookupCtxOkPoly ::
    foreach (g :: DCtx) ->
    DCtxOk g ->
    LookupDCtx g x (MkDelta RRel ModeL) ty ->
    DTyPolyL g ty
lookupCtxOkPoly (MkDCtxEntry (MkDelta _ ModeL) ty0 : g) (CtxCons ok (IsTyPoly p)) (LDHere _) =
    case meetCtxRelIdem g of
        Refl ->
            TP_L1
                ( weakenPolyBody
                    Zero
                    (MkDCtxEntry (MkDelta RRel ModeL) ty0 : meetCtxRel g)
                    DCInsZ
                    (CtxCons (ctxOkMeetRel g ok) (IsTyPoly p))
                    p
                )
lookupCtxOkPoly (MkDCtxEntry (MkDelta _ ModeL) DType0 : _) (CtxConsL0Var _) (LDHere _) = TP_Type0
lookupCtxOkPoly (MkDCtxEntry (MkDelta r1 m1) ty1 : g) ok@(CtxCons okRest _) (LDThere _ lk) =
    case lookupCtxOkPoly g okRest lk of
        TP_L1 p ->
            TP_L1
                ( weakenPolyBody
                    Zero
                    (MkDCtxEntry (MkDelta RRel m1) ty1 : meetCtxRel g)
                    DCInsZ
                    (ctxOkMeetRel (MkDCtxEntry (MkDelta r1 m1) ty1 : g) ok)
                    p
                )
        TP_Type0 -> TP_Type0
        TP_Type1 -> TP_Type1
lookupCtxOkPoly (MkDCtxEntry (MkDelta r1 ModeL) DType0 : g) ok@(CtxConsL0Var okRest) (LDThere _ lk) =
    case lookupCtxOkPoly g okRest lk of
        TP_L1 p ->
            TP_L1
                ( weakenPolyBody
                    Zero
                    (MkDCtxEntry (MkDelta RRel ModeL) DType0 : meetCtxRel g)
                    DCInsZ
                    (ctxOkMeetRel (MkDCtxEntry (MkDelta r1 ModeL) DType0 : g) ok)
                    p
                )
        TP_Type0 -> TP_Type0
        TP_Type1 -> TP_Type1

cHasTypeToMeetL :: foreach (g :: DCtx) -> DCHasType g (MkDelta r m) a ty -> DHasType (meetCtxRel g) m a ty
cHasTypeToMeetL g (CT_Rel d) = meetRelTyping g d
cHasTypeToMeetL _ (CT_Irrel d) = d

-- | Syntactic regularity for logical typing: every logical type is 'DIsPolyBody', 'DType0', or 'DType1'.
typingRegPolyL :: foreach (g :: DCtx) -> DHasType g ModeL a ty -> DTyPolyL g ty
typingRegPolyL g (T_Var _ ModeLeRefl ok lk) = lookupCtxOkPoly g ok lk
typingRegPolyL _ (T_Type0 _) = TP_Type1
typingRegPolyL _ (T_Void _) = TP_Type0
typingRegPolyL _ (T_Nat _) = TP_Type0
typingRegPolyL _ (T_Tree _) = TP_Type0
typingRegPolyL _ (T_Eq _ _ _) = TP_Type0
typingRegPolyL _ (T_PiL0 _ _ _ _ _) = TP_Type0
typingRegPolyL _ (T_Abs _ _ _ (IsTyPoly p) _) = TP_L1 p
typingRegPolyL g (T_App _ _ arg _ df dx) =
    case typingRegPolyL g df of
        TP_L1 (PolyBase (T_PiL0 _ _ _ _ dCod)) ->
            case meetCtxRelIdem g of
                Refl ->
                    TP_L1
                        ( PolyBase
                            ( substTypingZero
                                (meetCtxRel g)
                                arg
                                Refl
                                Refl
                                (CT_Rel (cHasTypeToMeetL g dx))
                                dCod
                            )
                        )
typingRegPolyL _ (T_AllL0 _) = TP_Type1
typingRegPolyL _ (T_TLamL0 tyB _) = TP_L1 (PolyAll tyB)
typingRegPolyL g (T_TAppL0 tA _ df dtA) =
    case typingRegPolyL g df of
        TP_L1 (PolyAll dPoly) ->
            TP_L1 (substPolyBodyZero (meetCtxRel g) tA Refl Refl (CT_Rel dtA) dPoly)
        TP_L1 (PolyBase d0) -> case l0TySpecialForm (meetCtxRel g) d0 of {}
typingRegPolyL _ (T_Reify _ (IsTyPoly p) _) = TP_L1 p
typingRegPolyL _ (T_Conv _ (IsTyPoly p) _) = TP_L1 p
typingRegPolyL g (T_Zero ok) = TP_L1 (PolyBase (T_Nat (ctxOkMeetRel g ok)))
typingRegPolyL g (T_Succ d) = TP_L1 (PolyBase (T_Nat (ctxOkMeetRel g (typingCtxOk d))))
typingRegPolyL g (T_Ind a1 _ _ dMot d1 _ _) =
    TP_L1 (PolyBase (substTypingZero (meetCtxRel g) a1 Refl Refl (CT_Rel (meetRelTyping g d1)) dMot))
typingRegPolyL g (T_Leaf ok) = TP_L1 (PolyBase (T_Tree (ctxOkMeetRel g ok)))
typingRegPolyL g (T_Fork d1 _) = TP_L1 (PolyBase (T_Tree (ctxOkMeetRel g (typingCtxOk d1))))
typingRegPolyL g (T_TreeInd t _ _ dMot dt _ _) =
    TP_L1 (PolyBase (substTypingZero (meetCtxRel g) t Refl Refl (CT_Rel (meetRelTyping g dt)) dMot))

polyBodyReflL ::
    forall g ty.
    DIsPolyBody g ModeL ty ->
    DDefEq g [] ModeL (DCoRefl ty) ty ty
polyBodyReflL (PolyBase d) = E_Refl d
polyBodyReflL (PolyAll d) = E_Refl (T_AllL0 d)

typingRegLAppRefl ::
    forall g r0 m0 arg bTy f aTy.
    foreach (g' :: DCtx) ->
    g' :~: g ->
    DHasType g ModeL f (DPi (MkDelta r0 m0) aTy bTy) ->
    DCHasType g (MkDelta r0 m0) arg aTy ->
    Tuple2 (DIsPolyBody (meetCtxRel g) ModeL (substDTm Zero arg bTy)) (DDefEq (meetCtxRel g) [] ModeL (DCoRefl (substDTm Zero arg bTy)) (substDTm Zero arg bTy) (substDTm Zero arg bTy))
typingRegLAppRefl g' Refl df dx =
    case typingRegPolyL g' df of
        TP_L1 (PolyBase (T_PiL0 _ _ _ _ dCod)) ->
            case termOfArg dx of
                MkDTmWrap arg' ->
                    case meetCtxRelIdem g' of
                        Refl ->
                            case substTypingZero (meetCtxRel g') arg' Refl Refl (CT_Rel (cHasTypeToMeetL g' dx)) dCod of
                                dTy -> (PolyBase dTy, E_Refl dTy)
  where
    termOfArg :: DCHasType g1 d1 a1 t1 -> DTmWrap a1
    termOfArg (CT_Rel d) = termOfTyping d
    termOfArg (CT_Irrel d) = termOfTyping d

typingRegLTAppL0Refl ::
    forall g tA bTy f.
    foreach (g' :: DCtx) (tA' :: DTm) ->
    g' :~: g ->
    tA' :~: tA ->
    DHasType g ModeL f (DAllL0 bTy) ->
    DHasType (meetCtxRel g) ModeL tA DType0 ->
    Tuple2 (DIsPolyBody (meetCtxRel g) ModeL (substDTm Zero tA bTy)) (DDefEq (meetCtxRel g) [] ModeL (DCoRefl (substDTm Zero tA bTy)) (substDTm Zero tA bTy) (substDTm Zero tA bTy))
typingRegLTAppL0Refl g' tA' Refl Refl df dtA =
    case typingRegPolyL g' df of
        TP_L1 (PolyAll dPoly) ->
            case substPolyBodyZero (meetCtxRel g') tA' Refl Refl (CT_Rel dtA) dPoly of
                pTy -> (pTy, polyBodyReflL pTy)
        TP_L1 (PolyBase d0) -> case l0TySpecialForm (meetCtxRel g') d0 of {}

-- | Build a motive equality coercion for natural-number induction from a scrutinee equality.
natMotStepCo ::
    forall g m a1 b1 motBody g1.
    foreach (g' :: DCtx) (a1' :: DTm) (b1' :: DTm) (motBody' :: DTm) ->
    g' :~: g ->
    a1' :~: a1 ->
    b1' :~: b1 ->
    motBody' :~: motBody ->
    ModeLe ModeL m ->
    DHasType (MkDCtxEntry (MkDelta RRel ModeL) DNat : meetCtxRel g) ModeL motBody DType0 ->
    DDefEq (meetCtxRel g) [] ModeL g1 a1 b1 ->
    DHasType (meetCtxRel g) ModeL a1 DNat ->
    DHasType (meetCtxRel g) ModeL b1 DNat ->
    DDefEqExists (meetCtxRel g) m (substDTm Zero a1 motBody) (substDTm Zero b1 motBody)
natMotStepCo g' a1' b1' motBody' Refl Refl Refl Refl leM dMot eq1 da1 db1 =
    case meetCtxRelIdem g' of
        Refl ->
            case typingCtxOk da1 of
                okMeet ->
                    case T_Nat okMeet of
                        dNat ->
                            case E_Refl dNat of
                                dNatRefl ->
                                    case T_PiL0 RRel ModeL DNat (DomL0 dNat) dMot of
                                        dPi ->
                                            case E_Refl dPi of
                                                dPiRefl ->
                                                    case T_Conv da1 (IsTyPoly (PolyBase dNat)) dNatRefl of
                                                        dConvA1 ->
                                                            case E_PiSnd ModeL a1' a1' motBody' motBody' (DCoRefl DNat) ModeLeRefl dPiRefl (E_Refl da1) da1 dNatRefl dConvA1 of
                                                                eqA ->
                                                                    case E_PiSnd ModeL a1' b1' motBody' motBody' (DCoRefl DNat) ModeLeRefl dPiRefl eq1 db1 dNatRefl dConvA1 of
                                                                        eqB ->
                                                                            case subModeDefEq leM (E_Trans (E_Sym eqA) eqB) of
                                                                                eqRes -> case coOfDefEq eqRes of
                                                                                    MkDCoWrap coRes -> MkDDefEqExists coRes eqRes

-- | Build a motive equality coercion for binary-tree induction from a scrutinee equality.
treeMotStepCo ::
    forall g m t1 t2 motBody g1.
    foreach (g' :: DCtx) (t1' :: DTm) (t2' :: DTm) (motBody' :: DTm) ->
    g' :~: g ->
    t1' :~: t1 ->
    t2' :~: t2 ->
    motBody' :~: motBody ->
    ModeLe ModeL m ->
    DHasType (MkDCtxEntry (MkDelta RRel ModeL) DTree : meetCtxRel g) ModeL motBody DType0 ->
    DDefEq (meetCtxRel g) [] ModeL g1 t1 t2 ->
    DHasType (meetCtxRel g) ModeL t1 DTree ->
    DHasType (meetCtxRel g) ModeL t2 DTree ->
    DDefEqExists (meetCtxRel g) m (substDTm Zero t1 motBody) (substDTm Zero t2 motBody)
treeMotStepCo g' t1' t2' motBody' Refl Refl Refl Refl leM dMot eq1 dt1 dt2 =
    case meetCtxRelIdem g' of
        Refl ->
            case typingCtxOk dt1 of
                okMeet ->
                    case T_Tree okMeet of
                        dTree ->
                            case E_Refl dTree of
                                dTreeRefl ->
                                    case T_PiL0 RRel ModeL DTree (DomL0 dTree) dMot of
                                        dPi ->
                                            case E_Refl dPi of
                                                dPiRefl ->
                                                    case T_Conv dt1 (IsTyPoly (PolyBase dTree)) dTreeRefl of
                                                        dConvT1 ->
                                                            case E_PiSnd ModeL t1' t1' motBody' motBody' (DCoRefl DTree) ModeLeRefl dPiRefl (E_Refl dt1) dt1 dTreeRefl dConvT1 of
                                                                eqA ->
                                                                    case E_PiSnd ModeL t1' t2' motBody' motBody' (DCoRefl DTree) ModeLeRefl dPiRefl eq1 dt2 dTreeRefl dConvT1 of
                                                                        eqB ->
                                                                            case subModeDefEq leM (E_Trans (E_Sym eqA) eqB) of
                                                                                eqRes -> case coOfDefEq eqRes of
                                                                                    MkDCoWrap coRes -> MkDDefEqExists coRes eqRes

-- | Every single logical head reduction step induces a definitional equality.
redToDefEq ::
    forall a b ty.
    foreach (g :: DCtx) ->
    DRed g ModeL a b ->
    DHasType g ModeL a ty ->
    DDefEqExists g ModeL a b
redToDefEq g (R_AppAbs r0 m0 arg body _ coSteps) d@(T_App _ _ _ bTy df dx) =
    case coStepsToDefEq g coSteps df of
        MkDDefEqExists _ eqF ->
            case preserveCoReds g df coSteps of
                df' ->
                    case T_App r0 m0 arg bTy df' dx of
                        dAppAbs ->
                            case typingRegLAppRefl g Refl df dx of
                                (pTy, dTyRefl) ->
                                    case E_Red (AB_AppAbs arg body dAppAbs) (preserveABeta g dAppAbs (AB_AppAbs arg body dAppAbs)) of
                                        eqBeta -> case dx of
                                            CT_Rel dArg ->
                                                case E_Trans (E_Trans (E_Sym (E_Red (AB_ConvRefl (T_Conv d (IsTyPoly pTy) dTyRefl) dTyRefl) d)) (E_AppCong m0 eqF (E_Refl dArg) d dAppAbs dTyRefl)) eqBeta of
                                                    eqAll -> case coOfDefEq eqAll of
                                                        MkDCoWrap cAll -> MkDDefEqExists cAll eqAll
                                            CT_Irrel dArg ->
                                                case E_Trans (E_Trans (E_Sym (E_Red (AB_ConvRefl (T_Conv d (IsTyPoly pTy) dTyRefl) dTyRefl) d)) (E_AppCongIrrel m0 eqF dArg dArg d dAppAbs dTyRefl)) eqBeta of
                                                    eqAll -> case coOfDefEq eqAll of
                                                        MkDCoWrap cAll -> MkDDefEqExists cAll eqAll
redToDefEq g (R_App rStep) d@(T_App r0 m0 arg bTy df dx) =
    case redToDefEq g rStep df of
        MkDDefEqExists _ eqF ->
            case T_App r0 m0 arg bTy (preserveRed g df rStep) dx of
                d2 ->
                    case typingRegLAppRefl g Refl df dx of
                        (pTy, dTyRefl) -> case dx of
                            CT_Rel dArg ->
                                case E_Trans (E_Sym (E_Red (AB_ConvRefl (T_Conv d (IsTyPoly pTy) dTyRefl) dTyRefl) d)) (E_AppCong m0 eqF (E_Refl dArg) d d2 dTyRefl) of
                                    eqOut -> case coOfDefEq eqOut of MkDCoWrap cOut -> MkDDefEqExists cOut eqOut
                            CT_Irrel dArg ->
                                case E_Trans (E_Sym (E_Red (AB_ConvRefl (T_Conv d (IsTyPoly pTy) dTyRefl) dTyRefl) d)) (E_AppCongIrrel m0 eqF dArg dArg d d2 dTyRefl) of
                                    eqOut -> case coOfDefEq eqOut of MkDCoWrap cOut -> MkDDefEqExists cOut eqOut
redToDefEq g (R_TAppL0Beta tA body _ coSteps) d@(T_TAppL0 _ bTy df dtA) =
    case coStepsToDefEq g coSteps df of
        MkDDefEqExists _ eqF ->
            case T_TAppL0 tA bTy (preserveCoReds g df coSteps) dtA of
                dBeta ->
                    case typingRegLTAppL0Refl g tA Refl Refl df dtA of
                        (pTy, dTyRefl) ->
                            case E_Trans (E_Sym (E_Red (AB_ConvRefl (T_Conv d (IsTyPoly pTy) dTyRefl) dTyRefl) d)) (E_TAppL0Cong eqF dtA dtA d dBeta dTyRefl) of
                                eqCong ->
                                    case E_Red (AB_TAppL0Beta tA body dBeta) (preserveABeta g dBeta (AB_TAppL0Beta tA body dBeta)) of
                                        eqB -> case E_Trans eqCong eqB of
                                            eqAll -> case coOfDefEq eqAll of MkDCoWrap cAll -> MkDDefEqExists cAll eqAll
redToDefEq g (R_TAppL0 rStep) d@(T_TAppL0 tA bTy df dtA) =
    case redToDefEq g rStep df of
        MkDDefEqExists _ eqF ->
            case T_TAppL0 tA bTy (preserveRed g df rStep) dtA of
                d2 ->
                    case typingRegLTAppL0Refl g tA Refl Refl df dtA of
                        (pTy, dTyRefl) ->
                            case E_Trans (E_Sym (E_Red (AB_ConvRefl (T_Conv d (IsTyPoly pTy) dTyRefl) dTyRefl) d)) (E_TAppL0Cong eqF dtA dtA d d2 dTyRefl) of
                                eqOut -> case coOfDefEq eqOut of MkDCoWrap cOut -> MkDDefEqExists cOut eqOut
redToDefEq g (R_Conv rStep) d@(T_Conv d1 _ _) =
    case redToDefEq g rStep d1 of
        MkDDefEqExists _ eqSub ->
            case E_ConvCong eqSub d (preserveRed g d (R_Conv rStep)) of
                eqOut -> case coOfDefEq eqOut of MkDCoWrap cOut -> MkDDefEqExists cOut eqOut
redToDefEq g (R_IndZero _ coSteps dIndA dIndZ co) d =
    case typingUnique d dIndA of
        Refl -> case dIndA of
            T_Ind a1 motBody _ dMot dA1 dA2 dA3 ->
                case coStepsToDefEq g coSteps dA1 of
                    MkDDefEqExists _ eq1 ->
                        case E_IndCong (E_Sym eq1) (E_Refl dA2) (E_Refl dA3) dIndZ dIndA co of
                            eqCong ->
                                case substTypingZero (meetCtxRel g) a1 Refl Refl (CT_Rel (meetRelTyping g dA1)) dMot of
                                    dTyA1 ->
                                        case preserveABeta g dIndZ (AB_IndZero dIndZ) of
                                            dBaseRes ->
                                                case E_ConvCong (E_Red (AB_IndZero dIndZ) dBaseRes) (T_Conv dIndZ (IsTyPoly (PolyBase dTyA1)) co) (T_Conv dBaseRes (IsTyPoly (PolyBase dTyA1)) co) of
                                                    eqBeta -> case E_Trans (E_Sym eqCong) eqBeta of
                                                        eqAll -> case coOfDefEq eqAll of MkDCoWrap cAll -> MkDDefEqExists cAll eqAll
redToDefEq g (R_IndSucc n a2 a3 _ coSteps dIndA dIndS co) d =
    case typingUnique d dIndA of
        Refl -> case dIndA of
            T_Ind a1 motBody _ dMot dA1 dA2 dA3 ->
                case coStepsToDefEq g coSteps dA1 of
                    MkDDefEqExists _ eq1 ->
                        case E_IndCong (E_Sym eq1) (E_Refl dA2) (E_Refl dA3) dIndS dIndA co of
                            eqCong ->
                                case substTypingZero (meetCtxRel g) a1 Refl Refl (CT_Rel (meetRelTyping g dA1)) dMot of
                                    dTyA1 ->
                                        case preserveABeta g dIndS (AB_IndSucc n a2 a3 dIndS) of
                                            dStepRes ->
                                                case E_ConvCong (E_Red (AB_IndSucc n a2 a3 dIndS) dStepRes) (T_Conv dIndS (IsTyPoly (PolyBase dTyA1)) co) (T_Conv dStepRes (IsTyPoly (PolyBase dTyA1)) co) of
                                                    eqBeta -> case E_Trans (E_Sym eqCong) eqBeta of
                                                        eqAll -> case coOfDefEq eqAll of MkDCoWrap cAll -> MkDDefEqExists cAll eqAll
redToDefEq g (R_Ind rStep dIndA dIndB co) d =
    case typingUnique d dIndA of
        Refl -> case dIndA of
            T_Ind _ _ _ _ dA1 dA2 dA3 ->
                case redToDefEq g rStep dA1 of
                    MkDDefEqExists _ eq1 ->
                        case E_Sym (E_IndCong (E_Sym eq1) (E_Refl dA2) (E_Refl dA3) dIndB dIndA co) of
                            eqAll -> case coOfDefEq eqAll of MkDCoWrap cAll -> MkDDefEqExists cAll eqAll
redToDefEq g (R_TreeIndLeaf _ coSteps dIndT dIndL co) d =
    case typingUnique d dIndT of
        Refl -> case dIndT of
            T_TreeInd t motBody _ dMot dt db ds ->
                case coStepsToDefEq g coSteps dt of
                    MkDDefEqExists _ eq1 ->
                        case E_TreeIndCong (E_Sym eq1) (E_Refl db) (E_Refl ds) dIndL dIndT co of
                            eqCong ->
                                case substTypingZero (meetCtxRel g) t Refl Refl (CT_Rel (meetRelTyping g dt)) dMot of
                                    dTyT ->
                                        case preserveABeta g dIndL (AB_TreeIndLeaf dIndL) of
                                            dBaseRes ->
                                                case E_ConvCong (E_Red (AB_TreeIndLeaf dIndL) dBaseRes) (T_Conv dIndL (IsTyPoly (PolyBase dTyT)) co) (T_Conv dBaseRes (IsTyPoly (PolyBase dTyT)) co) of
                                                    eqBeta -> case E_Trans (E_Sym eqCong) eqBeta of
                                                        eqAll -> case coOfDefEq eqAll of MkDCoWrap cAll -> MkDDefEqExists cAll eqAll
redToDefEq g (R_TreeIndFork l r b step _ coSteps dIndT dIndF co) d =
    case typingUnique d dIndT of
        Refl -> case dIndT of
            T_TreeInd t motBody _ dMot dt db ds ->
                case coStepsToDefEq g coSteps dt of
                    MkDDefEqExists _ eq1 ->
                        case E_TreeIndCong (E_Sym eq1) (E_Refl db) (E_Refl ds) dIndF dIndT co of
                            eqCong ->
                                case substTypingZero (meetCtxRel g) t Refl Refl (CT_Rel (meetRelTyping g dt)) dMot of
                                    dTyT ->
                                        case preserveABeta g dIndF (AB_TreeIndFork l r b step dIndF) of
                                            dStepRes ->
                                                case E_ConvCong (E_Red (AB_TreeIndFork l r b step dIndF) dStepRes) (T_Conv dIndF (IsTyPoly (PolyBase dTyT)) co) (T_Conv dStepRes (IsTyPoly (PolyBase dTyT)) co) of
                                                    eqBeta -> case E_Trans (E_Sym eqCong) eqBeta of
                                                        eqAll -> case coOfDefEq eqAll of MkDCoWrap cAll -> MkDDefEqExists cAll eqAll
redToDefEq g (R_TreeInd rStep dIndT dIndT' co) d =
    case typingUnique d dIndT of
        Refl -> case dIndT of
            T_TreeInd _ _ _ _ dt db ds ->
                case redToDefEq g rStep dt of
                    MkDDefEqExists _ eq1 ->
                        case E_Sym (E_TreeIndCong (E_Sym eq1) (E_Refl db) (E_Refl ds) dIndT' dIndT co) of
                            eqAll -> case coOfDefEq eqAll of MkDCoWrap cAll -> MkDDefEqExists cAll eqAll

-- | Every multi-step logical head reduction induces a definitional equality.
redsToDefEq ::
    forall a b ty.
    foreach (g :: DCtx) ->
    DReds g ModeL a b ->
    DHasType g ModeL a ty ->
    DDefEqExists g ModeL a b
redsToDefEq _ Rs_Refl d = case termOfTyping d of
    MkDTmWrap a -> MkDDefEqExists (DCoRefl a) (E_Refl d)
redsToDefEq g (Rs_Step _ rStep rest) d =
    case redToDefEq g rStep d of
        MkDDefEqExists c1 eq1 -> case redsToDefEq g rest (preserveRed g d rStep) of
            MkDDefEqExists c2 eq2 -> MkDDefEqExists (DCoTrans c1 c2) (E_Trans eq1 eq2)

--------------------------------------------------------------------------------
-- Section 4: Module-private strictly positive stratified logical relation
--------------------------------------------------------------------------------

data SNVoid (xi :: DVal) (e :: DTm) where
    MkSNVoid :: Void -> SNVoid xi e

data SNNat (xi :: DVal) (e :: DTm) where
    MkSNNat :: SNatComp e -> SNNat xi e

data STreeWrap (xi :: DVal) (e :: DTm) where
    MkSTreeWrap :: STreeComp e -> STreeWrap xi e

data SNEq (m :: Mode) (a :: DTm) (b :: DTm) (xi :: DVal) (e :: DTm) where
    MkSNEq ::
        forall m a b xi e v.
        DTmWrap v ->
        DReds [] ModeL e v ->
        DCoValue v ->
        DJoins [] (substVal xi a) (substVal xi b) ->
        SNEq m a b xi e

data SNPiL (pa :: DVal -> DTm -> Type) (pb :: DVal -> DTm -> Type) (r :: Rel) (a :: DTm) (xi :: DVal) (e :: DTm) where
    MkSNPiL ::
        forall pa pb r a xi e v ty body.
        DTmWrap v ->
        DTmWrap ty ->
        DTmWrap body ->
        DReds [] ModeL e v ->
        DCoValue v ->
        DCoSteps [] ModeL v (DAbs (MkDelta r ModeL) ty body) ->
        ( foreach (arg :: DTm) ->
          ClosedDTm arg ->
          DHasType [] ModeL arg (substVal xi a) ->
          pa xi arg ->
          pb (arg : xi) (substDTm Zero arg body)
        ) ->
        SNPiL pa pb r a xi e

data SNPiP (pb :: DVal -> DTm -> Type) (r :: Rel) (a :: DTm) (xi :: DVal) (e :: DTm) where
    MkSNPiP ::
        forall pb r a xi e v ty body.
        DTmWrap v ->
        DTmWrap ty ->
        DTmWrap body ->
        DReds [] ModeL e v ->
        DCoValue v ->
        DCoSteps [] ModeL v (DAbs (MkDelta r ModeP) ty body) ->
        ( foreach (arg :: DTm) ->
          ClosedDTm arg ->
          DHasType [] ModeP arg (substVal xi a) ->
          pb (arg : xi) (substDTm Zero arg body)
        ) ->
        SNPiP pb r a xi e

data LiftClosed (p :: DTm -> Type) (xi :: DVal) (e :: DTm) where
    MkLiftClosed :: p e -> LiftClosed p xi e

data ConstVoid (e :: DTm) where
    MkConstVoid :: Void -> ConstVoid e

type family AtEnv (env :: List (DTm -> Type)) (x :: Nat) :: DVal -> DTm -> Type where
    AtEnv (p : _) Zero = LiftClosed p
    AtEnv (_ : ps) (Succ x) = AtEnv ps x
    AtEnv [] _ = SNVoid

type family SN0 (env :: List (DTm -> Type)) (ty :: DTm) :: DVal -> DTm -> Type where
    SN0 env (DVar x) = AtEnv env x
    SN0 _ DVoid = SNVoid
    SN0 _ DNat = SNNat
    SN0 _ DTree = STreeWrap
    SN0 _ (DEq m a b) = SNEq m a b
    SN0 env (DPi (MkDelta r ModeL) a b) = SNPiL (SN0 env a) (SN0 (ConstVoid : env) b) r a
    SN0 env (DPi (MkDelta r ModeP) a b) = SNPiP (SN0 (ConstVoid : env) b) r a
    SN0 _ _ = SNVoid

data SN1 (env :: List (DTm -> Type)) (ty :: DTm) (xi :: DVal) (e :: DTm) where
    SN1Base :: SN0 env ty xi e -> SN1 env ty xi e
    SN1AllL0 ::
        forall env xi e b v body.
        DTmWrap v ->
        DTmWrap body ->
        DReds [] ModeL e v ->
        DCoValue v ->
        DCoSteps [] ModeL v (DTLamL0 body) ->
        ( foreach (tA :: DTm) ->
          ClosedDTm tA ->
          DHasType [] ModeL tA DType0 ->
          IsL0Ty [] tA ->
          SN1 (SN0 [] tA [] : env) b (tA : xi) (substDTm Zero tA body)
        ) ->
        SN1 env (DAllL0 b) xi e

{- | Compute the closed @L0@ semantic environment directly from the type mask
and value substitution, keeping 'TermEnv', 'EnvSync', 'ValSem', and
'SemResult' first-order in their indices and strictly positive.
-}
type family MkEnv (ms :: List Bool) (xi :: DVal) :: List (DTm -> Type) where
    MkEnv [] [] = []
    MkEnv (False : ms) (_ : xi) = ConstVoid : MkEnv ms xi
    MkEnv (True : ms) (tA : xi) = SN0 [] tA [] : MkEnv ms xi

-- | Term-only all-@False@ environment synchronization (layer 1).
data TermEnv (ms :: List Bool) (xi :: DVal) where
    TENil :: TermEnv [] []
    TECons ::
        forall ms xi.
        foreach (v :: DTm) ->
        ClosedDTm v ->
        TermEnv ms xi ->
        TermEnv (False : ms) (v : xi)

-- | Full environment synchronization including closed @L0@ type bindings (layer 2).
data EnvSync (ms :: List Bool) (xi :: DVal) where
    ESNil :: EnvSync [] []
    ESConsTerm ::
        forall ms xi.
        foreach (v :: DTm) ->
        ClosedDTm v ->
        EnvSync ms xi ->
        EnvSync (False : ms) (v : xi)
    ESConsL0 ::
        forall ms xi.
        foreach (tA :: DTm) ->
        ClosedDTm tA ->
        IsL0Ty [] tA ->
        EnvSync ms xi ->
        EnvSync (True : ms) (tA : xi)

-- | Semantic typing valuation for a context @g@.
data ValSem (g :: DCtx) (xi :: DVal) where
    VSNil :: ValSem [] []
    VSConsTermL ::
        forall g xi.
        foreach (r0 :: Rel) (v :: DTm) (ty :: DTm) ->
        ClosedDTm v ->
        DHasType [] ModeL v (substVal xi ty) ->
        IsL1Ty (ctxTyMask g) ty ->
        SN1 (MkEnv (ctxTyMask g) xi) ty xi v ->
        ValSem g xi ->
        ValSem (MkDCtxEntry (MkDelta r0 ModeL) ty : g) (v : xi)
    VSConsTermP ::
        forall g xi.
        foreach (r0 :: Rel) (v :: DTm) (ty :: DTm) ->
        ClosedDTm v ->
        DHasType [] ModeP v (substVal xi ty) ->
        ValSem g xi ->
        ValSem (MkDCtxEntry (MkDelta r0 ModeP) ty : g) (v : xi)
    VSConsL0Var ::
        forall g xi.
        foreach (r0 :: Rel) (tA :: DTm) ->
        ClosedDTm tA ->
        DHasType [] ModeL tA DType0 ->
        IsL0Ty [] tA ->
        ValSem g xi ->
        ValSem (MkDCtxEntry (MkDelta r0 ModeL) DType0 : g) (tA : xi)

data SemResult (g :: DCtx) (ty :: DTm) (xi :: DVal) (e :: DTm) where
    SR_L1 :: IsL1Ty (ctxTyMask g) ty -> SN1 (MkEnv (ctxTyMask g) xi) ty xi e -> SemResult g ty xi e
    SR_Type0 :: IsL0Ty [] e -> SemResult g DType0 xi e
    SR_Type1 :: DNormalizes e -> SemResult g DType1 xi e

isL1NotType0 :: forall r0 ms ty. IsL1Ty ms ty -> isType0Entry (MkDCtxEntry (MkDelta r0 ModeL) ty) :~: False
isL1NotType0 (L1Base (L0Var _ _)) = Refl
isL1NotType0 (L1Base L0Void) = Refl
isL1NotType0 (L1Base L0Nat) = Refl
isL1NotType0 (L1Base L0Tree) = Refl
isL1NotType0 (L1Base L0Eq) = Refl
isL1NotType0 (L1Base (L0PiL _ _)) = Refl
isL1NotType0 (L1Base (L0PiP _)) = Refl
isL1NotType0 (L1AllL0 _) = Refl

ctxTyMaskMeetRel :: foreach (g :: DCtx) -> ctxTyMask (meetCtxRel g) :~: ctxTyMask g
ctxTyMaskMeetRel [] = Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DType0 : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DType : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DType1 : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DVar _) : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DPi _ _ _) : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DAbs _ _ _) : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DApp _ _ _) : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DAllL0 _) : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DTLamL0 _) : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DTAppL0 _ _) : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DEq _ _ _) : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DConv _ _) : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DReify _ _) : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DVoid : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DNat : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DZero : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DSucc _) : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DInd _ _ _ _) : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DTree : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DLeaf : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DFork _ _) : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DTreeInd _ _ _ _) : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeP) _ : g) =
    case ctxTyMaskMeetRel g of Refl -> Refl

valSemCtxWrap :: ValSem g xi -> DCtxWrap g
valSemCtxWrap VSNil = MkDCtxWrap []
valSemCtxWrap (VSConsTermL r0 _ ty _ _ _ _ rest) = case valSemCtxWrap rest of
    MkDCtxWrap g -> MkDCtxWrap (MkDCtxEntry (MkDelta r0 ModeL) ty : g)
valSemCtxWrap (VSConsTermP r0 _ ty _ _ rest) = case valSemCtxWrap rest of
    MkDCtxWrap g -> MkDCtxWrap (MkDCtxEntry (MkDelta r0 ModeP) ty : g)
valSemCtxWrap (VSConsL0Var r0 _ _ _ _ rest) = case valSemCtxWrap rest of
    MkDCtxWrap g -> MkDCtxWrap (MkDCtxEntry (MkDelta r0 ModeL) DType0 : g)

valSemValWrap :: ValSem g xi -> DValWrap xi
valSemValWrap VSNil = MkDValWrap []
valSemValWrap (VSConsTermL _ v _ _ _ _ _ rest) = case valSemValWrap rest of
    MkDValWrap xi -> MkDValWrap (v : xi)
valSemValWrap (VSConsTermP _ v _ _ _ rest) = case valSemValWrap rest of
    MkDValWrap xi -> MkDValWrap (v : xi)
valSemValWrap (VSConsL0Var _ tA _ _ _ rest) = case valSemValWrap rest of
    MkDValWrap xi -> MkDValWrap (tA : xi)

valSemTyped :: ValSem g xi -> ValTyped g xi
valSemTyped VSNil = VTNil
valSemTyped (VSConsTermL r0 v ty clV dv _ _ rest) = case valSemCtxWrap rest of
    MkDCtxWrap g -> case valSemValWrap rest of
        MkDValWrap xi -> VTCons r0 ModeL v ty g xi clV dv (valSemTyped rest)
valSemTyped (VSConsTermP r0 v ty clV dv rest) = case valSemCtxWrap rest of
    MkDCtxWrap g -> case valSemValWrap rest of
        MkDValWrap xi -> VTCons r0 ModeP v ty g xi clV dv (valSemTyped rest)
valSemTyped (VSConsL0Var r0 tA clTA dTA _ rest) = case valSemCtxWrap rest of
    MkDCtxWrap g -> case valSemValWrap rest of
        MkDValWrap xi -> VTCons r0 ModeL tA DType0 g xi clTA dTA (valSemTyped rest)

valSemMeetRel :: ValSem g xi -> ValSem (meetCtxRel g) xi
valSemMeetRel VSNil = VSNil
valSemMeetRel (VSConsTermL _ v ty clV dv l1 sn rest) =
    case valSemCtxWrap rest of
        MkDCtxWrap g -> case ctxTyMaskMeetRel g of
            Refl -> VSConsTermL RRel v ty clV dv l1 sn (valSemMeetRel rest)
valSemMeetRel (VSConsTermP _ v ty clV dv rest) =
    VSConsTermP RRel v ty clV dv (valSemMeetRel rest)
valSemMeetRel (VSConsL0Var _ tA clTA dTA l0TA rest) =
    VSConsL0Var RRel tA clTA dTA l0TA (valSemMeetRel rest)

valSemSync :: ValSem g xi -> EnvSync (ctxTyMask g) xi
valSemSync VSNil = ESNil
valSemSync (VSConsTermL r0 v _ clV _ l1 _ rest) =
    case isL1NotType0 @r0 l1 of
        Refl -> ESConsTerm v clV (valSemSync rest)
valSemSync (VSConsTermP _ v _ clV _ rest) =
    ESConsTerm v clV (valSemSync rest)
valSemSync (VSConsL0Var _ tA clTA _ l0TA rest) =
    ESConsL0 tA clTA l0TA (valSemSync rest)

valSemClosed :: ValSem g xi -> ClosedVal xi
valSemClosed vs = valTypedClosed (valSemTyped vs)

envSyncClosed :: EnvSync ms xi -> ClosedVal xi
envSyncClosed ESNil = ClosedValNil
envSyncClosed (ESConsTerm _ clV rest) = ClosedValCons clV (envSyncClosed rest)
envSyncClosed (ESConsL0 _ clTA _ rest) = ClosedValCons clTA (envSyncClosed rest)

termEnvClosed :: TermEnv ms xi -> ClosedVal xi
termEnvClosed TENil = ClosedValNil
termEnvClosed (TECons _ clV rest) = ClosedValCons clV (termEnvClosed rest)

sn0ExpandClosed ::
    IsL0Ty [] ty ->
    DReds [] ModeL e1 e2 ->
    SN0 [] ty [] e2 ->
    SN0 [] ty [] e1
sn0ExpandClosed (L0Var _ lk) _ _ = case lk of {}
sn0ExpandClosed L0Void _ (MkSNVoid v) = absurd v
sn0ExpandClosed L0Nat reds (MkSNNat (SNC_Run v w r2 cv cs sv)) =
    MkSNNat (SNC_Run v w (redsTrans reds r2) cv cs sv)
sn0ExpandClosed L0Tree reds (MkSTreeWrap (STC_Run v w r2 cv cs sv)) =
    MkSTreeWrap (STC_Run v w (redsTrans reds r2) cv cs sv)
sn0ExpandClosed L0Eq reds (MkSNEq v r2 cv j) =
    MkSNEq v (redsTrans reds r2) cv j
sn0ExpandClosed (L0PiL _ _) reds (MkSNPiL v ty body r2 cv cs f) =
    MkSNPiL v ty body (redsTrans reds r2) cv cs f
sn0ExpandClosed (L0PiP _) reds (MkSNPiP v ty body r2 cv cs f) =
    MkSNPiP v ty body (redsTrans reds r2) cv cs f

sn1ExpandClosed ::
    IsL1Ty [] ty ->
    DReds [] ModeL e1 e2 ->
    SN1 [] ty [] e2 ->
    SN1 [] ty [] e1
sn1ExpandClosed (L1Base l0) reds (SN1Base s) = SN1Base (sn0ExpandClosed l0 reds s)
sn1ExpandClosed (L1Base l0) _ (SN1AllL0 _ _ _ _ _ _) = case l0 of {}
sn1ExpandClosed (L1AllL0 _) _ (SN1Base (MkSNVoid v)) = absurd v
sn1ExpandClosed (L1AllL0 _) reds (SN1AllL0 v body r2 cv cs f) =
    SN1AllL0 v body (redsTrans reds r2) cv cs f

sn0NormClosed :: IsL0Ty [] ty -> SN0 [] ty [] e -> DNormalizes e
sn0NormClosed (L0Var _ lk) _ = case lk of {}
sn0NormClosed L0Void (MkSNVoid v) = absurd v
sn0NormClosed L0Nat (MkSNNat (SNC_Run v _ reds cv _ _)) = MkDNormalizes v reds cv
sn0NormClosed L0Tree (MkSTreeWrap (STC_Run v _ reds cv _ _)) = MkDNormalizes v reds cv
sn0NormClosed L0Eq (MkSNEq (MkDTmWrap v) reds cv _) = MkDNormalizes v reds cv
sn0NormClosed (L0PiL _ _) (MkSNPiL (MkDTmWrap v) _ _ reds cv _ _) = MkDNormalizes v reds cv
sn0NormClosed (L0PiP _) (MkSNPiP (MkDTmWrap v) _ _ reds cv _ _) = MkDNormalizes v reds cv

sn1NormClosed :: IsL1Ty [] ty -> SN1 [] ty [] e -> DNormalizes e
sn1NormClosed (L1Base l0) (SN1Base s) = sn0NormClosed l0 s
sn1NormClosed (L1Base l0) (SN1AllL0 _ _ _ _ _ _) = case l0 of {}
sn1NormClosed (L1AllL0 _) (SN1Base (MkSNVoid v)) = absurd v
sn1NormClosed (L1AllL0 _) (SN1AllL0 (MkDTmWrap v) _ reds cv _ _) = MkDNormalizes v reds cv

--------------------------------------------------------------------------------
-- Section 5: Stratified environment closing/unclosing and semantic conversion
--------------------------------------------------------------------------------

termEnvNoTrue :: TermEnv ms xi -> LookupMask ms x True -> Void
termEnvNoTrue TENil lk = case lk of {}
termEnvNoTrue (TECons _ _ rest) (LMThere lk) = termEnvNoTrue rest lk

data AllFalse (pf :: List Bool) where
    AFNil :: AllFalse []
    AFCons :: AllFalse pf -> AllFalse (False : pf)

appBool :: List Bool -> List Bool -> List Bool
appBool [] ys = ys
appBool (x : xs) ys = x : appBool xs ys

allFalseApp :: AllFalse pf -> TermEnv ms xi -> LookupMask (appBool pf ms) x True -> Void
allFalseApp AFNil te lk = termEnvNoTrue te lk
allFalseApp (AFCons af) te (LMThere lk) = allFalseApp af te lk

-- | Layer 1 syntactic preservation: term-only valuations preserve 'IsL0Ty' and 'tyDepth'.
l0TySubstValTermAny ::
    forall pf ms xi a.
    foreach (c :: Nat) (xi' :: DVal) (a' :: DTm) ->
    xi' :~: xi ->
    a' :~: a ->
    AllFalse pf ->
    TermEnv ms xi ->
    IsL0Ty (appBool pf ms) a ->
    Tuple2 (IsL0Ty pf (substValAt c xi a)) (tyDepth (substValAt c xi a) :~: tyDepth a)
l0TySubstValTermAny _ _ _ Refl Refl af te (L0Var _ lk) = absurd (allFalseApp af te lk)
l0TySubstValTermAny _ _ _ Refl Refl _ _ L0Void = (L0Void, Refl)
l0TySubstValTermAny _ _ _ Refl Refl _ _ L0Nat = (L0Nat, Refl)
l0TySubstValTermAny _ _ _ Refl Refl _ _ L0Tree = (L0Tree, Refl)
l0TySubstValTermAny _ _ _ Refl Refl _ _ L0Eq = (L0Eq, Refl)
l0TySubstValTermAny c xi' (DPi _ a0 b0) Refl Refl af te (L0PiL la lb) =
    case l0TySubstValTermAny c xi' a0 Refl Refl af te la of
        (la', Refl) -> case l0TySubstValTermAny (Succ c) xi' b0 Refl Refl (AFCons af) te lb of
            (lb', Refl) -> (L0PiL la' lb', Refl)
l0TySubstValTermAny c xi' (DPi _ _ b0) Refl Refl af te (L0PiP lb) =
    case l0TySubstValTermAny (Succ c) xi' b0 Refl Refl (AFCons af) te lb of
        (lb', Refl) -> (L0PiP lb', Refl)

-- | Layer 1: close a term-only semantic environment by structural fuel on 'tyDepth'.
sn0CloseTerm ::
    forall ms xi a e.
    foreach (k :: Nat) (a' :: DTm) (xi' :: DVal) ->
    a' :~: a ->
    xi' :~: xi ->
    LE (tyDepth a) k ->
    TermEnv ms xi ->
    IsL0Ty ms a ->
    SN0 (MkEnv ms xi) a xi e ->
    SN0 [] (substVal xi a) [] e
sn0CloseTerm k a' xi' Refl Refl le te l0 s = case l0 of
    L0Var _ lk -> absurd (termEnvNoTrue te lk)
    L0Void -> case s of MkSNVoid v -> absurd v
    L0Nat -> case s of MkSNNat c -> MkSNNat c
    L0Tree -> case s of MkSTreeWrap c -> MkSTreeWrap c
    L0Eq -> case a' of
        DEq _ a0 b0 -> case s of
            MkSNEq v reds cv j ->
                case substValAtNil Zero (substVal xi' a0) of
                    Refl -> case substValAtNil Zero (substVal xi' b0) of
                        Refl -> MkSNEq v reds cv j
    L0PiL la lb -> case k of
        Zero -> case le of {}
        Succ k' -> case le of
            LESucc leK -> case a' of
                DPi _ a0 b0 -> case s of
                    MkSNPiL v ty body reds cv cs fun ->
                        case l0TySubstValTermAny (Succ Zero) xi' b0 Refl Refl (AFCons AFNil) te lb of
                            (lbSub, eqDB) ->
                                case substValAtNil Zero (substVal xi' a0) of
                                    Refl ->
                                        MkSNPiL
                                            v
                                            ty
                                            body
                                            reds
                                            cv
                                            cs
                                            ( \arg clArg dArg snArg ->
                                                case sn0UncloseTerm k' a0 xi' Refl Refl (leTrans (leMaxL (tyDepth a0) (tyDepth b0)) leK) te la snArg of
                                                    snArg' ->
                                                        case sn0CloseTerm k' b0 (arg : xi') Refl Refl (leTrans (leMaxR (tyDepth a0) (tyDepth b0)) leK) (TECons arg clArg te) lb (fun arg clArg dArg snArg') of
                                                            snBodyC ->
                                                                case substValConsOneEq arg xi' b0 clArg of
                                                                    Refl ->
                                                                        case eqDB of
                                                                            Refl ->
                                                                                sn0UncloseTerm
                                                                                    k'
                                                                                    (substValAt (Succ Zero) xi' b0)
                                                                                    [arg]
                                                                                    Refl
                                                                                    Refl
                                                                                    (leTrans (leMaxR (tyDepth a0) (tyDepth b0)) leK)
                                                                                    (TECons arg clArg TENil)
                                                                                    lbSub
                                                                                    snBodyC
                                            )
    L0PiP lb -> case k of
        Zero -> case le of {}
        Succ k' -> case le of
            LESucc leK -> case a' of
                DPi _ a0 b0 -> case s of
                    MkSNPiP v ty body reds cv cs fun ->
                        case l0TySubstValTermAny (Succ Zero) xi' b0 Refl Refl (AFCons AFNil) te lb of
                            (lbSub, eqDB) ->
                                case substValAtNil Zero (substVal xi' a0) of
                                    Refl ->
                                        MkSNPiP
                                            v
                                            ty
                                            body
                                            reds
                                            cv
                                            cs
                                            ( \arg clArg dArg ->
                                                case sn0CloseTerm k' b0 (arg : xi') Refl Refl leK (TECons arg clArg te) lb (fun arg clArg dArg) of
                                                    snBodyC ->
                                                        case substValConsOneEq arg xi' b0 clArg of
                                                            Refl ->
                                                                case eqDB of
                                                                    Refl ->
                                                                        sn0UncloseTerm
                                                                            k'
                                                                            (substValAt (Succ Zero) xi' b0)
                                                                            [arg]
                                                                            Refl
                                                                            Refl
                                                                            leK
                                                                            (TECons arg clArg TENil)
                                                                            lbSub
                                                                            snBodyC
                                            )

-- | Layer 1: unclose a term-only semantic environment by structural fuel on 'tyDepth'.
sn0UncloseTerm ::
    forall ms xi a e.
    foreach (k :: Nat) (a' :: DTm) (xi' :: DVal) ->
    a' :~: a ->
    xi' :~: xi ->
    LE (tyDepth a) k ->
    TermEnv ms xi ->
    IsL0Ty ms a ->
    SN0 [] (substVal xi a) [] e ->
    SN0 (MkEnv ms xi) a xi e
sn0UncloseTerm k a' xi' Refl Refl le te l0 s = case l0 of
    L0Var _ lk -> absurd (termEnvNoTrue te lk)
    L0Void -> case s of MkSNVoid v -> absurd v
    L0Nat -> case s of MkSNNat c -> MkSNNat c
    L0Tree -> case s of MkSTreeWrap c -> MkSTreeWrap c
    L0Eq -> case a' of
        DEq _ a0 b0 -> case s of
            MkSNEq v reds cv j ->
                case substValAtNil Zero (substVal xi' a0) of
                    Refl -> case substValAtNil Zero (substVal xi' b0) of
                        Refl -> MkSNEq v reds cv j
    L0PiL la lb -> case k of
        Zero -> case le of {}
        Succ k' -> case le of
            LESucc leK -> case a' of
                DPi _ a0 b0 -> case s of
                    MkSNPiL v ty body reds cv cs fun ->
                        case l0TySubstValTermAny (Succ Zero) xi' b0 Refl Refl (AFCons AFNil) te lb of
                            (lbSub, eqDB) ->
                                case substValAtNil Zero (substVal xi' a0) of
                                    Refl ->
                                        MkSNPiL
                                            v
                                            ty
                                            body
                                            reds
                                            cv
                                            cs
                                            ( \arg clArg dArg snArg ->
                                                case sn0CloseTerm k' a0 xi' Refl Refl (leTrans (leMaxL (tyDepth a0) (tyDepth b0)) leK) te la snArg of
                                                    snArgC ->
                                                        case eqDB of
                                                            Refl ->
                                                                case sn0CloseTerm
                                                                    k'
                                                                    (substValAt (Succ Zero) xi' b0)
                                                                    [arg]
                                                                    Refl
                                                                    Refl
                                                                    (leTrans (leMaxR (tyDepth a0) (tyDepth b0)) leK)
                                                                    (TECons arg clArg TENil)
                                                                    lbSub
                                                                    (fun arg clArg dArg snArgC) of
                                                                    snBodyC ->
                                                                        case substValConsOneEq arg xi' b0 clArg of
                                                                            Refl ->
                                                                                sn0UncloseTerm
                                                                                    k'
                                                                                    b0
                                                                                    (arg : xi')
                                                                                    Refl
                                                                                    Refl
                                                                                    (leTrans (leMaxR (tyDepth a0) (tyDepth b0)) leK)
                                                                                    (TECons arg clArg te)
                                                                                    lb
                                                                                    snBodyC
                                            )
    L0PiP lb -> case k of
        Zero -> case le of {}
        Succ k' -> case le of
            LESucc leK -> case a' of
                DPi _ a0 b0 -> case s of
                    MkSNPiP v ty body reds cv cs fun ->
                        case l0TySubstValTermAny (Succ Zero) xi' b0 Refl Refl (AFCons AFNil) te lb of
                            (lbSub, eqDB) ->
                                case substValAtNil Zero (substVal xi' a0) of
                                    Refl ->
                                        MkSNPiP
                                            v
                                            ty
                                            body
                                            reds
                                            cv
                                            cs
                                            ( \arg clArg dArg ->
                                                case eqDB of
                                                    Refl ->
                                                        case sn0CloseTerm
                                                            k'
                                                            (substValAt (Succ Zero) xi' b0)
                                                            [arg]
                                                            Refl
                                                            Refl
                                                            leK
                                                            (TECons arg clArg TENil)
                                                            lbSub
                                                            (fun arg clArg dArg) of
                                                            snBodyC ->
                                                                case substValConsOneEq arg xi' b0 clArg of
                                                                    Refl ->
                                                                        sn0UncloseTerm
                                                                            k'
                                                                            b0
                                                                            (arg : xi')
                                                                            Refl
                                                                            Refl
                                                                            leK
                                                                            (TECons arg clArg te)
                                                                            lb
                                                                            snBodyC
                                            )

data MaskPrefix (c :: Nat) (pf :: List Bool) where
    MPNil :: MaskPrefix Zero []
    MPCons :: foreach (b :: Bool) -> MaskPrefix c pf -> MaskPrefix (Succ c) (b : pf)

lookupEnvSyncVar ::
    forall ms xi x.
    LookupMask ms x True ->
    EnvSync ms xi ->
    Tuple2 (ClosedDTm (substVal xi (DVar x))) (IsL0Ty [] (substVal xi (DVar x)))
lookupEnvSyncVar LMHere (ESConsL0 _ clTA l0TA _) = (clTA, l0TA)
lookupEnvSyncVar (LMThere lk) (ESConsTerm _ _ rest) = lookupEnvSyncVar lk rest
lookupEnvSyncVar (LMThere lk) (ESConsL0 _ _ _ rest) = lookupEnvSyncVar lk rest

lookupMaskSplitPrefix ::
    forall c pf ms xi x.
    MaskPrefix c pf ->
    EnvSync ms xi ->
    foreach (x' :: Nat) ->
    x' :~: x ->
    LookupMask (appBool pf ms) x True ->
    IsL0Ty pf (substValAt c xi (DVar x))
lookupMaskSplitPrefix MPNil es _ Refl lk = case lookupEnvSyncVar lk es of (_, l0) -> l0
lookupMaskSplitPrefix (MPCons True _) _ Zero Refl LMHere = L0Var Zero LMHere
lookupMaskSplitPrefix (MPCons False rest) es (Succ x0) Refl (LMThere lk) =
    case lookupMaskSplitPrefix rest es x0 Refl lk of
        l0' -> case l0TyWeaken Zero MInsZ l0' of (l0W, _) -> l0W
lookupMaskSplitPrefix (MPCons True rest) es (Succ x0) Refl (LMThere lk) =
    case lookupMaskSplitPrefix rest es x0 Refl lk of
        l0' -> case l0TyWeaken Zero MInsZ l0' of (l0W, _) -> l0W

-- | Layer 2 syntactic preservation: any 'EnvSync' valuation preserves 'IsL0Ty'.
l0TySubstValEnvAny ::
    forall c pf ms xi a.
    MaskPrefix c pf ->
    EnvSync ms xi ->
    IsL0Ty (appBool pf ms) a ->
    IsL0Ty pf (substValAt c xi a)
l0TySubstValEnvAny mp es (L0Var x lk) = lookupMaskSplitPrefix mp es x Refl lk
l0TySubstValEnvAny _ _ L0Void = L0Void
l0TySubstValEnvAny _ _ L0Nat = L0Nat
l0TySubstValEnvAny _ _ L0Tree = L0Tree
l0TySubstValEnvAny _ _ L0Eq = L0Eq
l0TySubstValEnvAny mp es (L0PiL la lb) =
    L0PiL (l0TySubstValEnvAny mp es la) (l0TySubstValEnvAny (MPCons False mp) es lb)
l0TySubstValEnvAny mp es (L0PiP lb) =
    L0PiP (l0TySubstValEnvAny (MPCons False mp) es lb)

-- | Layer 3 syntactic preservation: any 'EnvSync' valuation preserves 'IsL1Ty' and 'allL0Depth'.
l1TySubstValEnvAny ::
    forall c pf ms xi a.
    MaskPrefix c pf ->
    EnvSync ms xi ->
    IsL1Ty (appBool pf ms) a ->
    Tuple2 (IsL1Ty pf (substValAt c xi a)) (allL0Depth (substValAt c xi a) :~: allL0Depth a)
l1TySubstValEnvAny mp es (L1Base l0) =
    case l0TySubstValEnvAny mp es l0 of
        l0' -> case isL0DepthZero l0 of
            Refl -> case isL0DepthZero l0' of
                Refl -> (L1Base l0', Refl)
l1TySubstValEnvAny mp es (L1AllL0 lb) =
    case l1TySubstValEnvAny (MPCons True mp) es lb of
        (lb', Refl) -> (L1AllL0 lb', Refl)

lookupEnvSyncClose ::
    forall ms xi xi0 x e.
    LookupMask ms x True ->
    EnvSync ms xi ->
    AtEnv (MkEnv ms xi) x xi0 e ->
    SN0 [] (substVal xi (DVar x)) [] e
lookupEnvSyncClose LMHere (ESConsL0 _ _ _ _) (MkLiftClosed s) = s
lookupEnvSyncClose (LMThere lk) (ESConsTerm _ _ rest) s = lookupEnvSyncClose lk rest s
lookupEnvSyncClose (LMThere lk) (ESConsL0 _ _ _ rest) s = lookupEnvSyncClose lk rest s

lookupEnvSyncUnclose ::
    forall ms xi xi0 x e.
    LookupMask ms x True ->
    EnvSync ms xi ->
    SN0 [] (substVal xi (DVar x)) [] e ->
    AtEnv (MkEnv ms xi) x xi0 e
lookupEnvSyncUnclose LMHere (ESConsL0 _ _ _ _) s = MkLiftClosed s
lookupEnvSyncUnclose (LMThere lk) (ESConsTerm _ _ rest) s = lookupEnvSyncUnclose lk rest s
lookupEnvSyncUnclose (LMThere lk) (ESConsL0 _ _ _ rest) s = lookupEnvSyncUnclose lk rest s

-- | Layer 2: close a general 'EnvSync' environment by structural recursion on 'IsL0Ty'.
sn0Close ::
    forall ms xi a e.
    foreach (a' :: DTm) (xi' :: DVal) ->
    a' :~: a ->
    xi' :~: xi ->
    EnvSync ms xi ->
    IsL0Ty ms a ->
    SN0 (MkEnv ms xi) a xi e ->
    SN0 [] (substVal xi a) [] e
sn0Close (DVar _) _ Refl Refl es (L0Var _ lk) s = lookupEnvSyncClose lk es s
sn0Close DVoid _ Refl Refl _ L0Void (MkSNVoid v) = absurd v
sn0Close DNat _ Refl Refl _ L0Nat (MkSNNat c) = MkSNNat c
sn0Close DTree _ Refl Refl _ L0Tree (MkSTreeWrap c) = MkSTreeWrap c
sn0Close (DEq _ a0 b0) xi' Refl Refl _ L0Eq s = case s of
    MkSNEq wV reds cv j ->
        case substValAtNil Zero (substVal xi' a0) of
            Refl -> case substValAtNil Zero (substVal xi' b0) of
                Refl -> MkSNEq wV reds cv j
sn0Close (DPi _ a0 b0) xi' Refl Refl es (L0PiL la lb) s = case s of
    MkSNPiL wV wTy wBody reds cv cs fun ->
        case l0TySubstValEnvAny (MPCons False MPNil) es lb of
            lbSub ->
                case substValAtNil Zero (substVal xi' a0) of
                    Refl ->
                        MkSNPiL
                            wV
                            wTy
                            wBody
                            reds
                            cv
                            cs
                            ( \arg clArg dArg snArg ->
                                case sn0Unclose a0 xi' Refl Refl es la snArg of
                                    snArg' ->
                                        case sn0Close b0 (arg : xi') Refl Refl (ESConsTerm arg clArg es) lb (fun arg clArg dArg snArg') of
                                            snBodyC ->
                                                case substValConsOneEq arg xi' b0 clArg of
                                                    Refl ->
                                                        sn0UncloseTerm
                                                            (tyDepth (substValAt (Succ Zero) xi' b0))
                                                            (substValAt (Succ Zero) xi' b0)
                                                            [arg]
                                                            Refl
                                                            Refl
                                                            (leRefl (tyDepth (substValAt (Succ Zero) xi' b0)))
                                                            (TECons arg clArg TENil)
                                                            lbSub
                                                            snBodyC
                            )
sn0Close (DPi _ a0 b0) xi' Refl Refl es (L0PiP lb) s = case s of
    MkSNPiP wV wTy wBody reds cv cs fun ->
        case l0TySubstValEnvAny (MPCons False MPNil) es lb of
            lbSub ->
                case substValAtNil Zero (substVal xi' a0) of
                    Refl ->
                        MkSNPiP
                            wV
                            wTy
                            wBody
                            reds
                            cv
                            cs
                            ( \arg clArg dArg ->
                                case sn0Close b0 (arg : xi') Refl Refl (ESConsTerm arg clArg es) lb (fun arg clArg dArg) of
                                    snBodyC ->
                                        case substValConsOneEq arg xi' b0 clArg of
                                            Refl ->
                                                sn0UncloseTerm
                                                    (tyDepth (substValAt (Succ Zero) xi' b0))
                                                    (substValAt (Succ Zero) xi' b0)
                                                    [arg]
                                                    Refl
                                                    Refl
                                                    (leRefl (tyDepth (substValAt (Succ Zero) xi' b0)))
                                                    (TECons arg clArg TENil)
                                                    lbSub
                                                    snBodyC
                            )

-- | Layer 2: unclose a general 'EnvSync' environment by structural recursion on 'IsL0Ty'.
sn0Unclose ::
    forall ms xi a e.
    foreach (a' :: DTm) (xi' :: DVal) ->
    a' :~: a ->
    xi' :~: xi ->
    EnvSync ms xi ->
    IsL0Ty ms a ->
    SN0 [] (substVal xi a) [] e ->
    SN0 (MkEnv ms xi) a xi e
sn0Unclose (DVar _) _ Refl Refl es (L0Var _ lk) s = lookupEnvSyncUnclose lk es s
sn0Unclose DVoid _ Refl Refl _ L0Void (MkSNVoid v) = absurd v
sn0Unclose DNat _ Refl Refl _ L0Nat (MkSNNat c) = MkSNNat c
sn0Unclose DTree _ Refl Refl _ L0Tree (MkSTreeWrap c) = MkSTreeWrap c
sn0Unclose (DEq _ a0 b0) xi' Refl Refl _ L0Eq s = case s of
    MkSNEq wV reds cv j ->
        case substValAtNil Zero (substVal xi' a0) of
            Refl -> case substValAtNil Zero (substVal xi' b0) of
                Refl -> MkSNEq wV reds cv j
sn0Unclose (DPi _ a0 b0) xi' Refl Refl es (L0PiL la lb) s = case s of
    MkSNPiL wV wTy wBody reds cv cs fun ->
        case l0TySubstValEnvAny (MPCons False MPNil) es lb of
            lbSub ->
                case substValAtNil Zero (substVal xi' a0) of
                    Refl ->
                        MkSNPiL
                            wV
                            wTy
                            wBody
                            reds
                            cv
                            cs
                            ( \arg clArg dArg snArg ->
                                case sn0Close a0 xi' Refl Refl es la snArg of
                                    snArgC ->
                                        case sn0CloseTerm
                                            (tyDepth (substValAt (Succ Zero) xi' b0))
                                            (substValAt (Succ Zero) xi' b0)
                                            [arg]
                                            Refl
                                            Refl
                                            (leRefl (tyDepth (substValAt (Succ Zero) xi' b0)))
                                            (TECons arg clArg TENil)
                                            lbSub
                                            (fun arg clArg dArg snArgC) of
                                            snBodyC ->
                                                case substValConsOneEq arg xi' b0 clArg of
                                                    Refl -> sn0Unclose b0 (arg : xi') Refl Refl (ESConsTerm arg clArg es) lb snBodyC
                            )
sn0Unclose (DPi _ a0 b0) xi' Refl Refl es (L0PiP lb) s = case s of
    MkSNPiP wV wTy wBody reds cv cs fun ->
        case l0TySubstValEnvAny (MPCons False MPNil) es lb of
            lbSub ->
                case substValAtNil Zero (substVal xi' a0) of
                    Refl ->
                        MkSNPiP
                            wV
                            wTy
                            wBody
                            reds
                            cv
                            cs
                            ( \arg clArg dArg ->
                                case sn0CloseTerm
                                    (tyDepth (substValAt (Succ Zero) xi' b0))
                                    (substValAt (Succ Zero) xi' b0)
                                    [arg]
                                    Refl
                                    Refl
                                    (leRefl (tyDepth (substValAt (Succ Zero) xi' b0)))
                                    (TECons arg clArg TENil)
                                    lbSub
                                    (fun arg clArg dArg) of
                                    snBodyC ->
                                        case substValConsOneEq arg xi' b0 clArg of
                                            Refl -> sn0Unclose b0 (arg : xi') Refl Refl (ESConsTerm arg clArg es) lb snBodyC
                            )

-- | Layer 3: close an 'SN1' derivation by structural fuel on 'allL0Depth'.
sn1Close ::
    forall ms xi a e.
    foreach (k :: Nat) (a' :: DTm) (xi' :: DVal) ->
    a' :~: a ->
    xi' :~: xi ->
    LE (allL0Depth a) k ->
    EnvSync ms xi ->
    IsL1Ty ms a ->
    SN1 (MkEnv ms xi) a xi e ->
    SN1 [] (substVal xi a) [] e
sn1Close k a' xi' Refl Refl le es l1 s = case l1 of
    L1Base l0 -> case s of
        SN1Base s0 -> SN1Base (sn0Close a' xi' Refl Refl es l0 s0)
        SN1AllL0 _ _ _ _ _ _ -> case l0 of {}
    L1AllL0 lb -> case a' of
        DAllL0 b0 -> case s of
            SN1Base (MkSNVoid v) -> absurd v
            SN1AllL0 v body reds cv cs fun -> case k of
                Zero -> case le of {}
                Succ k' -> case le of
                    LESucc leK ->
                        case l1TySubstValEnvAny (MPCons True MPNil) es lb of
                            (lbSub, eqD) ->
                                SN1AllL0
                                    v
                                    body
                                    reds
                                    cv
                                    cs
                                    ( \tA clTA dTA l0TA ->
                                        case sn1Close k' b0 (tA : xi') Refl Refl leK (ESConsL0 tA clTA l0TA es) lb (fun tA clTA dTA l0TA) of
                                            snBodyC ->
                                                case substValConsOneEq tA xi' b0 clTA of
                                                    Refl ->
                                                        case eqD of
                                                            Refl ->
                                                                sn1Unclose
                                                                    k'
                                                                    (substValAt (Succ Zero) xi' b0)
                                                                    [tA]
                                                                    Refl
                                                                    Refl
                                                                    leK
                                                                    (ESConsL0 tA clTA l0TA ESNil)
                                                                    lbSub
                                                                    snBodyC
                                    )

-- | Layer 3: unclose an 'SN1' derivation by structural fuel on 'allL0Depth'.
sn1Unclose ::
    forall ms xi a e.
    foreach (k :: Nat) (a' :: DTm) (xi' :: DVal) ->
    a' :~: a ->
    xi' :~: xi ->
    LE (allL0Depth a) k ->
    EnvSync ms xi ->
    IsL1Ty ms a ->
    SN1 [] (substVal xi a) [] e ->
    SN1 (MkEnv ms xi) a xi e
sn1Unclose k a' xi' Refl Refl le es l1 s = case l1 of
    L1Base l0 -> case s of
        SN1Base s0 -> SN1Base (sn0Unclose a' xi' Refl Refl es l0 s0)
        SN1AllL0 _ _ _ _ _ _ -> case l0TySubstValEnvAny MPNil es l0 of
            l0' -> case l0' of {}
    L1AllL0 lb -> case a' of
        DAllL0 b0 -> case s of
            SN1Base (MkSNVoid v) -> absurd v
            SN1AllL0 v body reds cv cs fun -> case k of
                Zero -> case le of {}
                Succ k' -> case le of
                    LESucc leK ->
                        case l1TySubstValEnvAny (MPCons True MPNil) es lb of
                            (lbSub, eqD) ->
                                SN1AllL0
                                    v
                                    body
                                    reds
                                    cv
                                    cs
                                    ( \tA clTA dTA l0TA ->
                                        case eqD of
                                            Refl ->
                                                case sn1Close
                                                    k'
                                                    (substValAt (Succ Zero) xi' b0)
                                                    [tA]
                                                    Refl
                                                    Refl
                                                    leK
                                                    (ESConsL0 tA clTA l0TA ESNil)
                                                    lbSub
                                                    (fun tA clTA dTA l0TA) of
                                                    snBodyC ->
                                                        case substValConsOneEq tA xi' b0 clTA of
                                                            Refl ->
                                                                sn1Unclose
                                                                    k'
                                                                    b0
                                                                    (tA : xi')
                                                                    Refl
                                                                    Refl
                                                                    leK
                                                                    (ESConsL0 tA clTA l0TA es)
                                                                    lb
                                                                    snBodyC
                                    )

-- | Layer 4: semantic conversion for closed @L0@ types by structural fuel on 'tyDepth'.
convSN0Closed ::
    forall t1 t2 co e.
    foreach (k :: Nat) (t1' :: DTm) (t2' :: DTm) (co' :: DCo) ->
    t1' :~: t1 ->
    t2' :~: t2 ->
    co' :~: co ->
    LE (tyDepth t1) k ->
    IsL0Ty [] t1 ->
    IsL0Ty [] t2 ->
    DHasType [] ModeL t1 DType0 ->
    DHasType [] ModeL t2 DType0 ->
    DHasType [] ModeL e t1 ->
    DDefEq [] [] ModeL co t1 t2 ->
    DJoins [] t1 t2 ->
    SN0 [] t1 [] e ->
    SN0 [] t2 [] (DConv e co)
convSN0Closed k t1' t2' co' Refl Refl Refl le l01 l02 dT1 dT2 dE dco j sn = case l01 of
    L0Var _ lk -> case lk of {}
    L0Void -> case sn of
        MkSNVoid v -> absurd v
    L0Nat -> case sn of
        MkSNNat (SNC_Run v w reds cv cs sv) -> case l02 of
            L0Var _ lk -> case lk of {}
            L0Void -> case joinsConsistent j Refl Refl of {}
            L0Nat ->
                MkSNNat
                    ( SNC_Run
                        (DConv v co')
                        w
                        (redsConv co' Refl reds)
                        (CV_Cast cv)
                        (CRs_Step v (CR_ConvRefl dco) cs)
                        sv
                    )
            L0Tree -> case joinsConsistent j Refl Refl of {}
            L0Eq -> case joinsConsistent j Refl Refl of {}
            L0PiL _ _ -> case joinsConsistent j Refl Refl of {}
            L0PiP _ -> case joinsConsistent j Refl Refl of {}
    L0Tree -> case sn of
        MkSTreeWrap (STC_Run v w reds cv cs sv) -> case l02 of
            L0Var _ lk -> case lk of {}
            L0Void -> case joinsConsistent j Refl Refl of {}
            L0Nat -> case joinsConsistent j Refl Refl of {}
            L0Tree ->
                MkSTreeWrap
                    ( STC_Run
                        (DConv v co')
                        w
                        (redsConv co' Refl reds)
                        (CV_Cast cv)
                        (CRs_Step v (CR_ConvRefl dco) cs)
                        sv
                    )
            L0Eq -> case joinsConsistent j Refl Refl of {}
            L0PiL _ _ -> case joinsConsistent j Refl Refl of {}
            L0PiP _ -> case joinsConsistent j Refl Refl of {}
    L0Eq -> case t1' of
        DEq _ a1 b1 -> case sn of
            MkSNEq (MkDTmWrap v) reds cv jAB -> case l02 of
                L0Var _ lk -> case lk of {}
                L0Void -> case joinsConsistent j Refl Refl of {}
                L0Nat -> case joinsConsistent j Refl Refl of {}
                L0Tree -> case joinsConsistent j Refl Refl of {}
                L0Eq -> case t2' of
                    DEq _ a2 b2 -> case joinsConsistent j Refl Refl of
                        Refl ->
                            case substValAtNil Zero a1 of
                                Refl -> case substValAtNil Zero b1 of
                                    Refl -> case substValAtNil Zero a2 of
                                        Refl -> case substValAtNil Zero b2 of
                                            Refl ->
                                                MkSNEq
                                                    (MkDTmWrap (DConv v co'))
                                                    (redsConv co' Refl reds)
                                                    (CV_Cast cv)
                                                    (joinsTrans (joinsSym (joinsEqProjL a1 b1 a2 b2 j)) (joinsTrans jAB (joinsEqProjR a1 b1 a2 b2 j)))
                L0PiL _ _ -> case joinsConsistent j Refl Refl of {}
                L0PiP _ -> case joinsConsistent j Refl Refl of {}
    L0PiL l0A1 l0B1 -> case k of
        Zero -> case le of {}
        Succ k' -> case le of
            LESucc leK -> case t1' of
                DPi (MkDelta r1 ModeL) a1 b1 -> case sn of
                    MkSNPiL (MkDTmWrap v) (MkDTmWrap _) (MkDTmWrap body) reds cv cs fun -> case l02 of
                        L0Var _ lk -> case lk of {}
                        L0Void -> case joinsConsistent j Refl Refl of {}
                        L0Nat -> case joinsConsistent j Refl Refl of {}
                        L0Tree -> case joinsConsistent j Refl Refl of {}
                        L0Eq -> case joinsConsistent j Refl Refl of {}
                        L0PiP _ -> case joinsConsistent j Refl Refl of {}
                        L0PiL l0A2 l0B2 -> case t2' of
                            DPi (MkDelta r2 ModeL) a2 b2 -> case joinsConsistent j Refl Refl of
                                Refl ->
                                    case dT1 of
                                        T_PiL0 _ _ _ (DomL0 dA1) dB1 -> case dT2 of
                                            T_PiL0 _ _ _ (DomL0 dA2) dB2 ->
                                                case joinsPiFst a1 b1 a2 b2 j of
                                                    jA@(MkJoinR _ pA1 pA2) ->
                                                        case l0TyParStarPreserves l0A1 pA1 of
                                                            (_, eqDA1) -> case l0TyParStarPreserves l0A2 pA2 of
                                                                (_, eqDA2) -> case eqDA1 of
                                                                    Refl -> case eqDA2 of
                                                                        Refl ->
                                                                            case preserveCoReds [] (preserveReds [] dE reds) cs of
                                                                                dAbs@(T_Abs _ _ _ _ _) ->
                                                                                    case E_Sym (E_PiFst ModeL ModeLeRefl dco) of
                                                                                        co1Sym ->
                                                                                            case CR_AbsPush r1 ModeL ModeL co' a1 a2 b1 b2 body (T_Conv dAbs (IsTyPoly (PolyBase dT2)) dco) ModeLeRefl dco of
                                                                                                crPush ->
                                                                                                    case substValAtNil Zero a2 of
                                                                                                        Refl ->
                                                                                                            MkSNPiL
                                                                                                                (MkDTmWrap (DConv v co'))
                                                                                                                (MkDTmWrap a2)
                                                                                                                (MkDTmWrap (DConv (substDTm Zero (DConv (DVar Zero) (DCoSym (shiftDCo Zero (DCoPiFst ModeL co')))) (shiftDTm (Succ Zero) body)) (rebindCo co' ModeL (DCoPiFst ModeL co'))))
                                                                                                                (redsConv co' Refl reds)
                                                                                                                (CV_Cast cv)
                                                                                                                (coRedsTrans (coStepsConvCong co' Refl cs) (CRs_Step (DAbs (MkDelta r1 ModeL) a2 (DConv (substDTm Zero (DConv (DVar Zero) (DCoSym (shiftDCo Zero (DCoPiFst ModeL co')))) (shiftDTm (Succ Zero) body)) (rebindCo co' ModeL (DCoPiFst ModeL co')))) crPush CRs_Refl))
                                                                                                                ( \arg clArg dArg snArg ->
                                                                                                                    case substValAtNil Zero a1 of
                                                                                                                        Refl ->
                                                                                                                            case convSN0Closed
                                                                                                                                k'
                                                                                                                                a2
                                                                                                                                a1
                                                                                                                                (DCoSym (DCoPiFst ModeL co'))
                                                                                                                                Refl
                                                                                                                                Refl
                                                                                                                                Refl
                                                                                                                                (leTrans (leMaxL (tyDepth a1) (tyDepth b1)) leK)
                                                                                                                                l0A2
                                                                                                                                l0A1
                                                                                                                                dA2
                                                                                                                                dA1
                                                                                                                                dArg
                                                                                                                                co1Sym
                                                                                                                                (joinsSym jA)
                                                                                                                                snArg of
                                                                                                                                snArgCast ->
                                                                                                                                    case T_Conv dArg (IsTyPoly (PolyBase dA1)) co1Sym of
                                                                                                                                        dArgCast ->
                                                                                                                                            case closedDTmOf dArgCast of
                                                                                                                                                clArgCast ->
                                                                                                                                                    case fun (DConv arg (DCoSym (DCoPiFst ModeL co'))) clArgCast dArgCast snArgCast of
                                                                                                                                                        snBody1 ->
                                                                                                                                                            case sn0CloseTerm
                                                                                                                                                                k'
                                                                                                                                                                b1
                                                                                                                                                                [DConv arg (DCoSym (DCoPiFst ModeL co'))]
                                                                                                                                                                Refl
                                                                                                                                                                Refl
                                                                                                                                                                (leTrans (leMaxR (tyDepth a1) (tyDepth b1)) leK)
                                                                                                                                                                (TECons (DConv arg (DCoSym (DCoPiFst ModeL co'))) clArgCast TENil)
                                                                                                                                                                l0B1
                                                                                                                                                                snBody1 of
                                                                                                                                                                snBody1C ->
                                                                                                                                                                    case substValAtCons Zero (DConv arg (DCoSym (DCoPiFst ModeL co'))) [] b1 clArgCast of
                                                                                                                                                                        Refl -> case substValAtNil (Succ Zero) b1 of
                                                                                                                                                                            Refl -> case substValAtCons Zero arg [] b2 clArg of
                                                                                                                                                                                Refl -> case substValAtNil (Succ Zero) b2 of
                                                                                                                                                                                    Refl ->
                                                                                                                                                                                        case l0TySubstTerm Zero (DConv arg (DCoSym (DCoPiFst ModeL co'))) MInsZ l0B1 of
                                                                                                                                                                                            (l0B1Sub, eqDB1) ->
                                                                                                                                                                                                case l0TySubstTerm Zero arg MInsZ l0B2 of
                                                                                                                                                                                                    (l0B2Sub, _) ->
                                                                                                                                                                                                        case substTypingZero [] (DConv arg (DCoSym (DCoPiFst ModeL co'))) Refl Refl (CT_Rel dArgCast) dB1 of
                                                                                                                                                                                                            dB1Sub ->
                                                                                                                                                                                                                case substTypingZero [] arg Refl Refl (CT_Rel dArg) dB2 of
                                                                                                                                                                                                                    dB2Sub ->
                                                                                                                                                                                                                        case T_App r1 ModeL (DConv arg (DCoSym (DCoPiFst ModeL co'))) b1 dAbs (cHasTypeClosed r1 dArgCast) of
                                                                                                                                                                                                                            dApp1 ->
                                                                                                                                                                                                                                case preserveABeta [] dApp1 (AB_AppAbs (DConv arg (DCoSym (DCoPiFst ModeL co'))) body dApp1) of
                                                                                                                                                                                                                                    dBody1Sub ->
                                                                                                                                                                                                                                        case E_PiSnd ModeL arg arg b1 b2 (DCoSym (DCoPiFst ModeL co')) ModeLeRefl dco (E_Refl dArg) dArg co1Sym dArgCast of
                                                                                                                                                                                                                                            co2 ->
                                                                                                                                                                                                                                                case joinsSubst
                                                                                                                                                                                                                                                    Zero
                                                                                                                                                                                                                                                    (DConv arg (DCoSym (DCoPiFst ModeL co')))
                                                                                                                                                                                                                                                    arg
                                                                                                                                                                                                                                                    ECInsZ
                                                                                                                                                                                                                                                    (typingParGrade dB1)
                                                                                                                                                                                                                                                    (typingParGrade dB2)
                                                                                                                                                                                                                                                    (joinsPiSnd a1 b1 a2 b2 j)
                                                                                                                                                                                                                                                    (CP_Rel (P_ConvCong (typingParGrade dArg)))
                                                                                                                                                                                                                                                    (CP_Rel (typingParGrade dArg))
                                                                                                                                                                                                                                                    (CJ_Rel (joinsConvL arg (typingParGrade dArg) (joinsRefl arg))) of
                                                                                                                                                                                                                                                    jBSub ->
                                                                                                                                                                                                                                                        case eqDB1 of
                                                                                                                                                                                                                                                            Refl ->
                                                                                                                                                                                                                                                                case convSN0Closed
                                                                                                                                                                                                                                                                    k'
                                                                                                                                                                                                                                                                    (substDTm Zero (DConv arg (DCoSym (DCoPiFst ModeL co'))) b1)
                                                                                                                                                                                                                                                                    (substDTm Zero arg b2)
                                                                                                                                                                                                                                                                    (DCoPiSnd co' ModeL (DCoRefl arg) (DCoSym (DCoPiFst ModeL co')))
                                                                                                                                                                                                                                                                    Refl
                                                                                                                                                                                                                                                                    Refl
                                                                                                                                                                                                                                                                    Refl
                                                                                                                                                                                                                                                                    (leTrans (leMaxR (tyDepth a1) (tyDepth b1)) leK)
                                                                                                                                                                                                                                                                    l0B1Sub
                                                                                                                                                                                                                                                                    l0B2Sub
                                                                                                                                                                                                                                                                    dB1Sub
                                                                                                                                                                                                                                                                    dB2Sub
                                                                                                                                                                                                                                                                    dBody1Sub
                                                                                                                                                                                                                                                                    co2
                                                                                                                                                                                                                                                                    jBSub
                                                                                                                                                                                                                                                                    snBody1C of
                                                                                                                                                                                                                                                                    snBody2C ->
                                                                                                                                                                                                                                                                        case substRebindCast arg (DCoPiFst ModeL co') body of
                                                                                                                                                                                                                                                                            Refl -> case substRebindCo arg co' ModeL (DCoPiFst ModeL co') of
                                                                                                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                                                                                                    sn0UncloseTerm
                                                                                                                                                                                                                                                                                        (tyDepth b2)
                                                                                                                                                                                                                                                                                        b2
                                                                                                                                                                                                                                                                                        [arg]
                                                                                                                                                                                                                                                                                        Refl
                                                                                                                                                                                                                                                                                        Refl
                                                                                                                                                                                                                                                                                        (leRefl (tyDepth b2))
                                                                                                                                                                                                                                                                                        (TECons arg clArg TENil)
                                                                                                                                                                                                                                                                                        l0B2
                                                                                                                                                                                                                                                                                        snBody2C
                                                                                                                )
    L0PiP l0B1 -> case k of
        Zero -> case le of {}
        Succ k' -> case le of
            LESucc leK -> case t1' of
                DPi (MkDelta r1 ModeP) a1 b1 -> case sn of
                    MkSNPiP (MkDTmWrap v) (MkDTmWrap _) (MkDTmWrap body) reds cv cs fun -> case l02 of
                        L0Var _ lk -> case lk of {}
                        L0Void -> case joinsConsistent j Refl Refl of {}
                        L0Nat -> case joinsConsistent j Refl Refl of {}
                        L0Tree -> case joinsConsistent j Refl Refl of {}
                        L0Eq -> case joinsConsistent j Refl Refl of {}
                        L0PiL _ _ -> case joinsConsistent j Refl Refl of {}
                        L0PiP l0B2 -> case t2' of
                            DPi (MkDelta r2 ModeP) a2 b2 -> case joinsConsistent j Refl Refl of
                                Refl ->
                                    case dT1 of
                                        T_PiL0 _ _ _ (DomP dA1) dB1 -> case dT2 of
                                            T_PiL0 _ _ _ (DomP _) dB2 ->
                                                case preserveCoReds [] (preserveReds [] dE reds) cs of
                                                    dAbs@(T_Abs _ _ _ _ _) ->
                                                        case E_Sym (E_PiFst ModeL ModeLeRefl dco) of
                                                            co1Sym ->
                                                                case CR_AbsPush r1 ModeP ModeL co' a1 a2 b1 b2 body (T_Conv dAbs (IsTyPoly (PolyBase dT2)) dco) ModeLeRefl dco of
                                                                    crPush ->
                                                                        case substValAtNil Zero a2 of
                                                                            Refl ->
                                                                                MkSNPiP
                                                                                    (MkDTmWrap (DConv v co'))
                                                                                    (MkDTmWrap a2)
                                                                                    (MkDTmWrap (DConv (substDTm Zero (DConv (DVar Zero) (DCoSym (shiftDCo Zero (DCoPiFst ModeL co')))) (shiftDTm (Succ Zero) body)) (rebindCo co' ModeL (DCoPiFst ModeL co'))))
                                                                                    (redsConv co' Refl reds)
                                                                                    (CV_Cast cv)
                                                                                    (coRedsTrans (coStepsConvCong co' Refl cs) (CRs_Step (DAbs (MkDelta r1 ModeP) a2 (DConv (substDTm Zero (DConv (DVar Zero) (DCoSym (shiftDCo Zero (DCoPiFst ModeL co')))) (shiftDTm (Succ Zero) body)) (rebindCo co' ModeL (DCoPiFst ModeL co')))) crPush CRs_Refl))
                                                                                    ( \arg clArg dArg ->
                                                                                        case substValAtNil Zero a1 of
                                                                                            Refl ->
                                                                                                case T_Conv dArg dA1 co1Sym of
                                                                                                    dArgCast ->
                                                                                                        case closedDTmOf dArgCast of
                                                                                                            clArgCast ->
                                                                                                                case fun (DConv arg (DCoSym (DCoPiFst ModeL co'))) clArgCast dArgCast of
                                                                                                                    snBody1 ->
                                                                                                                        case sn0CloseTerm
                                                                                                                            k'
                                                                                                                            b1
                                                                                                                            [DConv arg (DCoSym (DCoPiFst ModeL co'))]
                                                                                                                            Refl
                                                                                                                            Refl
                                                                                                                            leK
                                                                                                                            (TECons (DConv arg (DCoSym (DCoPiFst ModeL co'))) clArgCast TENil)
                                                                                                                            l0B1
                                                                                                                            snBody1 of
                                                                                                                            snBody1C ->
                                                                                                                                case substValAtCons Zero (DConv arg (DCoSym (DCoPiFst ModeL co'))) [] b1 clArgCast of
                                                                                                                                    Refl -> case substValAtNil (Succ Zero) b1 of
                                                                                                                                        Refl -> case substValAtCons Zero arg [] b2 clArg of
                                                                                                                                            Refl -> case substValAtNil (Succ Zero) b2 of
                                                                                                                                                Refl ->
                                                                                                                                                    case l0TySubstTerm Zero (DConv arg (DCoSym (DCoPiFst ModeL co'))) MInsZ l0B1 of
                                                                                                                                                        (l0B1Sub, eqDB1) ->
                                                                                                                                                            case l0TySubstTerm Zero arg MInsZ l0B2 of
                                                                                                                                                                (l0B2Sub, _) ->
                                                                                                                                                                    case substTypingZero [] (DConv arg (DCoSym (DCoPiFst ModeL co'))) Refl Refl (CT_Rel dArgCast) dB1 of
                                                                                                                                                                        dB1Sub ->
                                                                                                                                                                            case substTypingZero [] arg Refl Refl (CT_Rel dArg) dB2 of
                                                                                                                                                                                dB2Sub ->
                                                                                                                                                                                    case T_App r1 ModeP (DConv arg (DCoSym (DCoPiFst ModeL co'))) b1 dAbs (cHasTypeClosed r1 dArgCast) of
                                                                                                                                                                                        dApp1 ->
                                                                                                                                                                                            case preserveABeta [] dApp1 (AB_AppAbs (DConv arg (DCoSym (DCoPiFst ModeL co'))) body dApp1) of
                                                                                                                                                                                                dBody1Sub ->
                                                                                                                                                                                                    case E_PiSnd ModeL arg arg b1 b2 (DCoSym (DCoPiFst ModeL co')) ModeLeRefl dco (E_Refl dArg) dArg co1Sym dArgCast of
                                                                                                                                                                                                        co2 ->
                                                                                                                                                                                                            case joinsSubst
                                                                                                                                                                                                                Zero
                                                                                                                                                                                                                (DConv arg (DCoSym (DCoPiFst ModeL co')))
                                                                                                                                                                                                                arg
                                                                                                                                                                                                                ECInsZ
                                                                                                                                                                                                                (typingParGrade dB1)
                                                                                                                                                                                                                (typingParGrade dB2)
                                                                                                                                                                                                                (joinsPiSnd a1 b1 a2 b2 j)
                                                                                                                                                                                                                (CP_Rel (P_ConvCong (typingParGrade dArg)))
                                                                                                                                                                                                                (CP_Rel (typingParGrade dArg))
                                                                                                                                                                                                                (CJ_Rel (joinsConvL arg (typingParGrade dArg) (joinsRefl arg))) of
                                                                                                                                                                                                                jBSub ->
                                                                                                                                                                                                                    case eqDB1 of
                                                                                                                                                                                                                        Refl ->
                                                                                                                                                                                                                            case convSN0Closed
                                                                                                                                                                                                                                k'
                                                                                                                                                                                                                                (substDTm Zero (DConv arg (DCoSym (DCoPiFst ModeL co'))) b1)
                                                                                                                                                                                                                                (substDTm Zero arg b2)
                                                                                                                                                                                                                                (DCoPiSnd co' ModeL (DCoRefl arg) (DCoSym (DCoPiFst ModeL co')))
                                                                                                                                                                                                                                Refl
                                                                                                                                                                                                                                Refl
                                                                                                                                                                                                                                Refl
                                                                                                                                                                                                                                leK
                                                                                                                                                                                                                                l0B1Sub
                                                                                                                                                                                                                                l0B2Sub
                                                                                                                                                                                                                                dB1Sub
                                                                                                                                                                                                                                dB2Sub
                                                                                                                                                                                                                                dBody1Sub
                                                                                                                                                                                                                                co2
                                                                                                                                                                                                                                jBSub
                                                                                                                                                                                                                                snBody1C of
                                                                                                                                                                                                                                snBody2C ->
                                                                                                                                                                                                                                    case substRebindCast arg (DCoPiFst ModeL co') body of
                                                                                                                                                                                                                                        Refl -> case substRebindCo arg co' ModeL (DCoPiFst ModeL co') of
                                                                                                                                                                                                                                            Refl ->
                                                                                                                                                                                                                                                sn0UncloseTerm
                                                                                                                                                                                                                                                    (tyDepth b2)
                                                                                                                                                                                                                                                    b2
                                                                                                                                                                                                                                                    [arg]
                                                                                                                                                                                                                                                    Refl
                                                                                                                                                                                                                                                    Refl
                                                                                                                                                                                                                                                    (leRefl (tyDepth b2))
                                                                                                                                                                                                                                                    (TECons arg clArg TENil)
                                                                                                                                                                                                                                                    l0B2
                                                                                                                                                                                                                                                    snBody2C
                                                                                    )
  where
    cHasTypeClosed :: foreach (r :: Rel) -> DHasType [] m0 x ty -> DCHasType [] (MkDelta r m0) x ty
    cHasTypeClosed RRel d = CT_Rel d
    cHasTypeClosed RIrrel d = CT_Irrel d

-- | Layer 4: semantic conversion for closed @L1@ types by structural fuel on 'allL0Depth'.
convSN1Closed ::
    forall t1 t2 co e.
    foreach (k :: Nat) (t1' :: DTm) (t2' :: DTm) (co' :: DCo) ->
    t1' :~: t1 ->
    t2' :~: t2 ->
    co' :~: co ->
    LE (allL0Depth t1) k ->
    IsL1Ty [] t1 ->
    IsL1Ty [] t2 ->
    DIsPolyBody [] ModeL t1 ->
    DIsPolyBody [] ModeL t2 ->
    DHasType [] ModeL e t1 ->
    DDefEq [] [] ModeL co t1 t2 ->
    DJoins [] t1 t2 ->
    SN1 [] t1 [] e ->
    SN1 [] t2 [] (DConv e co)
convSN1Closed k t1' t2' co' Refl Refl Refl le l11 l12 p1 p2 dE dco j sn = case l11 of
    L1Base l01 -> case sn of
        SN1AllL0 _ _ _ _ _ _ -> case l01 of {}
        SN1Base sn0 -> case l12 of
            L1Base l02 -> case p1 of
                PolyBase dT1 -> case p2 of
                    PolyBase dT2 ->
                        SN1Base
                            ( convSN0Closed
                                (tyDepth t1')
                                t1'
                                t2'
                                co'
                                Refl
                                Refl
                                Refl
                                (leRefl (tyDepth t1'))
                                l01
                                l02
                                dT1
                                dT2
                                dE
                                dco
                                j
                                sn0
                            )
                    PolyAll _ -> case l02 of {}
                PolyAll _ -> case l01 of {}
            L1AllL0 _ -> case l01 of
                L0Var _ lk -> case lk of {}
                L0Void -> case joinsConsistent j Refl Refl of {}
                L0Nat -> case joinsConsistent j Refl Refl of {}
                L0Tree -> case joinsConsistent j Refl Refl of {}
                L0Eq -> case joinsConsistent j Refl Refl of {}
                L0PiL _ _ -> case joinsConsistent j Refl Refl of {}
                L0PiP _ -> case joinsConsistent j Refl Refl of {}
    L1AllL0 l1B1 -> case sn of
        SN1Base (MkSNVoid v) -> absurd v
        SN1AllL0 (MkDTmWrap v) (MkDTmWrap body) reds cv cs fun -> case k of
            Zero -> case le of {}
            Succ k' -> case le of
                LESucc leK -> case t1' of
                    DAllL0 b1 -> case l12 of
                        L1Base l02 -> case l02 of
                            L0Var _ lk -> case lk of {}
                            L0Void -> case joinsConsistent j Refl Refl of {}
                            L0Nat -> case joinsConsistent j Refl Refl of {}
                            L0Tree -> case joinsConsistent j Refl Refl of {}
                            L0Eq -> case joinsConsistent j Refl Refl of {}
                            L0PiL _ _ -> case joinsConsistent j Refl Refl of {}
                            L0PiP _ -> case joinsConsistent j Refl Refl of {}
                        L1AllL0 l1B2 -> case t2' of
                            DAllL0 b2 -> case p1 of
                                PolyBase d -> case d of {}
                                PolyAll pB1 -> case p2 of
                                    PolyBase d -> case d of {}
                                    PolyAll pB2 ->
                                        case preserveCoReds [] (preserveReds [] dE reds) cs of
                                            dTLam@(T_TLamL0 _ _) ->
                                                case CR_TLamL0Push co' b1 b2 (T_Conv dTLam (IsTyPoly p2) dco) ModeLeRefl dco of
                                                    crPush ->
                                                        SN1AllL0
                                                            (MkDTmWrap (DConv v co'))
                                                            (MkDTmWrap (DConv body (DCoAllL0Inst (shiftDCo Zero co') (DVar Zero))))
                                                            (redsConv co' Refl reds)
                                                            (CV_Cast cv)
                                                            (coRedsTrans (coStepsConvCong co' Refl cs) (CRs_Step (DTLamL0 (DConv body (DCoAllL0Inst (shiftDCo Zero co') (DVar Zero)))) crPush CRs_Refl))
                                                            ( \tA clTA dTA l0TA ->
                                                                case fun tA clTA dTA l0TA of
                                                                    snBody1 ->
                                                                        case sn1Close k' b1 [tA] Refl Refl leK (ESConsL0 tA clTA l0TA ESNil) l1B1 snBody1 of
                                                                            snBody1C ->
                                                                                case substValAtCons Zero tA [] b1 clTA of
                                                                                    Refl -> case substValAtNil (Succ Zero) b1 of
                                                                                        Refl -> case substValAtCons Zero tA [] b2 clTA of
                                                                                            Refl -> case substValAtNil (Succ Zero) b2 of
                                                                                                Refl ->
                                                                                                    case l1TySubstL0 Zero tA MInsZ l0TA l1B1 of
                                                                                                        (l1B1Sub, eqD1) ->
                                                                                                            case l1TySubstL0 Zero tA MInsZ l0TA l1B2 of
                                                                                                                (l1B2Sub, _) ->
                                                                                                                    case substPolyBodyZero [] tA Refl Refl (CT_Rel dTA) pB1 of
                                                                                                                        pB1Sub ->
                                                                                                                            case substPolyBodyZero [] tA Refl Refl (CT_Rel dTA) pB2 of
                                                                                                                                pB2Sub ->
                                                                                                                                    case T_TAppL0 tA b1 dTLam dTA of
                                                                                                                                        dTApp1 ->
                                                                                                                                            case preserveABeta [] dTApp1 (AB_TAppL0Beta tA body dTApp1) of
                                                                                                                                                dBody1Sub ->
                                                                                                                                                    case E_AllL0Inst tA b1 b2 dco dTA of
                                                                                                                                                        coInst ->
                                                                                                                                                            case joinsAllL0Inst tA b1 b2 j (typingParGrade dTA) of
                                                                                                                                                                jInst ->
                                                                                                                                                                    case eqD1 of
                                                                                                                                                                        Refl ->
                                                                                                                                                                            case convSN1Closed
                                                                                                                                                                                k'
                                                                                                                                                                                (substDTm Zero tA b1)
                                                                                                                                                                                (substDTm Zero tA b2)
                                                                                                                                                                                (DCoAllL0Inst co' tA)
                                                                                                                                                                                Refl
                                                                                                                                                                                Refl
                                                                                                                                                                                Refl
                                                                                                                                                                                leK
                                                                                                                                                                                l1B1Sub
                                                                                                                                                                                l1B2Sub
                                                                                                                                                                                pB1Sub
                                                                                                                                                                                pB2Sub
                                                                                                                                                                                dBody1Sub
                                                                                                                                                                                coInst
                                                                                                                                                                                jInst
                                                                                                                                                                                snBody1C of
                                                                                                                                                                                snBody2C ->
                                                                                                                                                                                    case substShiftDCoZero tA co' of
                                                                                                                                                                                        Refl ->
                                                                                                                                                                                            sn1Unclose
                                                                                                                                                                                                (allL0Depth b2)
                                                                                                                                                                                                b2
                                                                                                                                                                                                [tA]
                                                                                                                                                                                                Refl
                                                                                                                                                                                                Refl
                                                                                                                                                                                                (leRefl (allL0Depth b2))
                                                                                                                                                                                                (ESConsL0 tA clTA l0TA ESNil)
                                                                                                                                                                                                l1B2
                                                                                                                                                                                                snBody2C
                                                            )

--------------------------------------------------------------------------------
-- Section 6: Fundamental theorem (ICFP 2023, Theorem 4.14)
--------------------------------------------------------------------------------

substValNatStepCod ::
    foreach (ih :: DTm) (n :: DTm) (xi :: DVal) (motBody :: DTm) ->
    ClosedDTm ih ->
    ClosedDTm n ->
    ClosedVal xi ->
    substVal (ih : n : xi) (NatStepCod motBody) :~: substDTm Zero (DSucc n) (substValAt (Succ Zero) xi motBody)
substValNatStepCod ih n xi motBody clIh clN clXi =
    case substValShiftZero ih (n : xi) (substDTm Zero (DSucc (DVar Zero)) (shiftDTm (Succ Zero) motBody)) clIh of
        Refl -> case substValSubstZero (n : xi) (DSucc (DVar Zero)) (shiftDTm (Succ Zero) motBody) (ClosedValCons clN clXi) of
            Refl -> case substValAtCons (Succ Zero) n xi (shiftDTm (Succ Zero) motBody) clN of
                Refl -> case substValAtShiftAt (Succ Zero) (Succ Zero) xi motBody (leRefl (Succ Zero)) clXi of
                    Refl -> case substShiftDTm (Succ Zero) n (substValAt (Succ Zero) xi motBody) of
                        Refl -> Refl

substValTreeStepDomL ::
    foreach (l :: DTm) (r :: DTm) (xi :: DVal) (motBody :: DTm) ->
    ClosedDTm l ->
    ClosedDTm r ->
    substVal (r : l : xi) (shiftDTm Zero motBody) :~: substDTm Zero l (substValAt (Succ Zero) xi motBody)
substValTreeStepDomL l r xi motBody clL clR =
    case substValShiftZero r (l : xi) motBody clR of
        Refl -> case substValAtCons Zero l xi motBody clL of Refl -> Refl

substValTreeStepDomR ::
    foreach (ihL :: DTm) (l :: DTm) (r :: DTm) (xi :: DVal) (motBody :: DTm) ->
    ClosedDTm ihL ->
    ClosedDTm l ->
    ClosedDTm r ->
    ClosedVal xi ->
    substVal (ihL : r : l : xi) (shiftDTm Zero (shiftDTm (Succ Zero) motBody)) :~: substDTm Zero r (substValAt (Succ Zero) xi motBody)
substValTreeStepDomR ihL l r xi motBody clIhL clL clR clXi =
    case substValShiftZero ihL (r : l : xi) (shiftDTm (Succ Zero) motBody) clIhL of
        Refl -> case substValAtCons Zero r (l : xi) (shiftDTm (Succ Zero) motBody) clR of
            Refl -> case substValAtCons (Succ Zero) l xi (shiftDTm (Succ Zero) motBody) clL of
                Refl -> case substValAtShiftAt (Succ Zero) (Succ Zero) xi motBody (leRefl (Succ Zero)) clXi of
                    Refl -> case substShiftDTm (Succ Zero) l (substValAt (Succ Zero) xi motBody) of
                        Refl -> Refl

substValTreeStepCod ::
    foreach (ihR :: DTm) (ihL :: DTm) (l :: DTm) (r :: DTm) (xi :: DVal) (motBody :: DTm) ->
    ClosedDTm ihR ->
    ClosedDTm ihL ->
    ClosedDTm l ->
    ClosedDTm r ->
    ClosedVal xi ->
    substVal
        (ihR : ihL : r : l : xi)
        (shiftDTm Zero (shiftDTm Zero (substDTm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody)))))
        :~: substDTm Zero (DFork l r) (substValAt (Succ Zero) xi motBody)
substValTreeStepCod ihR ihL l r xi motBody clIhR clIhL clL clR clXi =
    case substValShiftZero ihR (ihL : r : l : xi) (shiftDTm Zero (substDTm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody)))) clIhR of
        Refl -> case substValShiftZero ihL (r : l : xi) (substDTm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody))) clIhL of
            Refl -> case substValSubstZero (r : l : xi) (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody)) (ClosedValCons clR (ClosedValCons clL clXi)) of
                Refl -> case substValAtCons (Succ Zero) r (l : xi) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody)) clR of
                    Refl -> case substValAtShiftAt (Succ Zero) (Succ Zero) (l : xi) (shiftDTm (Succ Zero) motBody) (leRefl (Succ Zero)) (ClosedValCons clL clXi) of
                        Refl -> case substShiftDTm (Succ Zero) r (substValAt (Succ Zero) (l : xi) (shiftDTm (Succ Zero) motBody)) of
                            Refl -> case substValAtCons (Succ Zero) l xi (shiftDTm (Succ Zero) motBody) clL of
                                Refl -> case substValAtShiftAt (Succ Zero) (Succ Zero) xi motBody (leRefl (Succ Zero)) clXi of
                                    Refl -> case substShiftDTm (Succ Zero) l (substValAt (Succ Zero) xi motBody) of
                                        Refl -> Refl

lookupValSem ::
    LookupDCtx g x (MkDelta RRel ModeL) ty ->
    ValSem g xi ->
    SemResult g ty xi (substVal xi (DVar x))
lookupValSem (LDHere ty0) vs@(VSConsTermL _ v _ clV _ l1 sn rest) =
    case valSemValWrap rest of
        MkDValWrap xiRest ->
            case isL1NotType0 @RRel l1 of
                Refl ->
                    case l1TyWeaken @False Zero MInsZ l1 of
                        (l1W, _, _) ->
                            case sn1Close (allL0Depth ty0) ty0 xiRest Refl Refl (leRefl (allL0Depth ty0)) (valSemSync rest) l1 sn of
                                snC ->
                                    case substValShiftZero v xiRest ty0 clV of
                                        Refl ->
                                            SR_L1
                                                l1W
                                                ( sn1Unclose
                                                    (allL0Depth (shiftDTm Zero ty0))
                                                    (shiftDTm Zero ty0)
                                                    (v : xiRest)
                                                    Refl
                                                    Refl
                                                    (leRefl (allL0Depth (shiftDTm Zero ty0)))
                                                    (valSemSync vs)
                                                    l1W
                                                    snC
                                                )
lookupValSem (LDHere DType0) (VSConsL0Var _ _ _ _ l0TA _) = SR_Type0 l0TA
lookupValSem (LDThere ty0 lk) vs@(VSConsTermL _ v _ clV _ l1Head _ rest) =
    case isL1NotType0 l1Head of
        Refl -> liftThere vs v clV ty0 Refl Refl rest (lookupValSem lk rest)
lookupValSem (LDThere ty0 lk) vs@(VSConsTermP _ v _ clV _ rest) =
    liftThere vs v clV ty0 Refl Refl rest (lookupValSem lk rest)
lookupValSem (LDThere ty0 lk) vs@(VSConsL0Var _ tA clTA _ _ rest) =
    liftThere vs tA clTA ty0 Refl Refl rest (lookupValSem lk rest)

liftThere ::
    forall g0 g1 xi0 xi1 ty0 e b0.
    (ctxTyMask g1 ~ (b0 : ctxTyMask g0)) =>
    ValSem g1 xi1 ->
    foreach (v :: DTm) ->
    ClosedDTm v ->
    foreach (ty0' :: DTm) ->
    ty0' :~: ty0 ->
    xi1 :~: (v : xi0) ->
    ValSem g0 xi0 ->
    SemResult g0 ty0 xi0 e ->
    SemResult g1 (shiftDTm Zero ty0) xi1 e
liftThere vs v clV ty0' Refl Refl rest (SR_L1 l1 sn) =
    case valSemValWrap rest of
        MkDValWrap xiRest ->
            case l1TyWeaken Zero MInsZ l1 of
                (l1W, _, _) ->
                    case sn1Close (allL0Depth ty0') ty0' xiRest Refl Refl (leRefl (allL0Depth ty0')) (valSemSync rest) l1 sn of
                        snC ->
                            case substValShiftZero v xiRest ty0' clV of
                                Refl ->
                                    SR_L1
                                        l1W
                                        ( sn1Unclose
                                            (allL0Depth (shiftDTm Zero ty0'))
                                            (shiftDTm Zero ty0')
                                            (v : xiRest)
                                            Refl
                                            Refl
                                            (leRefl (allL0Depth (shiftDTm Zero ty0')))
                                            (valSemSync vs)
                                            l1W
                                            snC
                                        )
liftThere _ _ _ _ Refl Refl _ (SR_Type0 l0E) = SR_Type0 l0E
liftThere _ _ _ _ Refl Refl _ (SR_Type1 norm) = SR_Type1 norm

liftIndReds ::
    forall motBodyC a2C a3C a1 v.
    foreach (motBodyC' :: DTm) (a2C' :: DTm) (a3C' :: DTm) (a1' :: DTm) (v' :: DTm) ->
    motBodyC' :~: motBodyC ->
    a2C' :~: a2C ->
    a3C' :~: a3C ->
    a1' :~: a1 ->
    v' :~: v ->
    DHasType [MkDCtxEntry (MkDelta RRel ModeL) DNat] ModeL motBodyC DType0 ->
    IsL0Ty [False] motBodyC ->
    DHasType [] ModeL a2C (substDTm Zero DZero motBodyC) ->
    DHasType [MkDCtxEntry (MkDelta RRel ModeL) DNat] ModeL a3C (DPi (MkDelta RRel ModeL) motBodyC (NatStepCod motBodyC)) ->
    DHasType [] ModeL a1 DNat ->
    DReds [] ModeL a1 v ->
    SN0 [] (substDTm Zero v motBodyC) [] (DInd v a2C a3C (DPi (MkDelta RRel ModeL) DNat motBodyC)) ->
    SN0 [] (substDTm Zero a1 motBodyC) [] (DInd a1 a2C a3C (DPi (MkDelta RRel ModeL) DNat motBodyC))
liftIndReds _ _ _ _ _ Refl Refl Refl Refl Refl _ _ _ _ _ Rs_Refl snV = snV
liftIndReds motBodyC a2C a3C a1 v Refl Refl Refl Refl Refl dMotC l0MotC dA2C dA3C dA1 (Rs_Step mid rStep rest) snV =
    case preserveRed [] dA1 rStep of
        dMid ->
            case liftIndReds motBodyC a2C a3C mid v Refl Refl Refl Refl Refl dMotC l0MotC dA2C dA3C dMid rest snV of
                snMid ->
                    case redToDefEq [] rStep dA1 of
                        MkDDefEqExists _ eqStep ->
                            case natMotStepCo [] mid a1 motBodyC Refl Refl Refl Refl ModeLeRefl dMotC (E_Sym eqStep) dMid dA1 of
                                MkDDefEqExists coS eqMot ->
                                    case l0TySubstTerm Zero mid MInsZ l0MotC of
                                        (l0Mid, _) ->
                                            case l0TySubstTerm Zero a1 MInsZ l0MotC of
                                                (l0A1, _) ->
                                                    case substTypingZero [] mid Refl Refl (CT_Rel dMid) dMotC of
                                                        dTyMid ->
                                                            case substTypingZero [] a1 Refl Refl (CT_Rel dA1) dMotC of
                                                                dTyA1 ->
                                                                    case T_Ind mid motBodyC ModeLeRefl dMotC dMid dA2C dA3C of
                                                                        dIndMid ->
                                                                            case T_Ind a1 motBodyC ModeLeRefl dMotC dA1 dA2C dA3C of
                                                                                dIndA1 ->
                                                                                    case joinsSubst
                                                                                        Zero
                                                                                        mid
                                                                                        a1
                                                                                        ECInsZ
                                                                                        (typingParGrade dMotC)
                                                                                        (typingParGrade dMotC)
                                                                                        (joinsRefl motBodyC)
                                                                                        (CP_Rel (typingParGrade dMid))
                                                                                        (CP_Rel (typingParGrade dA1))
                                                                                        (CJ_Rel (joinsSym (redJoins [] a1 mid dA1 rStep))) of
                                                                                        jMot ->
                                                                                            case convSN0Closed
                                                                                                (tyDepth (substDTm Zero mid motBodyC))
                                                                                                (substDTm Zero mid motBodyC)
                                                                                                (substDTm Zero a1 motBodyC)
                                                                                                coS
                                                                                                Refl
                                                                                                Refl
                                                                                                Refl
                                                                                                (leRefl (tyDepth (substDTm Zero mid motBodyC)))
                                                                                                l0Mid
                                                                                                l0A1
                                                                                                dTyMid
                                                                                                dTyA1
                                                                                                dIndMid
                                                                                                eqMot
                                                                                                jMot
                                                                                                snMid of
                                                                                                snConv ->
                                                                                                    sn0ExpandClosed
                                                                                                        l0A1
                                                                                                        (Rs_Step (DConv (DInd mid a2C a3C (DPi (MkDelta RRel ModeL) DNat motBodyC)) coS) (R_Ind rStep dIndA1 dIndMid eqMot) Rs_Refl)
                                                                                                        snConv

liftTreeIndReds ::
    forall motBodyC bC sC t v.
    foreach (motBodyC' :: DTm) (bC' :: DTm) (sC' :: DTm) (t' :: DTm) (v' :: DTm) ->
    motBodyC' :~: motBodyC ->
    bC' :~: bC ->
    sC' :~: sC ->
    t' :~: t ->
    v' :~: v ->
    DHasType [MkDCtxEntry (MkDelta RRel ModeL) DTree] ModeL motBodyC DType0 ->
    IsL0Ty [False] motBodyC ->
    DHasType [] ModeL bC (substDTm Zero DLeaf motBodyC) ->
    DHasType [MkDCtxEntry (MkDelta RRel ModeL) DTree, MkDCtxEntry (MkDelta RRel ModeL) DTree] ModeL sC (treeStepTy motBodyC) ->
    DHasType [] ModeL t DTree ->
    DReds [] ModeL t v ->
    SN0 [] (substDTm Zero v motBodyC) [] (DTreeInd v bC sC (DPi (MkDelta RRel ModeL) DTree motBodyC)) ->
    SN0 [] (substDTm Zero t motBodyC) [] (DTreeInd t bC sC (DPi (MkDelta RRel ModeL) DTree motBodyC))
liftTreeIndReds _ _ _ _ _ Refl Refl Refl Refl Refl _ _ _ _ _ Rs_Refl snV = snV
liftTreeIndReds motBodyC bC sC t v Refl Refl Refl Refl Refl dMotC l0MotC dbC dsC dt (Rs_Step mid rStep rest) snV =
    case preserveRed [] dt rStep of
        dMid ->
            case liftTreeIndReds motBodyC bC sC mid v Refl Refl Refl Refl Refl dMotC l0MotC dbC dsC dMid rest snV of
                snMid ->
                    case redToDefEq [] rStep dt of
                        MkDDefEqExists _ eqStep ->
                            case treeMotStepCo [] mid t motBodyC Refl Refl Refl Refl ModeLeRefl dMotC (E_Sym eqStep) dMid dt of
                                MkDDefEqExists coS eqMot ->
                                    case l0TySubstTerm Zero mid MInsZ l0MotC of
                                        (l0Mid, _) ->
                                            case l0TySubstTerm Zero t MInsZ l0MotC of
                                                (l0T, _) ->
                                                    case substTypingZero [] mid Refl Refl (CT_Rel dMid) dMotC of
                                                        dTyMid ->
                                                            case substTypingZero [] t Refl Refl (CT_Rel dt) dMotC of
                                                                dTyT ->
                                                                    case T_TreeInd mid motBodyC ModeLeRefl dMotC dMid dbC dsC of
                                                                        dIndMid ->
                                                                            case T_TreeInd t motBodyC ModeLeRefl dMotC dt dbC dsC of
                                                                                dIndT ->
                                                                                    case joinsSubst
                                                                                        Zero
                                                                                        mid
                                                                                        t
                                                                                        ECInsZ
                                                                                        (typingParGrade dMotC)
                                                                                        (typingParGrade dMotC)
                                                                                        (joinsRefl motBodyC)
                                                                                        (CP_Rel (typingParGrade dMid))
                                                                                        (CP_Rel (typingParGrade dt))
                                                                                        (CJ_Rel (joinsSym (redJoins [] t mid dt rStep))) of
                                                                                        jMot ->
                                                                                            case convSN0Closed
                                                                                                (tyDepth (substDTm Zero mid motBodyC))
                                                                                                (substDTm Zero mid motBodyC)
                                                                                                (substDTm Zero t motBodyC)
                                                                                                coS
                                                                                                Refl
                                                                                                Refl
                                                                                                Refl
                                                                                                (leRefl (tyDepth (substDTm Zero mid motBodyC)))
                                                                                                l0Mid
                                                                                                l0T
                                                                                                dTyMid
                                                                                                dTyT
                                                                                                dIndMid
                                                                                                eqMot
                                                                                                jMot
                                                                                                snMid of
                                                                                                snConv ->
                                                                                                    sn0ExpandClosed
                                                                                                        l0T
                                                                                                        (Rs_Step (DConv (DTreeInd mid bC sC (DPi (MkDelta RRel ModeL) DTree motBodyC)) coS) (R_TreeInd rStep dIndT dIndMid eqMot) Rs_Refl)
                                                                                                        snConv

-- | Structural recursion for natural-number induction in the fundamental theorem.
runInd ::
    forall g xi motBody a2 a3 n.
    DHasType (MkDCtxEntry (MkDelta RRel ModeL) DNat : g) ModeL a3 (DPi (MkDelta RRel ModeL) motBody (NatStepCod motBody)) ->
    SNatComp n ->
    foreach (motBody' :: DTm) (a2' :: DTm) (a3' :: DTm) (n' :: DTm) ->
    motBody' :~: motBody ->
    a2' :~: a2 ->
    a3' :~: a3 ->
    n' :~: n ->
    ValSem g xi ->
    DHasType [MkDCtxEntry (MkDelta RRel ModeL) DNat] ModeL (substValAt (Succ Zero) xi motBody) DType0 ->
    IsL0Ty (False : ctxTyMask g) motBody ->
    IsL0Ty [False] (substValAt (Succ Zero) xi motBody) ->
    DHasType [] ModeL (substVal xi a2) (substDTm Zero DZero (substValAt (Succ Zero) xi motBody)) ->
    DHasType
        [MkDCtxEntry (MkDelta RRel ModeL) DNat]
        ModeL
        (substValAt (Succ Zero) xi a3)
        (DPi (MkDelta RRel ModeL) (substValAt (Succ Zero) xi motBody) (NatStepCod (substValAt (Succ Zero) xi motBody))) ->
    SN0 [] (substDTm Zero DZero (substValAt (Succ Zero) xi motBody)) [] (substVal xi a2) ->
    DHasType [] ModeL n DNat ->
    SN0 [] (substDTm Zero n (substValAt (Succ Zero) xi motBody)) [] (DInd n (substVal xi a2) (substValAt (Succ Zero) xi a3) (DPi (MkDelta RRel ModeL) DNat (substValAt (Succ Zero) xi motBody)))
runInd d3 (SNC_Run v w reds cv coSteps snVal) motBody a2 a3 n Refl Refl Refl Refl vs dMotC l0Mot l0MotC dA2C dA3C snBase dN =
    case valSemValWrap vs of
        MkDValWrap xi ->
            case preserveReds [] dN reds of
                dV ->
                    case preserveCoReds [] dV coSteps of
                        dW ->
                            case coStepsToDefEq [] coSteps dV of
                                MkDDefEqExists _ eqVW ->
                                    case natMotStepCo [] w v (substValAt (Succ Zero) xi motBody) Refl Refl Refl Refl ModeLeRefl dMotC (E_Sym eqVW) dW dV of
                                        MkDDefEqExists coWV eqMotWV ->
                                            case l0TySubstTerm Zero w MInsZ l0MotC of
                                                (l0W, _) ->
                                                    case l0TySubstTerm Zero v MInsZ l0MotC of
                                                        (l0V, _) ->
                                                            case substTypingZero [] w Refl Refl (CT_Rel dW) dMotC of
                                                                dTyW ->
                                                                    case substTypingZero [] v Refl Refl (CT_Rel dV) dMotC of
                                                                        dTyV ->
                                                                            case joinsSubst
                                                                                Zero
                                                                                w
                                                                                v
                                                                                ECInsZ
                                                                                (typingParGrade dMotC)
                                                                                (typingParGrade dMotC)
                                                                                (joinsRefl (substValAt (Succ Zero) xi motBody))
                                                                                (CP_Rel (typingParGrade dW))
                                                                                (CP_Rel (typingParGrade dV))
                                                                                (CJ_Rel (joinsSym (coRedsJoins [] v w dV coSteps))) of
                                                                                jWV ->
                                                                                    case T_Ind v (substValAt (Succ Zero) xi motBody) ModeLeRefl dMotC dV dA2C dA3C of
                                                                                        dIndV ->
                                                                                            case snVal of
                                                                                                SNV_Zero ->
                                                                                                    case T_Ind DZero (substValAt (Succ Zero) xi motBody) ModeLeRefl dMotC dW dA2C dA3C of
                                                                                                        dIndZ ->
                                                                                                            case convSN0Closed
                                                                                                                (tyDepth (substDTm Zero DZero (substValAt (Succ Zero) xi motBody)))
                                                                                                                (substDTm Zero DZero (substValAt (Succ Zero) xi motBody))
                                                                                                                (substDTm Zero v (substValAt (Succ Zero) xi motBody))
                                                                                                                coWV
                                                                                                                Refl
                                                                                                                Refl
                                                                                                                Refl
                                                                                                                (leRefl (tyDepth (substDTm Zero DZero (substValAt (Succ Zero) xi motBody))))
                                                                                                                l0W
                                                                                                                l0V
                                                                                                                dTyW
                                                                                                                dTyV
                                                                                                                dA2C
                                                                                                                eqMotWV
                                                                                                                jWV
                                                                                                                snBase of
                                                                                                                snConv ->
                                                                                                                    liftIndReds
                                                                                                                        (substValAt (Succ Zero) xi motBody)
                                                                                                                        (substVal xi a2)
                                                                                                                        (substValAt (Succ Zero) xi a3)
                                                                                                                        n
                                                                                                                        v
                                                                                                                        Refl
                                                                                                                        Refl
                                                                                                                        Refl
                                                                                                                        Refl
                                                                                                                        Refl
                                                                                                                        dMotC
                                                                                                                        l0MotC
                                                                                                                        dA2C
                                                                                                                        dA3C
                                                                                                                        dN
                                                                                                                        reds
                                                                                                                        ( sn0ExpandClosed
                                                                                                                            l0V
                                                                                                                            (Rs_Step (DConv (substVal xi a2) coWV) (R_IndZero cv coSteps dIndV dIndZ eqMotWV) Rs_Refl)
                                                                                                                            snConv
                                                                                                                        )
                                                                                                SNV_Succ snPred -> case dW of
                                                                                                    T_Succ dPred -> case termOfTyping dPred of
                                                                                                        MkDTmWrap predTm ->
                                                                                                            case closedDTmOf dPred of
                                                                                                                clPred ->
                                                                                                                    case runInd d3 snPred motBody a2 a3 predTm Refl Refl Refl Refl vs dMotC l0Mot l0MotC dA2C dA3C snBase dPred of
                                                                                                                        snIH ->
                                                                                                                            case T_Ind predTm (substValAt (Succ Zero) xi motBody) ModeLeRefl dMotC dPred dA2C dA3C of
                                                                                                                                dIndPred ->
                                                                                                                                    case closedDTmOf dIndPred of
                                                                                                                                        clIndPred ->
                                                                                                                                            case VSConsTermL RRel predTm DNat clPred dPred (L1Base L0Nat) (SN1Base (MkSNNat snPred)) vs of
                                                                                                                                                vs' ->
                                                                                                                                                    case semTyping d3 vs' of
                                                                                                                                                        SR_L1 _ (SN1Base (MkSNPiL _ _ (MkDTmWrap fBody) fReds fCv fCoSteps fFun)) ->
                                                                                                                                                            case substValConsOneEq predTm xi motBody clPred of
                                                                                                                                                                Refl -> case substValAtCons Zero predTm [] (substValAt (Succ Zero) xi motBody) clPred of
                                                                                                                                                                    Refl -> case substValAtNil (Succ Zero) (substValAt (Succ Zero) xi motBody) of
                                                                                                                                                                        Refl ->
                                                                                                                                                                            case sn0Unclose motBody (predTm : xi) Refl Refl (valSemSync vs') l0Mot snIH of
                                                                                                                                                                                snIHOpen ->
                                                                                                                                                                                    case fFun (DInd predTm (substVal xi a2) (substValAt (Succ Zero) xi a3) (DPi (MkDelta RRel ModeL) DNat (substValAt (Succ Zero) xi motBody))) clIndPred dIndPred snIHOpen of
                                                                                                                                                                                        snResOpen ->
                                                                                                                                                                                            case l0TyWeaken Zero MInsZ (fst (l0TySubstTerm Zero (DSucc (DVar Zero)) MInsZ (fst (l0TyWeaken (Succ Zero) (MInsS MInsZ) l0Mot)))) of
                                                                                                                                                                                                (l0NatStep, _) ->
                                                                                                                                                                                                    case sn0Close (shiftDTm Zero (substDTm Zero (DSucc (DVar Zero)) (shiftDTm (Succ Zero) motBody))) (DInd predTm (substVal xi a2) (substValAt (Succ Zero) xi a3) (DPi (MkDelta RRel ModeL) DNat (substValAt (Succ Zero) xi motBody)) : predTm : xi) Refl Refl (ESConsTerm (DInd predTm (substVal xi a2) (substValAt (Succ Zero) xi a3) (DPi (MkDelta RRel ModeL) DNat (substValAt (Succ Zero) xi motBody))) clIndPred (valSemSync vs')) l0NatStep snResOpen of
                                                                                                                                                                                                        snResC ->
                                                                                                                                                                                                            case substValNatStepCod (DInd predTm (substVal xi a2) (substValAt (Succ Zero) xi a3) (DPi (MkDelta RRel ModeL) DNat (substValAt (Succ Zero) xi motBody))) predTm xi motBody clIndPred clPred (valSemClosed vs) of
                                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                                    case substValAtCons Zero predTm xi a3 clPred of
                                                                                                                                                                                                                        Refl ->
                                                                                                                                                                                                                            case sn0ExpandClosed
                                                                                                                                                                                                                                l0W
                                                                                                                                                                                                                                ( redsTrans
                                                                                                                                                                                                                                    (redsApp (MkDelta RRel ModeL) (DInd predTm (substVal xi a2) (substValAt (Succ Zero) xi a3) (DPi (MkDelta RRel ModeL) DNat (substValAt (Succ Zero) xi motBody))) Refl Refl fReds)
                                                                                                                                                                                                                                    (Rs_Step (substDTm Zero (DInd predTm (substVal xi a2) (substValAt (Succ Zero) xi a3) (DPi (MkDelta RRel ModeL) DNat (substValAt (Succ Zero) xi motBody))) fBody) (R_AppAbs RRel ModeL (DInd predTm (substVal xi a2) (substValAt (Succ Zero) xi a3) (DPi (MkDelta RRel ModeL) DNat (substValAt (Succ Zero) xi motBody))) fBody fCv fCoSteps) Rs_Refl)
                                                                                                                                                                                                                                )
                                                                                                                                                                                                                                snResC of
                                                                                                                                                                                                                                snApp ->
                                                                                                                                                                                                                                    case T_Ind (DSucc predTm) (substValAt (Succ Zero) xi motBody) ModeLeRefl dMotC dW dA2C dA3C of
                                                                                                                                                                                                                                        dIndSucc ->
                                                                                                                                                                                                                                            case preserveABeta [] dIndSucc (AB_IndSucc predTm (substVal xi a2) (substValAt (Succ Zero) xi a3) dIndSucc) of
                                                                                                                                                                                                                                                dAppStep ->
                                                                                                                                                                                                                                                    case convSN0Closed
                                                                                                                                                                                                                                                        (tyDepth (substDTm Zero (DSucc predTm) (substValAt (Succ Zero) xi motBody)))
                                                                                                                                                                                                                                                        (substDTm Zero (DSucc predTm) (substValAt (Succ Zero) xi motBody))
                                                                                                                                                                                                                                                        (substDTm Zero v (substValAt (Succ Zero) xi motBody))
                                                                                                                                                                                                                                                        coWV
                                                                                                                                                                                                                                                        Refl
                                                                                                                                                                                                                                                        Refl
                                                                                                                                                                                                                                                        Refl
                                                                                                                                                                                                                                                        (leRefl (tyDepth (substDTm Zero (DSucc predTm) (substValAt (Succ Zero) xi motBody))))
                                                                                                                                                                                                                                                        l0W
                                                                                                                                                                                                                                                        l0V
                                                                                                                                                                                                                                                        dTyW
                                                                                                                                                                                                                                                        dTyV
                                                                                                                                                                                                                                                        dAppStep
                                                                                                                                                                                                                                                        eqMotWV
                                                                                                                                                                                                                                                        jWV
                                                                                                                                                                                                                                                        snApp of
                                                                                                                                                                                                                                                        snConv ->
                                                                                                                                                                                                                                                            liftIndReds
                                                                                                                                                                                                                                                                (substValAt (Succ Zero) xi motBody)
                                                                                                                                                                                                                                                                (substVal xi a2)
                                                                                                                                                                                                                                                                (substValAt (Succ Zero) xi a3)
                                                                                                                                                                                                                                                                n
                                                                                                                                                                                                                                                                v
                                                                                                                                                                                                                                                                Refl
                                                                                                                                                                                                                                                                Refl
                                                                                                                                                                                                                                                                Refl
                                                                                                                                                                                                                                                                Refl
                                                                                                                                                                                                                                                                Refl
                                                                                                                                                                                                                                                                dMotC
                                                                                                                                                                                                                                                                l0MotC
                                                                                                                                                                                                                                                                dA2C
                                                                                                                                                                                                                                                                dA3C
                                                                                                                                                                                                                                                                dN
                                                                                                                                                                                                                                                                reds
                                                                                                                                                                                                                                                                ( sn0ExpandClosed
                                                                                                                                                                                                                                                                    l0V
                                                                                                                                                                                                                                                                    (Rs_Step (DConv (DApp (substDTm Zero predTm (substValAt (Succ Zero) xi a3)) (MkDelta RRel ModeL) (DInd predTm (substVal xi a2) (substValAt (Succ Zero) xi a3) (DPi (MkDelta RRel ModeL) DNat (substValAt (Succ Zero) xi motBody)))) coWV) (R_IndSucc predTm (substVal xi a2) (substValAt (Succ Zero) xi a3) cv coSteps dIndV dIndSucc eqMotWV) Rs_Refl)
                                                                                                                                                                                                                                                                    snConv
                                                                                                                                                                                                                                                                )
  where
    fst :: Tuple2 x y -> x
    fst (x, _) = x

-- | Structural branching recursion for binary-tree induction in the fundamental theorem.
runTreeInd ::
    forall g xi motBody b step t.
    DHasType (MkDCtxEntry (MkDelta RRel ModeL) DTree : MkDCtxEntry (MkDelta RRel ModeL) DTree : g) ModeL step (treeStepTy motBody) ->
    STreeComp t ->
    foreach (motBody' :: DTm) (b' :: DTm) (step' :: DTm) (t' :: DTm) ->
    motBody' :~: motBody ->
    b' :~: b ->
    step' :~: step ->
    t' :~: t ->
    ValSem g xi ->
    DHasType [MkDCtxEntry (MkDelta RRel ModeL) DTree] ModeL (substValAt (Succ Zero) xi motBody) DType0 ->
    IsL0Ty (False : ctxTyMask g) motBody ->
    IsL0Ty [False] (substValAt (Succ Zero) xi motBody) ->
    DHasType [] ModeL (substVal xi b) (substDTm Zero DLeaf (substValAt (Succ Zero) xi motBody)) ->
    DHasType
        [MkDCtxEntry (MkDelta RRel ModeL) DTree, MkDCtxEntry (MkDelta RRel ModeL) DTree]
        ModeL
        (substValAt (Succ (Succ Zero)) xi step)
        (treeStepTy (substValAt (Succ Zero) xi motBody)) ->
    SN0 [] (substDTm Zero DLeaf (substValAt (Succ Zero) xi motBody)) [] (substVal xi b) ->
    DHasType [] ModeL t DTree ->
    SN0 [] (substDTm Zero t (substValAt (Succ Zero) xi motBody)) [] (DTreeInd t (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody)))
runTreeInd ds (STC_Run v w reds cv coSteps snVal) motBody b step t Refl Refl Refl Refl vs dMotC l0Mot l0MotC dbC dsC snBase dT =
    case valSemValWrap vs of
        MkDValWrap xi ->
            case preserveReds [] dT reds of
                dV ->
                    case preserveCoReds [] dV coSteps of
                        dW ->
                            case coStepsToDefEq [] coSteps dV of
                                MkDDefEqExists _ eqVW ->
                                    case treeMotStepCo [] w v (substValAt (Succ Zero) xi motBody) Refl Refl Refl Refl ModeLeRefl dMotC (E_Sym eqVW) dW dV of
                                        MkDDefEqExists coWV eqMotWV ->
                                            case l0TySubstTerm Zero w MInsZ l0MotC of
                                                (l0W, _) ->
                                                    case l0TySubstTerm Zero v MInsZ l0MotC of
                                                        (l0V, _) ->
                                                            case substTypingZero [] w Refl Refl (CT_Rel dW) dMotC of
                                                                dTyW ->
                                                                    case substTypingZero [] v Refl Refl (CT_Rel dV) dMotC of
                                                                        dTyV ->
                                                                            case joinsSubst
                                                                                Zero
                                                                                w
                                                                                v
                                                                                ECInsZ
                                                                                (typingParGrade dMotC)
                                                                                (typingParGrade dMotC)
                                                                                (joinsRefl (substValAt (Succ Zero) xi motBody))
                                                                                (CP_Rel (typingParGrade dW))
                                                                                (CP_Rel (typingParGrade dV))
                                                                                (CJ_Rel (joinsSym (coRedsJoins [] v w dV coSteps))) of
                                                                                jWV ->
                                                                                    case T_TreeInd v (substValAt (Succ Zero) xi motBody) ModeLeRefl dMotC dV dbC dsC of
                                                                                        dIndV ->
                                                                                            case snVal of
                                                                                                STV_Leaf ->
                                                                                                    case T_TreeInd DLeaf (substValAt (Succ Zero) xi motBody) ModeLeRefl dMotC dW dbC dsC of
                                                                                                        dIndL ->
                                                                                                            case convSN0Closed
                                                                                                                (tyDepth (substDTm Zero DLeaf (substValAt (Succ Zero) xi motBody)))
                                                                                                                (substDTm Zero DLeaf (substValAt (Succ Zero) xi motBody))
                                                                                                                (substDTm Zero v (substValAt (Succ Zero) xi motBody))
                                                                                                                coWV
                                                                                                                Refl
                                                                                                                Refl
                                                                                                                Refl
                                                                                                                (leRefl (tyDepth (substDTm Zero DLeaf (substValAt (Succ Zero) xi motBody))))
                                                                                                                l0W
                                                                                                                l0V
                                                                                                                dTyW
                                                                                                                dTyV
                                                                                                                dbC
                                                                                                                eqMotWV
                                                                                                                jWV
                                                                                                                snBase of
                                                                                                                snConv ->
                                                                                                                    liftTreeIndReds
                                                                                                                        (substValAt (Succ Zero) xi motBody)
                                                                                                                        (substVal xi b)
                                                                                                                        (substValAt (Succ (Succ Zero)) xi step)
                                                                                                                        t
                                                                                                                        v
                                                                                                                        Refl
                                                                                                                        Refl
                                                                                                                        Refl
                                                                                                                        Refl
                                                                                                                        Refl
                                                                                                                        dMotC
                                                                                                                        l0MotC
                                                                                                                        dbC
                                                                                                                        dsC
                                                                                                                        dT
                                                                                                                        reds
                                                                                                                        ( sn0ExpandClosed
                                                                                                                            l0V
                                                                                                                            (Rs_Step (DConv (substVal xi b) coWV) (R_TreeIndLeaf cv coSteps dIndV dIndL eqMotWV) Rs_Refl)
                                                                                                                            snConv
                                                                                                                        )
                                                                                                STV_Fork snL snR -> case dW of
                                                                                                    T_Fork dL dR -> case termOfTyping dL of
                                                                                                        MkDTmWrap lTm -> case termOfTyping dR of
                                                                                                            MkDTmWrap rTm ->
                                                                                                                case closedDTmOf dL of
                                                                                                                    clL -> case closedDTmOf dR of
                                                                                                                        clR ->
                                                                                                                            case runTreeInd ds snL motBody b step lTm Refl Refl Refl Refl vs dMotC l0Mot l0MotC dbC dsC snBase dL of
                                                                                                                                snIHL ->
                                                                                                                                    case runTreeInd ds snR motBody b step rTm Refl Refl Refl Refl vs dMotC l0Mot l0MotC dbC dsC snBase dR of
                                                                                                                                        snIHR ->
                                                                                                                                            case T_TreeInd lTm (substValAt (Succ Zero) xi motBody) ModeLeRefl dMotC dL dbC dsC of
                                                                                                                                                dIndL ->
                                                                                                                                                    case T_TreeInd rTm (substValAt (Succ Zero) xi motBody) ModeLeRefl dMotC dR dbC dsC of
                                                                                                                                                        dIndR ->
                                                                                                                                                            case closedDTmOf dIndL of
                                                                                                                                                                clIndL -> case closedDTmOf dIndR of
                                                                                                                                                                    clIndR ->
                                                                                                                                                                        case VSConsTermL RRel rTm DTree clR dR (L1Base L0Tree) (SN1Base (MkSTreeWrap snR)) (VSConsTermL RRel lTm DTree clL dL (L1Base L0Tree) (SN1Base (MkSTreeWrap snL)) vs) of
                                                                                                                                                                            vs2 ->
                                                                                                                                                                                case semTyping ds vs2 of
                                                                                                                                                                                    SR_L1 _ (SN1Base (MkSNPiL _ _ (MkDTmWrap f1Body) f1Reds f1Cv f1CoSteps f1Fun)) ->
                                                                                                                                                                                        case substValTreeStepDomL lTm rTm xi motBody clL clR of
                                                                                                                                                                                            Refl ->
                                                                                                                                                                                                case l0TyWeaken Zero MInsZ l0Mot of
                                                                                                                                                                                                    (l0DomL, _) ->
                                                                                                                                                                                                        case sn0Unclose (shiftDTm Zero motBody) (rTm : lTm : xi) Refl Refl (valSemSync vs2) l0DomL snIHL of
                                                                                                                                                                                                            snIHLOpen ->
                                                                                                                                                                                                                case f1Fun (DTreeInd lTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody))) clIndL dIndL snIHLOpen of
                                                                                                                                                                                                                    MkSNPiL _ _ (MkDTmWrap f2Body) f2Reds f2Cv f2CoSteps f2Fun ->
                                                                                                                                                                                                                        case substValTreeStepDomR (DTreeInd lTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody))) lTm rTm xi motBody clIndL clL clR (valSemClosed vs) of
                                                                                                                                                                                                                            Refl ->
                                                                                                                                                                                                                                case l0TyWeaken Zero MInsZ (fst (l0TyWeaken (Succ Zero) (MInsS MInsZ) l0Mot)) of
                                                                                                                                                                                                                                    (l0DomR, _) ->
                                                                                                                                                                                                                                        case ESConsTerm (DTreeInd lTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody))) clIndL (valSemSync vs2) of
                                                                                                                                                                                                                                            es3 ->
                                                                                                                                                                                                                                                case sn0Unclose (shiftDTm Zero (shiftDTm (Succ Zero) motBody)) (DTreeInd lTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody)) : rTm : lTm : xi) Refl Refl es3 l0DomR snIHR of
                                                                                                                                                                                                                                                    snIHROpen ->
                                                                                                                                                                                                                                                        case f2Fun (DTreeInd rTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody))) clIndR dIndR snIHROpen of
                                                                                                                                                                                                                                                            snResOpen ->
                                                                                                                                                                                                                                                                case l0TyWeaken Zero MInsZ (fst (l0TyWeaken Zero MInsZ (fst (l0TySubstTerm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) MInsZ (fst (l0TyWeaken (Succ Zero) (MInsS MInsZ) (fst (l0TyWeaken (Succ Zero) (MInsS MInsZ) l0Mot)))))))) of
                                                                                                                                                                                                                                                                    (l0TreeCod, _) ->
                                                                                                                                                                                                                                                                        case sn0Close
                                                                                                                                                                                                                                                                            (shiftDTm Zero (shiftDTm Zero (substDTm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody)))))
                                                                                                                                                                                                                                                                            (DTreeInd rTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody)) : DTreeInd lTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody)) : rTm : lTm : xi)
                                                                                                                                                                                                                                                                            Refl
                                                                                                                                                                                                                                                                            Refl
                                                                                                                                                                                                                                                                            (ESConsTerm (DTreeInd rTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody))) clIndR es3)
                                                                                                                                                                                                                                                                            l0TreeCod
                                                                                                                                                                                                                                                                            snResOpen of
                                                                                                                                                                                                                                                                            snResC ->
                                                                                                                                                                                                                                                                                case substValTreeStepCod (DTreeInd rTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody))) (DTreeInd lTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody))) lTm rTm xi motBody clIndR clIndL clL clR (valSemClosed vs) of
                                                                                                                                                                                                                                                                                    Refl ->
                                                                                                                                                                                                                                                                                        case substValAtCons2 lTm rTm xi step clL clR of
                                                                                                                                                                                                                                                                                            Refl ->
                                                                                                                                                                                                                                                                                                case redsTrans
                                                                                                                                                                                                                                                                                                    ( redsApp
                                                                                                                                                                                                                                                                                                        (MkDelta RRel ModeL)
                                                                                                                                                                                                                                                                                                        (DTreeInd rTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody)))
                                                                                                                                                                                                                                                                                                        Refl
                                                                                                                                                                                                                                                                                                        Refl
                                                                                                                                                                                                                                                                                                        ( redsTrans
                                                                                                                                                                                                                                                                                                            (redsApp (MkDelta RRel ModeL) (DTreeInd lTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody))) Refl Refl f1Reds)
                                                                                                                                                                                                                                                                                                            (Rs_Step (substDTm Zero (DTreeInd lTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody))) f1Body) (R_AppAbs RRel ModeL (DTreeInd lTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody))) f1Body f1Cv f1CoSteps) f2Reds)
                                                                                                                                                                                                                                                                                                        )
                                                                                                                                                                                                                                                                                                    )
                                                                                                                                                                                                                                                                                                    (Rs_Step (substDTm Zero (DTreeInd rTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody))) f2Body) (R_AppAbs RRel ModeL (DTreeInd rTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody))) f2Body f2Cv f2CoSteps) Rs_Refl) of
                                                                                                                                                                                                                                                                                                    appReds ->
                                                                                                                                                                                                                                                                                                        case sn0ExpandClosed l0W appReds snResC of
                                                                                                                                                                                                                                                                                                            snApp ->
                                                                                                                                                                                                                                                                                                                case T_TreeInd (DFork lTm rTm) (substValAt (Succ Zero) xi motBody) ModeLeRefl dMotC dW dbC dsC of
                                                                                                                                                                                                                                                                                                                    dIndFork ->
                                                                                                                                                                                                                                                                                                                        case preserveABeta [] dIndFork (AB_TreeIndFork lTm rTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) dIndFork) of
                                                                                                                                                                                                                                                                                                                            dAppStep ->
                                                                                                                                                                                                                                                                                                                                case convSN0Closed
                                                                                                                                                                                                                                                                                                                                    (tyDepth (substDTm Zero (DFork lTm rTm) (substValAt (Succ Zero) xi motBody)))
                                                                                                                                                                                                                                                                                                                                    (substDTm Zero (DFork lTm rTm) (substValAt (Succ Zero) xi motBody))
                                                                                                                                                                                                                                                                                                                                    (substDTm Zero v (substValAt (Succ Zero) xi motBody))
                                                                                                                                                                                                                                                                                                                                    coWV
                                                                                                                                                                                                                                                                                                                                    Refl
                                                                                                                                                                                                                                                                                                                                    Refl
                                                                                                                                                                                                                                                                                                                                    Refl
                                                                                                                                                                                                                                                                                                                                    (leRefl (tyDepth (substDTm Zero (DFork lTm rTm) (substValAt (Succ Zero) xi motBody))))
                                                                                                                                                                                                                                                                                                                                    l0W
                                                                                                                                                                                                                                                                                                                                    l0V
                                                                                                                                                                                                                                                                                                                                    dTyW
                                                                                                                                                                                                                                                                                                                                    dTyV
                                                                                                                                                                                                                                                                                                                                    dAppStep
                                                                                                                                                                                                                                                                                                                                    eqMotWV
                                                                                                                                                                                                                                                                                                                                    jWV
                                                                                                                                                                                                                                                                                                                                    snApp of
                                                                                                                                                                                                                                                                                                                                    snConv ->
                                                                                                                                                                                                                                                                                                                                        liftTreeIndReds
                                                                                                                                                                                                                                                                                                                                            (substValAt (Succ Zero) xi motBody)
                                                                                                                                                                                                                                                                                                                                            (substVal xi b)
                                                                                                                                                                                                                                                                                                                                            (substValAt (Succ (Succ Zero)) xi step)
                                                                                                                                                                                                                                                                                                                                            t
                                                                                                                                                                                                                                                                                                                                            v
                                                                                                                                                                                                                                                                                                                                            Refl
                                                                                                                                                                                                                                                                                                                                            Refl
                                                                                                                                                                                                                                                                                                                                            Refl
                                                                                                                                                                                                                                                                                                                                            Refl
                                                                                                                                                                                                                                                                                                                                            Refl
                                                                                                                                                                                                                                                                                                                                            dMotC
                                                                                                                                                                                                                                                                                                                                            l0MotC
                                                                                                                                                                                                                                                                                                                                            dbC
                                                                                                                                                                                                                                                                                                                                            dsC
                                                                                                                                                                                                                                                                                                                                            dT
                                                                                                                                                                                                                                                                                                                                            reds
                                                                                                                                                                                                                                                                                                                                            ( sn0ExpandClosed
                                                                                                                                                                                                                                                                                                                                                l0V
                                                                                                                                                                                                                                                                                                                                                (Rs_Step (DConv (DApp (DApp (substDTm2 lTm rTm (substValAt (Succ (Succ Zero)) xi step)) (MkDelta RRel ModeL) (DTreeInd lTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody)))) (MkDelta RRel ModeL) (DTreeInd rTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ Zero) xi motBody)))) coWV) (R_TreeIndFork lTm rTm (substVal xi b) (substValAt (Succ (Succ Zero)) xi step) cv coSteps dIndV dIndFork eqMotWV) Rs_Refl)
                                                                                                                                                                                                                                                                                                                                                snConv
                                                                                                                                                                                                                                                                                                                                            )
  where
    fst :: Tuple2 x y -> x
    fst (x, _) = x

-- | Fundamental theorem for logical typing (ICFP 2023, Theorem 4.14, typing half).
semTyping ::
    DHasType g ModeL a ty ->
    ValSem g xi ->
    SemResult g ty xi (substVal xi a)
semTyping (T_Var _ ModeLeRefl _ lk) vs = lookupValSem lk vs
semTyping (T_Type0 _) _ = SR_Type1 (MkDNormalizes DType0 Rs_Refl (CV_Val V_Type0))
semTyping (T_Void _) _ = SR_Type0 L0Void
semTyping (T_Nat _) _ = SR_Type0 L0Nat
semTyping (T_Tree _) _ = SR_Type0 L0Tree
semTyping (T_Eq _ _ _) _ = SR_Type0 L0Eq
semTyping (T_PiL0 _ ModeL a (DomL0 dA) dCod) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g ->
            case semTyping dA vs of
                SR_Type0 l0A ->
                    case isL1NotType0 @RRel (L1Base (l0TySpecialForm g dA)) of
                        Refl ->
                            case l0TySubstValEnvAny (MPCons False MPNil) (valSemSync vs) (l0TySpecialForm (MkDCtxEntry (MkDelta RRel ModeL) a : g) dCod) of
                                l0B -> SR_Type0 (L0PiL l0A l0B)
                SR_L1 l1 _ -> case l1 of
                    L1Base l0 -> case l0 of {}
semTyping (T_PiL0 _ ModeP a (DomP _) dCod) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g ->
            case l0TySubstValEnvAny (MPCons False MPNil) (valSemSync vs) (l0TySpecialForm (MkDCtxEntry (MkDelta RRel ModeP) a : g) dCod) of
                l0B -> SR_Type0 (L0PiP l0B)
semTyping (T_Abs r0 m0 a tyPi body) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case termOfTyping body of
                MkDTmWrap bodyTm -> case typeOfTyping body of
                    MkDTmWrap bTy -> case ctxTyMaskMeetRel g of
                        Refl -> case tyPi of
                            IsTyPoly (PolyBase dPi@(T_PiL0 _ _ _ _ _)) ->
                                case l0TySpecialForm (meetCtxRel g) dPi of
                                    l0Pi@(L0PiL l0A l0B) ->
                                        SR_L1
                                            (L1Base l0Pi)
                                            ( SN1Base
                                                ( MkSNPiL
                                                    (MkDTmWrap (DAbs (MkDelta r0 ModeL) (substVal xi a) (substValAt (Succ Zero) xi bodyTm)))
                                                    (MkDTmWrap (substVal xi a))
                                                    (MkDTmWrap (substValAt (Succ Zero) xi bodyTm))
                                                    Rs_Refl
                                                    (CV_Val V_Abs)
                                                    CRs_Refl
                                                    ( \arg clArg dArg snArg ->
                                                        case isL1NotType0 @r0 (L1Base l0A) of
                                                            Refl ->
                                                                case semTyping body (VSConsTermL r0 arg a clArg dArg (L1Base l0A) (SN1Base snArg) vs) of
                                                                    SR_L1 _ (SN1Base snB) -> case substValAtCons Zero arg xi bodyTm clArg of
                                                                        Refl -> snB
                                                                    SR_L1 _ (SN1AllL0 _ _ _ _ _ _) -> case l0B of {}
                                                                    SR_Type0 _ -> case l0B of {}
                                                                    SR_Type1 _ -> case l0B of {}
                                                    )
                                                )
                                            )
                                    l0Pi@(L0PiP l0B) ->
                                        SR_L1
                                            (L1Base l0Pi)
                                            ( SN1Base
                                                ( MkSNPiP
                                                    (MkDTmWrap (DAbs (MkDelta r0 ModeP) (substVal xi a) (substValAt (Succ Zero) xi bodyTm)))
                                                    (MkDTmWrap (substVal xi a))
                                                    (MkDTmWrap (substValAt (Succ Zero) xi bodyTm))
                                                    Rs_Refl
                                                    (CV_Val V_Abs)
                                                    CRs_Refl
                                                    ( \arg clArg dArg ->
                                                        case semTyping body (VSConsTermP r0 arg a clArg dArg vs) of
                                                            SR_L1 _ (SN1Base snB) -> case substValAtCons Zero arg xi bodyTm clArg of
                                                                Refl -> snB
                                                            SR_L1 _ (SN1AllL0 _ _ _ _ _ _) -> case l0B of {}
                                                            SR_Type0 _ -> case l0B of {}
                                                            SR_Type1 _ -> case l0B of {}
                                                    )
                                                )
                                            )
semTyping (T_App r0 m0 arg bTy df dx) vs =
    case valSemValWrap vs of
        MkDValWrap xi ->
            case semTyping df vs of
                SR_L1 (L1Base l0Pi) (SN1Base snF) ->
                    case l0Pi of
                        L0PiL l0A l0B -> case snF of
                            MkSNPiL _ _ (MkDTmWrap fBody) fReds fCv fCoSteps fFun ->
                                case dx of
                                    CT_Rel dA ->
                                        case typeOfTyping dA of
                                            MkDTmWrap aTy' ->
                                                case substValTyping arg aTy' Refl Refl (valSemTyped vs) dA of
                                                    dArgC -> case semTyping dA vs of
                                                        SR_L1 _ (SN1Base snArg) ->
                                                            case closedDTmOf dArgC of
                                                                clArgC ->
                                                                    case fFun (substVal xi arg) clArgC dArgC snArg of
                                                                        snResOpen ->
                                                                            case sn0Close bTy (substVal xi arg : xi) Refl Refl (ESConsTerm (substVal xi arg) clArgC (valSemSync vs)) l0B snResOpen of
                                                                                snResC ->
                                                                                    case substValSubstZeroCons arg xi bTy clArgC (valSemClosed vs) of
                                                                                        Refl ->
                                                                                            case l0TySubstTerm Zero arg MInsZ l0B of
                                                                                                (l0BSub, _) ->
                                                                                                    case l0TySubstValEnvAny MPNil (valSemSync vs) l0BSub of
                                                                                                        l0BSubC ->
                                                                                                            case sn0ExpandClosed
                                                                                                                l0BSubC
                                                                                                                ( redsTrans
                                                                                                                    (redsApp (MkDelta r0 ModeL) (substVal xi arg) Refl Refl fReds)
                                                                                                                    (Rs_Step (substDTm Zero (substVal xi arg) fBody) (R_AppAbs r0 ModeL (substVal xi arg) fBody fCv fCoSteps) Rs_Refl)
                                                                                                                )
                                                                                                                snResC of
                                                                                                                snAppC ->
                                                                                                                    SR_L1
                                                                                                                        (L1Base l0BSub)
                                                                                                                        (SN1Base (sn0Unclose (substDTm Zero arg bTy) xi Refl Refl (valSemSync vs) l0BSub snAppC))
                                                        SR_L1 _ (SN1AllL0 _ _ _ _ _ _) -> case l0A of {}
                                                        SR_Type0 _ -> case l0A of {}
                                                        SR_Type1 _ -> case l0A of {}
                                    CT_Irrel dA ->
                                        case valSemCtxWrap vs of
                                            MkDCtxWrap g -> case ctxTyMaskMeetRel g of
                                                Refl ->
                                                    case typeOfTyping dA of
                                                        MkDTmWrap aTy' ->
                                                            case substValTyping arg aTy' Refl Refl (valSemTyped (valSemMeetRel vs)) dA of
                                                                dArgC -> case semTyping dA (valSemMeetRel vs) of
                                                                    SR_L1 _ (SN1Base snArg) ->
                                                                        case closedDTmOf dArgC of
                                                                            clArgC ->
                                                                                case fFun (substVal xi arg) clArgC dArgC snArg of
                                                                                    snResOpen ->
                                                                                        case sn0Close bTy (substVal xi arg : xi) Refl Refl (ESConsTerm (substVal xi arg) clArgC (valSemSync vs)) l0B snResOpen of
                                                                                            snResC ->
                                                                                                case substValSubstZeroCons arg xi bTy clArgC (valSemClosed vs) of
                                                                                                    Refl ->
                                                                                                        case l0TySubstTerm Zero arg MInsZ l0B of
                                                                                                            (l0BSub, _) ->
                                                                                                                case l0TySubstValEnvAny MPNil (valSemSync vs) l0BSub of
                                                                                                                    l0BSubC ->
                                                                                                                        case sn0ExpandClosed
                                                                                                                            l0BSubC
                                                                                                                            ( redsTrans
                                                                                                                                (redsApp (MkDelta r0 ModeL) (substVal xi arg) Refl Refl fReds)
                                                                                                                                (Rs_Step (substDTm Zero (substVal xi arg) fBody) (R_AppAbs r0 ModeL (substVal xi arg) fBody fCv fCoSteps) Rs_Refl)
                                                                                                                            )
                                                                                                                            snResC of
                                                                                                                            snAppC ->
                                                                                                                                SR_L1
                                                                                                                                    (L1Base l0BSub)
                                                                                                                                    (SN1Base (sn0Unclose (substDTm Zero arg bTy) xi Refl Refl (valSemSync vs) l0BSub snAppC))
                                                                    SR_L1 _ (SN1AllL0 _ _ _ _ _ _) -> case l0A of {}
                                                                    SR_Type0 _ -> case l0A of {}
                                                                    SR_Type1 _ -> case l0A of {}
                        L0PiP l0B -> case snF of
                            MkSNPiP _ _ (MkDTmWrap fBody) fReds fCv fCoSteps fFun ->
                                case semArgP dx vs of
                                    dArgC ->
                                        case closedDTmOf dArgC of
                                            clArgC ->
                                                case fFun (substVal xi arg) clArgC dArgC of
                                                    snResOpen ->
                                                        case sn0Close bTy (substVal xi arg : xi) Refl Refl (ESConsTerm (substVal xi arg) clArgC (valSemSync vs)) l0B snResOpen of
                                                            snResC ->
                                                                case substValSubstZeroCons arg xi bTy clArgC (valSemClosed vs) of
                                                                    Refl ->
                                                                        case l0TySubstTerm Zero arg MInsZ l0B of
                                                                            (l0BSub, _) ->
                                                                                case l0TySubstValEnvAny MPNil (valSemSync vs) l0BSub of
                                                                                    l0BSubC ->
                                                                                        case sn0ExpandClosed
                                                                                            l0BSubC
                                                                                            ( redsTrans
                                                                                                (redsApp (MkDelta r0 ModeP) (substVal xi arg) Refl Refl fReds)
                                                                                                (Rs_Step (substDTm Zero (substVal xi arg) fBody) (R_AppAbs r0 ModeP (substVal xi arg) fBody fCv fCoSteps) Rs_Refl)
                                                                                            )
                                                                                            snResC of
                                                                                            snAppC ->
                                                                                                SR_L1
                                                                                                    (L1Base l0BSub)
                                                                                                    (SN1Base (sn0Unclose (substDTm Zero arg bTy) xi Refl Refl (valSemSync vs) l0BSub snAppC))
  where
    semArgP ::
        forall g1 xi1 r1 a1 aTy1.
        DCHasType g1 (MkDelta r1 ModeP) a1 aTy1 ->
        ValSem g1 xi1 ->
        DHasType [] ModeP (substVal xi1 a1) (substVal xi1 aTy1)
    semArgP (CT_Rel dA) vs0 = case termOfTyping dA of
        MkDTmWrap a1' -> case typeOfTyping dA of
            MkDTmWrap aTy1' -> substValTyping a1' aTy1' Refl Refl (valSemTyped vs0) dA
    semArgP (CT_Irrel dA) vs0 = case termOfTyping dA of
        MkDTmWrap a1' -> case typeOfTyping dA of
            MkDTmWrap aTy1' -> substValTyping a1' aTy1' Refl Refl (valSemTyped (valSemMeetRel vs0)) dA
semTyping d@(T_AllL0 _) vs =
    case valSemValWrap vs of
        MkDValWrap xi -> case termOfTyping d of
            MkDTmWrap (DAllL0 b) -> SR_Type1 (MkDNormalizes (DAllL0 (substValAt (Succ Zero) xi b)) Rs_Refl (CV_Val V_AllL0))
semTyping (T_TLamL0 tyB body) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case termOfTyping body of
                MkDTmWrap bodyTm -> case ctxTyMaskMeetRel g of
                    Refl -> case l1TySpecialForm (MkDCtxEntry (MkDelta RRel ModeL) DType0 : meetCtxRel g) tyB of
                        l1B ->
                            SR_L1
                                (L1AllL0 l1B)
                                ( SN1AllL0
                                    (MkDTmWrap (DTLamL0 (substValAt (Succ Zero) xi bodyTm)))
                                    (MkDTmWrap (substValAt (Succ Zero) xi bodyTm))
                                    Rs_Refl
                                    (CV_Val V_TLamL0)
                                    CRs_Refl
                                    ( \tA clTA dTA l0TA ->
                                        case semTyping body (VSConsL0Var RIrrel tA clTA dTA l0TA vs) of
                                            SR_L1 _ snB -> case substValAtCons Zero tA xi bodyTm clTA of
                                                Refl -> snB
                                            SR_Type0 _ -> case l1B of
                                                L1Base l0 -> case l0 of {}
                                            SR_Type1 _ -> case l1B of
                                                L1Base l0 -> case l0 of {}
                                    )
                                )
semTyping (T_TAppL0 tA bTy df dtA) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi ->
                case semTyping df vs of
                    SR_L1 (L1AllL0 l1B) (SN1AllL0 _ (MkDTmWrap fBody) fReds fCv fCoSteps fFun) ->
                        case semTyping dtA (valSemMeetRel vs) of
                            SR_L1 l1 _ -> case l1 of
                                L1Base l0 -> case l0 of {}
                            SR_Type0 l0TA ->
                                case substValTyping tA DType0 Refl Refl (valSemTyped (valSemMeetRel vs)) dtA of
                                    dtAC ->
                                        case closedDTmOf dtAC of
                                            clTAC ->
                                                case fFun (substVal xi tA) clTAC dtAC l0TA of
                                                    snResOpen ->
                                                        case sn1Close (allL0Depth bTy) bTy (substVal xi tA : xi) Refl Refl (leRefl (allL0Depth bTy)) (ESConsL0 (substVal xi tA) clTAC l0TA (valSemSync vs)) l1B snResOpen of
                                                            snResC ->
                                                                case substValSubstZeroCons tA xi bTy clTAC (valSemClosed vs) of
                                                                    Refl -> case ctxTyMaskMeetRel g of
                                                                        Refl ->
                                                                            case l1TySubstL0 Zero tA MInsZ (l0TySpecialForm (meetCtxRel g) dtA) l1B of
                                                                                (l1BSub, _) ->
                                                                                    case l1TySubstValEnvAny MPNil (valSemSync vs) l1BSub of
                                                                                        (l1BSubC, _) ->
                                                                                            case sn1ExpandClosed
                                                                                                l1BSubC
                                                                                                ( redsTrans
                                                                                                    (redsTAppL0 (substVal xi tA) Refl fReds)
                                                                                                    (Rs_Step (substDTm Zero (substVal xi tA) fBody) (R_TAppL0Beta (substVal xi tA) fBody fCv fCoSteps) Rs_Refl)
                                                                                                )
                                                                                                snResC of
                                                                                                snAppC ->
                                                                                                    SR_L1
                                                                                                        l1BSub
                                                                                                        ( sn1Unclose
                                                                                                            (allL0Depth (substDTm Zero tA bTy))
                                                                                                            (substDTm Zero tA bTy)
                                                                                                            xi
                                                                                                            Refl
                                                                                                            Refl
                                                                                                            (leRefl (allL0Depth (substDTm Zero tA bTy)))
                                                                                                            (valSemSync vs)
                                                                                                            l1BSub
                                                                                                            snAppC
                                                                                                        )
                    SR_L1 (L1Base l0) _ -> case l0 of {}
                    SR_L1 (L1AllL0 _) (SN1Base (MkSNVoid v)) -> absurd v
semTyping (T_Reify m0 _ dEq) vs =
    case valSemValWrap vs of
        MkDValWrap xi -> case coOfDefEq dEq of
            MkDCoWrap co ->
                SR_L1
                    (L1Base L0Eq)
                    ( SN1Base
                        ( MkSNEq
                            (MkDTmWrap (DReify m0 (substValCo xi co)))
                            Rs_Refl
                            (CV_Val V_Reify)
                            (semDefEq [] Refl dEq vs)
                        )
                    )
semTyping (T_Conv d ty2 dco) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case ctxTyMaskMeetRel g of
                Refl -> case ty2 of
                    IsTyPoly p2 ->
                        case l1TySpecialForm (meetCtxRel g) p2 of
                            l12 ->
                                case semDefEq [] Refl dco (valSemMeetRel vs) of
                                    jTy -> case l1TySubstValEnvAny MPNil (valSemSync vs) l12 of
                                        (l12C, _) -> case semTyping d vs of
                                            SR_Type0 _ -> absurd (refuteL1JoinType0 l12C jTy)
                                            SR_Type1 _ -> absurd (refuteL1JoinType1 l12C jTy)
                                            SR_L1 l11 sn1 ->
                                                case typeOfTyping d of
                                                    MkDTmWrap t1 -> case polyBodyTermWrap p2 of
                                                        MkDTmWrap t2 -> case termOfTyping d of
                                                            MkDTmWrap aTm -> case coOfDefEq dco of
                                                                MkDCoWrap co ->
                                                                    case typingRegPolyL g d of
                                                                        TP_L1 p1 ->
                                                                            case substValPolyBody t1 Refl (valSemTyped (valSemMeetRel vs)) p1 of
                                                                                p1C -> case substValPolyBody t2 Refl (valSemTyped (valSemMeetRel vs)) p2 of
                                                                                    p2C -> case substValTyping aTm t1 Refl Refl (valSemTyped vs) d of
                                                                                        dC -> case substValDefEq co t1 t2 Refl Refl Refl (valSemTyped (valSemMeetRel vs)) dco of
                                                                                            dcoC -> case l1TySubstValEnvAny MPNil (valSemSync vs) l11 of
                                                                                                (l11C, _) ->
                                                                                                    case sn1Close (allL0Depth t1) t1 xi Refl Refl (leRefl (allL0Depth t1)) (valSemSync vs) l11 sn1 of
                                                                                                        sn1C ->
                                                                                                            case convSN1Closed
                                                                                                                (allL0Depth (substVal xi t1))
                                                                                                                (substVal xi t1)
                                                                                                                (substVal xi t2)
                                                                                                                (substValCo xi co)
                                                                                                                Refl
                                                                                                                Refl
                                                                                                                Refl
                                                                                                                (leRefl (allL0Depth (substVal xi t1)))
                                                                                                                l11C
                                                                                                                l12C
                                                                                                                p1C
                                                                                                                p2C
                                                                                                                dC
                                                                                                                dcoC
                                                                                                                jTy
                                                                                                                sn1C of
                                                                                                                sn2C ->
                                                                                                                    SR_L1
                                                                                                                        l12
                                                                                                                        ( sn1Unclose
                                                                                                                            (allL0Depth t2)
                                                                                                                            t2
                                                                                                                            xi
                                                                                                                            Refl
                                                                                                                            Refl
                                                                                                                            (leRefl (allL0Depth t2))
                                                                                                                            (valSemSync vs)
                                                                                                                            l12
                                                                                                                            sn2C
                                                                                                                        )
                                                                        TP_Type0 -> absurd (refuteL1JoinType0 l12C jTy)
                                                                        TP_Type1 -> absurd (refuteL1JoinType1 l12C jTy)
  where
    refuteL1JoinType0 :: IsL1Ty [] t2 -> DJoins [] DType0 t2 -> Void
    refuteL1JoinType0 (L1Base (L0Var _ lk)) _ = case lk of {}
    refuteL1JoinType0 (L1Base L0Void) j = case joinsConsistent j Refl Refl of {}
    refuteL1JoinType0 (L1Base L0Nat) j = case joinsConsistent j Refl Refl of {}
    refuteL1JoinType0 (L1Base L0Tree) j = case joinsConsistent j Refl Refl of {}
    refuteL1JoinType0 (L1Base L0Eq) j = case joinsConsistent j Refl Refl of {}
    refuteL1JoinType0 (L1Base (L0PiL _ _)) j = case joinsConsistent j Refl Refl of {}
    refuteL1JoinType0 (L1Base (L0PiP _)) j = case joinsConsistent j Refl Refl of {}
    refuteL1JoinType0 (L1AllL0 _) j = case joinsConsistent j Refl Refl of {}

    refuteL1JoinType1 :: IsL1Ty [] t2 -> DJoins [] DType1 t2 -> Void
    refuteL1JoinType1 (L1Base (L0Var _ lk)) _ = case lk of {}
    refuteL1JoinType1 (L1Base L0Void) j = case joinsConsistent j Refl Refl of {}
    refuteL1JoinType1 (L1Base L0Nat) j = case joinsConsistent j Refl Refl of {}
    refuteL1JoinType1 (L1Base L0Tree) j = case joinsConsistent j Refl Refl of {}
    refuteL1JoinType1 (L1Base L0Eq) j = case joinsConsistent j Refl Refl of {}
    refuteL1JoinType1 (L1Base (L0PiL _ _)) j = case joinsConsistent j Refl Refl of {}
    refuteL1JoinType1 (L1Base (L0PiP _)) j = case joinsConsistent j Refl Refl of {}
    refuteL1JoinType1 (L1AllL0 _) j = case joinsConsistent j Refl Refl of {}
semTyping (T_Zero _) _ =
    SR_L1 (L1Base L0Nat) (SN1Base (MkSNNat (SNC_Run DZero DZero Rs_Refl (CV_Val V_Zero) CRs_Refl SNV_Zero)))
semTyping (T_Succ d) vs =
    case valSemValWrap vs of
        MkDValWrap xi -> case termOfTyping d of
            MkDTmWrap a -> case semTyping d vs of
                SR_L1 _ (SN1Base (MkSNNat snA)) ->
                    SR_L1
                        (L1Base L0Nat)
                        ( SN1Base
                            ( MkSNNat
                                ( SNC_Run
                                    (DSucc (substVal xi a))
                                    (DSucc (substVal xi a))
                                    Rs_Refl
                                    (CV_Val V_Succ)
                                    CRs_Refl
                                    (SNV_Succ snA)
                                )
                            )
                        )
semTyping dInd@(T_Ind a1 motBody _ dMot d1 d2 d3) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case termOfTyping d2 of
                MkDTmWrap a2 -> case termOfTyping d3 of
                    MkDTmWrap a3 -> case ctxTyMaskMeetRel g of
                        Refl ->
                            case substValTyping (DInd a1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) (substDTm Zero a1 motBody) Refl Refl (valSemTyped vs) dInd of
                                dIndC ->
                                    case substValSubstZero xi a1 motBody (valSemClosed vs) of
                                        Refl ->
                                            case dIndC of
                                                T_Ind _ _ _ dMotC d1C d2C d3C ->
                                                    case semTyping d1 vs of
                                                        SR_L1 _ (SN1Base (MkSNNat snScrut)) ->
                                                            case l0TySpecialForm (MkDCtxEntry (MkDelta RRel ModeL) DNat : meetCtxRel g) dMot of
                                                                l0Mot ->
                                                                    case l0TySubstValEnvAny (MPCons False MPNil) (valSemSync vs) l0Mot of
                                                                        l0MotC ->
                                                                            case l0TySubstTerm Zero DZero MInsZ l0Mot of
                                                                                (l0Base, _) ->
                                                                                    case semTyping d2 vs of
                                                                                        SR_L1 _ (SN1Base snBaseOpen) ->
                                                                                            case sn0Close (substDTm Zero DZero motBody) xi Refl Refl (valSemSync vs) l0Base snBaseOpen of
                                                                                                snBaseC ->
                                                                                                    case substValSubstZero xi DZero motBody (valSemClosed vs) of
                                                                                                        Refl ->
                                                                                                            case runInd d3 snScrut motBody a2 a3 (substVal xi a1) Refl Refl Refl Refl vs dMotC l0Mot l0MotC d2C d3C snBaseC d1C of
                                                                                                                snResC ->
                                                                                                                    case l0TySubstTerm Zero a1 MInsZ l0Mot of
                                                                                                                        (l0Res, _) ->
                                                                                                                            SR_L1
                                                                                                                                (L1Base l0Res)
                                                                                                                                (SN1Base (sn0Unclose (substDTm Zero a1 motBody) xi Refl Refl (valSemSync vs) l0Res snResC))
                                                                                        SR_L1 _ (SN1AllL0 _ _ _ _ _ _) -> case l0Base of {}
                                                                                        SR_Type0 _ -> case l0Base of {}
                                                                                        SR_Type1 _ -> case l0Base of {}
semTyping (T_Leaf _) _ =
    SR_L1 (L1Base L0Tree) (SN1Base (MkSTreeWrap (STC_Run DLeaf DLeaf Rs_Refl (CV_Val V_Leaf) CRs_Refl STV_Leaf)))
semTyping (T_Fork d1 d2) vs =
    case valSemValWrap vs of
        MkDValWrap xi -> case termOfTyping d1 of
            MkDTmWrap l -> case termOfTyping d2 of
                MkDTmWrap r -> case semTyping d1 vs of
                    SR_L1 _ (SN1Base (MkSTreeWrap snL)) -> case semTyping d2 vs of
                        SR_L1 _ (SN1Base (MkSTreeWrap snR)) ->
                            SR_L1
                                (L1Base L0Tree)
                                ( SN1Base
                                    ( MkSTreeWrap
                                        ( STC_Run
                                            (DFork (substVal xi l) (substVal xi r))
                                            (DFork (substVal xi l) (substVal xi r))
                                            Rs_Refl
                                            (CV_Val V_Fork)
                                            CRs_Refl
                                            (STV_Fork snL snR)
                                        )
                                    )
                                )
semTyping dTInd@(T_TreeInd t motBody _ dMot dt db ds) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case termOfTyping db of
                MkDTmWrap b -> case termOfTyping ds of
                    MkDTmWrap step -> case ctxTyMaskMeetRel g of
                        Refl ->
                            case substValTyping (DTreeInd t b step (DPi (MkDelta RRel ModeL) DTree motBody)) (substDTm Zero t motBody) Refl Refl (valSemTyped vs) dTInd of
                                dTIndC ->
                                    case substValSubstZero xi t motBody (valSemClosed vs) of
                                        Refl ->
                                            case dTIndC of
                                                T_TreeInd _ _ _ dMotC dtC dbC dsC ->
                                                    case semTyping dt vs of
                                                        SR_L1 _ (SN1Base (MkSTreeWrap snScrut)) ->
                                                            case l0TySpecialForm (MkDCtxEntry (MkDelta RRel ModeL) DTree : meetCtxRel g) dMot of
                                                                l0Mot ->
                                                                    case l0TySubstValEnvAny (MPCons False MPNil) (valSemSync vs) l0Mot of
                                                                        l0MotC ->
                                                                            case l0TySubstTerm Zero DLeaf MInsZ l0Mot of
                                                                                (l0Base, _) ->
                                                                                    case semTyping db vs of
                                                                                        SR_L1 _ (SN1Base snBaseOpen) ->
                                                                                            case sn0Close (substDTm Zero DLeaf motBody) xi Refl Refl (valSemSync vs) l0Base snBaseOpen of
                                                                                                snBaseC ->
                                                                                                    case substValSubstZero xi DLeaf motBody (valSemClosed vs) of
                                                                                                        Refl ->
                                                                                                            case runTreeInd ds snScrut motBody b step (substVal xi t) Refl Refl Refl Refl vs dMotC l0Mot l0MotC dbC dsC snBaseC dtC of
                                                                                                                snResC ->
                                                                                                                    case l0TySubstTerm Zero t MInsZ l0Mot of
                                                                                                                        (l0Res, _) ->
                                                                                                                            SR_L1
                                                                                                                                (L1Base l0Res)
                                                                                                                                (SN1Base (sn0Unclose (substDTm Zero t motBody) xi Refl Refl (valSemSync vs) l0Res snResC))
                                                                                        SR_L1 _ (SN1AllL0 _ _ _ _ _ _) -> case l0Base of {}
                                                                                        SR_Type0 _ -> case l0Base of {}
                                                                                        SR_Type1 _ -> case l0Base of {}

-- | Fundamental theorem for scoped definitional equality (ICFP 2023, Theorem 4.14, equality half).
semDefEq ::
    forall g g0 m co a b xi.
    foreach (g0' :: DCtx) ->
    g0' :~: g0 ->
    DDefEq g g0 m co a b ->
    ValSem g xi ->
    DJoins (eraseCtx g0) (substValAt (lenCtx g0) xi a) (substValAt (lenCtx g0) xi b)
semDefEq _ Refl (E_Reflect g0 _ a b _ _ da0 _ _) vs =
    case valSemValWrap vs of
        MkDValWrap xi ->
            case semTyping da0 vs of
                SR_L1 _ (SN1Base (MkSNEq _ _ _ j)) ->
                    case substValAtShiftN (lenCtx g0) xi a (valSemClosed vs) of
                        Refl -> case substValAtShiftN (lenCtx g0) xi b (valSemClosed vs) of
                            Refl -> joinsShiftN g0 j
semDefEq g0 Refl (E_Refl d) vs =
    case valSemValWrap vs of
        MkDValWrap xi -> case termOfTyping d of
            MkDTmWrap a -> joinsRefl (substValAt (lenCtx g0) xi a)
semDefEq g0 Refl (E_Sym d) vs = joinsSym (semDefEq g0 Refl d vs)
semDefEq g0 Refl (E_Trans d1 d2) vs = joinsTrans (semDefEq g0 Refl d1 vs) (semDefEq g0 Refl d2 vs)
semDefEq g0 Refl (E_Red ab d) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case aBetaSrcWrap ab of
                MkDTmWrap a -> case termOfTyping d of
                    MkDTmWrap b ->
                        joinsSubstValAt
                            (lenCtx g0)
                            (eraseCtx g0)
                            xi
                            a
                            b
                            Refl
                            Refl
                            (eCtxAppOf @g g0)
                            (valTypedPar (valSemTyped vs))
                            (aBetaJoins a b ab)
semDefEq g0 Refl (E_ConvCong d d1 d2) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case d1 of
                T_Conv da1 _ _ -> case d2 of
                    T_Conv da2 _ _ -> case termOfTyping da1 of
                        MkDTmWrap a1 -> case termOfTyping da2 of
                            MkDTmWrap a2 ->
                                joinsConvL
                                    (substValAt (lenCtx g0) xi a1)
                                    (parSubstValAt (lenCtx g0) (eraseCtx g0) a1 a1 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) (typingParGrade da1))
                                    ( joinsConvR
                                        (substValAt (lenCtx g0) xi a2)
                                        (parSubstValAt (lenCtx g0) (eraseCtx g0) a2 a2 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) (typingParGrade da2))
                                        (semDefEq g0 Refl d vs)
                                    )
semDefEq g0 Refl (E_EqCong m0 d1 d2 _) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case endpointsOfDefEq d1 of
                (MkDTmWrap a1, MkDTmWrap a2) -> case endpointsOfDefEq d2 of
                    (MkDTmWrap b1, MkDTmWrap b2) -> case defEqParGrade d1 of
                        (pa1, pa2) -> case defEqParGrade d2 of
                            (pb1, pb2) ->
                                joinsEqCong
                                    m0
                                    (substValAt (lenCtx g0) xi b1)
                                    (substValAt (lenCtx g0) xi b2)
                                    (parSubstValAt (lenCtx g0) (eraseCtx g0) a1 a1 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pa1)
                                    (parSubstValAt (lenCtx g0) (eraseCtx g0) a2 a2 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pa2)
                                    (parSubstValAt (lenCtx g0) (eraseCtx g0) b1 b1 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pb1)
                                    (parSubstValAt (lenCtx g0) (eraseCtx g0) b2 b2 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pb2)
                                    (semDefEq g0 Refl d1 vs)
                                    (semDefEq g0 Refl d2 vs)
semDefEq _ Refl (E_ReifyCong m0 _ _ _) _ =
    MkJoinR (DReify m0 (DCoRefl DZero)) (StarRStep (DReify m0 (DCoRefl DZero)) (P_Reify m0) StarRRefl) (StarRStep (DReify m0 (DCoRefl DZero)) (P_Reify m0) StarRRefl)
semDefEq g0 Refl (E_PiCong r0 m0 g1 a1 b2 d1 d2 _ _) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case endpointsOfDefEq d1 of
                (_, MkDTmWrap a2) -> case endpointsOfDefEq d2 of
                    (MkDTmWrap b1, _) -> case defEqParGrade d1 of
                        (pa1, pa2) -> case defEqParGrade d2 of
                            (pb1, pb2) ->
                                case parSubstValAt (Succ (lenCtx g0)) (RRel : eraseCtx g0) b2 b2 Refl Refl Refl Refl (ECAppCons (eCtxAppOf @g g0)) (valTypedPar (valSemTyped vs)) pb2 of
                                    pb2' ->
                                        case substValSubstZeroAt (Succ (lenCtx g0)) xi (DConv (DVar Zero) (DCoSym (shiftDCo Zero g1))) (shiftDTm (Succ Zero) b2) (valSemClosed vs) of
                                            Refl -> case substValAtShiftAt (Succ Zero) (Succ (lenCtx g0)) xi b2 (LESucc LEZero) (valSemClosed vs) of
                                                Refl -> case substVarZeroShiftOne (substValAt (Succ (lenCtx g0)) xi b2) of
                                                    Refl ->
                                                        case parSubstZero
                                                            (DVar Zero)
                                                            (parShift (Succ Zero) (ECInsS ECInsZ) pb2')
                                                            ( CP_Rel
                                                                ( P_Conv (P_Var Zero LEHere) ::
                                                                    DPar
                                                                        (RRel : eraseCtx g0)
                                                                        (DConv (DVar Zero) (DCoSym (substValCoAt (Succ (lenCtx g0)) xi (shiftDCo Zero g1))))
                                                                        (DVar Zero)
                                                                )
                                                            ) of
                                                            pRebind ->
                                                                case parSubstZero
                                                                    (DConv (DVar Zero) (DCoSym (substValCoAt (Succ (lenCtx g0)) xi (shiftDCo Zero g1))))
                                                                    (parShift (Succ Zero) (ECInsS ECInsZ) pb2')
                                                                    ( CP_Rel
                                                                        ( P_ConvCong (P_Var Zero LEHere) ::
                                                                            DPar
                                                                                (RRel : eraseCtx g0)
                                                                                (DConv (DVar Zero) (DCoSym (substValCoAt (Succ (lenCtx g0)) xi (shiftDCo Zero g1))))
                                                                                (DConv (DVar Zero) (DCoSym (substValCoAt (Succ (lenCtx g0)) xi (shiftDCo Zero g1))))
                                                                        )
                                                                    ) of
                                                                    pRebindSelf ->
                                                                        joinsPiCong
                                                                            (MkDelta r0 m0)
                                                                            (substValAt (Succ (lenCtx g0)) xi b1)
                                                                            (substDTm Zero (DConv (DVar Zero) (DCoSym (substValCoAt (Succ (lenCtx g0)) xi (shiftDCo Zero g1)))) (shiftDTm (Succ Zero) (substValAt (Succ (lenCtx g0)) xi b2)))
                                                                            (parSubstValAt (lenCtx g0) (eraseCtx g0) a1 a1 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pa1)
                                                                            (parSubstValAt (lenCtx g0) (eraseCtx g0) a2 a2 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pa2)
                                                                            (parSubstValAt (Succ (lenCtx g0)) (RRel : eraseCtx g0) b1 b1 Refl Refl Refl Refl (ECAppCons (eCtxAppOf @g g0)) (valTypedPar (valSemTyped vs)) pb1)
                                                                            pRebindSelf
                                                                            (semDefEq g0 Refl d1 vs)
                                                                            ( joinsTrans
                                                                                (semDefEq (MkDCtxEntry (MkDelta RRel m0) a1 : g0) Refl d2 vs)
                                                                                (MkJoinR (substValAt (Succ (lenCtx g0)) xi b2) StarRRefl (StarRStep (substValAt (Succ (lenCtx g0)) xi b2) pRebind StarRRefl))
                                                                            )
semDefEq g0 Refl (E_AbsCong r0 m0 ty _ d _) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case endpointsOfDefEq d of
                (MkDTmWrap a1, MkDTmWrap a2) -> case defEqParGrade d of
                    (pa1, pa2) ->
                        joinsAbsCong
                            r0
                            m0
                            (substValAt (lenCtx g0) xi ty)
                            (substValAt (lenCtx g0) xi ty)
                            (substValAt (Succ (lenCtx g0)) xi a1)
                            (substValAt (Succ (lenCtx g0)) xi a2)
                            (parSubstValAt (Succ (lenCtx g0)) (r0 : eraseCtx g0) a1 a1 Refl Refl Refl Refl (ECAppCons (eCtxAppOf @g g0)) (valTypedPar (valSemTyped vs)) pa1)
                            (parSubstValAt (Succ (lenCtx g0)) (r0 : eraseCtx g0) a2 a2 Refl Refl Refl Refl (ECAppCons (eCtxAppOf @g g0)) (valTypedPar (valSemTyped vs)) pa2)
                            (semDefEq (MkDCtxEntry (MkDelta r0 m0) ty : g0) Refl d vs)
semDefEq g0 Refl (E_AppCong m0 d1 d2 _ _ _) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case endpointsOfDefEq d1 of
                (MkDTmWrap f1, MkDTmWrap f2) -> case endpointsOfDefEq d2 of
                    (MkDTmWrap x1, MkDTmWrap x2) -> case defEqParGrade d1 of
                        (pf1, pf2) -> case defEqParGrade d2 of
                            (px1, px2) ->
                                case parSubstValAt (lenCtx g0) (eraseCtx g0) f1 f1 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pf1 of
                                    pf1' -> case parSubstValAt (lenCtx g0) (eraseCtx g0) f2 f2 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pf2 of
                                        pf2' -> case parSubstValAt (lenCtx g0) (eraseCtx g0) x1 x1 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) px1 of
                                            px1' -> case parSubstValAt (lenCtx g0) (eraseCtx g0) x2 x2 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) px2 of
                                                px2' ->
                                                    joinsConvL
                                                        (DApp (substValAt (lenCtx g0) xi f1) (MkDelta RRel m0) (substValAt (lenCtx g0) xi x1))
                                                        (P_AppCong RRel m0 pf1' (CP_Rel px1'))
                                                        ( joinsAppCong
                                                            RRel
                                                            m0
                                                            (substValAt (lenCtx g0) xi x1)
                                                            (substValAt (lenCtx g0) xi x2)
                                                            pf1'
                                                            pf2'
                                                            (CP_Rel px1')
                                                            (CP_Rel px2')
                                                            (semDefEq g0 Refl d1 vs)
                                                            (CJ_Rel (semDefEq g0 Refl d2 vs))
                                                        )
semDefEq g0 Refl (E_AppCongIrrel m0 d1 b1 b2 _ _ _) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case endpointsOfDefEq d1 of
                (MkDTmWrap f1, MkDTmWrap f2) -> case termOfTyping b1 of
                    MkDTmWrap x1 -> case termOfTyping b2 of
                        MkDTmWrap x2 -> case defEqParGrade d1 of
                            (pf1, pf2) ->
                                case parSubstValAt (lenCtx g0) (eraseCtx g0) f1 f1 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pf1 of
                                    pf1' -> case parSubstValAt (lenCtx g0) (eraseCtx g0) f2 f2 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pf2 of
                                        pf2' ->
                                            joinsConvL
                                                (DApp (substValAt (lenCtx g0) xi f1) (MkDelta RIrrel m0) (substValAt (lenCtx g0) xi x1))
                                                (P_AppCong RIrrel m0 pf1' CP_Irrel)
                                                ( joinsAppCong
                                                    RIrrel
                                                    m0
                                                    (substValAt (lenCtx g0) xi x1)
                                                    (substValAt (lenCtx g0) xi x2)
                                                    pf1'
                                                    pf2'
                                                    CP_Irrel
                                                    CP_Irrel
                                                    (semDefEq g0 Refl d1 vs)
                                                    CJ_Irrel
                                                )
semDefEq g0 Refl (E_AllL0Cong d _ _) vs =
    joinsAllL0Cong (semDefEq (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g0) Refl d vs)
semDefEq g0 Refl (E_TLamL0Cong d _) vs =
    joinsTLamL0Cong (semDefEq (MkDCtxEntry (MkDelta RIrrel ModeL) DType0 : g0) Refl d vs)
semDefEq g0 Refl (E_TAppL0Cong d1 a1 a2 _ _ _) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case endpointsOfDefEq d1 of
                (MkDTmWrap f1, MkDTmWrap f2) -> case termOfTyping a1 of
                    MkDTmWrap ta1 -> case termOfTyping a2 of
                        MkDTmWrap ta2 -> case defEqParGrade d1 of
                            (pf1, pf2) ->
                                case parSubstValAt (lenCtx g0) (eraseCtx g0) f1 f1 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pf1 of
                                    pf1' -> case parSubstValAt (lenCtx g0) (eraseCtx g0) f2 f2 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pf2 of
                                        pf2' ->
                                            joinsConvL
                                                (DTAppL0 (substValAt (lenCtx g0) xi f1) (substValAt (lenCtx g0) xi ta1))
                                                (P_TAppL0Cong pf1')
                                                ( joinsTAppL0Cong
                                                    (substValAt (lenCtx g0) xi f1)
                                                    (substValAt (lenCtx g0) xi f2)
                                                    pf1'
                                                    pf2'
                                                    (semDefEq g0 Refl d1 vs)
                                                )
semDefEq g0 Refl (E_PiFst _ _ d) vs =
    case valSemValWrap vs of
        MkDValWrap xi -> case endpointsOfDefEq d of
            (MkDTmWrap (DPi _ a1 b1), MkDTmWrap (DPi _ a2 b2)) ->
                joinsPiFst
                    (substValAt (lenCtx g0) xi a1)
                    (substValAt (Succ (lenCtx g0)) xi b1)
                    (substValAt (lenCtx g0) xi a2)
                    (substValAt (Succ (lenCtx g0)) xi b2)
                    (semDefEq g0 Refl d vs)
semDefEq g0 Refl (E_PiSnd _ a1 a2 b1 b2 g2 _ d d1 da2 _ dconv) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case endpointsOfDefEq d of
                (MkDTmWrap (DPi _ ty1 _), MkDTmWrap (DPi _ ty2 _)) ->
                    case defEqParGrade d of
                        (P_Pi _ _ pb1, P_Pi _ _ pb2) ->
                            case substValSubstZeroAt (lenCtx g0) xi (DConv a1 g2) b1 (valSemClosed vs) of
                                Refl -> case substValSubstZeroAt (lenCtx g0) xi a2 b2 (valSemClosed vs) of
                                    Refl -> case dconv of
                                        T_Conv da1 _ _ ->
                                            case parSubstValAt (lenCtx g0) (eraseCtx g0) a1 a1 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) (typingParGrade da1) of
                                                pa1' -> case parSubstValAt (lenCtx g0) (eraseCtx g0) a2 a2 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) (typingParGrade da2) of
                                                    pa2' ->
                                                        joinsSubst
                                                            Zero
                                                            (DConv (substValAt (lenCtx g0) xi a1) (substValCoAt (lenCtx g0) xi g2))
                                                            (substValAt (lenCtx g0) xi a2)
                                                            ECInsZ
                                                            (parSubstValAt (Succ (lenCtx g0)) (RRel : eraseCtx g0) b1 b1 Refl Refl Refl Refl (ECAppCons (eCtxAppOf @g g0)) (valTypedPar (valSemTyped vs)) pb1)
                                                            (parSubstValAt (Succ (lenCtx g0)) (RRel : eraseCtx g0) b2 b2 Refl Refl Refl Refl (ECAppCons (eCtxAppOf @g g0)) (valTypedPar (valSemTyped vs)) pb2)
                                                            ( joinsPiSnd
                                                                (substValAt (lenCtx g0) xi ty1)
                                                                (substValAt (Succ (lenCtx g0)) xi b1)
                                                                (substValAt (lenCtx g0) xi ty2)
                                                                (substValAt (Succ (lenCtx g0)) xi b2)
                                                                (semDefEq g0 Refl d vs)
                                                            )
                                                            (CP_Rel (P_ConvCong pa1'))
                                                            (CP_Rel pa2')
                                                            (CJ_Rel (joinsConvL (substValAt (lenCtx g0) xi a1) pa1' (semDefEq g0 Refl d1 vs)))
semDefEq g0 Refl (E_AllL0Inst a b1 b2 d da) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi ->
                case substValSubstZeroAt (lenCtx g0) xi a b1 (valSemClosed vs) of
                    Refl -> case substValSubstZeroAt (lenCtx g0) xi a b2 (valSemClosed vs) of
                        Refl ->
                            joinsAllL0Inst
                                (substValAt (lenCtx g0) xi a)
                                (substValAt (Succ (lenCtx g0)) xi b1)
                                (substValAt (Succ (lenCtx g0)) xi b2)
                                (semDefEq g0 Refl d vs)
                                (parSubstValAt (lenCtx g0) (eraseCtx g0) a a Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) (typingParGrade da))
semDefEq g0 Refl (E_SuccCong d _) vs = joinsSuccCong (semDefEq g0 Refl d vs)
semDefEq g0 Refl (E_IndCong d1 d2 d3 t1 _ _) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case t1 of
                T_Ind _ motBody _ _ _ _ _ -> case endpointsOfDefEq d1 of
                    (MkDTmWrap a1, MkDTmWrap b1) -> case endpointsOfDefEq d2 of
                        (MkDTmWrap a2, MkDTmWrap b2) -> case endpointsOfDefEq d3 of
                            (MkDTmWrap a3, MkDTmWrap b3) -> case defEqParGrade d1 of
                                (pa1, pb1) -> case defEqParGrade d2 of
                                    (pa2, pb2) -> case defEqParGrade d3 of
                                        (pa3, pb3) ->
                                            case parSubstValAt (lenCtx g0) (eraseCtx g0) a1 a1 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pa1 of
                                                pa1' -> case parSubstValAt (lenCtx g0) (eraseCtx g0) b1 b1 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pb1 of
                                                    pb1' -> case parSubstValAt (lenCtx g0) (eraseCtx g0) a2 a2 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pa2 of
                                                        pa2' -> case parSubstValAt (lenCtx g0) (eraseCtx g0) b2 b2 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pb2 of
                                                            pb2' -> case parSubstValAt (Succ (lenCtx g0)) (RRel : eraseCtx g0) a3 a3 Refl Refl Refl Refl (ECAppCons (eCtxAppOf @g g0)) (valTypedPar (valSemTyped vs)) pa3 of
                                                                pa3' -> case parSubstValAt (Succ (lenCtx g0)) (RRel : eraseCtx g0) b3 b3 Refl Refl Refl Refl (ECAppCons (eCtxAppOf @g g0)) (valTypedPar (valSemTyped vs)) pb3 of
                                                                    pb3' ->
                                                                        joinsConvL
                                                                            (DInd (substValAt (lenCtx g0) xi a1) (substValAt (lenCtx g0) xi a2) (substValAt (Succ (lenCtx g0)) xi a3) (DPi (MkDelta RRel ModeL) DNat (substValAt (Succ (lenCtx g0)) xi motBody)))
                                                                            (P_IndCong pa1' pa2' pa3')
                                                                            ( joinsIndCong
                                                                                (substValAt (lenCtx g0) xi a1)
                                                                                (substValAt (lenCtx g0) xi a2)
                                                                                (substValAt (Succ (lenCtx g0)) xi a3)
                                                                                (substValAt (lenCtx g0) xi b1)
                                                                                (substValAt (lenCtx g0) xi b2)
                                                                                (substValAt (Succ (lenCtx g0)) xi b3)
                                                                                (DPi (MkDelta RRel ModeL) DNat (substValAt (Succ (lenCtx g0)) xi motBody))
                                                                                (DPi (MkDelta RRel ModeL) DNat (substValAt (Succ (lenCtx g0)) xi motBody))
                                                                                pa1'
                                                                                pb1'
                                                                                pa2'
                                                                                pb2'
                                                                                pa3'
                                                                                pb3'
                                                                                (semDefEq g0 Refl d1 vs)
                                                                                (semDefEq g0 Refl d2 vs)
                                                                                (semDefEq (MkDCtxEntry (MkDelta RRel ModeL) DNat : g0) Refl d3 vs)
                                                                            )
semDefEq g0 Refl (E_ForkCong d1 d2 _ _) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case endpointsOfDefEq d1 of
                (MkDTmWrap l1, MkDTmWrap l2) -> case endpointsOfDefEq d2 of
                    (MkDTmWrap r1, MkDTmWrap r2) -> case defEqParGrade d1 of
                        (pl1, pl2) -> case defEqParGrade d2 of
                            (pr1, pr2) ->
                                joinsForkCong
                                    (substValAt (lenCtx g0) xi r1)
                                    (substValAt (lenCtx g0) xi r2)
                                    (parSubstValAt (lenCtx g0) (eraseCtx g0) l1 l1 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pl1)
                                    (parSubstValAt (lenCtx g0) (eraseCtx g0) l2 l2 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pl2)
                                    (parSubstValAt (lenCtx g0) (eraseCtx g0) r1 r1 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pr1)
                                    (parSubstValAt (lenCtx g0) (eraseCtx g0) r2 r2 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pr2)
                                    (semDefEq g0 Refl d1 vs)
                                    (semDefEq g0 Refl d2 vs)
semDefEq g0 Refl (E_TreeIndCong d1 d2 d3 t1 _ _) vs =
    case valSemCtxWrap vs of
        MkDCtxWrap g -> case valSemValWrap vs of
            MkDValWrap xi -> case t1 of
                T_TreeInd _ motBody _ _ _ _ _ -> case endpointsOfDefEq d1 of
                    (MkDTmWrap tr1, MkDTmWrap tr2) -> case endpointsOfDefEq d2 of
                        (MkDTmWrap b1, MkDTmWrap b2) -> case endpointsOfDefEq d3 of
                            (MkDTmWrap s1, MkDTmWrap s2) -> case defEqParGrade d1 of
                                (pt1, pt2) -> case defEqParGrade d2 of
                                    (pb1, pb2) -> case defEqParGrade d3 of
                                        (ps1, ps2) ->
                                            case parSubstValAt (lenCtx g0) (eraseCtx g0) tr1 tr1 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pt1 of
                                                pt1' -> case parSubstValAt (lenCtx g0) (eraseCtx g0) tr2 tr2 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pt2 of
                                                    pt2' -> case parSubstValAt (lenCtx g0) (eraseCtx g0) b1 b1 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pb1 of
                                                        pb1' -> case parSubstValAt (lenCtx g0) (eraseCtx g0) b2 b2 Refl Refl Refl Refl (eCtxAppOf @g g0) (valTypedPar (valSemTyped vs)) pb2 of
                                                            pb2' -> case parSubstValAt (Succ (Succ (lenCtx g0))) (RRel : RRel : eraseCtx g0) s1 s1 Refl Refl Refl Refl (ECAppCons (ECAppCons (eCtxAppOf @g g0))) (valTypedPar (valSemTyped vs)) ps1 of
                                                                ps1' -> case parSubstValAt (Succ (Succ (lenCtx g0))) (RRel : RRel : eraseCtx g0) s2 s2 Refl Refl Refl Refl (ECAppCons (ECAppCons (eCtxAppOf @g g0))) (valTypedPar (valSemTyped vs)) ps2 of
                                                                    ps2' ->
                                                                        joinsConvL
                                                                            (DTreeInd (substValAt (lenCtx g0) xi tr1) (substValAt (lenCtx g0) xi b1) (substValAt (Succ (Succ (lenCtx g0))) xi s1) (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ (lenCtx g0)) xi motBody)))
                                                                            (P_TreeIndCong pt1' pb1' ps1')
                                                                            ( joinsTreeIndCong
                                                                                (substValAt (lenCtx g0) xi tr1)
                                                                                (substValAt (lenCtx g0) xi b1)
                                                                                (substValAt (Succ (Succ (lenCtx g0))) xi s1)
                                                                                (substValAt (lenCtx g0) xi tr2)
                                                                                (substValAt (lenCtx g0) xi b2)
                                                                                (substValAt (Succ (Succ (lenCtx g0))) xi s2)
                                                                                (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ (lenCtx g0)) xi motBody))
                                                                                (DPi (MkDelta RRel ModeL) DTree (substValAt (Succ (lenCtx g0)) xi motBody))
                                                                                pt1'
                                                                                pt2'
                                                                                pb1'
                                                                                pb2'
                                                                                ps1'
                                                                                ps2'
                                                                                (semDefEq g0 Refl d1 vs)
                                                                                (semDefEq g0 Refl d2 vs)
                                                                                (semDefEq (MkDCtxEntry (MkDelta RRel ModeL) DTree : MkDCtxEntry (MkDelta RRel ModeL) DTree : g0) Refl d3 vs)
                                                                            )

--------------------------------------------------------------------------------
-- Section 7: Public first-order logical soundness theorems
--------------------------------------------------------------------------------

-- | Every closed logical term of an @L1@ type normalizes to a coercion-wrapped value.
logicalNormalizeDE ::
    DHasType [] ModeL e ty ->
    DNormalizes e
logicalNormalizeDE d =
    case termOfTyping d of
        MkDTmWrap e -> case substValAtNil Zero e of
            Refl -> case semTyping d VSNil of
                SR_L1 l1 sn -> sn1NormClosed l1 sn
                SR_Type0 l0 -> case l0 of
                    L0Var _ lk -> case lk of {}
                    L0Void -> MkDNormalizes DVoid Rs_Refl (CV_Val V_Void)
                    L0Nat -> MkDNormalizes DNat Rs_Refl (CV_Val V_Nat)
                    L0Tree -> MkDNormalizes DTree Rs_Refl (CV_Val V_Tree)
                    L0Eq -> MkDNormalizes e Rs_Refl (CV_Val V_Eq)
                    L0PiL _ _ -> MkDNormalizes e Rs_Refl (CV_Val V_Pi)
                    L0PiP _ -> MkDNormalizes e Rs_Refl (CV_Val V_Pi)
                SR_Type1 norm -> norm

-- | Every closed logical natural-number term evaluates to a hereditary canonical numeral.
logicalCanonicalNat :: DHasType [] ModeL e DNat -> SNatComp e
logicalCanonicalNat d =
    case termOfTyping d of
        MkDTmWrap e -> case substValAtNil Zero e of
            Refl -> case semTyping d VSNil of
                SR_L1 _ (SN1Base (MkSNNat s)) -> s

-- | Every closed logical binary-tree term evaluates to a hereditary canonical tree.
logicalCanonicalTree :: DHasType [] ModeL e DTree -> STreeComp e
logicalCanonicalTree d =
    case termOfTyping d of
        MkDTmWrap e -> case substValAtNil Zero e of
            Refl -> case semTyping d VSNil of
                SR_L1 _ (SN1Base (MkSTreeWrap s)) -> s

-- | Every closed logical equality proof normalizes and witnesses parallel joinability.
logicalCanonicalEq :: DHasType [] ModeL e (DEq m a b) -> DCanonicalEq m a b e
logicalCanonicalEq d =
    case termOfTyping d of
        MkDTmWrap e -> case typeOfTyping d of
            MkDTmWrap (DEq _ a b) -> case substValAtNil Zero e of
                Refl -> case substValAtNil Zero a of
                    Refl -> case substValAtNil Zero b of
                        Refl -> case semTyping d VSNil of
                            SR_L1 _ (SN1Base (MkSNEq (MkDTmWrap v) reds cv j)) -> MkDCanonicalEq v reds cv j

-- | Every closed logical function normalizes to a coercion-wrapped abstraction.
logicalCanonicalPi :: DHasType [] ModeL e (DPi (MkDelta r m0) a b) -> DCanonicalPi r m0 a b e
logicalCanonicalPi d =
    case termOfTyping d of
        MkDTmWrap e -> case substValAtNil Zero e of
            Refl -> case semTyping d VSNil of
                SR_L1 (L1Base (L0PiL _ _)) (SN1Base (MkSNPiL (MkDTmWrap v) (MkDTmWrap ty) (MkDTmWrap body) reds cv cs _)) ->
                    MkDCanonicalPi v ty body reds cv cs
                SR_L1 (L1Base (L0PiP _)) (SN1Base (MkSNPiP (MkDTmWrap v) (MkDTmWrap ty) (MkDTmWrap body) reds cv cs _)) ->
                    MkDCanonicalPi v ty body reds cv cs

-- | Every closed logical Rank-1 polymorphic term normalizes to a coercion-wrapped @L0@ type abstraction.
logicalCanonicalAllL0 :: DHasType [] ModeL e (DAllL0 b) -> DCanonicalAllL0 b e
logicalCanonicalAllL0 d =
    case termOfTyping d of
        MkDTmWrap e -> case substValAtNil Zero e of
            Refl -> case semTyping d VSNil of
                SR_L1 (L1AllL0 _) (SN1AllL0 (MkDTmWrap v) (MkDTmWrap body) reds cv cs _) -> MkDCanonicalAllL0 v body reds cv cs
                SR_L1 (L1Base l0) _ -> case l0 of {}
                SR_L1 (L1AllL0 _) (SN1Base (MkSNVoid v)) -> absurd v

-- | Logical consistency: the empty type 'DVoid' is uninhabited in 'ModeL'.
logicalConsistentDE :: DHasType [] ModeL e DVoid -> Void
logicalConsistentDE d =
    case termOfTyping d of
        MkDTmWrap e -> case substValAtNil Zero e of
            Refl -> case semTyping d VSNil of
                SR_L1 _ (SN1Base (MkSNVoid v)) -> v

-- | Soundness of closed definitional equality (ICFP 2023, Corollary 4.15).
logicalDefEqSound :: DDefEq [] [] m co a b -> DJoins [] a b
logicalDefEqSound d =
    case endpointsOfDefEq d of
        (MkDTmWrap a, MkDTmWrap b) -> case substValAtNil Zero a of
            Refl -> case substValAtNil Zero b of
                Refl -> semDefEq [] Refl d VSNil
