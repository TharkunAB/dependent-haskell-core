{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Mode-aware parallel reduction, diamond property, Church-Rosser confluence,
and head-form consistency for Slice 10b (System DE with Variant A
@-XLogicalTypes@ stratification).

Design authority: Yiyun Liu and Stephanie Weirich, "Dependently-Typed
Programming with Logical Equality Reflection" (ICFP 2023, Section 4.1) and
@coq/lp.ott@ / @coq/par.v@, extended with Variant A 'DAllL0'/'DTLamL0'/'DTAppL0'
and binary trees 'DTree'/'DLeaf'/'DFork'/'DTreeInd'.
-}
module DHCore.Dep.SystemDE.Par (
    -- * Erased relevance contexts
    LookupECtx (..),
    lookupECtxUnique,
    ECtxIns (..),
    lookupECtxIns,
    ECtxLe (..),
    eCtxLeRefl,
    eCtxLeMeet,
    lookupECtxMono,

    -- * Parallel reduction and joinability
    DCPar (..),
    DPar (..),
    StarR (..),
    JoinR (..),
    Join1R (..),
    DParStar,
    DCParStar (..),
    DJoins,
    DCJoins (..),
    ParJoin,
    CParJoin,
    ParStarJoin,

    -- * Structural lemmas (monotone context, shift, substitution, grading)
    parMonoCtx,
    cparMonoCtx,
    parShift,
    cparShift,
    parSubst,
    cparSubst,
    parSubstZero,
    parSubst2,
    parGradeL,
    parGradeR,
    cparGradeL,
    cparGradeR,
    parStarGradeR,

    -- * Diamond property and Church-Rosser confluence
    parDiamond,
    cparDiamond,
    parStarTrans,
    parStarMonoCtx,
    parStarShift,
    parStarSubstFixed,
    parStarSubst,
    parStarConfluent,
    parConfluentRR,
    joinsRefl,
    joinsSym,
    joinsTrans,
    joinsTransRR,
    joinsMonoCtx,
    joinsShift,
    joinsSubstFixed,
    joinsSubst,
    joinsConvL,
    joinsConvR,

    -- * Congruence helpers for multi-step reduction and joinability
    parStarPiCong,
    parStarAbsCong,
    parStarAllL0Cong,
    parStarTLamL0Cong,
    parStarEqCong,
    parStarAppCong,
    parStarTAppL0Cong,
    parStarSuccCong,
    parStarIndCong,
    parStarForkCong,
    parStarTreeIndCong,
    parStarConvL,
    joinsPiCong,
    joinsAbsCong,
    joinsAllL0Cong,
    joinsTLamL0Cong,
    joinsEqCong,
    joinsAppCong,
    joinsTAppL0Cong,
    joinsSuccCong,
    joinsIndCong,
    joinsForkCong,
    joinsTreeIndCong,

    -- * Head forms, inversion, and consistency
    HeadForm (..),
    headForm (..),
    parHeadForm,
    parStarHeadForm,
    joinsConsistent,
    PiParts (..),
    AllL0Parts (..),
    EqParts (..),
    SuccParts (..),
    ForkParts (..),
    AbsParts (..),
    TLamL0Parts (..),
    parStarZeroInv,
    parStarLeafInv,
    parStarPiInv,
    parStarAllL0Inv,
    parStarEqInv,
    parStarSuccInv,
    parStarForkInv,
    parStarAbsInv,
    parStarTLamL0Inv,
    joinsPiFst,
    joinsPiSnd,
    joinsAllL0Inst,
    joinsEqProjL,
    joinsEqProjR,
    joinsSuccProj,
    joinsForkProjL,
    joinsForkProjR,

    -- * Valuation congruence for parallel reduction and joinability
    DValPar (..),
    ECtxApp (..),
    parValClosed,
    parSubstValAt,
    parStarSubstValAt,
    joinsSubstValAt,
    parSubstVal,
    parStarSubstVal,
    joinsSubstVal,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.SystemDE.Syntax (
    ClosedDTm,
    ClosedVal (..),
    DCo (..),
    DCtx,
    DCtxEntry (..),
    DTm (..),
    DVal,
    Delta (..),
    ECtx,
    Mode (..),
    Rel (..),
    RelLe (..),
    allRelCtx (..),
    eraseCtx (..),
    shiftDTm (..),
    shiftInstDTm,
    substDTm (..),
    substDTm2 (..),
    substDTm2Shift,
    substDTm2Subst,
    substSubstDTm,
    substVal (..),
    substValAt (..),
    substValAtCons,
    substValAtNil,
 )
import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (
    ConfluentRR,
    Join1R (..),
    JoinR (..),
    StarR (..),
    diamondToConfluentRR,
    joinTransRR,
    starRTrans,
 )
import Data.Type.Equality ((:~:) (Refl))

{- Note [Direct diamond proof for relevance-guarded parallel reduction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Liu & Weirich (ICFP 2023, Section 4.1; @coq/par.v@), 'DPar' tracks an
erased relevance context @w :: ECtx@ so that 'P_Var' only accepts 'RRel'
variables. This invariant lets 'CP_Irrel', 'P_Abs', 'P_TAppL0Cong',
'P_TAppL0Beta', 'P_Conv', 'P_ConvCong', 'P_Reify', 'P_Ind*', and 'P_TreeInd*'
erase irrelevant arguments, type annotations, motives, and coercions without
losing confluence on untyped terms.

Because 'P_AppAbs', 'P_TAppL0Beta', 'P_IndZero', 'P_IndSucc', 'P_TreeIndLeaf',
and 'P_TreeIndFork' take a recursive 'DPar' premise on the scrutinee or head
rather than a bare redex, cast-wrapped redexes contract in one parallel step
and 'parDiamond' holds by direct mutual structural induction on 'DPar' and
'DCPar'.
-}

--------------------------------------------------------------------------------
-- Erased relevance contexts
--------------------------------------------------------------------------------

-- | Lookup of variable @x@ with relevance @r@ in erased context @w@.
data LookupECtx (w :: ECtx) (x :: Nat) (r :: Rel) where
    LEHere :: LookupECtx (r : w) Zero r
    LEThere :: LookupECtx w x r -> LookupECtx (r0 : w) (Succ x) r

-- | Lookup in an erased context is deterministic.
lookupECtxUnique :: LookupECtx w x r1 -> LookupECtx w x r2 -> r1 :~: r2
lookupECtxUnique LEHere LEHere = Refl
lookupECtxUnique (LEThere lk1) (LEThere lk2) = lookupECtxUnique lk1 lk2

-- | Witness that @w'@ inserts relevance @r0@ into @w@ at position @c@.
data ECtxIns (c :: Nat) (r0 :: Rel) (w :: ECtx) (w' :: ECtx) where
    ECInsZ :: ECtxIns Zero r0 w (r0 : w)
    ECInsS :: ECtxIns c r0 w w' -> ECtxIns (Succ c) r0 (r : w) (r : w')

-- | Inserting a binder shifts lookups across the insertion point.
lookupECtxIns ::
    forall c r0 w w' x r.
    ECtxIns c r0 w w' ->
    LookupECtx w x r ->
    LookupECtx w' (shiftVar c x) r
lookupECtxIns ECInsZ lk = LEThere lk
lookupECtxIns (ECInsS _) LEHere = LEHere
lookupECtxIns (ECInsS ins) (LEThere lk) = LEThere (lookupECtxIns ins lk)

-- | Split a 'RRel' lookup against an insertion point for substitution.
data VarSplit (c :: Nat) (r0 :: Rel) (w :: ECtx) (x :: Nat) where
    VarHere :: thick c x :~: Nothing -> r0 :~: RRel -> VarSplit c r0 w x
    VarOther ::
        foreach (y :: Nat) ->
        thick c x :~: Just y ->
        LookupECtx w y RRel ->
        VarSplit c r0 w x

lookupECtxSplit ::
    forall c r0 w w'.
    foreach (x :: Nat) ->
    ECtxIns c r0 w w' ->
    LookupECtx w' x RRel ->
    VarSplit c r0 w x
lookupECtxSplit Zero ECInsZ LEHere = VarHere Refl Refl
lookupECtxSplit (Succ x) ECInsZ (LEThere lk) = VarOther x Refl lk
lookupECtxSplit Zero (ECInsS _) LEHere = VarOther Zero Refl LEHere
lookupECtxSplit (Succ x) (ECInsS ins) (LEThere lk) = case lookupECtxSplit x ins lk of
    VarHere eq1 eq2 -> case eq1 of Refl -> VarHere Refl eq2
    VarOther y eq1 lky -> case eq1 of Refl -> VarOther (Succ y) Refl (LEThere lky)

-- | Pointwise ordering @w1 <= w2@ (every 'RRel' in @w2@ is also 'RRel' in @w1@).
data ECtxLe (w1 :: ECtx) (w2 :: ECtx) where
    ECLeNil :: ECtxLe [] []
    ECLeCons :: RelLe r1 r2 -> ECtxLe w1 w2 -> ECtxLe (r1 : w1) (r2 : w2)

-- | Reflexivity of 'ECtxLe'.
eCtxLeRefl :: foreach (w :: ECtx) -> ECtxLe w w
eCtxLeRefl [] = ECLeNil
eCtxLeRefl (_ : w) = ECLeCons RelLeRefl (eCtxLeRefl w)

-- | Resurrecting a context makes every entry at least as relevant.
eCtxLeMeet :: foreach (g :: DCtx) -> ECtxLe (allRelCtx g) (eraseCtx g)
eCtxLeMeet [] = ECLeNil
eCtxLeMeet (MkDCtxEntry (MkDelta RRel _) _ : g) = ECLeCons RelLeRefl (eCtxLeMeet g)
eCtxLeMeet (MkDCtxEntry (MkDelta RIrrel _) _ : g) = ECLeCons RelLeRI (eCtxLeMeet g)

-- | 'RRel' lookups transport to more-relevant contexts.
lookupECtxMono :: ECtxLe w1 w2 -> LookupECtx w2 x RRel -> LookupECtx w1 x RRel
lookupECtxMono le LEHere = case le of
    ECLeCons RelLeRefl _ -> LEHere
lookupECtxMono le (LEThere lk) = case le of
    ECLeCons _ rest -> LEThere (lookupECtxMono rest lk)

--------------------------------------------------------------------------------
-- Parallel reduction and joinability
--------------------------------------------------------------------------------

-- | Guarded parallel reduction for an argument of relevance @r@.
data DCPar (w :: ECtx) (r :: Rel) (a :: DTm) (b :: DTm) where
    CP_Rel :: DPar w a b -> DCPar w RRel a b
    CP_Irrel :: DCPar w RIrrel a b

cpIrrel :: foreach (a :: DTm) (b :: DTm) -> DCPar w RIrrel a b
cpIrrel _ _ = CP_Irrel

-- | Mode-aware parallel reduction @w |- a => b@.
data DPar (w :: ECtx) (a :: DTm) (b :: DTm) where
    P_Var :: foreach (x :: Nat) -> LookupECtx w x RRel -> DPar w (DVar x) (DVar x)
    P_Type :: DPar w DType DType
    P_Type0 :: DPar w DType0 DType0
    P_Type1 :: DPar w DType1 DType1
    P_Pi ::
        foreach (d :: Delta) ->
        DPar w a1 a2 ->
        DPar (RRel : w) b1 b2 ->
        DPar w (DPi d a1 b1) (DPi d a2 b2)
    P_Abs ::
        foreach (r :: Rel) (m :: Mode) ->
        DPar (r : w) b1 b2 ->
        DPar w (DAbs (MkDelta r m) ty1 b1) (DAbs (MkDelta r m) ty2 b2)
    P_AppCong ::
        foreach (r :: Rel) (m :: Mode) ->
        DPar w f1 f2 ->
        DCPar w r x1 x2 ->
        DPar w (DApp f1 (MkDelta r m) x1) (DApp f2 (MkDelta r m) x2)
    P_AppAbs ::
        foreach (r :: Rel) (m :: Mode) (x2 :: DTm) (b2 :: DTm) ->
        DPar w f1 (DAbs (MkDelta r m) ty b2) ->
        DCPar w r x1 x2 ->
        DPar w (DApp f1 (MkDelta r m) x1) (substDTm Zero x2 b2)
    P_AllL0 ::
        DPar (RRel : w) b1 b2 ->
        DPar w (DAllL0 b1) (DAllL0 b2)
    P_TLamL0 ::
        DPar (RIrrel : w) b1 b2 ->
        DPar w (DTLamL0 b1) (DTLamL0 b2)
    P_TAppL0Cong ::
        DPar w f1 f2 ->
        DPar w (DTAppL0 f1 a1) (DTAppL0 f2 a2)
    P_TAppL0Beta ::
        foreach (a2 :: DTm) (b2 :: DTm) ->
        DPar w f1 (DTLamL0 b2) ->
        DPar w (DTAppL0 f1 a1) (substDTm Zero a2 b2)
    P_Eq ::
        foreach (m :: Mode) ->
        DPar w a1 a2 ->
        DPar w b1 b2 ->
        DPar w (DEq m a1 b1) (DEq m a2 b2)
    P_Conv :: DPar w a1 a2 -> DPar w (DConv a1 g) a2
    P_ConvCong :: DPar w a1 a2 -> DPar w (DConv a1 g1) (DConv a2 g2)
    P_Reify :: foreach (m :: Mode) -> DPar w (DReify m g1) (DReify m g2)
    P_Void :: DPar w DVoid DVoid
    P_Nat :: DPar w DNat DNat
    P_Zero :: DPar w DZero DZero
    P_Succ :: DPar w a1 a2 -> DPar w (DSucc a1) (DSucc a2)
    P_IndZero ::
        DPar w a1 DZero ->
        DPar w a2 b2 ->
        DPar (RRel : w) a3 b3 ->
        DPar w (DInd a1 a2 a3 mot) b2
    P_IndSucc ::
        foreach (b1 :: DTm) (b3 :: DTm) ->
        DPar w a1 (DSucc b1) ->
        DPar w a2 b2 ->
        DPar (RRel : w) a3 b3 ->
        DPar w (DInd a1 a2 a3 mot) (DApp (substDTm Zero b1 b3) (MkDelta RRel ModeL) (DInd b1 b2 b3 mot'))
    P_IndCong ::
        DPar w a1 b1 ->
        DPar w a2 b2 ->
        DPar (RRel : w) a3 b3 ->
        DPar w (DInd a1 a2 a3 mot) (DInd b1 b2 b3 mot')
    P_Tree :: DPar w DTree DTree
    P_Leaf :: DPar w DLeaf DLeaf
    P_Fork :: DPar w l1 l2 -> DPar w r1 r2 -> DPar w (DFork l1 r1) (DFork l2 r2)
    P_TreeIndLeaf ::
        DPar w t1 DLeaf ->
        DPar w b1 b2 ->
        DPar (RRel : RRel : w) s1 s2 ->
        DPar w (DTreeInd t1 b1 s1 mot) b2
    P_TreeIndFork ::
        foreach (l :: DTm) (r :: DTm) (s2 :: DTm) ->
        DPar w t1 (DFork l r) ->
        DPar w b1 b2 ->
        DPar (RRel : RRel : w) s1 s2 ->
        DPar
            w
            (DTreeInd t1 b1 s1 mot)
            ( DApp
                (DApp (substDTm2 l r s2) (MkDelta RRel ModeL) (DTreeInd l b2 s2 mot'))
                (MkDelta RRel ModeL)
                (DTreeInd r b2 s2 mot')
            )
    P_TreeIndCong ::
        DPar w t1 t2 ->
        DPar w b1 b2 ->
        DPar (RRel : RRel : w) s1 s2 ->
        DPar w (DTreeInd t1 b1 s1 mot) (DTreeInd t2 b2 s2 mot')

-- | Reflexive-transitive closure of parallel reduction @w |- a =>* b@.
type DParStar w = StarR (DPar w)

-- | Guarded multi-step parallel reduction.
data DCParStar (w :: ECtx) (r :: Rel) (a :: DTm) (b :: DTm) where
    CPS_Rel :: DParStar w a b -> DCParStar w RRel a b
    CPS_Irrel :: DCParStar w RIrrel a b

-- | Joinability under parallel reduction @w |- a <=> b@.
type DJoins w = JoinR (DPar w)

-- | Guarded joinability.
data DCJoins (w :: ECtx) (r :: Rel) (a :: DTm) (b :: DTm) where
    CJ_Rel :: DJoins w a b -> DCJoins w RRel a b
    CJ_Irrel :: DCJoins w RIrrel a b

-- | Common one-step reduct witness for 'parDiamond'.
type ParJoin w = Join1R (DPar w)

-- | Common one-step guarded reduct witness for 'cparDiamond'.
type CParJoin w r = Join1R (DCPar w r)

-- | Common multi-step reduct witness for 'parStarConfluent'.
type ParStarJoin w = JoinR (DPar w)

--------------------------------------------------------------------------------
-- Structural lemmas (monotone context, shift, substitution, grading)
--------------------------------------------------------------------------------

-- | Guarded parallel reduction is monotone in context relevance.
cparMonoCtx :: ECtxLe w1 w2 -> DCPar w2 r a b -> DCPar w1 r a b
cparMonoCtx le (CP_Rel p) = CP_Rel (parMonoCtx le p)
cparMonoCtx _ CP_Irrel = CP_Irrel

-- | Parallel reduction is monotone in context relevance.
parMonoCtx :: ECtxLe w1 w2 -> DPar w2 a b -> DPar w1 a b
parMonoCtx le (P_Var x lk) = P_Var x (lookupECtxMono le lk)
parMonoCtx _ P_Type = P_Type
parMonoCtx _ P_Type0 = P_Type0
parMonoCtx _ P_Type1 = P_Type1
parMonoCtx le (P_Pi d p1 p2) = P_Pi d (parMonoCtx le p1) (parMonoCtx (ECLeCons RelLeRefl le) p2)
parMonoCtx le (P_Abs r m p) = P_Abs r m (parMonoCtx (ECLeCons RelLeRefl le) p)
parMonoCtx le (P_AppCong r m pf px) = P_AppCong r m (parMonoCtx le pf) (cparMonoCtx le px)
parMonoCtx le (P_AppAbs r m x2 b2 pf px) = P_AppAbs r m x2 b2 (parMonoCtx le pf) (cparMonoCtx le px)
parMonoCtx le (P_AllL0 p) = P_AllL0 (parMonoCtx (ECLeCons RelLeRefl le) p)
parMonoCtx le (P_TLamL0 p) = P_TLamL0 (parMonoCtx (ECLeCons RelLeRefl le) p)
parMonoCtx le (P_TAppL0Cong pf) = P_TAppL0Cong (parMonoCtx le pf)
parMonoCtx le (P_TAppL0Beta a2 b2 pf) = P_TAppL0Beta a2 b2 (parMonoCtx le pf)
parMonoCtx le (P_Eq m p1 p2) = P_Eq m (parMonoCtx le p1) (parMonoCtx le p2)
parMonoCtx le (P_Conv p) = P_Conv (parMonoCtx le p)
parMonoCtx le (P_ConvCong p) = P_ConvCong (parMonoCtx le p)
parMonoCtx _ (P_Reify m) = P_Reify m
parMonoCtx _ P_Void = P_Void
parMonoCtx _ P_Nat = P_Nat
parMonoCtx _ P_Zero = P_Zero
parMonoCtx le (P_Succ p) = P_Succ (parMonoCtx le p)
parMonoCtx le (P_IndZero p1 p2 p3) =
    P_IndZero (parMonoCtx le p1) (parMonoCtx le p2) (parMonoCtx (ECLeCons RelLeRefl le) p3)
parMonoCtx le (P_IndSucc b1 b3 p1 p2 p3) =
    P_IndSucc b1 b3 (parMonoCtx le p1) (parMonoCtx le p2) (parMonoCtx (ECLeCons RelLeRefl le) p3)
parMonoCtx le (P_IndCong p1 p2 p3) =
    P_IndCong (parMonoCtx le p1) (parMonoCtx le p2) (parMonoCtx (ECLeCons RelLeRefl le) p3)
parMonoCtx _ P_Tree = P_Tree
parMonoCtx _ P_Leaf = P_Leaf
parMonoCtx le (P_Fork p1 p2) = P_Fork (parMonoCtx le p1) (parMonoCtx le p2)
parMonoCtx le (P_TreeIndLeaf p1 p2 p3) =
    P_TreeIndLeaf
        (parMonoCtx le p1)
        (parMonoCtx le p2)
        (parMonoCtx (ECLeCons RelLeRefl (ECLeCons RelLeRefl le)) p3)
parMonoCtx le (P_TreeIndFork l r s2 p1 p2 p3) =
    P_TreeIndFork
        l
        r
        s2
        (parMonoCtx le p1)
        (parMonoCtx le p2)
        (parMonoCtx (ECLeCons RelLeRefl (ECLeCons RelLeRefl le)) p3)
parMonoCtx le (P_TreeIndCong p1 p2 p3) =
    P_TreeIndCong
        (parMonoCtx le p1)
        (parMonoCtx le p2)
        (parMonoCtx (ECLeCons RelLeRefl (ECLeCons RelLeRefl le)) p3)

-- | Guarded parallel reduction is preserved by weakening.
cparShift ::
    forall r0 w w' r a b.
    foreach (c :: Nat) ->
    ECtxIns c r0 w w' ->
    DCPar w r a b ->
    DCPar w' r (shiftDTm c a) (shiftDTm c b)
cparShift c ins (CP_Rel p) = CP_Rel (parShift c ins p)
cparShift _ _ CP_Irrel = CP_Irrel

-- | Parallel reduction is preserved by weakening.
parShift ::
    forall r0 w w' a b.
    foreach (c :: Nat) ->
    ECtxIns c r0 w w' ->
    DPar w a b ->
    DPar w' (shiftDTm c a) (shiftDTm c b)
parShift c ins (P_Var x lk) = P_Var (shiftVar c x) (lookupECtxIns ins lk)
parShift _ _ P_Type = P_Type
parShift _ _ P_Type0 = P_Type0
parShift _ _ P_Type1 = P_Type1
parShift c ins (P_Pi d p1 p2) = P_Pi d (parShift c ins p1) (parShift (Succ c) (ECInsS ins) p2)
parShift c ins (P_Abs r m p) = P_Abs r m (parShift (Succ c) (ECInsS ins) p)
parShift c ins (P_AppCong r m pf px) = P_AppCong r m (parShift c ins pf) (cparShift c ins px)
parShift c ins (P_AppAbs r m x2 b2 pf px) =
    case shiftInstDTm Zero c LEZero x2 b2 of
        Refl -> P_AppAbs r m (shiftDTm c x2) (shiftDTm (Succ c) b2) (parShift c ins pf) (cparShift c ins px)
parShift c ins (P_AllL0 p) = P_AllL0 (parShift (Succ c) (ECInsS ins) p)
parShift c ins (P_TLamL0 p) = P_TLamL0 (parShift (Succ c) (ECInsS ins) p)
parShift c ins (P_TAppL0Cong pf) = P_TAppL0Cong (parShift c ins pf)
parShift c ins (P_TAppL0Beta a2 b2 pf) =
    case shiftInstDTm Zero c LEZero a2 b2 of
        Refl -> P_TAppL0Beta (shiftDTm c a2) (shiftDTm (Succ c) b2) (parShift c ins pf)
parShift c ins (P_Eq m p1 p2) = P_Eq m (parShift c ins p1) (parShift c ins p2)
parShift c ins (P_Conv p) = P_Conv (parShift c ins p)
parShift c ins (P_ConvCong p) = P_ConvCong (parShift c ins p)
parShift _ _ (P_Reify m) = P_Reify m
parShift _ _ P_Void = P_Void
parShift _ _ P_Nat = P_Nat
parShift _ _ P_Zero = P_Zero
parShift c ins (P_Succ p) = P_Succ (parShift c ins p)
parShift c ins (P_IndZero p1 p2 p3) =
    P_IndZero (parShift c ins p1) (parShift c ins p2) (parShift (Succ c) (ECInsS ins) p3)
parShift c ins (P_IndSucc b1 b3 p1 p2 p3) =
    case shiftInstDTm Zero c LEZero b1 b3 of
        Refl ->
            P_IndSucc
                (shiftDTm c b1)
                (shiftDTm (Succ c) b3)
                (parShift c ins p1)
                (parShift c ins p2)
                (parShift (Succ c) (ECInsS ins) p3)
parShift c ins (P_IndCong p1 p2 p3) =
    P_IndCong (parShift c ins p1) (parShift c ins p2) (parShift (Succ c) (ECInsS ins) p3)
parShift _ _ P_Tree = P_Tree
parShift _ _ P_Leaf = P_Leaf
parShift c ins (P_Fork p1 p2) = P_Fork (parShift c ins p1) (parShift c ins p2)
parShift c ins (P_TreeIndLeaf p1 p2 p3) =
    P_TreeIndLeaf
        (parShift c ins p1)
        (parShift c ins p2)
        (parShift (Succ (Succ c)) (ECInsS (ECInsS ins)) p3)
parShift c ins (P_TreeIndFork l r s2 p1 p2 p3) =
    case substDTm2Shift c l r s2 of
        Refl ->
            P_TreeIndFork
                (shiftDTm c l)
                (shiftDTm c r)
                (shiftDTm (Succ (Succ c)) s2)
                (parShift c ins p1)
                (parShift c ins p2)
                (parShift (Succ (Succ c)) (ECInsS (ECInsS ins)) p3)
parShift c ins (P_TreeIndCong p1 p2 p3) =
    P_TreeIndCong
        (parShift c ins p1)
        (parShift c ins p2)
        (parShift (Succ (Succ c)) (ECInsS (ECInsS ins)) p3)

-- | Guarded parallel reduction is preserved by parallel substitution.
cparSubst ::
    forall r0 w w' r a1 a2 s1.
    foreach (c :: Nat) (s2 :: DTm) ->
    ECtxIns c r0 w w' ->
    DCPar w' r a1 a2 ->
    DCPar w r0 s1 s2 ->
    DCPar w r (substDTm c s1 a1) (substDTm c s2 a2)
cparSubst c s2 ins (CP_Rel p) ps = CP_Rel (parSubst c s2 ins p ps)
cparSubst _ _ _ CP_Irrel _ = CP_Irrel

-- | Parallel reduction is preserved by parallel substitution.
parSubst ::
    forall r0 w w' a1 a2 s1.
    foreach (c :: Nat) (s2 :: DTm) ->
    ECtxIns c r0 w w' ->
    DPar w' a1 a2 ->
    DCPar w r0 s1 s2 ->
    DPar w (substDTm c s1 a1) (substDTm c s2 a2)
parSubst _ _ ins (P_Var x lk) ps = case lookupECtxSplit x ins lk of
    VarHere eq1 eq2 -> case eq1 of
        Refl -> case eq2 of
            Refl -> case ps of
                CP_Rel p -> p
    VarOther y eq1 lky -> case eq1 of
        Refl -> P_Var y lky
parSubst _ _ _ P_Type _ = P_Type
parSubst _ _ _ P_Type0 _ = P_Type0
parSubst _ _ _ P_Type1 _ = P_Type1
parSubst c s2 ins (P_Pi d p1 p2) ps =
    P_Pi
        d
        (parSubst c s2 ins p1 ps)
        (parSubst (Succ c) (shiftDTm Zero s2) (ECInsS ins) p2 (cparShift Zero ECInsZ ps))
parSubst c s2 ins (P_Abs r m p) ps =
    P_Abs r m (parSubst (Succ c) (shiftDTm Zero s2) (ECInsS ins) p (cparShift Zero ECInsZ ps))
parSubst c s2 ins (P_AppCong r m pf px) ps =
    P_AppCong r m (parSubst c s2 ins pf ps) (cparSubst c s2 ins px ps)
parSubst c s2 ins (P_AppAbs r m x2 b2 pf px) ps =
    case substSubstDTm Zero c LEZero s2 x2 b2 of
        Refl ->
            P_AppAbs
                r
                m
                (substDTm c s2 x2)
                (substDTm (Succ c) (shiftDTm Zero s2) b2)
                (parSubst c s2 ins pf ps)
                (cparSubst c s2 ins px ps)
parSubst c s2 ins (P_AllL0 p) ps =
    P_AllL0 (parSubst (Succ c) (shiftDTm Zero s2) (ECInsS ins) p (cparShift Zero ECInsZ ps))
parSubst c s2 ins (P_TLamL0 p) ps =
    P_TLamL0 (parSubst (Succ c) (shiftDTm Zero s2) (ECInsS ins) p (cparShift Zero ECInsZ ps))
parSubst c s2 ins (P_TAppL0Cong pf) ps =
    P_TAppL0Cong (parSubst c s2 ins pf ps)
parSubst c s2 ins (P_TAppL0Beta a2 b2 pf) ps =
    case substSubstDTm Zero c LEZero s2 a2 b2 of
        Refl ->
            P_TAppL0Beta
                (substDTm c s2 a2)
                (substDTm (Succ c) (shiftDTm Zero s2) b2)
                (parSubst c s2 ins pf ps)
parSubst c s2 ins (P_Eq m p1 p2) ps =
    P_Eq m (parSubst c s2 ins p1 ps) (parSubst c s2 ins p2 ps)
parSubst c s2 ins (P_Conv p) ps = P_Conv (parSubst c s2 ins p ps)
parSubst c s2 ins (P_ConvCong p) ps = P_ConvCong (parSubst c s2 ins p ps)
parSubst _ _ _ (P_Reify m) _ = P_Reify m
parSubst _ _ _ P_Void _ = P_Void
parSubst _ _ _ P_Nat _ = P_Nat
parSubst _ _ _ P_Zero _ = P_Zero
parSubst c s2 ins (P_Succ p) ps = P_Succ (parSubst c s2 ins p ps)
parSubst c s2 ins (P_IndZero p1 p2 p3) ps =
    P_IndZero
        (parSubst c s2 ins p1 ps)
        (parSubst c s2 ins p2 ps)
        (parSubst (Succ c) (shiftDTm Zero s2) (ECInsS ins) p3 (cparShift Zero ECInsZ ps))
parSubst c s2 ins (P_IndSucc b1 b3 p1 p2 p3) ps =
    case substSubstDTm Zero c LEZero s2 b1 b3 of
        Refl ->
            P_IndSucc
                (substDTm c s2 b1)
                (substDTm (Succ c) (shiftDTm Zero s2) b3)
                (parSubst c s2 ins p1 ps)
                (parSubst c s2 ins p2 ps)
                (parSubst (Succ c) (shiftDTm Zero s2) (ECInsS ins) p3 (cparShift Zero ECInsZ ps))
parSubst c s2 ins (P_IndCong p1 p2 p3) ps =
    P_IndCong
        (parSubst c s2 ins p1 ps)
        (parSubst c s2 ins p2 ps)
        (parSubst (Succ c) (shiftDTm Zero s2) (ECInsS ins) p3 (cparShift Zero ECInsZ ps))
parSubst _ _ _ P_Tree _ = P_Tree
parSubst _ _ _ P_Leaf _ = P_Leaf
parSubst c s2 ins (P_Fork p1 p2) ps =
    P_Fork (parSubst c s2 ins p1 ps) (parSubst c s2 ins p2 ps)
parSubst c s2 ins (P_TreeIndLeaf p1 p2 p3) ps =
    P_TreeIndLeaf
        (parSubst c s2 ins p1 ps)
        (parSubst c s2 ins p2 ps)
        ( parSubst
            (Succ (Succ c))
            (shiftDTm Zero (shiftDTm Zero s2))
            (ECInsS (ECInsS ins))
            p3
            (cparShift Zero ECInsZ (cparShift Zero ECInsZ ps))
        )
parSubst c s2 ins (P_TreeIndFork l r s2' p1 p2 p3) ps =
    case substDTm2Subst c s2 l r s2' of
        Refl ->
            P_TreeIndFork
                (substDTm c s2 l)
                (substDTm c s2 r)
                (substDTm (Succ (Succ c)) (shiftDTm Zero (shiftDTm Zero s2)) s2')
                (parSubst c s2 ins p1 ps)
                (parSubst c s2 ins p2 ps)
                ( parSubst
                    (Succ (Succ c))
                    (shiftDTm Zero (shiftDTm Zero s2))
                    (ECInsS (ECInsS ins))
                    p3
                    (cparShift Zero ECInsZ (cparShift Zero ECInsZ ps))
                )
parSubst c s2 ins (P_TreeIndCong p1 p2 p3) ps =
    P_TreeIndCong
        (parSubst c s2 ins p1 ps)
        (parSubst c s2 ins p2 ps)
        ( parSubst
            (Succ (Succ c))
            (shiftDTm Zero (shiftDTm Zero s2))
            (ECInsS (ECInsS ins))
            p3
            (cparShift Zero ECInsZ (cparShift Zero ECInsZ ps))
        )

-- | Substitution at index 0 for parallel reduction.
parSubstZero ::
    forall r0 w a1 a2 s1.
    foreach (s2 :: DTm) ->
    DPar (r0 : w) a1 a2 ->
    DCPar w r0 s1 s2 ->
    DPar w (substDTm Zero s1 a1) (substDTm Zero s2 a2)
parSubstZero s2 = parSubst Zero s2 ECInsZ

-- | Two-variable substitution for 'DTreeInd' step branches.
parSubst2 ::
    forall w s1 s2 l1 r1.
    foreach (l2 :: DTm) (r2 :: DTm) ->
    DPar (RRel : RRel : w) s1 s2 ->
    DCPar w RRel l1 l2 ->
    DCPar w RRel r1 r2 ->
    DPar w (substDTm2 l1 r1 s1) (substDTm2 l2 r2 s2)
parSubst2 l2 r2 ps pl pr =
    parSubstZero l2 (parSubstZero (shiftDTm Zero r2) ps (cparShift Zero ECInsZ pr)) pl

-- | Left-endpoint reflexivity (grading) of guarded parallel reduction.
cparGradeL :: DCPar w r a b -> DCPar w r a a
cparGradeL (CP_Rel p) = CP_Rel (parGradeL p)
cparGradeL CP_Irrel = CP_Irrel

-- | Right-endpoint reflexivity (grading) of guarded parallel reduction.
cparGradeR :: DCPar w r a b -> DCPar w r b b
cparGradeR (CP_Rel p) = CP_Rel (parGradeR p)
cparGradeR CP_Irrel = CP_Irrel

-- | Left-endpoint reflexivity (grading) of parallel reduction.
parGradeL :: DPar w a b -> DPar w a a
parGradeL (P_Var x lk) = P_Var x lk
parGradeL P_Type = P_Type
parGradeL P_Type0 = P_Type0
parGradeL P_Type1 = P_Type1
parGradeL (P_Pi d p1 p2) = P_Pi d (parGradeL p1) (parGradeL p2)
parGradeL (P_Abs r m p) = P_Abs r m (parGradeL p)
parGradeL (P_AppCong r m pf px) = P_AppCong r m (parGradeL pf) (cparGradeL px)
parGradeL (P_AppAbs r m _ _ pf px) = P_AppCong r m (parGradeL pf) (cparGradeL px)
parGradeL (P_AllL0 p) = P_AllL0 (parGradeL p)
parGradeL (P_TLamL0 p) = P_TLamL0 (parGradeL p)
parGradeL (P_TAppL0Cong pf) = P_TAppL0Cong (parGradeL pf)
parGradeL (P_TAppL0Beta _ _ pf) = P_TAppL0Cong (parGradeL pf)
parGradeL (P_Eq m p1 p2) = P_Eq m (parGradeL p1) (parGradeL p2)
parGradeL (P_Conv p) = P_ConvCong (parGradeL p)
parGradeL (P_ConvCong p) = P_ConvCong (parGradeL p)
parGradeL (P_Reify m) = P_Reify m
parGradeL P_Void = P_Void
parGradeL P_Nat = P_Nat
parGradeL P_Zero = P_Zero
parGradeL (P_Succ p) = P_Succ (parGradeL p)
parGradeL (P_IndZero p1 p2 p3) = P_IndCong (parGradeL p1) (parGradeL p2) (parGradeL p3)
parGradeL (P_IndSucc _ _ p1 p2 p3) = P_IndCong (parGradeL p1) (parGradeL p2) (parGradeL p3)
parGradeL (P_IndCong p1 p2 p3) = P_IndCong (parGradeL p1) (parGradeL p2) (parGradeL p3)
parGradeL P_Tree = P_Tree
parGradeL P_Leaf = P_Leaf
parGradeL (P_Fork p1 p2) = P_Fork (parGradeL p1) (parGradeL p2)
parGradeL (P_TreeIndLeaf p1 p2 p3) = P_TreeIndCong (parGradeL p1) (parGradeL p2) (parGradeL p3)
parGradeL (P_TreeIndFork _ _ _ p1 p2 p3) = P_TreeIndCong (parGradeL p1) (parGradeL p2) (parGradeL p3)
parGradeL (P_TreeIndCong p1 p2 p3) = P_TreeIndCong (parGradeL p1) (parGradeL p2) (parGradeL p3)

-- | Right-endpoint reflexivity (grading) of parallel reduction.
parGradeR :: DPar w a b -> DPar w b b
parGradeR (P_Var x lk) = P_Var x lk
parGradeR P_Type = P_Type
parGradeR P_Type0 = P_Type0
parGradeR P_Type1 = P_Type1
parGradeR (P_Pi d p1 p2) = P_Pi d (parGradeR p1) (parGradeR p2)
parGradeR (P_Abs r m p) = P_Abs r m (parGradeR p)
parGradeR (P_AppCong r m pf px) = P_AppCong r m (parGradeR pf) (cparGradeR px)
parGradeR (P_AppAbs _ _ x2 _ pf px) = case parGradeR pf of
    P_Abs _ _ pb -> parSubstZero x2 pb (cparGradeR px)
parGradeR (P_AllL0 p) = P_AllL0 (parGradeR p)
parGradeR (P_TLamL0 p) = P_TLamL0 (parGradeR p)
parGradeR (P_TAppL0Cong pf) = P_TAppL0Cong (parGradeR pf)
parGradeR (P_TAppL0Beta a2 _ pf) = case parGradeR pf of
    P_TLamL0 pb -> parSubstZero a2 pb (cpIrrel a2 a2)
parGradeR (P_Eq m p1 p2) = P_Eq m (parGradeR p1) (parGradeR p2)
parGradeR (P_Conv p) = parGradeR p
parGradeR (P_ConvCong p) = P_ConvCong (parGradeR p)
parGradeR (P_Reify m) = P_Reify m
parGradeR P_Void = P_Void
parGradeR P_Nat = P_Nat
parGradeR P_Zero = P_Zero
parGradeR (P_Succ p) = P_Succ (parGradeR p)
parGradeR (P_IndZero _ p2 _) = parGradeR p2
parGradeR (P_IndSucc b1 _ p1 p2 p3) = case parGradeR p1 of
    P_Succ pb1 ->
        P_AppCong
            RRel
            ModeL
            (parSubstZero b1 (parGradeR p3) (CP_Rel pb1))
            (CP_Rel (P_IndCong pb1 (parGradeR p2) (parGradeR p3)))
parGradeR (P_IndCong p1 p2 p3) = P_IndCong (parGradeR p1) (parGradeR p2) (parGradeR p3)
parGradeR P_Tree = P_Tree
parGradeR P_Leaf = P_Leaf
parGradeR (P_Fork p1 p2) = P_Fork (parGradeR p1) (parGradeR p2)
parGradeR (P_TreeIndLeaf _ p2 _) = parGradeR p2
parGradeR (P_TreeIndFork l r _ p1 p2 p3) = case parGradeR p1 of
    P_Fork pl pr ->
        P_AppCong
            RRel
            ModeL
            ( P_AppCong
                RRel
                ModeL
                (parSubst2 l r (parGradeR p3) (CP_Rel pl) (CP_Rel pr))
                (CP_Rel (P_TreeIndCong pl (parGradeR p2) (parGradeR p3)))
            )
            (CP_Rel (P_TreeIndCong pr (parGradeR p2) (parGradeR p3)))
parGradeR (P_TreeIndCong p1 p2 p3) = P_TreeIndCong (parGradeR p1) (parGradeR p2) (parGradeR p3)

-- | Grade the right endpoint of a multi-step parallel reduction given a left grading.
parStarGradeR :: DPar w a a -> DParStar w a b -> DPar w b b
parStarGradeR pa StarRRefl = pa
parStarGradeR _ (StarRStep _ p rest) = parStarGradeR (parGradeR p) rest

--------------------------------------------------------------------------------
-- Diamond property and Church-Rosser confluence
--------------------------------------------------------------------------------

-- | One-step diamond property for guarded parallel reduction.
cparDiamond :: DCPar w r a b1 -> DCPar w r a b2 -> CParJoin w r b1 b2
cparDiamond (CP_Rel p1) (CP_Rel p2) = case parDiamond p1 p2 of
    MkJoin1R c q1 q2 -> MkJoin1R c (CP_Rel q1) (CP_Rel q2)
cparDiamond CP_Irrel CP_Irrel = MkJoin1R DZero CP_Irrel CP_Irrel

-- | One-step diamond property for parallel reduction (ICFP 2023, Lemma 4.2).
parDiamond :: DPar w a b1 -> DPar w a b2 -> ParJoin w b1 b2
parDiamond (P_Var x lk) (P_Var _ _) = MkJoin1R (DVar x) (P_Var x lk) (P_Var x lk)
parDiamond P_Type P_Type = MkJoin1R DType P_Type P_Type
parDiamond P_Type0 P_Type0 = MkJoin1R DType0 P_Type0 P_Type0
parDiamond P_Type1 P_Type1 = MkJoin1R DType1 P_Type1 P_Type1
parDiamond (P_Pi d p11 p12) (P_Pi _ p21 p22) = case parDiamond p11 p21 of
    MkJoin1R c1 q11 q21 -> case parDiamond p12 p22 of
        MkJoin1R c2 q12 q22 -> MkJoin1R (DPi d c1 c2) (P_Pi d q11 q12) (P_Pi d q21 q22)
parDiamond (P_Abs r m p1) (P_Abs _ _ p2) = case parDiamond p1 p2 of
    MkJoin1R c q1 q2 -> MkJoin1R (DAbs (MkDelta r m) DZero c) (P_Abs r m q1) (P_Abs r m q2)
parDiamond (P_AppCong r m pf1 px1) (P_AppCong _ _ pf2 px2) = case parDiamond pf1 pf2 of
    MkJoin1R cf qf1 qf2 -> case cparDiamond px1 px2 of
        MkJoin1R cx qx1 qx2 -> MkJoin1R (DApp cf (MkDelta r m) cx) (P_AppCong r m qf1 qx1) (P_AppCong r m qf2 qx2)
parDiamond (P_AppCong r m pf1 px1) (P_AppAbs _ _ _ _ pf2 px2) = case parDiamond pf1 pf2 of
    MkJoin1R c qf1 (P_Abs _ _ qb2) -> case c of
        DAbs _ _ b0 -> case cparDiamond px1 px2 of
            MkJoin1R cx qx1 qx2 -> MkJoin1R (substDTm Zero cx b0) (P_AppAbs r m cx b0 qf1 qx1) (parSubstZero cx qb2 qx2)
parDiamond (P_AppAbs r m _ _ pf1 px1) (P_AppCong _ _ pf2 px2) = case parDiamond pf1 pf2 of
    MkJoin1R c (P_Abs _ _ qb1) qf2 -> case c of
        DAbs _ _ b0 -> case cparDiamond px1 px2 of
            MkJoin1R cx qx1 qx2 -> MkJoin1R (substDTm Zero cx b0) (parSubstZero cx qb1 qx1) (P_AppAbs r m cx b0 qf2 qx2)
parDiamond (P_AppAbs _ _ _ _ pf1 px1) (P_AppAbs _ _ _ _ pf2 px2) = case parDiamond pf1 pf2 of
    MkJoin1R c (P_Abs _ _ qb1) (P_Abs _ _ qb2) -> case c of
        DAbs _ _ b0 -> case cparDiamond px1 px2 of
            MkJoin1R cx qx1 qx2 -> MkJoin1R (substDTm Zero cx b0) (parSubstZero cx qb1 qx1) (parSubstZero cx qb2 qx2)
parDiamond (P_AllL0 p1) (P_AllL0 p2) = case parDiamond p1 p2 of
    MkJoin1R c q1 q2 -> MkJoin1R (DAllL0 c) (P_AllL0 q1) (P_AllL0 q2)
parDiamond (P_TLamL0 p1) (P_TLamL0 p2) = case parDiamond p1 p2 of
    MkJoin1R c q1 q2 -> MkJoin1R (DTLamL0 c) (P_TLamL0 q1) (P_TLamL0 q2)
parDiamond (P_TAppL0Cong pf1) (P_TAppL0Cong pf2) = case parDiamond pf1 pf2 of
    MkJoin1R cf qf1 qf2 -> MkJoin1R (DTAppL0 cf DZero) (P_TAppL0Cong qf1) (P_TAppL0Cong qf2)
parDiamond (P_TAppL0Cong pf1) (P_TAppL0Beta a2 _ pf2) = case parDiamond pf1 pf2 of
    MkJoin1R c qf1 (P_TLamL0 qb2) -> case c of
        DTLamL0 b0 ->
            MkJoin1R (substDTm Zero DZero b0) (P_TAppL0Beta DZero b0 qf1) (parSubstZero DZero qb2 (cpIrrel a2 DZero))
parDiamond (P_TAppL0Beta a1 _ pf1) (P_TAppL0Cong pf2) = case parDiamond pf1 pf2 of
    MkJoin1R c (P_TLamL0 qb1) qf2 -> case c of
        DTLamL0 b0 ->
            MkJoin1R (substDTm Zero DZero b0) (parSubstZero DZero qb1 (cpIrrel a1 DZero)) (P_TAppL0Beta DZero b0 qf2)
parDiamond (P_TAppL0Beta a1 _ pf1) (P_TAppL0Beta a2 _ pf2) = case parDiamond pf1 pf2 of
    MkJoin1R c (P_TLamL0 qb1) (P_TLamL0 qb2) -> case c of
        DTLamL0 b0 ->
            MkJoin1R (substDTm Zero DZero b0) (parSubstZero DZero qb1 (cpIrrel a1 DZero)) (parSubstZero DZero qb2 (cpIrrel a2 DZero))
parDiamond (P_Eq m p11 p12) (P_Eq _ p21 p22) = case parDiamond p11 p21 of
    MkJoin1R c1 q11 q21 -> case parDiamond p12 p22 of
        MkJoin1R c2 q12 q22 -> MkJoin1R (DEq m c1 c2) (P_Eq m q11 q12) (P_Eq m q21 q22)
parDiamond (P_Conv p1) (P_Conv p2) = parDiamond p1 p2
parDiamond (P_Conv p1) (P_ConvCong p2) = case parDiamond p1 p2 of
    MkJoin1R c q1 q2 -> MkJoin1R c q1 (P_Conv q2)
parDiamond (P_ConvCong p1) (P_Conv p2) = case parDiamond p1 p2 of
    MkJoin1R c q1 q2 -> MkJoin1R c (P_Conv q1) q2
parDiamond (P_ConvCong p1) (P_ConvCong p2) = case parDiamond p1 p2 of
    MkJoin1R c q1 q2 -> MkJoin1R c (P_Conv q1) (P_Conv q2)
parDiamond (P_Reify m) (P_Reify _) = MkJoin1R (DReify m (DCoRefl DZero)) (P_Reify m) (P_Reify m)
parDiamond P_Void P_Void = MkJoin1R DVoid P_Void P_Void
parDiamond P_Nat P_Nat = MkJoin1R DNat P_Nat P_Nat
parDiamond P_Zero P_Zero = MkJoin1R DZero P_Zero P_Zero
parDiamond (P_Succ p1) (P_Succ p2) = case parDiamond p1 p2 of
    MkJoin1R c q1 q2 -> MkJoin1R (DSucc c) (P_Succ q1) (P_Succ q2)
parDiamond (P_IndZero _ p12 _) (P_IndZero _ p22 _) = parDiamond p12 p22
parDiamond (P_IndZero p11 _ _) (P_IndSucc _ _ p21 _ _) = case parDiamond p11 p21 of
    MkJoin1R _ P_Zero q2 -> case q2 of {}
parDiamond (P_IndZero p11 p12 p13) (P_IndCong p21 p22 p23) = case parDiamond p11 p21 of
    MkJoin1R _ P_Zero q21 -> case parDiamond p12 p22 of
        MkJoin1R c2 q12 q22 -> case parDiamond p13 p23 of
            MkJoin1R _ _ q23 -> MkJoin1R c2 q12 (P_IndZero q21 q22 q23)
parDiamond (P_IndSucc _ _ p11 _ _) (P_IndZero p21 _ _) = case parDiamond p11 p21 of
    MkJoin1R _ q1 P_Zero -> case q1 of {}
parDiamond (P_IndSucc _ _ p11 p12 p13) (P_IndSucc _ _ p21 p22 p23) = case parDiamond p11 p21 of
    MkJoin1R c1 (P_Succ q11) (P_Succ q21) -> case c1 of
        DSucc d1 -> case parDiamond p12 p22 of
            MkJoin1R d2 q12 q22 -> case parDiamond p13 p23 of
                MkJoin1R d3 q13 q23 ->
                    MkJoin1R
                        (DApp (substDTm Zero d1 d3) (MkDelta RRel ModeL) (DInd d1 d2 d3 DZero))
                        (P_AppCong RRel ModeL (parSubstZero d1 q13 (CP_Rel q11)) (CP_Rel (P_IndCong q11 q12 q13)))
                        (P_AppCong RRel ModeL (parSubstZero d1 q23 (CP_Rel q21)) (CP_Rel (P_IndCong q21 q22 q23)))
parDiamond (P_IndSucc _ _ p11 p12 p13) (P_IndCong p21 p22 p23) = case parDiamond p11 p21 of
    MkJoin1R c1 (P_Succ q11) q21 -> case c1 of
        DSucc d1 -> case parDiamond p12 p22 of
            MkJoin1R d2 q12 q22 -> case parDiamond p13 p23 of
                MkJoin1R d3 q13 q23 ->
                    MkJoin1R
                        (DApp (substDTm Zero d1 d3) (MkDelta RRel ModeL) (DInd d1 d2 d3 DZero))
                        (P_AppCong RRel ModeL (parSubstZero d1 q13 (CP_Rel q11)) (CP_Rel (P_IndCong q11 q12 q13)))
                        (P_IndSucc d1 d3 q21 q22 q23)
parDiamond (P_IndCong p11 p12 p13) (P_IndZero p21 p22 p23) = case parDiamond p11 p21 of
    MkJoin1R _ q11 P_Zero -> case parDiamond p12 p22 of
        MkJoin1R c2 q12 q22 -> case parDiamond p13 p23 of
            MkJoin1R _ q13 _ -> MkJoin1R c2 (P_IndZero q11 q12 q13) q22
parDiamond (P_IndCong p11 p12 p13) (P_IndSucc _ _ p21 p22 p23) = case parDiamond p11 p21 of
    MkJoin1R c1 q11 (P_Succ q21) -> case c1 of
        DSucc d1 -> case parDiamond p12 p22 of
            MkJoin1R d2 q12 q22 -> case parDiamond p13 p23 of
                MkJoin1R d3 q13 q23 ->
                    MkJoin1R
                        (DApp (substDTm Zero d1 d3) (MkDelta RRel ModeL) (DInd d1 d2 d3 DZero))
                        (P_IndSucc d1 d3 q11 q12 q13)
                        (P_AppCong RRel ModeL (parSubstZero d1 q23 (CP_Rel q21)) (CP_Rel (P_IndCong q21 q22 q23)))
parDiamond (P_IndCong p11 p12 p13) (P_IndCong p21 p22 p23) = case parDiamond p11 p21 of
    MkJoin1R d1 q11 q21 -> case parDiamond p12 p22 of
        MkJoin1R d2 q12 q22 -> case parDiamond p13 p23 of
            MkJoin1R d3 q13 q23 ->
                MkJoin1R (DInd d1 d2 d3 DZero) (P_IndCong q11 q12 q13) (P_IndCong q21 q22 q23)
parDiamond P_Tree P_Tree = MkJoin1R DTree P_Tree P_Tree
parDiamond P_Leaf P_Leaf = MkJoin1R DLeaf P_Leaf P_Leaf
parDiamond (P_Fork p11 p12) (P_Fork p21 p22) = case parDiamond p11 p21 of
    MkJoin1R c1 q11 q21 -> case parDiamond p12 p22 of
        MkJoin1R c2 q12 q22 -> MkJoin1R (DFork c1 c2) (P_Fork q11 q12) (P_Fork q21 q22)
parDiamond (P_TreeIndLeaf _ p12 _) (P_TreeIndLeaf _ p22 _) = parDiamond p12 p22
parDiamond (P_TreeIndLeaf p11 _ _) (P_TreeIndFork _ _ _ p21 _ _) = case parDiamond p11 p21 of
    MkJoin1R _ P_Leaf q2 -> case q2 of {}
parDiamond (P_TreeIndLeaf p11 p12 p13) (P_TreeIndCong p21 p22 p23) = case parDiamond p11 p21 of
    MkJoin1R _ P_Leaf q21 -> case parDiamond p12 p22 of
        MkJoin1R c2 q12 q22 -> case parDiamond p13 p23 of
            MkJoin1R _ _ q23 -> MkJoin1R c2 q12 (P_TreeIndLeaf q21 q22 q23)
parDiamond (P_TreeIndFork _ _ _ p11 _ _) (P_TreeIndLeaf p21 _ _) = case parDiamond p11 p21 of
    MkJoin1R _ q1 P_Leaf -> case q1 of {}
parDiamond (P_TreeIndFork _ _ _ p11 p12 p13) (P_TreeIndFork _ _ _ p21 p22 p23) = case parDiamond p11 p21 of
    MkJoin1R c1 (P_Fork q1l q1r) (P_Fork q2l q2r) -> case c1 of
        DFork dl dr -> case parDiamond p12 p22 of
            MkJoin1R d2 q12 q22 -> case parDiamond p13 p23 of
                MkJoin1R d3 q13 q23 ->
                    MkJoin1R
                        ( DApp
                            (DApp (substDTm2 dl dr d3) (MkDelta RRel ModeL) (DTreeInd dl d2 d3 DZero))
                            (MkDelta RRel ModeL)
                            (DTreeInd dr d2 d3 DZero)
                        )
                        ( P_AppCong
                            RRel
                            ModeL
                            (P_AppCong RRel ModeL (parSubst2 dl dr q13 (CP_Rel q1l) (CP_Rel q1r)) (CP_Rel (P_TreeIndCong q1l q12 q13)))
                            (CP_Rel (P_TreeIndCong q1r q12 q13))
                        )
                        ( P_AppCong
                            RRel
                            ModeL
                            (P_AppCong RRel ModeL (parSubst2 dl dr q23 (CP_Rel q2l) (CP_Rel q2r)) (CP_Rel (P_TreeIndCong q2l q22 q23)))
                            (CP_Rel (P_TreeIndCong q2r q22 q23))
                        )
parDiamond (P_TreeIndFork _ _ _ p11 p12 p13) (P_TreeIndCong p21 p22 p23) = case parDiamond p11 p21 of
    MkJoin1R c1 (P_Fork q1l q1r) q21 -> case c1 of
        DFork dl dr -> case parDiamond p12 p22 of
            MkJoin1R d2 q12 q22 -> case parDiamond p13 p23 of
                MkJoin1R d3 q13 q23 ->
                    MkJoin1R
                        ( DApp
                            (DApp (substDTm2 dl dr d3) (MkDelta RRel ModeL) (DTreeInd dl d2 d3 DZero))
                            (MkDelta RRel ModeL)
                            (DTreeInd dr d2 d3 DZero)
                        )
                        ( P_AppCong
                            RRel
                            ModeL
                            (P_AppCong RRel ModeL (parSubst2 dl dr q13 (CP_Rel q1l) (CP_Rel q1r)) (CP_Rel (P_TreeIndCong q1l q12 q13)))
                            (CP_Rel (P_TreeIndCong q1r q12 q13))
                        )
                        (P_TreeIndFork dl dr d3 q21 q22 q23)
parDiamond (P_TreeIndCong p11 p12 p13) (P_TreeIndLeaf p21 p22 p23) = case parDiamond p11 p21 of
    MkJoin1R _ q11 P_Leaf -> case parDiamond p12 p22 of
        MkJoin1R c2 q12 q22 -> case parDiamond p13 p23 of
            MkJoin1R _ q13 _ -> MkJoin1R c2 (P_TreeIndLeaf q11 q12 q13) q22
parDiamond (P_TreeIndCong p11 p12 p13) (P_TreeIndFork _ _ _ p21 p22 p23) = case parDiamond p11 p21 of
    MkJoin1R c1 q11 (P_Fork q2l q2r) -> case c1 of
        DFork dl dr -> case parDiamond p12 p22 of
            MkJoin1R d2 q12 q22 -> case parDiamond p13 p23 of
                MkJoin1R d3 q13 q23 ->
                    MkJoin1R
                        ( DApp
                            (DApp (substDTm2 dl dr d3) (MkDelta RRel ModeL) (DTreeInd dl d2 d3 DZero))
                            (MkDelta RRel ModeL)
                            (DTreeInd dr d2 d3 DZero)
                        )
                        (P_TreeIndFork dl dr d3 q11 q12 q13)
                        ( P_AppCong
                            RRel
                            ModeL
                            (P_AppCong RRel ModeL (parSubst2 dl dr q23 (CP_Rel q2l) (CP_Rel q2r)) (CP_Rel (P_TreeIndCong q2l q22 q23)))
                            (CP_Rel (P_TreeIndCong q2r q22 q23))
                        )
parDiamond (P_TreeIndCong p11 p12 p13) (P_TreeIndCong p21 p22 p23) = case parDiamond p11 p21 of
    MkJoin1R d1 q11 q21 -> case parDiamond p12 p22 of
        MkJoin1R d2 q12 q22 -> case parDiamond p13 p23 of
            MkJoin1R d3 q13 q23 ->
                MkJoin1R (DTreeInd d1 d2 d3 DZero) (P_TreeIndCong q11 q12 q13) (P_TreeIndCong q21 q22 q23)

-- | Transitivity of multi-step parallel reduction.
parStarTrans :: DParStar w a b -> DParStar w b c -> DParStar w a c
parStarTrans = starRTrans

-- | Multi-step parallel reduction is monotone in context relevance.
parStarMonoCtx :: ECtxLe w1 w2 -> DParStar w2 a b -> DParStar w1 a b
parStarMonoCtx _ StarRRefl = StarRRefl
parStarMonoCtx le (StarRStep mid p rest) = StarRStep mid (parMonoCtx le p) (parStarMonoCtx le rest)

-- | Multi-step parallel reduction is preserved by weakening.
parStarShift ::
    forall r0 w w' a b.
    foreach (c :: Nat) ->
    ECtxIns c r0 w w' ->
    DParStar w a b ->
    DParStar w' (shiftDTm c a) (shiftDTm c b)
parStarShift _ _ StarRRefl = StarRRefl
parStarShift c ins (StarRStep mid p rest) =
    StarRStep (shiftDTm c mid) (parShift c ins p) (parStarShift c ins rest)

-- | Substitute a fixed well-graded term into a multi-step parallel reduction.
parStarSubstFixed ::
    forall r0 w w' a1 a2.
    foreach (c :: Nat) (s :: DTm) ->
    ECtxIns c r0 w w' ->
    DParStar w' a1 a2 ->
    DCPar w r0 s s ->
    DParStar w (substDTm c s a1) (substDTm c s a2)
parStarSubstFixed _ _ _ StarRRefl _ = StarRRefl
parStarSubstFixed c s ins (StarRStep mid p rest) ps =
    StarRStep (substDTm c s mid) (parSubst c s ins p ps) (parStarSubstFixed c s ins rest ps)

-- | Step a substituted argument through a fixed well-graded body.
parStarSubstArg ::
    forall r0 w w' s1 s2.
    foreach (c :: Nat) (a :: DTm) (s2' :: DTm) ->
    s2' :~: s2 ->
    ECtxIns c r0 w w' ->
    DPar w' a a ->
    DCParStar w r0 s1 s2 ->
    DParStar w (substDTm c s1 a) (substDTm c s2 a)
parStarSubstArg _ _ _ Refl _ _ (CPS_Rel StarRRefl) = StarRRefl
parStarSubstArg c a s2' Refl ins pa (CPS_Rel (StarRStep mid ps rest)) =
    StarRStep (substDTm c mid a) (parSubst c mid ins pa (CP_Rel ps)) (parStarSubstArg c a s2' Refl ins pa (CPS_Rel rest))
parStarSubstArg c a s2' Refl ins pa CPS_Irrel =
    StarRStep (substDTm c s2' a) (parSubst c s2' ins pa (CP_Irrel :: DCPar w RIrrel s1 s2')) StarRRefl

-- | Substitute a multi-step reducing term into a graded multi-step reduction.
parStarSubst ::
    forall r0 w w' a1 s1.
    foreach (c :: Nat) (a2 :: DTm) (s1' :: DTm) (s2 :: DTm) ->
    s1' :~: s1 ->
    ECtxIns c r0 w w' ->
    DPar w' a1 a1 ->
    DParStar w' a1 a2 ->
    DCPar w r0 s1 s1 ->
    DCParStar w r0 s1 s2 ->
    DParStar w (substDTm c s1 a1) (substDTm c s2 a2)
parStarSubst c a2 s1' s2 Refl ins pa1 stepsA ps1 stepsS =
    parStarTrans
        (parStarSubstFixed c s1' ins stepsA ps1)
        (parStarSubstArg c a2 s2 Refl ins (parStarGradeR pa1 stepsA) stepsS)

-- | Strip lemma: one step and a multi-step path join.
parStrip ::
    foreach (b :: DTm) ->
    DPar w a b ->
    DParStar w a c ->
    ParStarJoin w b c
parStrip b p StarRRefl = MkJoinR b StarRRefl (StarRStep b p StarRRefl)
parStrip _ p (StarRStep _ p1 rest) = case parDiamond p p1 of
    MkJoin1R d q1 q2 -> case parStrip d q2 rest of
        MkJoinR e r1 r2 -> MkJoinR e (StarRStep d q1 r1) r2

-- | Church-Rosser confluence for multi-step parallel reduction.
parStarConfluent ::
    foreach (c :: DTm) ->
    DParStar w a b ->
    DParStar w a c ->
    ParStarJoin w b c
parStarConfluent c StarRRefl q = MkJoinR c q StarRRefl
parStarConfluent _ (StarRStep mid p rest) q = case parStrip mid p q of
    MkJoinR d r1 r2 -> case parStarConfluent d rest r1 of
        MkJoinR e s1 s2 -> MkJoinR e s1 (parStarTrans r2 s2)

-- | Retained-peak Church-Rosser confluence via @dependent-math@'s 'diamondToConfluentRR'.
parConfluentRR :: ConfluentRR (DPar w)
parConfluentRR = diamondToConfluentRR (\_ -> parDiamond)

-- | Retained-midpoint transitivity of joinability via @dependent-math@'s 'joinTransRR'.
joinsTransRR :: foreach (b :: DTm) -> DJoins w a b -> DJoins w b c -> DJoins w a c
joinsTransRR = joinTransRR parConfluentRR

-- | Reflexivity of joinability.
joinsRefl :: foreach (a :: DTm) -> DJoins w a a
joinsRefl a = MkJoinR a StarRRefl StarRRefl

-- | Symmetry of joinability.
joinsSym :: DJoins w a b -> DJoins w b a
joinsSym (MkJoinR c p1 p2) = MkJoinR c p2 p1

-- | Transitivity of joinability via Church-Rosser confluence.
joinsTrans :: DJoins w a b -> DJoins w b c -> DJoins w a c
joinsTrans (MkJoinR d1 p1 p2) (MkJoinR d2 q1 q2) = case parStarConfluent d2 p2 q1 of
    MkJoinR e r1 r2 -> MkJoinR e (parStarTrans p1 r1) (parStarTrans q2 r2)

-- | Joinability is monotone in context relevance.
joinsMonoCtx :: ECtxLe w1 w2 -> DJoins w2 a b -> DJoins w1 a b
joinsMonoCtx le (MkJoinR c p1 p2) = MkJoinR c (parStarMonoCtx le p1) (parStarMonoCtx le p2)

-- | Joinability is preserved by weakening.
joinsShift ::
    forall r0 w w' a b.
    foreach (c :: Nat) ->
    ECtxIns c r0 w w' ->
    DJoins w a b ->
    DJoins w' (shiftDTm c a) (shiftDTm c b)
joinsShift c ins (MkJoinR mid p1 p2) =
    MkJoinR (shiftDTm c mid) (parStarShift c ins p1) (parStarShift c ins p2)

-- | Substitute a fixed well-graded term into a joinability proof.
joinsSubstFixed ::
    forall r0 w w' a1 a2.
    foreach (c :: Nat) (s :: DTm) ->
    ECtxIns c r0 w w' ->
    DJoins w' a1 a2 ->
    DCPar w r0 s s ->
    DJoins w (substDTm c s a1) (substDTm c s a2)
joinsSubstFixed c s ins (MkJoinR mid p1 p2) ps =
    MkJoinR (substDTm c s mid) (parStarSubstFixed c s ins p1 ps) (parStarSubstFixed c s ins p2 ps)

-- | Substitute joinable well-graded terms into a joinability proof.
joinsSubst ::
    forall r0 w w' a1 a2.
    foreach (c :: Nat) (s1 :: DTm) (s2 :: DTm) ->
    ECtxIns c r0 w w' ->
    DPar w' a1 a1 ->
    DPar w' a2 a2 ->
    DJoins w' a1 a2 ->
    DCPar w r0 s1 s1 ->
    DCPar w r0 s2 s2 ->
    DCJoins w r0 s1 s2 ->
    DJoins w (substDTm c s1 a1) (substDTm c s2 a2)
joinsSubst c s1 s2 ins pa1 pa2 (MkJoinR mid p1 p2) ps1 ps2 (CJ_Rel (MkJoinR sMid q1 q2)) =
    MkJoinR
        (substDTm c sMid mid)
        (parStarSubst c mid s1 sMid Refl ins pa1 p1 ps1 (CPS_Rel q1))
        (parStarSubst c mid s2 sMid Refl ins pa2 p2 ps2 (CPS_Rel q2))
joinsSubst c s1 s2 ins pa1 pa2 (MkJoinR mid p1 p2) ps1 ps2 CJ_Irrel =
    MkJoinR
        (substDTm c DZero mid)
        (parStarSubst c mid s1 DZero Refl ins pa1 p1 ps1 CPS_Irrel)
        (parStarSubst c mid s2 DZero Refl ins pa2 p2 ps2 CPS_Irrel)

-- | Strip a cast on the left of a multi-step parallel reduction.
parStarConvL :: foreach (a :: DTm) -> DPar w a a -> DParStar w a b -> DParStar w (DConv a g) b
parStarConvL a pa StarRRefl = StarRStep a (P_Conv pa) StarRRefl
parStarConvL _ _ (StarRStep mid p rest) = StarRStep mid (P_Conv p) rest

-- | Strip a cast on the left of a joinability proof.
joinsConvL :: foreach (a :: DTm) -> DPar w a a -> DJoins w a b -> DJoins w (DConv a g) b
joinsConvL a pa (MkJoinR c p1 p2) = MkJoinR c (parStarConvL a pa p1) p2

-- | Strip a cast on the right of a joinability proof.
joinsConvR :: foreach (b :: DTm) -> DPar w b b -> DJoins w a b -> DJoins w a (DConv b g)
joinsConvR b pb (MkJoinR c p1 p2) = MkJoinR c p1 (parStarConvL b pb p2)

--------------------------------------------------------------------------------
-- Congruence helpers for multi-step reduction and joinability
--------------------------------------------------------------------------------

parStarPiL ::
    foreach (d :: Delta) (b :: DTm) ->
    DPar (RRel : w) b b ->
    DParStar w a1 a2 ->
    DParStar w (DPi d a1 b) (DPi d a2 b)
parStarPiL _ _ _ StarRRefl = StarRRefl
parStarPiL d b pb (StarRStep mid p rest) = StarRStep (DPi d mid b) (P_Pi d p pb) (parStarPiL d b pb rest)

parStarPiR ::
    foreach (d :: Delta) (a :: DTm) ->
    DPar w a a ->
    DParStar (RRel : w) b1 b2 ->
    DParStar w (DPi d a b1) (DPi d a b2)
parStarPiR _ _ _ StarRRefl = StarRRefl
parStarPiR d a pa (StarRStep mid p rest) = StarRStep (DPi d a mid) (P_Pi d pa p) (parStarPiR d a pa rest)

-- | Congruence for 'DPi' under multi-step parallel reduction.
parStarPiCong ::
    foreach (d :: Delta) (a2 :: DTm) (b1 :: DTm) ->
    DPar w a1 a1 ->
    DPar (RRel : w) b1 b1 ->
    DParStar w a1 a2 ->
    DParStar (RRel : w) b1 b2 ->
    DParStar w (DPi d a1 b1) (DPi d a2 b2)
parStarPiCong d a2 b1 pa1 pb1 pA pB =
    parStarTrans (parStarPiL d b1 pb1 pA) (parStarPiR d a2 (parStarGradeR pa1 pA) pB)

-- | Congruence for 'DAllL0' under multi-step parallel reduction.
parStarAllL0Cong :: DParStar (RRel : w) b1 b2 -> DParStar w (DAllL0 b1) (DAllL0 b2)
parStarAllL0Cong StarRRefl = StarRRefl
parStarAllL0Cong (StarRStep mid p rest) = StarRStep (DAllL0 mid) (P_AllL0 p) (parStarAllL0Cong rest)

-- | Congruence for 'DAbs' under multi-step parallel reduction (ignoring type annotations).
parStarAbsCong ::
    foreach (r :: Rel) (m :: Mode) (ty1 :: DTm) (ty2 :: DTm) (a1 :: DTm) ->
    DPar (r : w) a1 a1 ->
    DParStar (r : w) a1 a2 ->
    DParStar w (DAbs (MkDelta r m) ty1 a1) (DAbs (MkDelta r m) ty2 a2)
parStarAbsCong r m _ ty2 a1 pa1 StarRRefl = StarRStep (DAbs (MkDelta r m) ty2 a1) (P_Abs r m pa1) StarRRefl
parStarAbsCong r m _ ty2 _ _ (StarRStep mid p rest) = StarRStep (DAbs (MkDelta r m) ty2 mid) (P_Abs r m p) (go r m ty2 rest)
  where
    go :: foreach (r' :: Rel) (m' :: Mode) (ty' :: DTm) -> DParStar (r' : w) u v -> DParStar w (DAbs (MkDelta r' m') ty' u) (DAbs (MkDelta r' m') ty' v)
    go _ _ _ StarRRefl = StarRRefl
    go r' m' ty' (StarRStep m0 q qs) = StarRStep (DAbs (MkDelta r' m') ty' m0) (P_Abs r' m' q) (go r' m' ty' qs)

-- | Congruence for 'DTLamL0' under multi-step parallel reduction.
parStarTLamL0Cong :: DParStar (RIrrel : w) b1 b2 -> DParStar w (DTLamL0 b1) (DTLamL0 b2)
parStarTLamL0Cong StarRRefl = StarRRefl
parStarTLamL0Cong (StarRStep mid p rest) = StarRStep (DTLamL0 mid) (P_TLamL0 p) (parStarTLamL0Cong rest)

parStarEqL ::
    foreach (m :: Mode) (b :: DTm) ->
    DPar w b b ->
    DParStar w a1 a2 ->
    DParStar w (DEq m a1 b) (DEq m a2 b)
parStarEqL _ _ _ StarRRefl = StarRRefl
parStarEqL m b pb (StarRStep mid p rest) = StarRStep (DEq m mid b) (P_Eq m p pb) (parStarEqL m b pb rest)

parStarEqR ::
    foreach (m :: Mode) (a :: DTm) ->
    DPar w a a ->
    DParStar w b1 b2 ->
    DParStar w (DEq m a b1) (DEq m a b2)
parStarEqR _ _ _ StarRRefl = StarRRefl
parStarEqR m a pa (StarRStep mid p rest) = StarRStep (DEq m a mid) (P_Eq m pa p) (parStarEqR m a pa rest)

-- | Congruence for 'DEq' under multi-step parallel reduction.
parStarEqCong ::
    foreach (m :: Mode) (a2 :: DTm) (b1 :: DTm) ->
    DPar w a1 a1 ->
    DPar w b1 b1 ->
    DParStar w a1 a2 ->
    DParStar w b1 b2 ->
    DParStar w (DEq m a1 b1) (DEq m a2 b2)
parStarEqCong m a2 b1 pa1 pb1 pA pB =
    parStarTrans (parStarEqL m b1 pb1 pA) (parStarEqR m a2 (parStarGradeR pa1 pA) pB)

parStarAppL ::
    foreach (r :: Rel) (m :: Mode) (x :: DTm) ->
    DCPar w r x x ->
    DParStar w f1 f2 ->
    DParStar w (DApp f1 (MkDelta r m) x) (DApp f2 (MkDelta r m) x)
parStarAppL _ _ _ _ StarRRefl = StarRRefl
parStarAppL r m x px (StarRStep mid pf rest) =
    StarRStep (DApp mid (MkDelta r m) x) (P_AppCong r m pf px) (parStarAppL r m x px rest)

parStarAppR ::
    foreach (r :: Rel) (m :: Mode) (f :: DTm) (x2 :: DTm) ->
    DPar w f f ->
    DCParStar w r x1 x2 ->
    DParStar w (DApp f (MkDelta r m) x1) (DApp f (MkDelta r m) x2)
parStarAppR _ _ _ _ _ (CPS_Rel StarRRefl) = StarRRefl
parStarAppR r m f x2 pf (CPS_Rel (StarRStep mid px rest)) =
    StarRStep (DApp f (MkDelta r m) mid) (P_AppCong r m pf (CP_Rel px)) (parStarAppR r m f x2 pf (CPS_Rel rest))
parStarAppR r m f x2 pf CPS_Irrel =
    StarRStep (DApp f (MkDelta r m) x2) (P_AppCong r m pf CP_Irrel) StarRRefl

-- | Congruence for 'DApp' under multi-step parallel reduction.
parStarAppCong ::
    foreach (r :: Rel) (m :: Mode) (f2 :: DTm) (x1 :: DTm) (x2 :: DTm) ->
    DPar w f1 f1 ->
    DCPar w r x1 x1 ->
    DParStar w f1 f2 ->
    DCParStar w r x1 x2 ->
    DParStar w (DApp f1 (MkDelta r m) x1) (DApp f2 (MkDelta r m) x2)
parStarAppCong r m f2 x1 x2 pf1 px1 pF pX =
    parStarTrans (parStarAppL r m x1 px1 pF) (parStarAppR r m f2 x2 (parStarGradeR pf1 pF) pX)

-- | Congruence for 'DTAppL0' under multi-step parallel reduction.
parStarTAppL0Cong ::
    foreach (f1 :: DTm) (a2 :: DTm) ->
    DPar w f1 f1 ->
    DParStar w f1 f2 ->
    DParStar w (DTAppL0 f1 a1) (DTAppL0 f2 a2)
parStarTAppL0Cong f1 a2 pf1 StarRRefl = StarRStep (DTAppL0 f1 a2) (P_TAppL0Cong pf1) StarRRefl
parStarTAppL0Cong _ a2 _ (StarRStep mid pf rest) = StarRStep (DTAppL0 mid a2) (P_TAppL0Cong pf) (go a2 rest)
  where
    go :: foreach (a' :: DTm) -> DParStar w u v -> DParStar w (DTAppL0 u a') (DTAppL0 v a')
    go _ StarRRefl = StarRRefl
    go a' (StarRStep m' q qs) = StarRStep (DTAppL0 m' a') (P_TAppL0Cong q) (go a' qs)

-- | Congruence for 'DSucc' under multi-step parallel reduction.
parStarSuccCong :: DParStar w a1 a2 -> DParStar w (DSucc a1) (DSucc a2)
parStarSuccCong StarRRefl = StarRRefl
parStarSuccCong (StarRStep mid p rest) = StarRStep (DSucc mid) (P_Succ p) (parStarSuccCong rest)

parStarForkL ::
    foreach (r :: DTm) ->
    DPar w r r ->
    DParStar w l1 l2 ->
    DParStar w (DFork l1 r) (DFork l2 r)
parStarForkL _ _ StarRRefl = StarRRefl
parStarForkL r pr (StarRStep mid pl rest) = StarRStep (DFork mid r) (P_Fork pl pr) (parStarForkL r pr rest)

parStarForkR ::
    foreach (l :: DTm) ->
    DPar w l l ->
    DParStar w r1 r2 ->
    DParStar w (DFork l r1) (DFork l r2)
parStarForkR _ _ StarRRefl = StarRRefl
parStarForkR l pl (StarRStep mid pr rest) = StarRStep (DFork l mid) (P_Fork pl pr) (parStarForkR l pl rest)

-- | Congruence for 'DFork' under multi-step parallel reduction.
parStarForkCong ::
    foreach (l2 :: DTm) (r1 :: DTm) ->
    DPar w l1 l1 ->
    DPar w r1 r1 ->
    DParStar w l1 l2 ->
    DParStar w r1 r2 ->
    DParStar w (DFork l1 r1) (DFork l2 r2)
parStarForkCong l2 r1 pl1 pr1 pL pR =
    parStarTrans (parStarForkL r1 pr1 pL) (parStarForkR l2 (parStarGradeR pl1 pL) pR)

parStarInd1 ::
    foreach (a2 :: DTm) (a3 :: DTm) (mot :: DTm) ->
    DPar w a2 a2 ->
    DPar (RRel : w) a3 a3 ->
    DParStar w a1 b1 ->
    DParStar w (DInd a1 a2 a3 mot) (DInd b1 a2 a3 mot)
parStarInd1 _ _ _ _ _ StarRRefl = StarRRefl
parStarInd1 a2 a3 mot p2 p3 (StarRStep mid p rest) =
    StarRStep (DInd mid a2 a3 mot) (P_IndCong p p2 p3) (parStarInd1 a2 a3 mot p2 p3 rest)

parStarInd2 ::
    foreach (b1 :: DTm) (a3 :: DTm) (mot :: DTm) ->
    DPar w b1 b1 ->
    DPar (RRel : w) a3 a3 ->
    DParStar w a2 b2 ->
    DParStar w (DInd b1 a2 a3 mot) (DInd b1 b2 a3 mot)
parStarInd2 _ _ _ _ _ StarRRefl = StarRRefl
parStarInd2 b1 a3 mot p1 p3 (StarRStep mid p rest) =
    StarRStep (DInd b1 mid a3 mot) (P_IndCong p1 p p3) (parStarInd2 b1 a3 mot p1 p3 rest)

parStarInd3 ::
    foreach (b1 :: DTm) (b2 :: DTm) (mot :: DTm) ->
    DPar w b1 b1 ->
    DPar w b2 b2 ->
    DParStar (RRel : w) a3 b3 ->
    DParStar w (DInd b1 b2 a3 mot) (DInd b1 b2 b3 mot)
parStarInd3 _ _ _ _ _ StarRRefl = StarRRefl
parStarInd3 b1 b2 mot p1 p2 (StarRStep mid p rest) =
    StarRStep (DInd b1 b2 mid mot) (P_IndCong p1 p2 p) (parStarInd3 b1 b2 mot p1 p2 rest)

-- | Congruence for 'DInd' under multi-step parallel reduction (ignoring motive annotation).
parStarIndCong ::
    foreach (a1 :: DTm) (a2 :: DTm) (a3 :: DTm) (b1 :: DTm) (b2 :: DTm) (b3 :: DTm) (mot1 :: DTm) (mot2 :: DTm) ->
    DPar w a1 a1 ->
    DPar w a2 a2 ->
    DPar (RRel : w) a3 a3 ->
    DParStar w a1 b1 ->
    DParStar w a2 b2 ->
    DParStar (RRel : w) a3 b3 ->
    DParStar w (DInd a1 a2 a3 mot1) (DInd b1 b2 b3 mot2)
parStarIndCong a1 a2 a3 b1 b2 _ _ mot2 pa1 pa2 pa3 p1 p2 p3 =
    StarRStep
        (DInd a1 a2 a3 mot2)
        (P_IndCong pa1 pa2 pa3)
        ( parStarTrans
            (parStarInd1 a2 a3 mot2 pa2 pa3 p1)
            ( parStarTrans
                (parStarInd2 b1 a3 mot2 (parStarGradeR pa1 p1) pa3 p2)
                (parStarInd3 b1 b2 mot2 (parStarGradeR pa1 p1) (parStarGradeR pa2 p2) p3)
            )
        )

parStarTreeInd1 ::
    foreach (b :: DTm) (s :: DTm) (mot :: DTm) ->
    DPar w b b ->
    DPar (RRel : RRel : w) s s ->
    DParStar w t1 t2 ->
    DParStar w (DTreeInd t1 b s mot) (DTreeInd t2 b s mot)
parStarTreeInd1 _ _ _ _ _ StarRRefl = StarRRefl
parStarTreeInd1 b s mot pb ps (StarRStep mid p rest) =
    StarRStep (DTreeInd mid b s mot) (P_TreeIndCong p pb ps) (parStarTreeInd1 b s mot pb ps rest)

parStarTreeInd2 ::
    foreach (t2 :: DTm) (s :: DTm) (mot :: DTm) ->
    DPar w t2 t2 ->
    DPar (RRel : RRel : w) s s ->
    DParStar w b1 b2 ->
    DParStar w (DTreeInd t2 b1 s mot) (DTreeInd t2 b2 s mot)
parStarTreeInd2 _ _ _ _ _ StarRRefl = StarRRefl
parStarTreeInd2 t2 s mot pt ps (StarRStep mid p rest) =
    StarRStep (DTreeInd t2 mid s mot) (P_TreeIndCong pt p ps) (parStarTreeInd2 t2 s mot pt ps rest)

parStarTreeInd3 ::
    foreach (t2 :: DTm) (b2 :: DTm) (mot :: DTm) ->
    DPar w t2 t2 ->
    DPar w b2 b2 ->
    DParStar (RRel : RRel : w) s1 s2 ->
    DParStar w (DTreeInd t2 b2 s1 mot) (DTreeInd t2 b2 s2 mot)
parStarTreeInd3 _ _ _ _ _ StarRRefl = StarRRefl
parStarTreeInd3 t2 b2 mot pt pb (StarRStep mid p rest) =
    StarRStep (DTreeInd t2 b2 mid mot) (P_TreeIndCong pt pb p) (parStarTreeInd3 t2 b2 mot pt pb rest)

-- | Congruence for 'DTreeInd' under multi-step parallel reduction (ignoring motive annotation).
parStarTreeIndCong ::
    foreach (t1 :: DTm) (b1 :: DTm) (s1 :: DTm) (t2 :: DTm) (b2 :: DTm) (s2 :: DTm) (mot1 :: DTm) (mot2 :: DTm) ->
    DPar w t1 t1 ->
    DPar w b1 b1 ->
    DPar (RRel : RRel : w) s1 s1 ->
    DParStar w t1 t2 ->
    DParStar w b1 b2 ->
    DParStar (RRel : RRel : w) s1 s2 ->
    DParStar w (DTreeInd t1 b1 s1 mot1) (DTreeInd t2 b2 s2 mot2)
parStarTreeIndCong t1 b1 s1 t2 b2 _ _ mot2 pt1 pb1 ps1 p1 p2 p3 =
    StarRStep
        (DTreeInd t1 b1 s1 mot2)
        (P_TreeIndCong pt1 pb1 ps1)
        ( parStarTrans
            (parStarTreeInd1 b1 s1 mot2 pb1 ps1 p1)
            ( parStarTrans
                (parStarTreeInd2 t2 s1 mot2 (parStarGradeR pt1 p1) ps1 p2)
                (parStarTreeInd3 t2 b2 mot2 (parStarGradeR pt1 p1) (parStarGradeR pb1 p2) p3)
            )
        )

-- | Congruence for 'DAbs' under joinability.
joinsAbsCong ::
    foreach (r :: Rel) (m :: Mode) (ty1 :: DTm) (ty2 :: DTm) (a1 :: DTm) (a2 :: DTm) ->
    DPar (r : w) a1 a1 ->
    DPar (r : w) a2 a2 ->
    DJoins (r : w) a1 a2 ->
    DJoins w (DAbs (MkDelta r m) ty1 a1) (DAbs (MkDelta r m) ty2 a2)
joinsAbsCong r m ty1 ty2 a1 a2 pa1 pa2 (MkJoinR c p1 p2) =
    MkJoinR (DAbs (MkDelta r m) DZero c) (parStarAbsCong r m ty1 DZero a1 pa1 p1) (parStarAbsCong r m ty2 DZero a2 pa2 p2)

-- | Congruence for 'DTLamL0' under joinability.
joinsTLamL0Cong :: DJoins (RIrrel : w) b1 b2 -> DJoins w (DTLamL0 b1) (DTLamL0 b2)
joinsTLamL0Cong (MkJoinR cb p1 p2) = MkJoinR (DTLamL0 cb) (parStarTLamL0Cong p1) (parStarTLamL0Cong p2)

-- | Congruence for 'DInd' under joinability.
joinsIndCong ::
    foreach (a1 :: DTm) (a2 :: DTm) (a3 :: DTm) (b1 :: DTm) (b2 :: DTm) (b3 :: DTm) (mot1 :: DTm) (mot2 :: DTm) ->
    DPar w a1 a1 ->
    DPar w b1 b1 ->
    DPar w a2 a2 ->
    DPar w b2 b2 ->
    DPar (RRel : w) a3 a3 ->
    DPar (RRel : w) b3 b3 ->
    DJoins w a1 b1 ->
    DJoins w a2 b2 ->
    DJoins (RRel : w) a3 b3 ->
    DJoins w (DInd a1 a2 a3 mot1) (DInd b1 b2 b3 mot2)
joinsIndCong a1 a2 a3 b1 b2 b3 mot1 mot2 pa1 pb1 pa2 pb2 pa3 pb3 (MkJoinR c1 p1 q1) (MkJoinR c2 p2 q2) (MkJoinR c3 p3 q3) =
    MkJoinR
        (DInd c1 c2 c3 DZero)
        (parStarIndCong a1 a2 a3 c1 c2 c3 mot1 DZero pa1 pa2 pa3 p1 p2 p3)
        (parStarIndCong b1 b2 b3 c1 c2 c3 mot2 DZero pb1 pb2 pb3 q1 q2 q3)

-- | Congruence for 'DTreeInd' under joinability.
joinsTreeIndCong ::
    foreach (t1 :: DTm) (b1 :: DTm) (s1 :: DTm) (t2 :: DTm) (b2 :: DTm) (s2 :: DTm) (mot1 :: DTm) (mot2 :: DTm) ->
    DPar w t1 t1 ->
    DPar w t2 t2 ->
    DPar w b1 b1 ->
    DPar w b2 b2 ->
    DPar (RRel : RRel : w) s1 s1 ->
    DPar (RRel : RRel : w) s2 s2 ->
    DJoins w t1 t2 ->
    DJoins w b1 b2 ->
    DJoins (RRel : RRel : w) s1 s2 ->
    DJoins w (DTreeInd t1 b1 s1 mot1) (DTreeInd t2 b2 s2 mot2)
joinsTreeIndCong t1 b1 s1 t2 b2 s2 mot1 mot2 pt1 pt2 pb1 pb2 ps1 ps2 (MkJoinR ct p1 q1) (MkJoinR cb p2 q2) (MkJoinR cs p3 q3) =
    MkJoinR
        (DTreeInd ct cb cs DZero)
        (parStarTreeIndCong t1 b1 s1 ct cb cs mot1 DZero pt1 pb1 ps1 p1 p2 p3)
        (parStarTreeIndCong t2 b2 s2 ct cb cs mot2 DZero pt2 pb2 ps2 q1 q2 q3)

-- | Congruence for 'DPi' under joinability.
joinsPiCong ::
    foreach (d :: Delta) (b1 :: DTm) (b2 :: DTm) ->
    DPar w a1 a1 ->
    DPar w a2 a2 ->
    DPar (RRel : w) b1 b1 ->
    DPar (RRel : w) b2 b2 ->
    DJoins w a1 a2 ->
    DJoins (RRel : w) b1 b2 ->
    DJoins w (DPi d a1 b1) (DPi d a2 b2)
joinsPiCong d b1 b2 pa1 pa2 pb1 pb2 (MkJoinR ca pA1 pA2) (MkJoinR cb pB1 pB2) =
    MkJoinR (DPi d ca cb) (parStarPiCong d ca b1 pa1 pb1 pA1 pB1) (parStarPiCong d ca b2 pa2 pb2 pA2 pB2)

-- | Congruence for 'DAllL0' under joinability.
joinsAllL0Cong :: DJoins (RRel : w) b1 b2 -> DJoins w (DAllL0 b1) (DAllL0 b2)
joinsAllL0Cong (MkJoinR cb p1 p2) = MkJoinR (DAllL0 cb) (parStarAllL0Cong p1) (parStarAllL0Cong p2)

-- | Congruence for 'DEq' under joinability.
joinsEqCong ::
    foreach (m :: Mode) (b1 :: DTm) (b2 :: DTm) ->
    DPar w a1 a1 ->
    DPar w a2 a2 ->
    DPar w b1 b1 ->
    DPar w b2 b2 ->
    DJoins w a1 a2 ->
    DJoins w b1 b2 ->
    DJoins w (DEq m a1 b1) (DEq m a2 b2)
joinsEqCong m b1 b2 pa1 pa2 pb1 pb2 (MkJoinR ca pA1 pA2) (MkJoinR cb pB1 pB2) =
    MkJoinR (DEq m ca cb) (parStarEqCong m ca b1 pa1 pb1 pA1 pB1) (parStarEqCong m ca b2 pa2 pb2 pA2 pB2)

-- | Congruence for 'DApp' under joinability.
joinsAppCong ::
    foreach (r :: Rel) (m :: Mode) (x1 :: DTm) (x2 :: DTm) ->
    DPar w f1 f1 ->
    DPar w f2 f2 ->
    DCPar w r x1 x1 ->
    DCPar w r x2 x2 ->
    DJoins w f1 f2 ->
    DCJoins w r x1 x2 ->
    DJoins w (DApp f1 (MkDelta r m) x1) (DApp f2 (MkDelta r m) x2)
joinsAppCong r m x1 x2 pf1 pf2 px1 px2 (MkJoinR cf pF1 pF2) (CJ_Rel (MkJoinR cx pX1 pX2)) =
    MkJoinR
        (DApp cf (MkDelta r m) cx)
        (parStarAppCong r m cf x1 cx pf1 px1 pF1 (CPS_Rel pX1))
        (parStarAppCong r m cf x2 cx pf2 px2 pF2 (CPS_Rel pX2))
joinsAppCong r m x1 x2 pf1 pf2 px1 px2 (MkJoinR cf pF1 pF2) CJ_Irrel =
    MkJoinR
        (DApp cf (MkDelta r m) DZero)
        (parStarAppCong r m cf x1 DZero pf1 px1 pF1 CPS_Irrel)
        (parStarAppCong r m cf x2 DZero pf2 px2 pF2 CPS_Irrel)

-- | Congruence for 'DTAppL0' under joinability.
joinsTAppL0Cong ::
    foreach (f1 :: DTm) (f2 :: DTm) ->
    DPar w f1 f1 ->
    DPar w f2 f2 ->
    DJoins w f1 f2 ->
    DJoins w (DTAppL0 f1 a1) (DTAppL0 f2 a2)
joinsTAppL0Cong f1 f2 pf1 pf2 (MkJoinR cf pF1 pF2) =
    MkJoinR (DTAppL0 cf DZero) (parStarTAppL0Cong f1 DZero pf1 pF1) (parStarTAppL0Cong f2 DZero pf2 pF2)

-- | Congruence for 'DSucc' under joinability.
joinsSuccCong :: DJoins w a1 a2 -> DJoins w (DSucc a1) (DSucc a2)
joinsSuccCong (MkJoinR c p1 p2) = MkJoinR (DSucc c) (parStarSuccCong p1) (parStarSuccCong p2)

-- | Congruence for 'DFork' under joinability.
joinsForkCong ::
    foreach (r1 :: DTm) (r2 :: DTm) ->
    DPar w l1 l1 ->
    DPar w l2 l2 ->
    DPar w r1 r1 ->
    DPar w r2 r2 ->
    DJoins w l1 l2 ->
    DJoins w r1 r2 ->
    DJoins w (DFork l1 r1) (DFork l2 r2)
joinsForkCong r1 r2 pl1 pl2 pr1 pr2 (MkJoinR cl pL1 pL2) (MkJoinR cr pR1 pR2) =
    MkJoinR (DFork cl cr) (parStarForkCong cl r1 pl1 pr1 pL1 pR1) (parStarForkCong cl r2 pl2 pr2 pL2 pR2)

--------------------------------------------------------------------------------
-- Head forms, inversion, and consistency
--------------------------------------------------------------------------------

-- | Canonical outer head form preserved by parallel reduction.
data HeadForm
    = HFType
    | HFType0
    | HFType1
    | HFPi Delta
    | HFAbs Delta
    | HFAllL0
    | HFTLamL0
    | HFEq Mode
    | HFReify Mode
    | HFVoid
    | HFNat
    | HFZero
    | HFSucc
    | HFTree
    | HFLeaf
    | HFFork
    deriving (Eq, Show)

-- | Compute the head form of a term, if it is a head-form constructor.
headForm :: DTm -> Maybe HeadForm
headForm DType = Just HFType
headForm DType0 = Just HFType0
headForm DType1 = Just HFType1
headForm (DPi d _ _) = Just (HFPi d)
headForm (DAbs d _ _) = Just (HFAbs d)
headForm (DAllL0 _) = Just HFAllL0
headForm (DTLamL0 _) = Just HFTLamL0
headForm (DEq m _ _) = Just (HFEq m)
headForm (DReify m _) = Just (HFReify m)
headForm DVoid = Just HFVoid
headForm DNat = Just HFNat
headForm DZero = Just HFZero
headForm (DSucc _) = Just HFSucc
headForm DTree = Just HFTree
headForm DLeaf = Just HFLeaf
headForm (DFork _ _) = Just HFFork
headForm _ = Nothing

-- | One parallel reduction step preserves any existing head form.
parHeadForm :: DPar w a b -> headForm a :~: Just h -> headForm b :~: Just h
parHeadForm (P_Var _ _) eq = case eq of {}
parHeadForm P_Type Refl = Refl
parHeadForm P_Type0 Refl = Refl
parHeadForm P_Type1 Refl = Refl
parHeadForm (P_Pi _ _ _) Refl = Refl
parHeadForm (P_Abs _ _ _) Refl = Refl
parHeadForm (P_AppCong _ _ _ _) eq = case eq of {}
parHeadForm (P_AppAbs _ _ _ _ _ _) eq = case eq of {}
parHeadForm (P_AllL0 _) Refl = Refl
parHeadForm (P_TLamL0 _) Refl = Refl
parHeadForm (P_TAppL0Cong _) eq = case eq of {}
parHeadForm (P_TAppL0Beta _ _ _) eq = case eq of {}
parHeadForm (P_Eq _ _ _) Refl = Refl
parHeadForm (P_Conv _) eq = case eq of {}
parHeadForm (P_ConvCong _) eq = case eq of {}
parHeadForm (P_Reify _) Refl = Refl
parHeadForm P_Void Refl = Refl
parHeadForm P_Nat Refl = Refl
parHeadForm P_Zero Refl = Refl
parHeadForm (P_Succ _) Refl = Refl
parHeadForm (P_IndZero _ _ _) eq = case eq of {}
parHeadForm (P_IndSucc _ _ _ _ _) eq = case eq of {}
parHeadForm (P_IndCong _ _ _) eq = case eq of {}
parHeadForm P_Tree Refl = Refl
parHeadForm P_Leaf Refl = Refl
parHeadForm (P_Fork _ _) Refl = Refl
parHeadForm (P_TreeIndLeaf _ _ _) eq = case eq of {}
parHeadForm (P_TreeIndFork _ _ _ _ _ _) eq = case eq of {}
parHeadForm (P_TreeIndCong _ _ _) eq = case eq of {}

-- | Multi-step parallel reduction preserves any existing head form.
parStarHeadForm :: DParStar w a b -> headForm a :~: Just h -> headForm b :~: Just h
parStarHeadForm StarRRefl eq = eq
parStarHeadForm (StarRStep _ p rest) eq = parStarHeadForm rest (parHeadForm p eq)

-- | Joinability consistency (ICFP 2023, Lemma 4.6): joinable head forms agree.
joinsConsistent :: DJoins w a b -> headForm a :~: Just h1 -> headForm b :~: Just h2 -> h1 :~: h2
joinsConsistent (MkJoinR _ p1 p2) eq1 eq2 = case parStarHeadForm p1 eq1 of
    Refl -> case parStarHeadForm p2 eq2 of
        Refl -> Refl

-- | Multi-step inversion for 'DZero'.
parStarZeroInv :: DParStar w DZero b -> b :~: DZero
parStarZeroInv StarRRefl = Refl
parStarZeroInv (StarRStep _ P_Zero rest) = parStarZeroInv rest

-- | Multi-step inversion for 'DLeaf'.
parStarLeafInv :: DParStar w DLeaf b -> b :~: DLeaf
parStarLeafInv StarRRefl = Refl
parStarLeafInv (StarRStep _ P_Leaf rest) = parStarLeafInv rest

-- | Unpacked reduct of a 'DPi' term under 'DParStar'.
data PiParts (w :: ECtx) (d :: Delta) (a1 :: DTm) (b1 :: DTm) (c :: DTm) where
    MkPiParts ::
        forall w d a1 b1.
        foreach (a2 :: DTm) (b2 :: DTm) ->
        DParStar w a1 a2 ->
        DParStar (RRel : w) b1 b2 ->
        PiParts w d a1 b1 (DPi d a2 b2)

-- | Multi-step inversion for 'DPi'.
parStarPiInv ::
    foreach (a1 :: DTm) (b1 :: DTm) ->
    DParStar w (DPi d a1 b1) c ->
    PiParts w d a1 b1 c
parStarPiInv a1 b1 StarRRefl = MkPiParts a1 b1 StarRRefl StarRRefl
parStarPiInv _ _ (StarRStep mid (P_Pi _ pa pb) rest) = case mid of
    DPi _ m1 m2 -> case parStarPiInv m1 m2 rest of
        MkPiParts a2 b2 pA pB -> MkPiParts a2 b2 (StarRStep m1 pa pA) (StarRStep m2 pb pB)

-- | Unpacked reduct of a 'DAllL0' term under 'DParStar'.
data AllL0Parts (w :: ECtx) (b1 :: DTm) (c :: DTm) where
    MkAllL0Parts :: forall w b1. foreach (b2 :: DTm) -> DParStar (RRel : w) b1 b2 -> AllL0Parts w b1 (DAllL0 b2)

-- | Multi-step inversion for 'DAllL0'.
parStarAllL0Inv ::
    foreach (b1 :: DTm) ->
    DParStar w (DAllL0 b1) c ->
    AllL0Parts w b1 c
parStarAllL0Inv b1 StarRRefl = MkAllL0Parts b1 StarRRefl
parStarAllL0Inv _ (StarRStep mid (P_AllL0 pb) rest) = case mid of
    DAllL0 m -> case parStarAllL0Inv m rest of
        MkAllL0Parts b2 pB -> MkAllL0Parts b2 (StarRStep m pb pB)

-- | Unpacked reduct of a 'DEq' term under 'DParStar'.
data EqParts (w :: ECtx) (m :: Mode) (a1 :: DTm) (b1 :: DTm) (c :: DTm) where
    MkEqParts ::
        forall w m a1 b1.
        foreach (a2 :: DTm) (b2 :: DTm) ->
        DParStar w a1 a2 ->
        DParStar w b1 b2 ->
        EqParts w m a1 b1 (DEq m a2 b2)

-- | Multi-step inversion for 'DEq'.
parStarEqInv ::
    foreach (a1 :: DTm) (b1 :: DTm) ->
    DParStar w (DEq m a1 b1) c ->
    EqParts w m a1 b1 c
parStarEqInv a1 b1 StarRRefl = MkEqParts a1 b1 StarRRefl StarRRefl
parStarEqInv _ _ (StarRStep mid (P_Eq _ pa pb) rest) = case mid of
    DEq _ m1 m2 -> case parStarEqInv m1 m2 rest of
        MkEqParts a2 b2 pA pB -> MkEqParts a2 b2 (StarRStep m1 pa pA) (StarRStep m2 pb pB)

-- | Unpacked reduct of a 'DSucc' term under 'DParStar'.
data SuccParts (w :: ECtx) (a1 :: DTm) (c :: DTm) where
    MkSuccParts :: forall w a1. foreach (a2 :: DTm) -> DParStar w a1 a2 -> SuccParts w a1 (DSucc a2)

-- | Multi-step inversion for 'DSucc'.
parStarSuccInv ::
    foreach (a1 :: DTm) ->
    DParStar w (DSucc a1) c ->
    SuccParts w a1 c
parStarSuccInv a1 StarRRefl = MkSuccParts a1 StarRRefl
parStarSuccInv _ (StarRStep mid (P_Succ pa) rest) = case mid of
    DSucc m -> case parStarSuccInv m rest of
        MkSuccParts a2 pA -> MkSuccParts a2 (StarRStep m pa pA)

-- | Unpacked reduct of a 'DFork' term under 'DParStar'.
data ForkParts (w :: ECtx) (l1 :: DTm) (r1 :: DTm) (c :: DTm) where
    MkForkParts ::
        forall w l1 r1.
        foreach (l2 :: DTm) (r2 :: DTm) ->
        DParStar w l1 l2 ->
        DParStar w r1 r2 ->
        ForkParts w l1 r1 (DFork l2 r2)

-- | Multi-step inversion for 'DFork'.
parStarForkInv ::
    foreach (l1 :: DTm) (r1 :: DTm) ->
    DParStar w (DFork l1 r1) c ->
    ForkParts w l1 r1 c
parStarForkInv l1 r1 StarRRefl = MkForkParts l1 r1 StarRRefl StarRRefl
parStarForkInv _ _ (StarRStep mid (P_Fork pl pr) rest) = case mid of
    DFork ml mr -> case parStarForkInv ml mr rest of
        MkForkParts l2 r2 pL pR -> MkForkParts l2 r2 (StarRStep ml pl pL) (StarRStep mr pr pR)

-- | Unpacked reduct of a 'DAbs' term under 'DParStar'.
data AbsParts (w :: ECtx) (r :: Rel) (m :: Mode) (b1 :: DTm) (c :: DTm) where
    MkAbsParts :: forall w r m b1 ty2 b2. DParStar (r : w) b1 b2 -> AbsParts w r m b1 (DAbs (MkDelta r m) ty2 b2)

-- | Multi-step inversion for 'DAbs'.
parStarAbsInv :: DParStar w (DAbs (MkDelta r m) ty1 b1) c -> AbsParts w r m b1 c
parStarAbsInv StarRRefl = MkAbsParts StarRRefl
parStarAbsInv (StarRStep mid (P_Abs _ _ pb) rest) = case mid of
    DAbs _ _ mb -> case parStarAbsInv rest of
        MkAbsParts pB -> MkAbsParts (StarRStep mb pb pB)

-- | Unpacked reduct of a 'DTLamL0' term under 'DParStar'.
data TLamL0Parts (w :: ECtx) (b1 :: DTm) (c :: DTm) where
    MkTLamL0Parts :: forall w b1 b2. DParStar (RIrrel : w) b1 b2 -> TLamL0Parts w b1 (DTLamL0 b2)

-- | Multi-step inversion for 'DTLamL0'.
parStarTLamL0Inv :: DParStar w (DTLamL0 b1) c -> TLamL0Parts w b1 c
parStarTLamL0Inv StarRRefl = MkTLamL0Parts StarRRefl
parStarTLamL0Inv (StarRStep mid (P_TLamL0 pb) rest) = case mid of
    DTLamL0 mb -> case parStarTLamL0Inv rest of
        MkTLamL0Parts pB -> MkTLamL0Parts (StarRStep mb pb pB)

-- | Domain projection of joinable 'DPi' types.
joinsPiFst ::
    foreach (a1 :: DTm) (b1 :: DTm) (a2 :: DTm) (b2 :: DTm) ->
    DJoins w (DPi d a1 b1) (DPi d a2 b2) ->
    DJoins w a1 a2
joinsPiFst a1 b1 a2 b2 (MkJoinR _ p1 p2) = case parStarPiInv a1 b1 p1 of
    MkPiParts ca _ pA1 _ -> case parStarPiInv a2 b2 p2 of
        MkPiParts _ _ pA2 _ -> MkJoinR ca pA1 pA2

-- | Codomain projection of joinable 'DPi' types.
joinsPiSnd ::
    foreach (a1 :: DTm) (b1 :: DTm) (a2 :: DTm) (b2 :: DTm) ->
    DJoins w (DPi d a1 b1) (DPi d a2 b2) ->
    DJoins (RRel : w) b1 b2
joinsPiSnd a1 b1 a2 b2 (MkJoinR _ p1 p2) = case parStarPiInv a1 b1 p1 of
    MkPiParts _ cb _ pB1 -> case parStarPiInv a2 b2 p2 of
        MkPiParts _ _ _ pB2 -> MkJoinR cb pB1 pB2

-- | Body projection of joinable 'DAllL0' types instantiated at a well-graded type.
joinsAllL0Inst ::
    foreach (a :: DTm) (b1 :: DTm) (b2 :: DTm) ->
    DJoins w (DAllL0 b1) (DAllL0 b2) ->
    DPar w a a ->
    DJoins w (substDTm Zero a b1) (substDTm Zero a b2)
joinsAllL0Inst a b1 b2 (MkJoinR _ p1 p2) pa = case parStarAllL0Inv b1 p1 of
    MkAllL0Parts cb pB1 -> case parStarAllL0Inv b2 p2 of
        MkAllL0Parts _ pB2 -> joinsSubstFixed Zero a ECInsZ (MkJoinR cb pB1 pB2) (CP_Rel pa)

-- | Left endpoint projection of joinable 'DEq' types.
joinsEqProjL ::
    foreach (a1 :: DTm) (b1 :: DTm) (a2 :: DTm) (b2 :: DTm) ->
    DJoins w (DEq m a1 b1) (DEq m a2 b2) ->
    DJoins w a1 a2
joinsEqProjL a1 b1 a2 b2 (MkJoinR _ p1 p2) = case parStarEqInv a1 b1 p1 of
    MkEqParts ca _ pA1 _ -> case parStarEqInv a2 b2 p2 of
        MkEqParts _ _ pA2 _ -> MkJoinR ca pA1 pA2

-- | Right endpoint projection of joinable 'DEq' types.
joinsEqProjR ::
    foreach (a1 :: DTm) (b1 :: DTm) (a2 :: DTm) (b2 :: DTm) ->
    DJoins w (DEq m a1 b1) (DEq m a2 b2) ->
    DJoins w b1 b2
joinsEqProjR a1 b1 a2 b2 (MkJoinR _ p1 p2) = case parStarEqInv a1 b1 p1 of
    MkEqParts _ cb _ pB1 -> case parStarEqInv a2 b2 p2 of
        MkEqParts _ _ _ pB2 -> MkJoinR cb pB1 pB2

-- | Predecessor projection of joinable 'DSucc' terms.
joinsSuccProj ::
    foreach (a1 :: DTm) (a2 :: DTm) ->
    DJoins w (DSucc a1) (DSucc a2) ->
    DJoins w a1 a2
joinsSuccProj a1 a2 (MkJoinR _ p1 p2) = case parStarSuccInv a1 p1 of
    MkSuccParts ca pA1 -> case parStarSuccInv a2 p2 of
        MkSuccParts _ pA2 -> MkJoinR ca pA1 pA2

-- | Left subtree projection of joinable 'DFork' terms.
joinsForkProjL ::
    foreach (l1 :: DTm) (r1 :: DTm) (l2 :: DTm) (r2 :: DTm) ->
    DJoins w (DFork l1 r1) (DFork l2 r2) ->
    DJoins w l1 l2
joinsForkProjL l1 r1 l2 r2 (MkJoinR _ p1 p2) = case parStarForkInv l1 r1 p1 of
    MkForkParts cl _ pL1 _ -> case parStarForkInv l2 r2 p2 of
        MkForkParts _ _ pL2 _ -> MkJoinR cl pL1 pL2

-- | Right subtree projection of joinable 'DFork' terms.
joinsForkProjR ::
    foreach (l1 :: DTm) (r1 :: DTm) (l2 :: DTm) (r2 :: DTm) ->
    DJoins w (DFork l1 r1) (DFork l2 r2) ->
    DJoins w r1 r2
joinsForkProjR l1 r1 l2 r2 (MkJoinR _ p1 p2) = case parStarForkInv l1 r1 p1 of
    MkForkParts _ cr _ pR1 -> case parStarForkInv l2 r2 p2 of
        MkForkParts _ _ _ pR2 -> MkJoinR cr pR1 pR2

--------------------------------------------------------------------------------
-- Valuation congruence for parallel reduction and joinability
--------------------------------------------------------------------------------

-- | Pointwise parallel-reduction grading witness for a closed valuation.
data DValPar (w :: ECtx) (xi :: DVal) where
    DValParNil :: DValPar [] []
    DValParCons ::
        foreach (r :: Rel) (v :: DTm) (xi :: DVal) ->
        ClosedDTm v ->
        DCPar [] r v v ->
        DValPar w xi ->
        DValPar (r : w) (v : xi)

-- | Extract 'ClosedVal' from 'DValPar'.
parValClosed :: DValPar w xi -> ClosedVal xi
parValClosed DValParNil = ClosedValNil
parValClosed (DValParCons _ _ _ cl _ rest) = ClosedValCons cl (parValClosed rest)

cparWeakenPrefix ::
    foreach (p :: ECtx) ->
    ClosedDTm v ->
    DCPar [] r v v ->
    DCPar p r v v
cparWeakenPrefix [] _ pv = pv
cparWeakenPrefix (_ : p) clV pv = case clV Zero of
    Refl -> cparShift Zero ECInsZ (cparWeakenPrefix p clV pv)

eCtxSnoc :: ECtx -> Rel -> ECtx
eCtxSnoc [] r = r : []
eCtxSnoc (r1 : rs) r = r1 : eCtxSnoc rs r

data ECtxApp (c :: Nat) (p :: ECtx) (w :: ECtx) (pw :: ECtx) where
    ECAppNil :: ECtxApp Zero [] w w
    ECAppCons :: ECtxApp c p w pw -> ECtxApp (Succ c) (r : p) w (r : pw)

eCtxAppNilEq :: ECtxApp k q [] q' -> q' :~: q
eCtxAppNilEq ECAppNil = Refl
eCtxAppNilEq (ECAppCons rest) = case eCtxAppNilEq rest of Refl -> Refl

eCtxAppSnoc :: ECtxApp k q (r0 : u) qu -> ECtxApp (Succ k) (eCtxSnoc q r0) u qu
eCtxAppSnoc ECAppNil = ECAppCons ECAppNil
eCtxAppSnoc (ECAppCons rest) = ECAppCons (eCtxAppSnoc rest)

eCtxSnocIns :: ECtxApp k q w qw -> ECtxIns k r0 q (eCtxSnoc q r0)
eCtxSnocIns ECAppNil = ECInsZ
eCtxSnocIns (ECAppCons rest) = ECInsS (eCtxSnocIns rest)

parSubstValAt ::
    forall c p w pw xi a b.
    foreach (c' :: Nat) (p' :: ECtx) (a' :: DTm) (b' :: DTm) ->
    c' :~: c ->
    p' :~: p ->
    a' :~: a ->
    b' :~: b ->
    ECtxApp c p w pw ->
    DValPar w xi ->
    DPar pw a b ->
    DPar p (substValAt c xi a) (substValAt c xi b)
parSubstValAt c' _ a' b' Refl Refl Refl Refl ECAppNil DValParNil pab =
    case substValAtNil c' a' of
        Refl -> case substValAtNil c' b' of
            Refl -> pab
parSubstValAt c' _ a' b' Refl Refl Refl Refl (ECAppCons app) DValParNil pab =
    case substValAtNil c' a' of
        Refl -> case substValAtNil c' b' of
            Refl -> case eCtxAppNilEq (ECAppCons app) of
                Refl -> pab
parSubstValAt c' p' a' b' Refl Refl Refl Refl app (DValParCons r0 v xi' clV pv rest) pab =
    case substValAtCons c' v xi' a' clV of
        Refl -> case substValAtCons c' v xi' b' clV of
            Refl ->
                parSubst
                    c'
                    v
                    (eCtxSnocIns app)
                    (parSubstValAt (Succ c') (eCtxSnoc p' r0) a' b' Refl Refl Refl Refl (eCtxAppSnoc app) rest pab)
                    (cparWeakenPrefix p' clV pv)

-- | Apply a closed graded valuation at depth @c@ to a 'DParStar' reduction.
parStarSubstValAt ::
    forall c p w pw.
    foreach (c' :: Nat) (p' :: ECtx) (xi :: DVal) (a :: DTm) (b :: DTm) ->
    c' :~: c ->
    p' :~: p ->
    ECtxApp c p w pw ->
    DValPar w xi ->
    DParStar pw a b ->
    DParStar p (substValAt c xi a) (substValAt c xi b)
parStarSubstValAt _ _ _ _ _ Refl Refl _ _ StarRRefl = StarRRefl
parStarSubstValAt c' p' xi a b Refl Refl app dv (StarRStep mid p rest) =
    StarRStep
        (substValAt c' xi mid)
        (parSubstValAt c' p' a mid Refl Refl Refl Refl app dv p)
        (parStarSubstValAt c' p' xi mid b Refl Refl app dv rest)

-- | Apply a closed graded valuation at depth @c@ to a 'DJoins' proof.
joinsSubstValAt ::
    forall c p w pw.
    foreach (c' :: Nat) (p' :: ECtx) (xi :: DVal) (a :: DTm) (b :: DTm) ->
    c' :~: c ->
    p' :~: p ->
    ECtxApp c p w pw ->
    DValPar w xi ->
    DJoins pw a b ->
    DJoins p (substValAt c xi a) (substValAt c xi b)
joinsSubstValAt c' p' xi a b Refl Refl app dv (MkJoinR mid p1 p2) =
    MkJoinR
        (substValAt c' xi mid)
        (parStarSubstValAt c' p' xi a mid Refl Refl app dv p1)
        (parStarSubstValAt c' p' xi b mid Refl Refl app dv p2)

-- | Apply a closed graded valuation at top level to a 'DPar' step.
parSubstVal ::
    forall w xi.
    foreach (a :: DTm) (b :: DTm) ->
    DValPar w xi ->
    DPar w a b ->
    DPar [] (substVal xi a) (substVal xi b)
parSubstVal a b dv pab =
    parSubstValAt Zero [] a b Refl Refl Refl Refl ECAppNil dv pab

-- | Apply a closed graded valuation at top level to a 'DParStar' reduction.
parStarSubstVal ::
    forall w.
    foreach (xi :: DVal) (a :: DTm) (b :: DTm) ->
    DValPar w xi ->
    DParStar w a b ->
    DParStar [] (substVal xi a) (substVal xi b)
parStarSubstVal _ _ _ _ StarRRefl = StarRRefl
parStarSubstVal xi a b dv (StarRStep mid p rest) =
    StarRStep (substVal xi mid) (parSubstVal a mid dv p) (parStarSubstVal xi mid b dv rest)

-- | Apply a closed graded valuation at top level to a 'DJoins' proof.
joinsSubstVal ::
    forall w.
    foreach (xi :: DVal) (a :: DTm) (b :: DTm) ->
    DValPar w xi ->
    DJoins w a b ->
    DJoins [] (substVal xi a) (substVal xi b)
joinsSubstVal xi a b dv (MkJoinR c p1 p2) =
    MkJoinR (substVal xi c) (parStarSubstVal xi a c dv p1) (parStarSubstVal xi b c dv p2)
