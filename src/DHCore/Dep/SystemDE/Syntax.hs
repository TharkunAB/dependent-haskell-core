{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Syntax, mode lattice, de Bruijn shifting and substitution, parallel
valuations, and erasure for Slice 10b (System DE with Variant A
@-XLogicalTypes@ universe stratification).

Design authority: Yiyun Liu and Stephanie Weirich, "Dependently-Typed
Programming with Logical Equality Reflection" (ICFP 2023, Figures 1-6 and
Appendices A-C), extended with binary trees ('DTree') for branching structural
induction (@size (mirror t) :~: size t@) and the Variant A predicative
universe stratification ('DType0', 'DType1', 'DAllL0', 'DTLamL0', 'DTAppL0').
-}
module DHCore.Dep.SystemDE.Syntax (
    -- * Mode lattice and predicative levels
    Rel (..),
    RelLe (..),
    relMeet (..),
    relLeRefl,
    relLeTrans,
    relLeMeetL,
    Mode (..),
    ModeLe (..),
    modeLeRefl,
    modeLeTrans,
    Delta (..),
    DeltaLe (..),
    deltaLeRefl,
    deltaLeTrans,
    deltaRel (..),
    deltaMode (..),
    ULevel (..),
    LevelLe (..),
    maxLevel (..),

    -- * System DE terms and explicit coercions
    DTm (..),
    DCo (..),

    -- * Contexts and relevance projection
    DCtxEntry (..),
    DCtx,
    ECtx,
    meetEntryRel (..),
    meetCtxRel (..),
    eraseCtx (..),
    allRelCtx (..),
    meetCtxRelIdem,
    eraseCtxMeetRel,

    -- * De Bruijn shifting and single-variable substitution
    shiftDTm (..),
    shiftDCo (..),
    shiftDTmN (..),
    shiftDCoN (..),
    substDVar (..),
    substDTm (..),
    substDCo (..),
    substDTm2 (..),

    -- * Shifting and substitution commutation laws
    shiftShiftDTm,
    shiftShiftDCo,
    substShiftDTm,
    substShiftDCo,
    shiftSubstDTm,
    shiftSubstDCo,
    shiftInstDTm,
    shiftInstDCo,
    substSubstDTm,
    substSubstDCo,
    substShiftDTmZero,
    substShiftDCoZero,
    substDTm2Shift,
    substDTm2Subst,

    -- * Parallel closed valuations
    DVal,
    ClosedDTm,
    ClosedVal (..),
    lookupDVal (..),
    substValAt (..),
    substValCoAt (..),
    substVal (..),
    substValCo (..),
    shiftClosedDTm,
    substClosedDTm,
    substValAtNil,
    substValCoAtNil,
    substValNil,
    substValAtClosed,
    substValAtCons,
    substValCoAtCons,
    substValAtCons2,
    substValAtShift,
    substValCoAtShift,
    substValShiftZero,
    substValSubstZeroAt,
    substValSubstZero,
    substValSubst2,

    -- * Erased untyped language and runtime erasure
    DErased (..),
    shiftDErased (..),
    substDEVar (..),
    substDErased (..),
    substDErased2 (..),
    eraseDTm (..),
    eraseDTmShift,
    eraseDTmSubst,
    eraseDTmSubst2,
    rHole,
    RHole,
    eraseToRTerm (..),
    eraseToRTermShift,
    eraseToRTermSubst,
) where

import DHCore.Arith (
    Dich (..),
    LE (..),
    Tri (..),
    dich,
    leShiftVar,
    leSuccR,
    leToLtSucc,
    leTrans,
    ltLeTrans,
    ltSuccR,
    shiftVarGe,
    shiftVarLt,
    shiftVarShiftVarE,
    thickEq,
    thickGt,
    thickLt,
    thickShiftVar,
    tri,
 )
import DHCore.Dep.EraseThm.Runtime (RTerm (..), shiftRTerm (..), substRTerm (..))
import DHCore.Dep.EraseThm.RuntimeLemmas (shiftShiftRTerm, shiftSubstRTerm)
import DHCore.Dep.Syntax (SlotTag (..))
import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [System DE mode lattice and Variant A stratification]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
System DE (Liu & Weirich, ICFP 2023, Section 2 and Figures 1-3) tracks two
independent modal axes on every binder:

  * Relevance ('Rel' <= 'Irrel'): relevant binders survive erasure; irrelevant
    binders erase to 'DEHole' and are resurrected in type and coercion
    positions via 'meetCtxRel' (written @rel /\ G@ in @lp.ott@).
  * Termination fragment ('ModeL' <= 'ModeP'): logical terms are terminating
    and consistent; programmatic terms may use @DType : DType@ and diverge.
    Logical terms embed into programmatic positions ('ModeL' <= 'ModeP'), but
    programmatic terms cannot justify logical typing or 'DCoReflect'.

Under the Variant A @-XLogicalTypes@ stratification, 'DType' (@Type :: Type@)
remains strictly programmatic ('ModeP'). The logical fragment ('ModeL') uses
two inferred predicative universes:

  * 'DType0' (level 'UL0'): small strictly positive inductive types ('DNat',
    'DTree', 'DVoid'), propositional equalities ('DEq'), and dependent function
    types over 'UL0' or 'ModeP' domains.
  * 'DType1' (level 'UL1'): 'DType0' itself, Rank-1 polymorphic signatures
    'DAllL0' quantifying over 'DType0', and type-valued motives such as
    @Nat %L -> Type_0@.

Because 'DAllL0' only quantifies over 'DType0' and 'DTAppL0' requires a
'DType0' argument, impredicative instantiation and @Type :: Type@ in 'ModeL'
are unrepresentable by construction.
-}

--------------------------------------------------------------------------------
-- Mode lattice and predicative levels
--------------------------------------------------------------------------------

-- | Compile-time relevance (@RRel <= RIrrel@).
data Rel = RRel | RIrrel
    deriving (Eq, Show)

-- | Ordering on relevance (@RRel <= RIrrel@).
data RelLe (r1 :: Rel) (r2 :: Rel) where
    RelLeRefl :: RelLe r r
    RelLeRI :: RelLe RRel RIrrel

-- | Greatest lower bound on relevance (@RRel /\ r = RRel@).
relMeet :: Rel -> Rel -> Rel
relMeet RRel _ = RRel
relMeet RIrrel r = r

-- | Reflexivity of 'RelLe'.
relLeRefl :: foreach (r :: Rel) -> RelLe r r
relLeRefl _ = RelLeRefl

-- | Transitivity of 'RelLe'.
relLeTrans :: RelLe r1 r2 -> RelLe r2 r3 -> RelLe r1 r3
relLeTrans RelLeRefl q = q
relLeTrans RelLeRI RelLeRefl = RelLeRI

-- | Meeting with 'RRel' always produces a smaller or equal relevance.
relLeMeetL :: foreach (r :: Rel) -> RelLe (relMeet RRel r) r
relLeMeetL RRel = RelLeRefl
relLeMeetL RIrrel = RelLeRI

-- | Termination modality (@ModeL <= ModeP@).
data Mode = ModeL | ModeP
    deriving (Eq, Show)

-- | Ordering on termination modes (@ModeL <= ModeP@).
data ModeLe (m1 :: Mode) (m2 :: Mode) where
    ModeLeRefl :: ModeLe m m
    ModeLeLP :: ModeLe ModeL ModeP

-- | Reflexivity of 'ModeLe'.
modeLeRefl :: foreach (m :: Mode) -> ModeLe m m
modeLeRefl _ = ModeLeRefl

-- | Transitivity of 'ModeLe'.
modeLeTrans :: ModeLe m1 m2 -> ModeLe m2 m3 -> ModeLe m1 m3
modeLeTrans ModeLeRefl q = q
modeLeTrans ModeLeLP ModeLeRefl = ModeLeLP

-- | Product mode @(rho, theta)@ annotating every System DE binder and application.
data Delta = MkDelta Rel Mode
    deriving (Eq, Show)

-- | Componentwise ordering on 'Delta'.
data DeltaLe (d1 :: Delta) (d2 :: Delta) where
    MkDeltaLe :: RelLe r1 r2 -> ModeLe m1 m2 -> DeltaLe (MkDelta r1 m1) (MkDelta r2 m2)

-- | Reflexivity of 'DeltaLe'.
deltaLeRefl :: foreach (d :: Delta) -> DeltaLe d d
deltaLeRefl (MkDelta _ _) = MkDeltaLe RelLeRefl ModeLeRefl

-- | Transitivity of 'DeltaLe'.
deltaLeTrans :: DeltaLe d1 d2 -> DeltaLe d2 d3 -> DeltaLe d1 d3
deltaLeTrans (MkDeltaLe r1 m1) (MkDeltaLe r2 m2) = MkDeltaLe (relLeTrans r1 r2) (modeLeTrans m1 m2)

-- | Extract the relevance component of a 'Delta'.
deltaRel :: Delta -> Rel
deltaRel (MkDelta r _) = r

-- | Extract the termination mode component of a 'Delta'.
deltaMode :: Delta -> Mode
deltaMode (MkDelta _ m) = m

-- | Predicative logical universe level under Variant A ('UL0' < 'UL1').
data ULevel = UL0 | UL1
    deriving (Eq, Show)

-- | Ordering on predicative levels.
data LevelLe (l1 :: ULevel) (l2 :: ULevel) where
    LevelLeRefl :: LevelLe l l
    LevelLe01 :: LevelLe UL0 UL1

-- | Maximum of two predicative levels.
maxLevel :: ULevel -> ULevel -> ULevel
maxLevel UL0 l = l
maxLevel UL1 _ = UL1

--------------------------------------------------------------------------------
-- System DE terms and explicit coercions
--------------------------------------------------------------------------------

{- | Terms and types of System DE (unified syntax following Liu & Weirich
ICFP 2023, Figure 1), using de Bruijn indices.
-}
data DTm
    = DVar Nat
    | DType
    | DType0
    | DType1
    | DPi Delta DTm DTm
    | DAbs Delta DTm DTm
    | DApp DTm Delta DTm
    | DAllL0 DTm
    | DTLamL0 DTm
    | DTAppL0 DTm DTm
    | DEq Mode DTm DTm
    | DConv DTm DCo
    | DReify Mode DCo
    | DVoid
    | DNat
    | DZero
    | DSucc DTm
    | DInd DTm DTm DTm DTm
    | DTree
    | DLeaf
    | DFork DTm DTm
    | DTreeInd DTm DTm DTm DTm
    deriving (Eq, Show)

-- | Explicit coercions of System DE (ICFP 2023, Figure 4, plus 'DAllL0' and 'DTree').
data DCo
    = DCoReflect DTm
    | DCoRefl DTm
    | DCoSym DCo
    | DCoTrans DCo DCo
    | DCoRed DTm DTm
    | DCoConvCong DCo DCo DCo
    | DCoEqCong Mode DCo DCo
    | DCoReifyCong Mode DCo DCo
    | DCoPiCong Delta DCo DCo
    | DCoAbsCong Delta DTm DCo
    | DCoAppCong DCo Mode DCo DCo
    | DCoAppCongIrrel DCo Mode DTm DTm DCo
    | DCoAllL0Cong DCo
    | DCoTLamL0Cong DCo
    | DCoTAppL0Cong DCo DTm DTm DCo
    | DCoPiFst Mode DCo
    | DCoPiSnd DCo Mode DCo DCo
    | DCoAllL0Inst DCo DTm
    | DCoSuccCong DCo
    | DCoIndCong DCo DCo DCo DTm DCo
    | DCoForkCong DCo DCo
    | DCoTreeIndCong DCo DCo DCo DTm DCo
    deriving (Eq, Show)

--------------------------------------------------------------------------------
-- Contexts and relevance resurrection
--------------------------------------------------------------------------------

-- | One binding entry @(rho, theta, A)@ in a System DE typing context.
data DCtxEntry = MkDCtxEntry Delta DTm
    deriving (Eq, Show)

-- | Typing context with de Bruijn index 0 at the head.
type DCtx = List DCtxEntry

-- | Erased relevance context used by mode-aware parallel reduction ('DPar').
type ECtx = List Rel

-- | Resurrect one context entry to 'RRel' (@rel /\ (rho, theta) = (RRel, theta)@).
meetEntryRel :: DCtxEntry -> DCtxEntry
meetEntryRel (MkDCtxEntry (MkDelta _ m) ty) = MkDCtxEntry (MkDelta RRel m) ty

-- | Resurrect every binder in a context to 'RRel' (@rel /\ G@ in @lp.ott@).
meetCtxRel :: DCtx -> DCtx
meetCtxRel [] = []
meetCtxRel (e : g) = meetEntryRel e : meetCtxRel g

-- | Project a typing context to its erased relevance list (@|G|@ in @lp.ott@).
eraseCtx :: DCtx -> ECtx
eraseCtx [] = []
eraseCtx (MkDCtxEntry (MkDelta r _) _ : g) = r : eraseCtx g

-- | All-'RRel' erased context of the same length as @g@.
allRelCtx :: DCtx -> ECtx
allRelCtx [] = []
allRelCtx (_ : g) = RRel : allRelCtx g

-- | 'meetCtxRel' is idempotent.
meetCtxRelIdem :: foreach (g :: DCtx) -> meetCtxRel (meetCtxRel g) :~: meetCtxRel g
meetCtxRelIdem [] = Refl
meetCtxRelIdem (MkDCtxEntry (MkDelta _ _) _ : g) = case meetCtxRelIdem g of
    Refl -> Refl

-- | Erasing a resurrected context yields an all-'Rel' list.
eraseCtxMeetRel :: foreach (g :: DCtx) -> eraseCtx (meetCtxRel g) :~: allRelCtx g
eraseCtxMeetRel [] = Refl
eraseCtxMeetRel (MkDCtxEntry (MkDelta _ _) _ : g) = case eraseCtxMeetRel g of
    Refl -> Refl

--------------------------------------------------------------------------------
-- De Bruijn shifting and single-variable substitution
--------------------------------------------------------------------------------

-- | Shift free de Bruijn variables at or above cutoff @c@ by one in a term.
shiftDTm :: Nat -> DTm -> DTm
shiftDTm c (DVar x) = DVar (shiftVar c x)
shiftDTm _ DType = DType
shiftDTm _ DType0 = DType0
shiftDTm _ DType1 = DType1
shiftDTm c (DPi d a b) = DPi d (shiftDTm c a) (shiftDTm (Succ c) b)
shiftDTm c (DAbs d a b) = DAbs d (shiftDTm c a) (shiftDTm (Succ c) b)
shiftDTm c (DApp f d x) = DApp (shiftDTm c f) d (shiftDTm c x)
shiftDTm c (DAllL0 b) = DAllL0 (shiftDTm (Succ c) b)
shiftDTm c (DTLamL0 b) = DTLamL0 (shiftDTm (Succ c) b)
shiftDTm c (DTAppL0 f a) = DTAppL0 (shiftDTm c f) (shiftDTm c a)
shiftDTm c (DEq m a b) = DEq m (shiftDTm c a) (shiftDTm c b)
shiftDTm c (DConv a g) = DConv (shiftDTm c a) (shiftDCo c g)
shiftDTm c (DReify m g) = DReify m (shiftDCo c g)
shiftDTm _ DVoid = DVoid
shiftDTm _ DNat = DNat
shiftDTm _ DZero = DZero
shiftDTm c (DSucc a) = DSucc (shiftDTm c a)
shiftDTm c (DInd a1 a2 a3 mot) = DInd (shiftDTm c a1) (shiftDTm c a2) (shiftDTm (Succ c) a3) (shiftDTm c mot)
shiftDTm _ DTree = DTree
shiftDTm _ DLeaf = DLeaf
shiftDTm c (DFork l r) = DFork (shiftDTm c l) (shiftDTm c r)
shiftDTm c (DTreeInd t b s mot) = DTreeInd (shiftDTm c t) (shiftDTm c b) (shiftDTm (Succ (Succ c)) s) (shiftDTm c mot)

-- | Shift free de Bruijn variables at or above cutoff @c@ by one in a coercion.
shiftDCo :: Nat -> DCo -> DCo
shiftDCo c (DCoReflect a) = DCoReflect (shiftDTm c a)
shiftDCo c (DCoRefl a) = DCoRefl (shiftDTm c a)
shiftDCo c (DCoSym g) = DCoSym (shiftDCo c g)
shiftDCo c (DCoTrans g1 g2) = DCoTrans (shiftDCo c g1) (shiftDCo c g2)
shiftDCo c (DCoRed a b) = DCoRed (shiftDTm c a) (shiftDTm c b)
shiftDCo c (DCoConvCong g g1 g2) = DCoConvCong (shiftDCo c g) (shiftDCo c g1) (shiftDCo c g2)
shiftDCo c (DCoEqCong m g1 g2) = DCoEqCong m (shiftDCo c g1) (shiftDCo c g2)
shiftDCo c (DCoReifyCong m g1 g2) = DCoReifyCong m (shiftDCo c g1) (shiftDCo c g2)
shiftDCo c (DCoPiCong d g1 g2) = DCoPiCong d (shiftDCo c g1) (shiftDCo (Succ c) g2)
shiftDCo c (DCoAbsCong d a g2) = DCoAbsCong d (shiftDTm c a) (shiftDCo (Succ c) g2)
shiftDCo c (DCoAppCong g1 m g2 g3) = DCoAppCong (shiftDCo c g1) m (shiftDCo c g2) (shiftDCo c g3)
shiftDCo c (DCoAppCongIrrel g1 m b1 b2 g3) = DCoAppCongIrrel (shiftDCo c g1) m (shiftDTm c b1) (shiftDTm c b2) (shiftDCo c g3)
shiftDCo c (DCoAllL0Cong g) = DCoAllL0Cong (shiftDCo (Succ c) g)
shiftDCo c (DCoTLamL0Cong g) = DCoTLamL0Cong (shiftDCo (Succ c) g)
shiftDCo c (DCoTAppL0Cong g1 a1 a2 g3) = DCoTAppL0Cong (shiftDCo c g1) (shiftDTm c a1) (shiftDTm c a2) (shiftDCo c g3)
shiftDCo c (DCoPiFst m g) = DCoPiFst m (shiftDCo c g)
shiftDCo c (DCoPiSnd g m g1 g2) = DCoPiSnd (shiftDCo c g) m (shiftDCo c g1) (shiftDCo c g2)
shiftDCo c (DCoAllL0Inst g a) = DCoAllL0Inst (shiftDCo c g) (shiftDTm c a)
shiftDCo c (DCoSuccCong g) = DCoSuccCong (shiftDCo c g)
shiftDCo c (DCoIndCong g1 g2 g3 mot g4) = DCoIndCong (shiftDCo c g1) (shiftDCo c g2) (shiftDCo (Succ c) g3) (shiftDTm c mot) (shiftDCo c g4)
shiftDCo c (DCoForkCong g1 g2) = DCoForkCong (shiftDCo c g1) (shiftDCo c g2)
shiftDCo c (DCoTreeIndCong g1 g2 g3 mot g4) = DCoTreeIndCong (shiftDCo c g1) (shiftDCo c g2) (shiftDCo (Succ (Succ c)) g3) (shiftDTm c mot) (shiftDCo c g4)

-- | Shift a term by @k@ positions at cutoff @c@.
shiftDTmN :: Nat -> Nat -> DTm -> DTm
shiftDTmN Zero _ t = t
shiftDTmN (Succ k) c t = shiftDTm c (shiftDTmN k c t)

-- | Shift a coercion by @k@ positions at cutoff @c@.
shiftDCoN :: Nat -> Nat -> DCo -> DCo
shiftDCoN Zero _ g = g
shiftDCoN (Succ k) c g = shiftDCo c (shiftDCoN k c g)

-- | Variable substitution helper using 'thick'.
substDVar :: DTm -> Maybe Nat -> DTm
substDVar s Nothing = s
substDVar _ (Just y) = DVar y

-- | Substitute term @s@ for de Bruijn variable @c@ in a term.
substDTm :: Nat -> DTm -> DTm -> DTm
substDTm c s (DVar x) = substDVar s (thick c x)
substDTm _ _ DType = DType
substDTm _ _ DType0 = DType0
substDTm _ _ DType1 = DType1
substDTm c s (DPi d a b) = DPi d (substDTm c s a) (substDTm (Succ c) (shiftDTm Zero s) b)
substDTm c s (DAbs d a b) = DAbs d (substDTm c s a) (substDTm (Succ c) (shiftDTm Zero s) b)
substDTm c s (DApp f d x) = DApp (substDTm c s f) d (substDTm c s x)
substDTm c s (DAllL0 b) = DAllL0 (substDTm (Succ c) (shiftDTm Zero s) b)
substDTm c s (DTLamL0 b) = DTLamL0 (substDTm (Succ c) (shiftDTm Zero s) b)
substDTm c s (DTAppL0 f a) = DTAppL0 (substDTm c s f) (substDTm c s a)
substDTm c s (DEq m a b) = DEq m (substDTm c s a) (substDTm c s b)
substDTm c s (DConv a g) = DConv (substDTm c s a) (substDCo c s g)
substDTm c s (DReify m g) = DReify m (substDCo c s g)
substDTm _ _ DVoid = DVoid
substDTm _ _ DNat = DNat
substDTm _ _ DZero = DZero
substDTm c s (DSucc a) = DSucc (substDTm c s a)
substDTm c s (DInd a1 a2 a3 mot) = DInd (substDTm c s a1) (substDTm c s a2) (substDTm (Succ c) (shiftDTm Zero s) a3) (substDTm c s mot)
substDTm _ _ DTree = DTree
substDTm _ _ DLeaf = DLeaf
substDTm c s (DFork l r) = DFork (substDTm c s l) (substDTm c s r)
substDTm c s (DTreeInd t b step mot) =
    DTreeInd
        (substDTm c s t)
        (substDTm c s b)
        (substDTm (Succ (Succ c)) (shiftDTm Zero (shiftDTm Zero s)) step)
        (substDTm c s mot)

-- | Substitute term @s@ for de Bruijn variable @c@ in a coercion.
substDCo :: Nat -> DTm -> DCo -> DCo
substDCo c s (DCoReflect a) = DCoReflect (substDTm c s a)
substDCo c s (DCoRefl a) = DCoRefl (substDTm c s a)
substDCo c s (DCoSym g) = DCoSym (substDCo c s g)
substDCo c s (DCoTrans g1 g2) = DCoTrans (substDCo c s g1) (substDCo c s g2)
substDCo c s (DCoRed a b) = DCoRed (substDTm c s a) (substDTm c s b)
substDCo c s (DCoConvCong g g1 g2) = DCoConvCong (substDCo c s g) (substDCo c s g1) (substDCo c s g2)
substDCo c s (DCoEqCong m g1 g2) = DCoEqCong m (substDCo c s g1) (substDCo c s g2)
substDCo c s (DCoReifyCong m g1 g2) = DCoReifyCong m (substDCo c s g1) (substDCo c s g2)
substDCo c s (DCoPiCong d g1 g2) = DCoPiCong d (substDCo c s g1) (substDCo (Succ c) (shiftDTm Zero s) g2)
substDCo c s (DCoAbsCong d a g2) = DCoAbsCong d (substDTm c s a) (substDCo (Succ c) (shiftDTm Zero s) g2)
substDCo c s (DCoAppCong g1 m g2 g3) = DCoAppCong (substDCo c s g1) m (substDCo c s g2) (substDCo c s g3)
substDCo c s (DCoAppCongIrrel g1 m b1 b2 g3) = DCoAppCongIrrel (substDCo c s g1) m (substDTm c s b1) (substDTm c s b2) (substDCo c s g3)
substDCo c s (DCoAllL0Cong g) = DCoAllL0Cong (substDCo (Succ c) (shiftDTm Zero s) g)
substDCo c s (DCoTLamL0Cong g) = DCoTLamL0Cong (substDCo (Succ c) (shiftDTm Zero s) g)
substDCo c s (DCoTAppL0Cong g1 a1 a2 g3) = DCoTAppL0Cong (substDCo c s g1) (substDTm c s a1) (substDTm c s a2) (substDCo c s g3)
substDCo c s (DCoPiFst m g) = DCoPiFst m (substDCo c s g)
substDCo c s (DCoPiSnd g m g1 g2) = DCoPiSnd (substDCo c s g) m (substDCo c s g1) (substDCo c s g2)
substDCo c s (DCoAllL0Inst g a) = DCoAllL0Inst (substDCo c s g) (substDTm c s a)
substDCo c s (DCoSuccCong g) = DCoSuccCong (substDCo c s g)
substDCo c s (DCoIndCong g1 g2 g3 mot g4) =
    DCoIndCong (substDCo c s g1) (substDCo c s g2) (substDCo (Succ c) (shiftDTm Zero s) g3) (substDTm c s mot) (substDCo c s g4)
substDCo c s (DCoForkCong g1 g2) = DCoForkCong (substDCo c s g1) (substDCo c s g2)
substDCo c s (DCoTreeIndCong g1 g2 g3 mot g4) =
    DCoTreeIndCong
        (substDCo c s g1)
        (substDCo c s g2)
        (substDCo (Succ (Succ c)) (shiftDTm Zero (shiftDTm Zero s)) g3)
        (substDTm c s mot)
        (substDCo c s g4)

-- | Instantiate the two binders of a 'DTreeInd' step (@l@ at index 1, @r@ at index 0).
substDTm2 :: DTm -> DTm -> DTm -> DTm
substDTm2 l r body = substDTm Zero l (substDTm Zero (shiftDTm Zero r) body)

--------------------------------------------------------------------------------
-- Shifting and substitution commutation laws
--------------------------------------------------------------------------------

-- | Two shifts commute across ordered cutoffs (@i <= c@).
shiftShiftDTm ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: DTm) ->
    shiftDTm (Succ c) (shiftDTm i t) :~: shiftDTm i (shiftDTm c t)
shiftShiftDTm le (DVar x) = case shiftVarShiftVarE le x of Refl -> Refl
shiftShiftDTm _ DType = Refl
shiftShiftDTm _ DType0 = Refl
shiftShiftDTm _ DType1 = Refl
shiftShiftDTm le (DPi _ a b) = case shiftShiftDTm le a of
    Refl -> case shiftShiftDTm (LESucc le) b of Refl -> Refl
shiftShiftDTm le (DAbs _ a b) = case shiftShiftDTm le a of
    Refl -> case shiftShiftDTm (LESucc le) b of Refl -> Refl
shiftShiftDTm le (DApp f _ x) = case shiftShiftDTm le f of
    Refl -> case shiftShiftDTm le x of Refl -> Refl
shiftShiftDTm le (DAllL0 b) = case shiftShiftDTm (LESucc le) b of Refl -> Refl
shiftShiftDTm le (DTLamL0 b) = case shiftShiftDTm (LESucc le) b of Refl -> Refl
shiftShiftDTm le (DTAppL0 f a) = case shiftShiftDTm le f of
    Refl -> case shiftShiftDTm le a of Refl -> Refl
shiftShiftDTm le (DEq _ a b) = case shiftShiftDTm le a of
    Refl -> case shiftShiftDTm le b of Refl -> Refl
shiftShiftDTm le (DConv a g) = case shiftShiftDTm le a of
    Refl -> case shiftShiftDCo le g of Refl -> Refl
shiftShiftDTm le (DReify _ g) = case shiftShiftDCo le g of Refl -> Refl
shiftShiftDTm _ DVoid = Refl
shiftShiftDTm _ DNat = Refl
shiftShiftDTm _ DZero = Refl
shiftShiftDTm le (DSucc a) = case shiftShiftDTm le a of Refl -> Refl
shiftShiftDTm le (DInd a1 a2 a3 mot) = case shiftShiftDTm le a1 of
    Refl -> case shiftShiftDTm le a2 of
        Refl -> case shiftShiftDTm (LESucc le) a3 of
            Refl -> case shiftShiftDTm le mot of Refl -> Refl
shiftShiftDTm _ DTree = Refl
shiftShiftDTm _ DLeaf = Refl
shiftShiftDTm le (DFork l r) = case shiftShiftDTm le l of
    Refl -> case shiftShiftDTm le r of Refl -> Refl
shiftShiftDTm le (DTreeInd t b s mot) = case shiftShiftDTm le t of
    Refl -> case shiftShiftDTm le b of
        Refl -> case shiftShiftDTm (LESucc (LESucc le)) s of
            Refl -> case shiftShiftDTm le mot of Refl -> Refl

-- | Two shifts commute across ordered cutoffs in a coercion (@i <= c@).
shiftShiftDCo ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (g :: DCo) ->
    shiftDCo (Succ c) (shiftDCo i g) :~: shiftDCo i (shiftDCo c g)
shiftShiftDCo le (DCoReflect a) = case shiftShiftDTm le a of Refl -> Refl
shiftShiftDCo le (DCoRefl a) = case shiftShiftDTm le a of Refl -> Refl
shiftShiftDCo le (DCoSym g) = case shiftShiftDCo le g of Refl -> Refl
shiftShiftDCo le (DCoTrans g1 g2) = case shiftShiftDCo le g1 of
    Refl -> case shiftShiftDCo le g2 of Refl -> Refl
shiftShiftDCo le (DCoRed a b) = case shiftShiftDTm le a of
    Refl -> case shiftShiftDTm le b of Refl -> Refl
shiftShiftDCo le (DCoConvCong g g1 g2) = case shiftShiftDCo le g of
    Refl -> case shiftShiftDCo le g1 of
        Refl -> case shiftShiftDCo le g2 of Refl -> Refl
shiftShiftDCo le (DCoEqCong _ g1 g2) = case shiftShiftDCo le g1 of
    Refl -> case shiftShiftDCo le g2 of Refl -> Refl
shiftShiftDCo le (DCoReifyCong _ g1 g2) = case shiftShiftDCo le g1 of
    Refl -> case shiftShiftDCo le g2 of Refl -> Refl
shiftShiftDCo le (DCoPiCong _ g1 g2) = case shiftShiftDCo le g1 of
    Refl -> case shiftShiftDCo (LESucc le) g2 of Refl -> Refl
shiftShiftDCo le (DCoAbsCong _ a g2) = case shiftShiftDTm le a of
    Refl -> case shiftShiftDCo (LESucc le) g2 of Refl -> Refl
shiftShiftDCo le (DCoAppCong g1 _ g2 g3) = case shiftShiftDCo le g1 of
    Refl -> case shiftShiftDCo le g2 of
        Refl -> case shiftShiftDCo le g3 of Refl -> Refl
shiftShiftDCo le (DCoAppCongIrrel g1 _ b1 b2 g3) = case shiftShiftDCo le g1 of
    Refl -> case shiftShiftDTm le b1 of
        Refl -> case shiftShiftDTm le b2 of
            Refl -> case shiftShiftDCo le g3 of Refl -> Refl
shiftShiftDCo le (DCoAllL0Cong g) = case shiftShiftDCo (LESucc le) g of Refl -> Refl
shiftShiftDCo le (DCoTLamL0Cong g) = case shiftShiftDCo (LESucc le) g of Refl -> Refl
shiftShiftDCo le (DCoTAppL0Cong g1 a1 a2 g3) = case shiftShiftDCo le g1 of
    Refl -> case shiftShiftDTm le a1 of
        Refl -> case shiftShiftDTm le a2 of
            Refl -> case shiftShiftDCo le g3 of Refl -> Refl
shiftShiftDCo le (DCoPiFst _ g) = case shiftShiftDCo le g of Refl -> Refl
shiftShiftDCo le (DCoPiSnd g _ g1 g2) = case shiftShiftDCo le g of
    Refl -> case shiftShiftDCo le g1 of
        Refl -> case shiftShiftDCo le g2 of Refl -> Refl
shiftShiftDCo le (DCoAllL0Inst g a) = case shiftShiftDCo le g of
    Refl -> case shiftShiftDTm le a of Refl -> Refl
shiftShiftDCo le (DCoSuccCong g) = case shiftShiftDCo le g of Refl -> Refl
shiftShiftDCo le (DCoIndCong g1 g2 g3 mot g4) = case shiftShiftDCo le g1 of
    Refl -> case shiftShiftDCo le g2 of
        Refl -> case shiftShiftDCo (LESucc le) g3 of
            Refl -> case shiftShiftDTm le mot of
                Refl -> case shiftShiftDCo le g4 of Refl -> Refl
shiftShiftDCo le (DCoForkCong g1 g2) = case shiftShiftDCo le g1 of
    Refl -> case shiftShiftDCo le g2 of Refl -> Refl
shiftShiftDCo le (DCoTreeIndCong g1 g2 g3 mot g4) = case shiftShiftDCo le g1 of
    Refl -> case shiftShiftDCo le g2 of
        Refl -> case shiftShiftDCo (LESucc (LESucc le)) g3 of
            Refl -> case shiftShiftDTm le mot of
                Refl -> case shiftShiftDCo le g4 of Refl -> Refl

-- | Substituting into a freshly shifted term is the identity.
substShiftDTm :: foreach (c :: Nat) (s :: DTm) (t :: DTm) -> substDTm c s (shiftDTm c t) :~: t
substShiftDTm c _ (DVar x) = case thickShiftVar c x of Refl -> Refl
substShiftDTm _ _ DType = Refl
substShiftDTm _ _ DType0 = Refl
substShiftDTm _ _ DType1 = Refl
substShiftDTm c s (DPi _ a b) = case substShiftDTm c s a of
    Refl -> case substShiftDTm (Succ c) (shiftDTm Zero s) b of Refl -> Refl
substShiftDTm c s (DAbs _ a b) = case substShiftDTm c s a of
    Refl -> case substShiftDTm (Succ c) (shiftDTm Zero s) b of Refl -> Refl
substShiftDTm c s (DApp f _ x) = case substShiftDTm c s f of
    Refl -> case substShiftDTm c s x of Refl -> Refl
substShiftDTm c s (DAllL0 b) = case substShiftDTm (Succ c) (shiftDTm Zero s) b of Refl -> Refl
substShiftDTm c s (DTLamL0 b) = case substShiftDTm (Succ c) (shiftDTm Zero s) b of Refl -> Refl
substShiftDTm c s (DTAppL0 f a) = case substShiftDTm c s f of
    Refl -> case substShiftDTm c s a of Refl -> Refl
substShiftDTm c s (DEq _ a b) = case substShiftDTm c s a of
    Refl -> case substShiftDTm c s b of Refl -> Refl
substShiftDTm c s (DConv a g) = case substShiftDTm c s a of
    Refl -> case substShiftDCo c s g of Refl -> Refl
substShiftDTm c s (DReify _ g) = case substShiftDCo c s g of Refl -> Refl
substShiftDTm _ _ DVoid = Refl
substShiftDTm _ _ DNat = Refl
substShiftDTm _ _ DZero = Refl
substShiftDTm c s (DSucc a) = case substShiftDTm c s a of Refl -> Refl
substShiftDTm c s (DInd a1 a2 a3 mot) = case substShiftDTm c s a1 of
    Refl -> case substShiftDTm c s a2 of
        Refl -> case substShiftDTm (Succ c) (shiftDTm Zero s) a3 of
            Refl -> case substShiftDTm c s mot of Refl -> Refl
substShiftDTm _ _ DTree = Refl
substShiftDTm _ _ DLeaf = Refl
substShiftDTm c s (DFork l r) = case substShiftDTm c s l of
    Refl -> case substShiftDTm c s r of Refl -> Refl
substShiftDTm c s (DTreeInd t b step mot) = case substShiftDTm c s t of
    Refl -> case substShiftDTm c s b of
        Refl -> case substShiftDTm (Succ (Succ c)) (shiftDTm Zero (shiftDTm Zero s)) step of
            Refl -> case substShiftDTm c s mot of Refl -> Refl

-- | Substituting into a freshly shifted coercion is the identity.
substShiftDCo :: foreach (c :: Nat) (s :: DTm) (g :: DCo) -> substDCo c s (shiftDCo c g) :~: g
substShiftDCo c s (DCoReflect a) = case substShiftDTm c s a of Refl -> Refl
substShiftDCo c s (DCoRefl a) = case substShiftDTm c s a of Refl -> Refl
substShiftDCo c s (DCoSym g) = case substShiftDCo c s g of Refl -> Refl
substShiftDCo c s (DCoTrans g1 g2) = case substShiftDCo c s g1 of
    Refl -> case substShiftDCo c s g2 of Refl -> Refl
substShiftDCo c s (DCoRed a b) = case substShiftDTm c s a of
    Refl -> case substShiftDTm c s b of Refl -> Refl
substShiftDCo c s (DCoConvCong g g1 g2) = case substShiftDCo c s g of
    Refl -> case substShiftDCo c s g1 of
        Refl -> case substShiftDCo c s g2 of Refl -> Refl
substShiftDCo c s (DCoEqCong _ g1 g2) = case substShiftDCo c s g1 of
    Refl -> case substShiftDCo c s g2 of Refl -> Refl
substShiftDCo c s (DCoReifyCong _ g1 g2) = case substShiftDCo c s g1 of
    Refl -> case substShiftDCo c s g2 of Refl -> Refl
substShiftDCo c s (DCoPiCong _ g1 g2) = case substShiftDCo c s g1 of
    Refl -> case substShiftDCo (Succ c) (shiftDTm Zero s) g2 of Refl -> Refl
substShiftDCo c s (DCoAbsCong _ a g2) = case substShiftDTm c s a of
    Refl -> case substShiftDCo (Succ c) (shiftDTm Zero s) g2 of Refl -> Refl
substShiftDCo c s (DCoAppCong g1 _ g2 g3) = case substShiftDCo c s g1 of
    Refl -> case substShiftDCo c s g2 of
        Refl -> case substShiftDCo c s g3 of Refl -> Refl
substShiftDCo c s (DCoAppCongIrrel g1 _ b1 b2 g3) = case substShiftDCo c s g1 of
    Refl -> case substShiftDTm c s b1 of
        Refl -> case substShiftDTm c s b2 of
            Refl -> case substShiftDCo c s g3 of Refl -> Refl
substShiftDCo c s (DCoAllL0Cong g) = case substShiftDCo (Succ c) (shiftDTm Zero s) g of Refl -> Refl
substShiftDCo c s (DCoTLamL0Cong g) = case substShiftDCo (Succ c) (shiftDTm Zero s) g of Refl -> Refl
substShiftDCo c s (DCoTAppL0Cong g1 a1 a2 g3) = case substShiftDCo c s g1 of
    Refl -> case substShiftDTm c s a1 of
        Refl -> case substShiftDTm c s a2 of
            Refl -> case substShiftDCo c s g3 of Refl -> Refl
substShiftDCo c s (DCoPiFst _ g) = case substShiftDCo c s g of Refl -> Refl
substShiftDCo c s (DCoPiSnd g _ g1 g2) = case substShiftDCo c s g of
    Refl -> case substShiftDCo c s g1 of
        Refl -> case substShiftDCo c s g2 of Refl -> Refl
substShiftDCo c s (DCoAllL0Inst g a) = case substShiftDCo c s g of
    Refl -> case substShiftDTm c s a of Refl -> Refl
substShiftDCo c s (DCoSuccCong g) = case substShiftDCo c s g of Refl -> Refl
substShiftDCo c s (DCoIndCong g1 g2 g3 mot g4) = case substShiftDCo c s g1 of
    Refl -> case substShiftDCo c s g2 of
        Refl -> case substShiftDCo (Succ c) (shiftDTm Zero s) g3 of
            Refl -> case substShiftDTm c s mot of
                Refl -> case substShiftDCo c s g4 of Refl -> Refl
substShiftDCo c s (DCoForkCong g1 g2) = case substShiftDCo c s g1 of
    Refl -> case substShiftDCo c s g2 of Refl -> Refl
substShiftDCo c s (DCoTreeIndCong g1 g2 g3 mot g4) = case substShiftDCo c s g1 of
    Refl -> case substShiftDCo c s g2 of
        Refl -> case substShiftDCo (Succ (Succ c)) (shiftDTm Zero (shiftDTm Zero s)) g3 of
            Refl -> case substShiftDTm c s mot of
                Refl -> case substShiftDCo c s g4 of Refl -> Refl

-- | Specialization of 'substShiftDTm' at index 0.
substShiftDTmZero :: foreach (s :: DTm) (t :: DTm) -> substDTm Zero s (shiftDTm Zero t) :~: t
substShiftDTmZero = substShiftDTm Zero

-- | Specialization of 'substShiftDCo' at index 0.
substShiftDCoZero :: foreach (s :: DTm) (g :: DCo) -> substDCo Zero s (shiftDCo Zero g) :~: g
substShiftDCoZero = substShiftDCo Zero

shiftSubstVarD ::
    foreach (x :: Nat) (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: DTm) ->
    Tri x c ->
    Dich i x ->
    substDVar (shiftDTm i s) (thick (Succ c) (shiftVar i x)) :~: shiftDTm i (substDVar s (thick c x))
shiftSubstVarD x i c _ _ (TriLt xc) (DichGt xi) = case thickLt c x xc of
    Refl -> case shiftVarLt i x xi of
        Refl -> case thickLt (Succ c) x (ltSuccR xc) of Refl -> Refl
shiftSubstVarD x i c _ _ (TriLt xc) (DichLe ix) = case thickLt c x xc of
    Refl -> case shiftVarGe i x ix of
        Refl -> case thickLt (Succ c) (Succ x) (LESucc xc) of Refl -> Refl
shiftSubstVarD _ i c le _ (TriEq Refl) _ = case thickEq c of
    Refl -> case shiftVarGe i c le of
        Refl -> case thickEq (Succ c) of Refl -> Refl
shiftSubstVarD _ i c le _ (TriGt y Refl cy) _ = case thickGt c y cy of
    Refl -> case shiftVarGe i y (leTrans le cy) of
        Refl -> case shiftVarGe i (Succ y) (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (Succ c) (Succ y) (LESucc cy) of Refl -> Refl

-- | A shift commutes with a substitution above it (@i <= c@).
shiftSubstDTm ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: DTm) (t :: DTm) ->
    substDTm (Succ c) (shiftDTm i s) (shiftDTm i t) :~: shiftDTm i (substDTm c s t)
shiftSubstDTm i c le s (DVar x) = shiftSubstVarD x i c le s (tri x c) (dich i x)
shiftSubstDTm _ _ _ _ DType = Refl
shiftSubstDTm _ _ _ _ DType0 = Refl
shiftSubstDTm _ _ _ _ DType1 = Refl
shiftSubstDTm i c le s (DPi _ a b) = case shiftSubstDTm i c le s a of
    Refl -> case shiftShiftDTm (LEZero :: LE Zero i) s of
        Refl -> case shiftSubstDTm (Succ i) (Succ c) (LESucc le) (shiftDTm Zero s) b of Refl -> Refl
shiftSubstDTm i c le s (DAbs _ a b) = case shiftSubstDTm i c le s a of
    Refl -> case shiftShiftDTm (LEZero :: LE Zero i) s of
        Refl -> case shiftSubstDTm (Succ i) (Succ c) (LESucc le) (shiftDTm Zero s) b of Refl -> Refl
shiftSubstDTm i c le s (DApp f _ x) = case shiftSubstDTm i c le s f of
    Refl -> case shiftSubstDTm i c le s x of Refl -> Refl
shiftSubstDTm i c le s (DAllL0 b) = case shiftShiftDTm (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstDTm (Succ i) (Succ c) (LESucc le) (shiftDTm Zero s) b of Refl -> Refl
shiftSubstDTm i c le s (DTLamL0 b) = case shiftShiftDTm (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstDTm (Succ i) (Succ c) (LESucc le) (shiftDTm Zero s) b of Refl -> Refl
shiftSubstDTm i c le s (DTAppL0 f a) = case shiftSubstDTm i c le s f of
    Refl -> case shiftSubstDTm i c le s a of Refl -> Refl
shiftSubstDTm i c le s (DEq _ a b) = case shiftSubstDTm i c le s a of
    Refl -> case shiftSubstDTm i c le s b of Refl -> Refl
shiftSubstDTm i c le s (DConv a g) = case shiftSubstDTm i c le s a of
    Refl -> case shiftSubstDCo i c le s g of Refl -> Refl
shiftSubstDTm i c le s (DReify _ g) = case shiftSubstDCo i c le s g of Refl -> Refl
shiftSubstDTm _ _ _ _ DVoid = Refl
shiftSubstDTm _ _ _ _ DNat = Refl
shiftSubstDTm _ _ _ _ DZero = Refl
shiftSubstDTm i c le s (DSucc a) = case shiftSubstDTm i c le s a of Refl -> Refl
shiftSubstDTm i c le s (DInd a1 a2 a3 mot) = case shiftSubstDTm i c le s a1 of
    Refl -> case shiftSubstDTm i c le s a2 of
        Refl -> case shiftShiftDTm (LEZero :: LE Zero i) s of
            Refl -> case shiftSubstDTm (Succ i) (Succ c) (LESucc le) (shiftDTm Zero s) a3 of
                Refl -> case shiftSubstDTm i c le s mot of Refl -> Refl
shiftSubstDTm _ _ _ _ DTree = Refl
shiftSubstDTm _ _ _ _ DLeaf = Refl
shiftSubstDTm i c le s (DFork l r) = case shiftSubstDTm i c le s l of
    Refl -> case shiftSubstDTm i c le s r of Refl -> Refl
shiftSubstDTm i c le s (DTreeInd t b step mot) = case shiftSubstDTm i c le s t of
    Refl -> case shiftSubstDTm i c le s b of
        Refl -> case shiftShiftDTm (LEZero :: LE Zero i) s of
            Refl -> case shiftShiftDTm (LEZero :: LE Zero (Succ i)) (shiftDTm Zero s) of
                Refl -> case shiftSubstDTm (Succ (Succ i)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftDTm Zero (shiftDTm Zero s)) step of
                    Refl -> case shiftSubstDTm i c le s mot of Refl -> Refl

-- | A shift commutes with a substitution above it in a coercion (@i <= c@).
shiftSubstDCo ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: DTm) (g :: DCo) ->
    substDCo (Succ c) (shiftDTm i s) (shiftDCo i g) :~: shiftDCo i (substDCo c s g)
shiftSubstDCo i c le s (DCoReflect a) = case shiftSubstDTm i c le s a of Refl -> Refl
shiftSubstDCo i c le s (DCoRefl a) = case shiftSubstDTm i c le s a of Refl -> Refl
shiftSubstDCo i c le s (DCoSym g) = case shiftSubstDCo i c le s g of Refl -> Refl
shiftSubstDCo i c le s (DCoTrans g1 g2) = case shiftSubstDCo i c le s g1 of
    Refl -> case shiftSubstDCo i c le s g2 of Refl -> Refl
shiftSubstDCo i c le s (DCoRed a b) = case shiftSubstDTm i c le s a of
    Refl -> case shiftSubstDTm i c le s b of Refl -> Refl
shiftSubstDCo i c le s (DCoConvCong g g1 g2) = case shiftSubstDCo i c le s g of
    Refl -> case shiftSubstDCo i c le s g1 of
        Refl -> case shiftSubstDCo i c le s g2 of Refl -> Refl
shiftSubstDCo i c le s (DCoEqCong _ g1 g2) = case shiftSubstDCo i c le s g1 of
    Refl -> case shiftSubstDCo i c le s g2 of Refl -> Refl
shiftSubstDCo i c le s (DCoReifyCong _ g1 g2) = case shiftSubstDCo i c le s g1 of
    Refl -> case shiftSubstDCo i c le s g2 of Refl -> Refl
shiftSubstDCo i c le s (DCoPiCong _ g1 g2) = case shiftSubstDCo i c le s g1 of
    Refl -> case shiftShiftDTm (LEZero :: LE Zero i) s of
        Refl -> case shiftSubstDCo (Succ i) (Succ c) (LESucc le) (shiftDTm Zero s) g2 of Refl -> Refl
shiftSubstDCo i c le s (DCoAbsCong _ a g2) = case shiftSubstDTm i c le s a of
    Refl -> case shiftShiftDTm (LEZero :: LE Zero i) s of
        Refl -> case shiftSubstDCo (Succ i) (Succ c) (LESucc le) (shiftDTm Zero s) g2 of Refl -> Refl
shiftSubstDCo i c le s (DCoAppCong g1 _ g2 g3) = case shiftSubstDCo i c le s g1 of
    Refl -> case shiftSubstDCo i c le s g2 of
        Refl -> case shiftSubstDCo i c le s g3 of Refl -> Refl
shiftSubstDCo i c le s (DCoAppCongIrrel g1 _ b1 b2 g3) = case shiftSubstDCo i c le s g1 of
    Refl -> case shiftSubstDTm i c le s b1 of
        Refl -> case shiftSubstDTm i c le s b2 of
            Refl -> case shiftSubstDCo i c le s g3 of Refl -> Refl
shiftSubstDCo i c le s (DCoAllL0Cong g) = case shiftShiftDTm (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstDCo (Succ i) (Succ c) (LESucc le) (shiftDTm Zero s) g of Refl -> Refl
shiftSubstDCo i c le s (DCoTLamL0Cong g) = case shiftShiftDTm (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstDCo (Succ i) (Succ c) (LESucc le) (shiftDTm Zero s) g of Refl -> Refl
shiftSubstDCo i c le s (DCoTAppL0Cong g1 a1 a2 g3) = case shiftSubstDCo i c le s g1 of
    Refl -> case shiftSubstDTm i c le s a1 of
        Refl -> case shiftSubstDTm i c le s a2 of
            Refl -> case shiftSubstDCo i c le s g3 of Refl -> Refl
shiftSubstDCo i c le s (DCoPiFst _ g) = case shiftSubstDCo i c le s g of Refl -> Refl
shiftSubstDCo i c le s (DCoPiSnd g _ g1 g2) = case shiftSubstDCo i c le s g of
    Refl -> case shiftSubstDCo i c le s g1 of
        Refl -> case shiftSubstDCo i c le s g2 of Refl -> Refl
shiftSubstDCo i c le s (DCoAllL0Inst g a) = case shiftSubstDCo i c le s g of
    Refl -> case shiftSubstDTm i c le s a of Refl -> Refl
shiftSubstDCo i c le s (DCoSuccCong g) = case shiftSubstDCo i c le s g of Refl -> Refl
shiftSubstDCo i c le s (DCoIndCong g1 g2 g3 mot g4) = case shiftSubstDCo i c le s g1 of
    Refl -> case shiftSubstDCo i c le s g2 of
        Refl -> case shiftShiftDTm (LEZero :: LE Zero i) s of
            Refl -> case shiftSubstDCo (Succ i) (Succ c) (LESucc le) (shiftDTm Zero s) g3 of
                Refl -> case shiftSubstDTm i c le s mot of
                    Refl -> case shiftSubstDCo i c le s g4 of Refl -> Refl
shiftSubstDCo i c le s (DCoForkCong g1 g2) = case shiftSubstDCo i c le s g1 of
    Refl -> case shiftSubstDCo i c le s g2 of Refl -> Refl
shiftSubstDCo i c le s (DCoTreeIndCong g1 g2 g3 mot g4) = case shiftSubstDCo i c le s g1 of
    Refl -> case shiftSubstDCo i c le s g2 of
        Refl -> case shiftShiftDTm (LEZero :: LE Zero i) s of
            Refl -> case shiftShiftDTm (LEZero :: LE Zero (Succ i)) (shiftDTm Zero s) of
                Refl -> case shiftSubstDCo (Succ (Succ i)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftDTm Zero (shiftDTm Zero s)) g3 of
                    Refl -> case shiftSubstDTm i c le s mot of
                        Refl -> case shiftSubstDCo i c le s g4 of Refl -> Refl

shiftInstVarD ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: DTm) ->
    Tri x j ->
    shiftDTm c (substDVar t (thick j x)) :~: substDVar (shiftDTm c t) (thick j (shiftVar (Succ c) x))
shiftInstVarD x j c le _ (TriLt xj) = case thickLt j x xj of
    Refl -> case shiftVarLt c x (ltLeTrans xj le) of
        Refl -> case shiftVarLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of Refl -> Refl
shiftInstVarD _ j c le _ (TriEq Refl) = case thickEq j of
    Refl -> case shiftVarLt (Succ c) j (leToLtSucc le) of Refl -> Refl
shiftInstVarD _ j c _ _ (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> case thickGt j (shiftVar c y) (leTrans jy (leShiftVar c y)) of Refl -> Refl

-- | A shift above a substitution moves inside it (@j <= c@).
shiftInstDTm ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: DTm) (b :: DTm) ->
    shiftDTm c (substDTm j t b) :~: substDTm j (shiftDTm c t) (shiftDTm (Succ c) b)
shiftInstDTm j c le t (DVar x) = shiftInstVarD x j c le t (tri x j)
shiftInstDTm _ _ _ _ DType = Refl
shiftInstDTm _ _ _ _ DType0 = Refl
shiftInstDTm _ _ _ _ DType1 = Refl
shiftInstDTm j c le t (DPi _ a b) = case shiftInstDTm j c le t a of
    Refl -> case shiftShiftDTm (LEZero :: LE Zero c) t of
        Refl -> case shiftInstDTm (Succ j) (Succ c) (LESucc le) (shiftDTm Zero t) b of Refl -> Refl
shiftInstDTm j c le t (DAbs _ a b) = case shiftInstDTm j c le t a of
    Refl -> case shiftShiftDTm (LEZero :: LE Zero c) t of
        Refl -> case shiftInstDTm (Succ j) (Succ c) (LESucc le) (shiftDTm Zero t) b of Refl -> Refl
shiftInstDTm j c le t (DApp f _ x) = case shiftInstDTm j c le t f of
    Refl -> case shiftInstDTm j c le t x of Refl -> Refl
shiftInstDTm j c le t (DAllL0 b) = case shiftShiftDTm (LEZero :: LE Zero c) t of
    Refl -> case shiftInstDTm (Succ j) (Succ c) (LESucc le) (shiftDTm Zero t) b of Refl -> Refl
shiftInstDTm j c le t (DTLamL0 b) = case shiftShiftDTm (LEZero :: LE Zero c) t of
    Refl -> case shiftInstDTm (Succ j) (Succ c) (LESucc le) (shiftDTm Zero t) b of Refl -> Refl
shiftInstDTm j c le t (DTAppL0 f a) = case shiftInstDTm j c le t f of
    Refl -> case shiftInstDTm j c le t a of Refl -> Refl
shiftInstDTm j c le t (DEq _ a b) = case shiftInstDTm j c le t a of
    Refl -> case shiftInstDTm j c le t b of Refl -> Refl
shiftInstDTm j c le t (DConv a g) = case shiftInstDTm j c le t a of
    Refl -> case shiftInstDCo j c le t g of Refl -> Refl
shiftInstDTm j c le t (DReify _ g) = case shiftInstDCo j c le t g of Refl -> Refl
shiftInstDTm _ _ _ _ DVoid = Refl
shiftInstDTm _ _ _ _ DNat = Refl
shiftInstDTm _ _ _ _ DZero = Refl
shiftInstDTm j c le t (DSucc a) = case shiftInstDTm j c le t a of Refl -> Refl
shiftInstDTm j c le t (DInd a1 a2 a3 mot) = case shiftInstDTm j c le t a1 of
    Refl -> case shiftInstDTm j c le t a2 of
        Refl -> case shiftShiftDTm (LEZero :: LE Zero c) t of
            Refl -> case shiftInstDTm (Succ j) (Succ c) (LESucc le) (shiftDTm Zero t) a3 of
                Refl -> case shiftInstDTm j c le t mot of Refl -> Refl
shiftInstDTm _ _ _ _ DTree = Refl
shiftInstDTm _ _ _ _ DLeaf = Refl
shiftInstDTm j c le t (DFork l r) = case shiftInstDTm j c le t l of
    Refl -> case shiftInstDTm j c le t r of Refl -> Refl
shiftInstDTm j c le t (DTreeInd tr b step mot) = case shiftInstDTm j c le t tr of
    Refl -> case shiftInstDTm j c le t b of
        Refl -> case shiftShiftDTm (LEZero :: LE Zero c) t of
            Refl -> case shiftShiftDTm (LEZero :: LE Zero (Succ c)) (shiftDTm Zero t) of
                Refl -> case shiftInstDTm (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftDTm Zero (shiftDTm Zero t)) step of
                    Refl -> case shiftInstDTm j c le t mot of Refl -> Refl

-- | A shift above a substitution moves inside it in a coercion (@j <= c@).
shiftInstDCo ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: DTm) (g :: DCo) ->
    shiftDCo c (substDCo j t g) :~: substDCo j (shiftDTm c t) (shiftDCo (Succ c) g)
shiftInstDCo j c le t (DCoReflect a) = case shiftInstDTm j c le t a of Refl -> Refl
shiftInstDCo j c le t (DCoRefl a) = case shiftInstDTm j c le t a of Refl -> Refl
shiftInstDCo j c le t (DCoSym g) = case shiftInstDCo j c le t g of Refl -> Refl
shiftInstDCo j c le t (DCoTrans g1 g2) = case shiftInstDCo j c le t g1 of
    Refl -> case shiftInstDCo j c le t g2 of Refl -> Refl
shiftInstDCo j c le t (DCoRed a b) = case shiftInstDTm j c le t a of
    Refl -> case shiftInstDTm j c le t b of Refl -> Refl
shiftInstDCo j c le t (DCoConvCong g g1 g2) = case shiftInstDCo j c le t g of
    Refl -> case shiftInstDCo j c le t g1 of
        Refl -> case shiftInstDCo j c le t g2 of Refl -> Refl
shiftInstDCo j c le t (DCoEqCong _ g1 g2) = case shiftInstDCo j c le t g1 of
    Refl -> case shiftInstDCo j c le t g2 of Refl -> Refl
shiftInstDCo j c le t (DCoReifyCong _ g1 g2) = case shiftInstDCo j c le t g1 of
    Refl -> case shiftInstDCo j c le t g2 of Refl -> Refl
shiftInstDCo j c le t (DCoPiCong _ g1 g2) = case shiftInstDCo j c le t g1 of
    Refl -> case shiftShiftDTm (LEZero :: LE Zero c) t of
        Refl -> case shiftInstDCo (Succ j) (Succ c) (LESucc le) (shiftDTm Zero t) g2 of Refl -> Refl
shiftInstDCo j c le t (DCoAbsCong _ a g2) = case shiftInstDTm j c le t a of
    Refl -> case shiftShiftDTm (LEZero :: LE Zero c) t of
        Refl -> case shiftInstDCo (Succ j) (Succ c) (LESucc le) (shiftDTm Zero t) g2 of Refl -> Refl
shiftInstDCo j c le t (DCoAppCong g1 _ g2 g3) = case shiftInstDCo j c le t g1 of
    Refl -> case shiftInstDCo j c le t g2 of
        Refl -> case shiftInstDCo j c le t g3 of Refl -> Refl
shiftInstDCo j c le t (DCoAppCongIrrel g1 _ b1 b2 g3) = case shiftInstDCo j c le t g1 of
    Refl -> case shiftInstDTm j c le t b1 of
        Refl -> case shiftInstDTm j c le t b2 of
            Refl -> case shiftInstDCo j c le t g3 of Refl -> Refl
shiftInstDCo j c le t (DCoAllL0Cong g) = case shiftShiftDTm (LEZero :: LE Zero c) t of
    Refl -> case shiftInstDCo (Succ j) (Succ c) (LESucc le) (shiftDTm Zero t) g of Refl -> Refl
shiftInstDCo j c le t (DCoTLamL0Cong g) = case shiftShiftDTm (LEZero :: LE Zero c) t of
    Refl -> case shiftInstDCo (Succ j) (Succ c) (LESucc le) (shiftDTm Zero t) g of Refl -> Refl
shiftInstDCo j c le t (DCoTAppL0Cong g1 a1 a2 g3) = case shiftInstDCo j c le t g1 of
    Refl -> case shiftInstDTm j c le t a1 of
        Refl -> case shiftInstDTm j c le t a2 of
            Refl -> case shiftInstDCo j c le t g3 of Refl -> Refl
shiftInstDCo j c le t (DCoPiFst _ g) = case shiftInstDCo j c le t g of Refl -> Refl
shiftInstDCo j c le t (DCoPiSnd g _ g1 g2) = case shiftInstDCo j c le t g of
    Refl -> case shiftInstDCo j c le t g1 of
        Refl -> case shiftInstDCo j c le t g2 of Refl -> Refl
shiftInstDCo j c le t (DCoAllL0Inst g a) = case shiftInstDCo j c le t g of
    Refl -> case shiftInstDTm j c le t a of Refl -> Refl
shiftInstDCo j c le t (DCoSuccCong g) = case shiftInstDCo j c le t g of Refl -> Refl
shiftInstDCo j c le t (DCoIndCong g1 g2 g3 mot g4) = case shiftInstDCo j c le t g1 of
    Refl -> case shiftInstDCo j c le t g2 of
        Refl -> case shiftShiftDTm (LEZero :: LE Zero c) t of
            Refl -> case shiftInstDCo (Succ j) (Succ c) (LESucc le) (shiftDTm Zero t) g3 of
                Refl -> case shiftInstDTm j c le t mot of
                    Refl -> case shiftInstDCo j c le t g4 of Refl -> Refl
shiftInstDCo j c le t (DCoForkCong g1 g2) = case shiftInstDCo j c le t g1 of
    Refl -> case shiftInstDCo j c le t g2 of Refl -> Refl
shiftInstDCo j c le t (DCoTreeIndCong g1 g2 g3 mot g4) = case shiftInstDCo j c le t g1 of
    Refl -> case shiftInstDCo j c le t g2 of
        Refl -> case shiftShiftDTm (LEZero :: LE Zero c) t of
            Refl -> case shiftShiftDTm (LEZero :: LE Zero (Succ c)) (shiftDTm Zero t) of
                Refl -> case shiftInstDCo (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftDTm Zero (shiftDTm Zero t)) g3 of
                    Refl -> case shiftInstDTm j c le t mot of
                        Refl -> case shiftInstDCo j c le t g4 of Refl -> Refl

substSubstAboveD ::
    foreach (y :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: DTm) (t :: DTm) ->
    LE j y ->
    Tri y c ->
    substDTm c s (DVar y)
        :~: substDTm j (substDTm c s t) (substDVar (shiftDTm j s) (thick (Succ c) (Succ y)))
substSubstAboveD y j c _ _ _ jy (TriLt yc) = case thickLt c y yc of
    Refl -> case thickLt (Succ c) (Succ y) (LESucc yc) of
        Refl -> case thickGt j y jy of Refl -> Refl
substSubstAboveD _ j c _ s t _ (TriEq Refl) = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case substShiftDTm j (substDTm c s t) s of Refl -> Refl
substSubstAboveD _ j c le _ _ _ (TriGt z Refl cz) = case thickGt c z cz of
    Refl -> case thickGt (Succ c) (Succ z) (LESucc cz) of
        Refl -> case thickGt j z (leTrans le cz) of Refl -> Refl

substSubstVarD ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: DTm) (t :: DTm) ->
    Tri x j ->
    substDTm c s (substDVar t (thick j x))
        :~: substDTm j (substDTm c s t) (substDVar (shiftDTm j s) (thick (Succ c) x))
substSubstVarD x j c le _ _ (TriLt xj) = case thickLt j x xj of
    Refl -> case thickLt c x (ltLeTrans xj le) of
        Refl -> case thickLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of Refl -> Refl
substSubstVarD _ j c le _ _ (TriEq Refl) = case thickEq j of
    Refl -> case thickLt (Succ c) j (leToLtSucc le) of Refl -> Refl
substSubstVarD _ j c le s t (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> substSubstAboveD y j c le s t jy (tri y c)

-- | Two substitutions commute across ordered cutoffs (@j <= c@).
substSubstDTm ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: DTm) (t :: DTm) (b :: DTm) ->
    substDTm c s (substDTm j t b)
        :~: substDTm j (substDTm c s t) (substDTm (Succ c) (shiftDTm j s) b)
substSubstDTm j c le s t (DVar x) = substSubstVarD x j c le s t (tri x j)
substSubstDTm _ _ _ _ _ DType = Refl
substSubstDTm _ _ _ _ _ DType0 = Refl
substSubstDTm _ _ _ _ _ DType1 = Refl
substSubstDTm j c le s t (DPi _ a b) = case substSubstDTm j c le s t a of
    Refl -> case shiftSubstDTm Zero c LEZero s t of
        Refl -> case shiftShiftDTm (LEZero :: LE Zero j) s of
            Refl -> case substSubstDTm (Succ j) (Succ c) (LESucc le) (shiftDTm Zero s) (shiftDTm Zero t) b of Refl -> Refl
substSubstDTm j c le s t (DAbs _ a b) = case substSubstDTm j c le s t a of
    Refl -> case shiftSubstDTm Zero c LEZero s t of
        Refl -> case shiftShiftDTm (LEZero :: LE Zero j) s of
            Refl -> case substSubstDTm (Succ j) (Succ c) (LESucc le) (shiftDTm Zero s) (shiftDTm Zero t) b of Refl -> Refl
substSubstDTm j c le s t (DApp f _ x) = case substSubstDTm j c le s t f of
    Refl -> case substSubstDTm j c le s t x of Refl -> Refl
substSubstDTm j c le s t (DAllL0 b) = case shiftSubstDTm Zero c LEZero s t of
    Refl -> case shiftShiftDTm (LEZero :: LE Zero j) s of
        Refl -> case substSubstDTm (Succ j) (Succ c) (LESucc le) (shiftDTm Zero s) (shiftDTm Zero t) b of Refl -> Refl
substSubstDTm j c le s t (DTLamL0 b) = case shiftSubstDTm Zero c LEZero s t of
    Refl -> case shiftShiftDTm (LEZero :: LE Zero j) s of
        Refl -> case substSubstDTm (Succ j) (Succ c) (LESucc le) (shiftDTm Zero s) (shiftDTm Zero t) b of Refl -> Refl
substSubstDTm j c le s t (DTAppL0 f a) = case substSubstDTm j c le s t f of
    Refl -> case substSubstDTm j c le s t a of Refl -> Refl
substSubstDTm j c le s t (DEq _ a b) = case substSubstDTm j c le s t a of
    Refl -> case substSubstDTm j c le s t b of Refl -> Refl
substSubstDTm j c le s t (DConv a g) = case substSubstDTm j c le s t a of
    Refl -> case substSubstDCo j c le s t g of Refl -> Refl
substSubstDTm j c le s t (DReify _ g) = case substSubstDCo j c le s t g of Refl -> Refl
substSubstDTm _ _ _ _ _ DVoid = Refl
substSubstDTm _ _ _ _ _ DNat = Refl
substSubstDTm _ _ _ _ _ DZero = Refl
substSubstDTm j c le s t (DSucc a) = case substSubstDTm j c le s t a of Refl -> Refl
substSubstDTm j c le s t (DInd a1 a2 a3 mot) = case substSubstDTm j c le s t a1 of
    Refl -> case substSubstDTm j c le s t a2 of
        Refl -> case shiftSubstDTm Zero c LEZero s t of
            Refl -> case shiftShiftDTm (LEZero :: LE Zero j) s of
                Refl -> case substSubstDTm (Succ j) (Succ c) (LESucc le) (shiftDTm Zero s) (shiftDTm Zero t) a3 of
                    Refl -> case substSubstDTm j c le s t mot of Refl -> Refl
substSubstDTm _ _ _ _ _ DTree = Refl
substSubstDTm _ _ _ _ _ DLeaf = Refl
substSubstDTm j c le s t (DFork l r) = case substSubstDTm j c le s t l of
    Refl -> case substSubstDTm j c le s t r of Refl -> Refl
substSubstDTm j c le s t (DTreeInd tr b step mot) = case substSubstDTm j c le s t tr of
    Refl -> case substSubstDTm j c le s t b of
        Refl -> case shiftSubstDTm Zero c LEZero s t of
            Refl -> case shiftSubstDTm Zero (Succ c) LEZero (shiftDTm Zero s) (shiftDTm Zero t) of
                Refl -> case shiftShiftDTm (LEZero :: LE Zero j) s of
                    Refl -> case shiftShiftDTm (LEZero :: LE Zero (Succ j)) (shiftDTm Zero s) of
                        Refl -> case substSubstDTm (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftDTm Zero (shiftDTm Zero s)) (shiftDTm Zero (shiftDTm Zero t)) step of
                            Refl -> case substSubstDTm j c le s t mot of Refl -> Refl

-- | Two substitutions commute across ordered cutoffs in a coercion (@j <= c@).
substSubstDCo ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: DTm) (t :: DTm) (g :: DCo) ->
    substDCo c s (substDCo j t g)
        :~: substDCo j (substDTm c s t) (substDCo (Succ c) (shiftDTm j s) g)
substSubstDCo j c le s t (DCoReflect a) = case substSubstDTm j c le s t a of Refl -> Refl
substSubstDCo j c le s t (DCoRefl a) = case substSubstDTm j c le s t a of Refl -> Refl
substSubstDCo j c le s t (DCoSym g) = case substSubstDCo j c le s t g of Refl -> Refl
substSubstDCo j c le s t (DCoTrans g1 g2) = case substSubstDCo j c le s t g1 of
    Refl -> case substSubstDCo j c le s t g2 of Refl -> Refl
substSubstDCo j c le s t (DCoRed a b) = case substSubstDTm j c le s t a of
    Refl -> case substSubstDTm j c le s t b of Refl -> Refl
substSubstDCo j c le s t (DCoConvCong g g1 g2) = case substSubstDCo j c le s t g of
    Refl -> case substSubstDCo j c le s t g1 of
        Refl -> case substSubstDCo j c le s t g2 of Refl -> Refl
substSubstDCo j c le s t (DCoEqCong _ g1 g2) = case substSubstDCo j c le s t g1 of
    Refl -> case substSubstDCo j c le s t g2 of Refl -> Refl
substSubstDCo j c le s t (DCoReifyCong _ g1 g2) = case substSubstDCo j c le s t g1 of
    Refl -> case substSubstDCo j c le s t g2 of Refl -> Refl
substSubstDCo j c le s t (DCoPiCong _ g1 g2) = case substSubstDCo j c le s t g1 of
    Refl -> case shiftSubstDTm Zero c LEZero s t of
        Refl -> case shiftShiftDTm (LEZero :: LE Zero j) s of
            Refl -> case substSubstDCo (Succ j) (Succ c) (LESucc le) (shiftDTm Zero s) (shiftDTm Zero t) g2 of Refl -> Refl
substSubstDCo j c le s t (DCoAbsCong _ a g2) = case substSubstDTm j c le s t a of
    Refl -> case shiftSubstDTm Zero c LEZero s t of
        Refl -> case shiftShiftDTm (LEZero :: LE Zero j) s of
            Refl -> case substSubstDCo (Succ j) (Succ c) (LESucc le) (shiftDTm Zero s) (shiftDTm Zero t) g2 of Refl -> Refl
substSubstDCo j c le s t (DCoAppCong g1 _ g2 g3) = case substSubstDCo j c le s t g1 of
    Refl -> case substSubstDCo j c le s t g2 of
        Refl -> case substSubstDCo j c le s t g3 of Refl -> Refl
substSubstDCo j c le s t (DCoAppCongIrrel g1 _ b1 b2 g3) = case substSubstDCo j c le s t g1 of
    Refl -> case substSubstDTm j c le s t b1 of
        Refl -> case substSubstDTm j c le s t b2 of
            Refl -> case substSubstDCo j c le s t g3 of Refl -> Refl
substSubstDCo j c le s t (DCoAllL0Cong g) = case shiftSubstDTm Zero c LEZero s t of
    Refl -> case shiftShiftDTm (LEZero :: LE Zero j) s of
        Refl -> case substSubstDCo (Succ j) (Succ c) (LESucc le) (shiftDTm Zero s) (shiftDTm Zero t) g of Refl -> Refl
substSubstDCo j c le s t (DCoTLamL0Cong g) = case shiftSubstDTm Zero c LEZero s t of
    Refl -> case shiftShiftDTm (LEZero :: LE Zero j) s of
        Refl -> case substSubstDCo (Succ j) (Succ c) (LESucc le) (shiftDTm Zero s) (shiftDTm Zero t) g of Refl -> Refl
substSubstDCo j c le s t (DCoTAppL0Cong g1 a1 a2 g3) = case substSubstDCo j c le s t g1 of
    Refl -> case substSubstDTm j c le s t a1 of
        Refl -> case substSubstDTm j c le s t a2 of
            Refl -> case substSubstDCo j c le s t g3 of Refl -> Refl
substSubstDCo j c le s t (DCoPiFst _ g) = case substSubstDCo j c le s t g of Refl -> Refl
substSubstDCo j c le s t (DCoPiSnd g _ g1 g2) = case substSubstDCo j c le s t g of
    Refl -> case substSubstDCo j c le s t g1 of
        Refl -> case substSubstDCo j c le s t g2 of Refl -> Refl
substSubstDCo j c le s t (DCoAllL0Inst g a) = case substSubstDCo j c le s t g of
    Refl -> case substSubstDTm j c le s t a of Refl -> Refl
substSubstDCo j c le s t (DCoSuccCong g) = case substSubstDCo j c le s t g of Refl -> Refl
substSubstDCo j c le s t (DCoIndCong g1 g2 g3 mot g4) = case substSubstDCo j c le s t g1 of
    Refl -> case substSubstDCo j c le s t g2 of
        Refl -> case shiftSubstDTm Zero c LEZero s t of
            Refl -> case shiftShiftDTm (LEZero :: LE Zero j) s of
                Refl -> case substSubstDCo (Succ j) (Succ c) (LESucc le) (shiftDTm Zero s) (shiftDTm Zero t) g3 of
                    Refl -> case substSubstDTm j c le s t mot of
                        Refl -> case substSubstDCo j c le s t g4 of Refl -> Refl
substSubstDCo j c le s t (DCoForkCong g1 g2) = case substSubstDCo j c le s t g1 of
    Refl -> case substSubstDCo j c le s t g2 of Refl -> Refl
substSubstDCo j c le s t (DCoTreeIndCong g1 g2 g3 mot g4) = case substSubstDCo j c le s t g1 of
    Refl -> case substSubstDCo j c le s t g2 of
        Refl -> case shiftSubstDTm Zero c LEZero s t of
            Refl -> case shiftSubstDTm Zero (Succ c) LEZero (shiftDTm Zero s) (shiftDTm Zero t) of
                Refl -> case shiftShiftDTm (LEZero :: LE Zero j) s of
                    Refl -> case shiftShiftDTm (LEZero :: LE Zero (Succ j)) (shiftDTm Zero s) of
                        Refl -> case substSubstDCo (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftDTm Zero (shiftDTm Zero s)) (shiftDTm Zero (shiftDTm Zero t)) g3 of
                            Refl -> case substSubstDTm j c le s t mot of
                                Refl -> case substSubstDCo j c le s t g4 of Refl -> Refl

shiftInstDTmZero ::
    foreach (c :: Nat) (t :: DTm) (b :: DTm) ->
    shiftDTm c (substDTm Zero t b) :~: substDTm Zero (shiftDTm c t) (shiftDTm (Succ c) b)
shiftInstDTmZero c = shiftInstDTm Zero c LEZero

-- | Shifting above 'substDTm2' moves inside both arguments and the body.
substDTm2Shift ::
    foreach (c :: Nat) (l :: DTm) (r :: DTm) (body :: DTm) ->
    shiftDTm c (substDTm2 l r body)
        :~: substDTm2 (shiftDTm c l) (shiftDTm c r) (shiftDTm (Succ (Succ c)) body)
substDTm2Shift c l r body =
    case shiftInstDTmZero c l (substDTm Zero (shiftDTm Zero r) body) of
        Refl -> case shiftInstDTmZero (Succ c) (shiftDTm Zero r) body of
            Refl -> case shiftShiftDTm (LEZero :: LE Zero c) r of
                Refl -> Refl

-- | Substituting above 'substDTm2' distributes across both arguments and the body.
substDTm2Subst ::
    foreach (c :: Nat) (s :: DTm) (l :: DTm) (r :: DTm) (body :: DTm) ->
    substDTm c s (substDTm2 l r body)
        :~: substDTm2
                (substDTm c s l)
                (substDTm c s r)
                (substDTm (Succ (Succ c)) (shiftDTm Zero (shiftDTm Zero s)) body)
substDTm2Subst c s l r body =
    case substSubstDTm Zero c LEZero s l (substDTm Zero (shiftDTm Zero r) body) of
        Refl -> case substSubstDTm Zero (Succ c) LEZero (shiftDTm Zero s) (shiftDTm Zero r) body of
            Refl -> case shiftSubstDTm Zero c LEZero s r of
                Refl -> Refl

--------------------------------------------------------------------------------
-- Parallel closed valuations
--------------------------------------------------------------------------------

-- | Parallel substitution environment mapping de Bruijn indices to closed terms.
type DVal = List DTm

-- | Witness that a term is closed (shifting at any cutoff is the identity).
type ClosedDTm (t :: DTm) = foreach (c :: Nat) -> shiftDTm c t :~: t

-- | Witness that every term in a valuation is closed.
data ClosedVal (xi :: DVal) where
    ClosedValNil :: ClosedVal []
    ClosedValCons :: ClosedDTm a -> ClosedVal xi -> ClosedVal (a : xi)

-- | Look up de Bruijn variable @x@ above binder depth @c@ in a valuation.
lookupDVal :: Nat -> DVal -> Nat -> DTm
lookupDVal Zero [] x = DVar x
lookupDVal Zero (a : _) Zero = a
lookupDVal Zero (_ : xi) (Succ x) = lookupDVal Zero xi x
lookupDVal (Succ _) _ Zero = DVar Zero
lookupDVal (Succ c) xi (Succ x) = shiftDTm Zero (lookupDVal c xi x)

-- | Apply a valuation at binder depth @c@ to a term in one traversal.
substValAt :: Nat -> DVal -> DTm -> DTm
substValAt c xi (DVar x) = lookupDVal c xi x
substValAt _ _ DType = DType
substValAt _ _ DType0 = DType0
substValAt _ _ DType1 = DType1
substValAt c xi (DPi d a b) = DPi d (substValAt c xi a) (substValAt (Succ c) xi b)
substValAt c xi (DAbs d a b) = DAbs d (substValAt c xi a) (substValAt (Succ c) xi b)
substValAt c xi (DApp f d x) = DApp (substValAt c xi f) d (substValAt c xi x)
substValAt c xi (DAllL0 b) = DAllL0 (substValAt (Succ c) xi b)
substValAt c xi (DTLamL0 b) = DTLamL0 (substValAt (Succ c) xi b)
substValAt c xi (DTAppL0 f a) = DTAppL0 (substValAt c xi f) (substValAt c xi a)
substValAt c xi (DEq m a b) = DEq m (substValAt c xi a) (substValAt c xi b)
substValAt c xi (DConv a g) = DConv (substValAt c xi a) (substValCoAt c xi g)
substValAt c xi (DReify m g) = DReify m (substValCoAt c xi g)
substValAt _ _ DVoid = DVoid
substValAt _ _ DNat = DNat
substValAt _ _ DZero = DZero
substValAt c xi (DSucc a) = DSucc (substValAt c xi a)
substValAt c xi (DInd a1 a2 a3 mot) = DInd (substValAt c xi a1) (substValAt c xi a2) (substValAt (Succ c) xi a3) (substValAt c xi mot)
substValAt _ _ DTree = DTree
substValAt _ _ DLeaf = DLeaf
substValAt c xi (DFork l r) = DFork (substValAt c xi l) (substValAt c xi r)
substValAt c xi (DTreeInd t b step mot) = DTreeInd (substValAt c xi t) (substValAt c xi b) (substValAt (Succ (Succ c)) xi step) (substValAt c xi mot)

-- | Apply a valuation at binder depth @c@ to a coercion in one traversal.
substValCoAt :: Nat -> DVal -> DCo -> DCo
substValCoAt c xi (DCoReflect a) = DCoReflect (substValAt c xi a)
substValCoAt c xi (DCoRefl a) = DCoRefl (substValAt c xi a)
substValCoAt c xi (DCoSym g) = DCoSym (substValCoAt c xi g)
substValCoAt c xi (DCoTrans g1 g2) = DCoTrans (substValCoAt c xi g1) (substValCoAt c xi g2)
substValCoAt c xi (DCoRed a b) = DCoRed (substValAt c xi a) (substValAt c xi b)
substValCoAt c xi (DCoConvCong g g1 g2) = DCoConvCong (substValCoAt c xi g) (substValCoAt c xi g1) (substValCoAt c xi g2)
substValCoAt c xi (DCoEqCong m g1 g2) = DCoEqCong m (substValCoAt c xi g1) (substValCoAt c xi g2)
substValCoAt c xi (DCoReifyCong m g1 g2) = DCoReifyCong m (substValCoAt c xi g1) (substValCoAt c xi g2)
substValCoAt c xi (DCoPiCong d g1 g2) = DCoPiCong d (substValCoAt c xi g1) (substValCoAt (Succ c) xi g2)
substValCoAt c xi (DCoAbsCong d a g2) = DCoAbsCong d (substValAt c xi a) (substValCoAt (Succ c) xi g2)
substValCoAt c xi (DCoAppCong g1 m g2 g3) = DCoAppCong (substValCoAt c xi g1) m (substValCoAt c xi g2) (substValCoAt c xi g3)
substValCoAt c xi (DCoAppCongIrrel g1 m b1 b2 g3) = DCoAppCongIrrel (substValCoAt c xi g1) m (substValAt c xi b1) (substValAt c xi b2) (substValCoAt c xi g3)
substValCoAt c xi (DCoAllL0Cong g) = DCoAllL0Cong (substValCoAt (Succ c) xi g)
substValCoAt c xi (DCoTLamL0Cong g) = DCoTLamL0Cong (substValCoAt (Succ c) xi g)
substValCoAt c xi (DCoTAppL0Cong g1 a1 a2 g3) = DCoTAppL0Cong (substValCoAt c xi g1) (substValAt c xi a1) (substValAt c xi a2) (substValCoAt c xi g3)
substValCoAt c xi (DCoPiFst m g) = DCoPiFst m (substValCoAt c xi g)
substValCoAt c xi (DCoPiSnd g m g1 g2) = DCoPiSnd (substValCoAt c xi g) m (substValCoAt c xi g1) (substValCoAt c xi g2)
substValCoAt c xi (DCoAllL0Inst g a) = DCoAllL0Inst (substValCoAt c xi g) (substValAt c xi a)
substValCoAt c xi (DCoSuccCong g) = DCoSuccCong (substValCoAt c xi g)
substValCoAt c xi (DCoIndCong g1 g2 g3 mot g4) =
    DCoIndCong (substValCoAt c xi g1) (substValCoAt c xi g2) (substValCoAt (Succ c) xi g3) (substValAt c xi mot) (substValCoAt c xi g4)
substValCoAt c xi (DCoForkCong g1 g2) = DCoForkCong (substValCoAt c xi g1) (substValCoAt c xi g2)
substValCoAt c xi (DCoTreeIndCong g1 g2 g3 mot g4) =
    DCoTreeIndCong (substValCoAt c xi g1) (substValCoAt c xi g2) (substValCoAt (Succ (Succ c)) xi g3) (substValAt c xi mot) (substValCoAt c xi g4)

-- | Apply a valuation at top level (depth 0) to a term.
substVal :: DVal -> DTm -> DTm
substVal xi t = substValAt Zero xi t

-- | Apply a valuation at top level (depth 0) to a coercion.
substValCo :: DVal -> DCo -> DCo
substValCo xi g = substValCoAt Zero xi g

-- | Shifting a closed term at any cutoff is the identity.
shiftClosedDTm :: foreach (c :: Nat) (t :: DTm) -> ClosedDTm t -> shiftDTm c t :~: t
shiftClosedDTm c _ cl = cl c

-- | Substituting into a closed term at any cutoff is the identity.
substClosedDTm :: foreach (c :: Nat) (s :: DTm) (t :: DTm) -> ClosedDTm t -> substDTm c s t :~: t
substClosedDTm c s t cl = case cl c of
    Refl -> substShiftDTm c s t

lookupValNil :: foreach (c :: Nat) (x :: Nat) -> lookupDVal c [] x :~: DVar x
lookupValNil Zero _ = Refl
lookupValNil (Succ _) Zero = Refl
lookupValNil (Succ c) (Succ x) = case lookupValNil c x of Refl -> Refl

-- | Applying the empty valuation at any depth is the identity on terms.
substValAtNil :: foreach (c :: Nat) (t :: DTm) -> substValAt c [] t :~: t
substValAtNil c (DVar x) = lookupValNil c x
substValAtNil _ DType = Refl
substValAtNil _ DType0 = Refl
substValAtNil _ DType1 = Refl
substValAtNil c (DPi _ a b) = case substValAtNil c a of
    Refl -> case substValAtNil (Succ c) b of Refl -> Refl
substValAtNil c (DAbs _ a b) = case substValAtNil c a of
    Refl -> case substValAtNil (Succ c) b of Refl -> Refl
substValAtNil c (DApp f _ x) = case substValAtNil c f of
    Refl -> case substValAtNil c x of Refl -> Refl
substValAtNil c (DAllL0 b) = case substValAtNil (Succ c) b of Refl -> Refl
substValAtNil c (DTLamL0 b) = case substValAtNil (Succ c) b of Refl -> Refl
substValAtNil c (DTAppL0 f a) = case substValAtNil c f of
    Refl -> case substValAtNil c a of Refl -> Refl
substValAtNil c (DEq _ a b) = case substValAtNil c a of
    Refl -> case substValAtNil c b of Refl -> Refl
substValAtNil c (DConv a g) = case substValAtNil c a of
    Refl -> case substValCoAtNil c g of Refl -> Refl
substValAtNil c (DReify _ g) = case substValCoAtNil c g of Refl -> Refl
substValAtNil _ DVoid = Refl
substValAtNil _ DNat = Refl
substValAtNil _ DZero = Refl
substValAtNil c (DSucc a) = case substValAtNil c a of Refl -> Refl
substValAtNil c (DInd a1 a2 a3 mot) = case substValAtNil c a1 of
    Refl -> case substValAtNil c a2 of
        Refl -> case substValAtNil (Succ c) a3 of
            Refl -> case substValAtNil c mot of Refl -> Refl
substValAtNil _ DTree = Refl
substValAtNil _ DLeaf = Refl
substValAtNil c (DFork l r) = case substValAtNil c l of
    Refl -> case substValAtNil c r of Refl -> Refl
substValAtNil c (DTreeInd t b s mot) = case substValAtNil c t of
    Refl -> case substValAtNil c b of
        Refl -> case substValAtNil (Succ (Succ c)) s of
            Refl -> case substValAtNil c mot of Refl -> Refl

substValCoAtNil :: foreach (c :: Nat) (g :: DCo) -> substValCoAt c [] g :~: g
substValCoAtNil c (DCoReflect a) = case substValAtNil c a of Refl -> Refl
substValCoAtNil c (DCoRefl a) = case substValAtNil c a of Refl -> Refl
substValCoAtNil c (DCoSym g) = case substValCoAtNil c g of Refl -> Refl
substValCoAtNil c (DCoTrans g1 g2) = case substValCoAtNil c g1 of
    Refl -> case substValCoAtNil c g2 of Refl -> Refl
substValCoAtNil c (DCoRed a b) = case substValAtNil c a of
    Refl -> case substValAtNil c b of Refl -> Refl
substValCoAtNil c (DCoConvCong g g1 g2) = case substValCoAtNil c g of
    Refl -> case substValCoAtNil c g1 of
        Refl -> case substValCoAtNil c g2 of Refl -> Refl
substValCoAtNil c (DCoEqCong _ g1 g2) = case substValCoAtNil c g1 of
    Refl -> case substValCoAtNil c g2 of Refl -> Refl
substValCoAtNil c (DCoReifyCong _ g1 g2) = case substValCoAtNil c g1 of
    Refl -> case substValCoAtNil c g2 of Refl -> Refl
substValCoAtNil c (DCoPiCong _ g1 g2) = case substValCoAtNil c g1 of
    Refl -> case substValCoAtNil (Succ c) g2 of Refl -> Refl
substValCoAtNil c (DCoAbsCong _ a g2) = case substValAtNil c a of
    Refl -> case substValCoAtNil (Succ c) g2 of Refl -> Refl
substValCoAtNil c (DCoAppCong g1 _ g2 g3) = case substValCoAtNil c g1 of
    Refl -> case substValCoAtNil c g2 of
        Refl -> case substValCoAtNil c g3 of Refl -> Refl
substValCoAtNil c (DCoAppCongIrrel g1 _ b1 b2 g3) = case substValCoAtNil c g1 of
    Refl -> case substValAtNil c b1 of
        Refl -> case substValAtNil c b2 of
            Refl -> case substValCoAtNil c g3 of Refl -> Refl
substValCoAtNil c (DCoAllL0Cong g) = case substValCoAtNil (Succ c) g of Refl -> Refl
substValCoAtNil c (DCoTLamL0Cong g) = case substValCoAtNil (Succ c) g of Refl -> Refl
substValCoAtNil c (DCoTAppL0Cong g1 a1 a2 g3) = case substValCoAtNil c g1 of
    Refl -> case substValAtNil c a1 of
        Refl -> case substValAtNil c a2 of
            Refl -> case substValCoAtNil c g3 of Refl -> Refl
substValCoAtNil c (DCoPiFst _ g) = case substValCoAtNil c g of Refl -> Refl
substValCoAtNil c (DCoPiSnd g _ g1 g2) = case substValCoAtNil c g of
    Refl -> case substValCoAtNil c g1 of
        Refl -> case substValCoAtNil c g2 of Refl -> Refl
substValCoAtNil c (DCoAllL0Inst g a) = case substValCoAtNil c g of
    Refl -> case substValAtNil c a of Refl -> Refl
substValCoAtNil c (DCoSuccCong g) = case substValCoAtNil c g of Refl -> Refl
substValCoAtNil c (DCoIndCong g1 g2 g3 mot g4) = case substValCoAtNil c g1 of
    Refl -> case substValCoAtNil c g2 of
        Refl -> case substValCoAtNil (Succ c) g3 of
            Refl -> case substValAtNil c mot of
                Refl -> case substValCoAtNil c g4 of Refl -> Refl
substValCoAtNil c (DCoForkCong g1 g2) = case substValCoAtNil c g1 of
    Refl -> case substValCoAtNil c g2 of Refl -> Refl
substValCoAtNil c (DCoTreeIndCong g1 g2 g3 mot g4) = case substValCoAtNil c g1 of
    Refl -> case substValCoAtNil c g2 of
        Refl -> case substValCoAtNil (Succ (Succ c)) g3 of
            Refl -> case substValAtNil c mot of
                Refl -> case substValCoAtNil c g4 of Refl -> Refl

-- | Applying the empty valuation at top level is the identity.
substValNil :: foreach (t :: DTm) -> substVal [] t :~: t
substValNil = substValAtNil Zero

lookupValCons ::
    foreach (c :: Nat) (a :: DTm) (xi :: DVal) (x :: Nat) ->
    ClosedDTm a ->
    substDTm c a (lookupDVal (Succ c) xi x) :~: lookupDVal c (a : xi) x
lookupValCons Zero _ _ Zero _ = Refl
lookupValCons Zero a xi (Succ x) _ = substShiftDTm Zero a (lookupDVal Zero xi x)
lookupValCons (Succ _) _ _ Zero _ = Refl
lookupValCons (Succ c) a xi (Succ x) clA =
    case clA Zero of
        Refl -> case shiftSubstDTm Zero c LEZero a (lookupDVal (Succ c) xi x) of
            Refl -> case lookupValCons c a xi x clA of Refl -> Refl

-- | Extending a valuation with a closed term factors through single substitution at depth @c@.
substValAtCons ::
    foreach (c :: Nat) (a :: DTm) (xi :: DVal) (t :: DTm) ->
    ClosedDTm a ->
    substDTm c a (substValAt (Succ c) xi t) :~: substValAt c (a : xi) t
substValAtCons c a xi (DVar x) clA = lookupValCons c a xi x clA
substValAtCons _ _ _ DType _ = Refl
substValAtCons _ _ _ DType0 _ = Refl
substValAtCons _ _ _ DType1 _ = Refl
substValAtCons c a xi (DPi _ t1 t2) clA = case substValAtCons c a xi t1 clA of
    Refl -> case clA Zero of
        Refl -> case substValAtCons (Succ c) a xi t2 clA of Refl -> Refl
substValAtCons c a xi (DAbs _ t1 t2) clA = case substValAtCons c a xi t1 clA of
    Refl -> case clA Zero of
        Refl -> case substValAtCons (Succ c) a xi t2 clA of Refl -> Refl
substValAtCons c a xi (DApp f _ x) clA = case substValAtCons c a xi f clA of
    Refl -> case substValAtCons c a xi x clA of Refl -> Refl
substValAtCons c a xi (DAllL0 b) clA = case clA Zero of
    Refl -> case substValAtCons (Succ c) a xi b clA of Refl -> Refl
substValAtCons c a xi (DTLamL0 b) clA = case clA Zero of
    Refl -> case substValAtCons (Succ c) a xi b clA of Refl -> Refl
substValAtCons c a xi (DTAppL0 f t1) clA = case substValAtCons c a xi f clA of
    Refl -> case substValAtCons c a xi t1 clA of Refl -> Refl
substValAtCons c a xi (DEq _ t1 t2) clA = case substValAtCons c a xi t1 clA of
    Refl -> case substValAtCons c a xi t2 clA of Refl -> Refl
substValAtCons c a xi (DConv t1 g) clA = case substValAtCons c a xi t1 clA of
    Refl -> case substValCoAtCons c a xi g clA of Refl -> Refl
substValAtCons c a xi (DReify _ g) clA = case substValCoAtCons c a xi g clA of Refl -> Refl
substValAtCons _ _ _ DVoid _ = Refl
substValAtCons _ _ _ DNat _ = Refl
substValAtCons _ _ _ DZero _ = Refl
substValAtCons c a xi (DSucc t1) clA = case substValAtCons c a xi t1 clA of Refl -> Refl
substValAtCons c a xi (DInd a1 a2 a3 mot) clA = case substValAtCons c a xi a1 clA of
    Refl -> case substValAtCons c a xi a2 clA of
        Refl -> case clA Zero of
            Refl -> case substValAtCons (Succ c) a xi a3 clA of
                Refl -> case substValAtCons c a xi mot clA of Refl -> Refl
substValAtCons _ _ _ DTree _ = Refl
substValAtCons _ _ _ DLeaf _ = Refl
substValAtCons c a xi (DFork l r) clA = case substValAtCons c a xi l clA of
    Refl -> case substValAtCons c a xi r clA of Refl -> Refl
substValAtCons c a xi (DTreeInd tr b step mot) clA = case substValAtCons c a xi tr clA of
    Refl -> case substValAtCons c a xi b clA of
        Refl -> case clA Zero of
            Refl -> case substValAtCons (Succ (Succ c)) a xi step clA of
                Refl -> case substValAtCons c a xi mot clA of Refl -> Refl

substValCoAtCons ::
    foreach (c :: Nat) (a :: DTm) (xi :: DVal) (g :: DCo) ->
    ClosedDTm a ->
    substDCo c a (substValCoAt (Succ c) xi g) :~: substValCoAt c (a : xi) g
substValCoAtCons c a xi (DCoReflect t1) clA = case substValAtCons c a xi t1 clA of Refl -> Refl
substValCoAtCons c a xi (DCoRefl t1) clA = case substValAtCons c a xi t1 clA of Refl -> Refl
substValCoAtCons c a xi (DCoSym g) clA = case substValCoAtCons c a xi g clA of Refl -> Refl
substValCoAtCons c a xi (DCoTrans g1 g2) clA = case substValCoAtCons c a xi g1 clA of
    Refl -> case substValCoAtCons c a xi g2 clA of Refl -> Refl
substValCoAtCons c a xi (DCoRed t1 t2) clA = case substValAtCons c a xi t1 clA of
    Refl -> case substValAtCons c a xi t2 clA of Refl -> Refl
substValCoAtCons c a xi (DCoConvCong g g1 g2) clA = case substValCoAtCons c a xi g clA of
    Refl -> case substValCoAtCons c a xi g1 clA of
        Refl -> case substValCoAtCons c a xi g2 clA of Refl -> Refl
substValCoAtCons c a xi (DCoEqCong _ g1 g2) clA = case substValCoAtCons c a xi g1 clA of
    Refl -> case substValCoAtCons c a xi g2 clA of Refl -> Refl
substValCoAtCons c a xi (DCoReifyCong _ g1 g2) clA = case substValCoAtCons c a xi g1 clA of
    Refl -> case substValCoAtCons c a xi g2 clA of Refl -> Refl
substValCoAtCons c a xi (DCoPiCong _ g1 g2) clA = case substValCoAtCons c a xi g1 clA of
    Refl -> case clA Zero of
        Refl -> case substValCoAtCons (Succ c) a xi g2 clA of Refl -> Refl
substValCoAtCons c a xi (DCoAbsCong _ t1 g2) clA = case substValAtCons c a xi t1 clA of
    Refl -> case clA Zero of
        Refl -> case substValCoAtCons (Succ c) a xi g2 clA of Refl -> Refl
substValCoAtCons c a xi (DCoAppCong g1 _ g2 g3) clA = case substValCoAtCons c a xi g1 clA of
    Refl -> case substValCoAtCons c a xi g2 clA of
        Refl -> case substValCoAtCons c a xi g3 clA of Refl -> Refl
substValCoAtCons c a xi (DCoAppCongIrrel g1 _ b1 b2 g3) clA = case substValCoAtCons c a xi g1 clA of
    Refl -> case substValAtCons c a xi b1 clA of
        Refl -> case substValAtCons c a xi b2 clA of
            Refl -> case substValCoAtCons c a xi g3 clA of Refl -> Refl
substValCoAtCons c a xi (DCoAllL0Cong g) clA = case clA Zero of
    Refl -> case substValCoAtCons (Succ c) a xi g clA of Refl -> Refl
substValCoAtCons c a xi (DCoTLamL0Cong g) clA = case clA Zero of
    Refl -> case substValCoAtCons (Succ c) a xi g clA of Refl -> Refl
substValCoAtCons c a xi (DCoTAppL0Cong g1 a1 a2 g3) clA = case substValCoAtCons c a xi g1 clA of
    Refl -> case substValAtCons c a xi a1 clA of
        Refl -> case substValAtCons c a xi a2 clA of
            Refl -> case substValCoAtCons c a xi g3 clA of Refl -> Refl
substValCoAtCons c a xi (DCoPiFst _ g) clA = case substValCoAtCons c a xi g clA of Refl -> Refl
substValCoAtCons c a xi (DCoPiSnd g _ g1 g2) clA = case substValCoAtCons c a xi g clA of
    Refl -> case substValCoAtCons c a xi g1 clA of
        Refl -> case substValCoAtCons c a xi g2 clA of Refl -> Refl
substValCoAtCons c a xi (DCoAllL0Inst g t1) clA = case substValCoAtCons c a xi g clA of
    Refl -> case substValAtCons c a xi t1 clA of Refl -> Refl
substValCoAtCons c a xi (DCoSuccCong g) clA = case substValCoAtCons c a xi g clA of Refl -> Refl
substValCoAtCons c a xi (DCoIndCong g1 g2 g3 mot g4) clA = case substValCoAtCons c a xi g1 clA of
    Refl -> case substValCoAtCons c a xi g2 clA of
        Refl -> case clA Zero of
            Refl -> case substValCoAtCons (Succ c) a xi g3 clA of
                Refl -> case substValAtCons c a xi mot clA of
                    Refl -> case substValCoAtCons c a xi g4 clA of Refl -> Refl
substValCoAtCons c a xi (DCoForkCong g1 g2) clA = case substValCoAtCons c a xi g1 clA of
    Refl -> case substValCoAtCons c a xi g2 clA of Refl -> Refl
substValCoAtCons c a xi (DCoTreeIndCong g1 g2 g3 mot g4) clA = case substValCoAtCons c a xi g1 clA of
    Refl -> case substValCoAtCons c a xi g2 clA of
        Refl -> case clA Zero of
            Refl -> case substValCoAtCons (Succ (Succ c)) a xi g3 clA of
                Refl -> case substValAtCons c a xi mot clA of
                    Refl -> case substValCoAtCons c a xi g4 clA of Refl -> Refl

-- | Applying a valuation to a closed term leaves it unchanged.
substValAtClosed ::
    foreach (c :: Nat) (xi :: DVal) (t :: DTm) ->
    ClosedVal xi ->
    ClosedDTm t ->
    substValAt c xi t :~: t
substValAtClosed c [] t ClosedValNil _ = substValAtNil c t
substValAtClosed c (a : xi) t (ClosedValCons clA clXi) clT =
    case substValAtCons c a xi t clA of
        Refl -> case substValAtClosed (Succ c) xi t clXi clT of
            Refl -> substClosedDTm c a t clT

-- | Extending a valuation by two closed terms factors through 'substDTm2'.
substValAtCons2 ::
    foreach (l :: DTm) (r :: DTm) (xi :: DVal) (body :: DTm) ->
    ClosedDTm l ->
    ClosedDTm r ->
    substDTm2 l r (substValAt (Succ (Succ Zero)) xi body) :~: substVal (r : l : xi) body
substValAtCons2 l r xi body clL clR =
    case clR Zero of
        Refl -> case substSubstDTm Zero Zero LEZero l r (substValAt (Succ (Succ Zero)) xi body) of
            Refl -> case substClosedDTm Zero l r clR of
                Refl -> case clL Zero of
                    Refl -> case substValAtCons (Succ Zero) l xi body clL of
                        Refl -> substValAtCons Zero r (l : xi) body clR

lookupValShiftAt ::
    foreach (c :: Nat) (u :: DVal) (x :: Nat) ->
    lookupDVal (Succ c) u (shiftVar c x) :~: shiftDTm c (lookupDVal c u x)
lookupValShiftAt Zero _ _ = Refl
lookupValShiftAt (Succ _) _ Zero = Refl
lookupValShiftAt (Succ c) u (Succ x) = case lookupValShiftAt c u x of
    Refl -> case shiftShiftDTm (LEZero :: LE Zero c) (lookupDVal c u x) of Refl -> Refl

substValAtShift ::
    foreach (c :: Nat) (u :: DVal) (e :: DTm) ->
    substValAt (Succ c) u (shiftDTm c e) :~: shiftDTm c (substValAt c u e)
substValAtShift c u (DVar x) = lookupValShiftAt c u x
substValAtShift _ _ DType = Refl
substValAtShift _ _ DType0 = Refl
substValAtShift _ _ DType1 = Refl
substValAtShift c u (DPi _ t1 t2) = case substValAtShift c u t1 of
    Refl -> case substValAtShift (Succ c) u t2 of Refl -> Refl
substValAtShift c u (DAbs _ t1 t2) = case substValAtShift c u t1 of
    Refl -> case substValAtShift (Succ c) u t2 of Refl -> Refl
substValAtShift c u (DApp f _ x) = case substValAtShift c u f of
    Refl -> case substValAtShift c u x of Refl -> Refl
substValAtShift c u (DAllL0 b) = case substValAtShift (Succ c) u b of Refl -> Refl
substValAtShift c u (DTLamL0 b) = case substValAtShift (Succ c) u b of Refl -> Refl
substValAtShift c u (DTAppL0 f t1) = case substValAtShift c u f of
    Refl -> case substValAtShift c u t1 of Refl -> Refl
substValAtShift c u (DEq _ t1 t2) = case substValAtShift c u t1 of
    Refl -> case substValAtShift c u t2 of Refl -> Refl
substValAtShift c u (DConv t1 g) = case substValAtShift c u t1 of
    Refl -> case substValCoAtShift c u g of Refl -> Refl
substValAtShift c u (DReify _ g) = case substValCoAtShift c u g of Refl -> Refl
substValAtShift _ _ DVoid = Refl
substValAtShift _ _ DNat = Refl
substValAtShift _ _ DZero = Refl
substValAtShift c u (DSucc t1) = case substValAtShift c u t1 of Refl -> Refl
substValAtShift c u (DInd a1 a2 a3 mot) = case substValAtShift c u a1 of
    Refl -> case substValAtShift c u a2 of
        Refl -> case substValAtShift (Succ c) u a3 of
            Refl -> case substValAtShift c u mot of Refl -> Refl
substValAtShift _ _ DTree = Refl
substValAtShift _ _ DLeaf = Refl
substValAtShift c u (DFork l r) = case substValAtShift c u l of
    Refl -> case substValAtShift c u r of Refl -> Refl
substValAtShift c u (DTreeInd tr b step mot) = case substValAtShift c u tr of
    Refl -> case substValAtShift c u b of
        Refl -> case substValAtShift (Succ (Succ c)) u step of
            Refl -> case substValAtShift c u mot of Refl -> Refl

substValCoAtShift ::
    foreach (c :: Nat) (u :: DVal) (g :: DCo) ->
    substValCoAt (Succ c) u (shiftDCo c g) :~: shiftDCo c (substValCoAt c u g)
substValCoAtShift c u (DCoReflect t1) = case substValAtShift c u t1 of Refl -> Refl
substValCoAtShift c u (DCoRefl t1) = case substValAtShift c u t1 of Refl -> Refl
substValCoAtShift c u (DCoSym g) = case substValCoAtShift c u g of Refl -> Refl
substValCoAtShift c u (DCoTrans g1 g2) = case substValCoAtShift c u g1 of
    Refl -> case substValCoAtShift c u g2 of Refl -> Refl
substValCoAtShift c u (DCoRed t1 t2) = case substValAtShift c u t1 of
    Refl -> case substValAtShift c u t2 of Refl -> Refl
substValCoAtShift c u (DCoConvCong g g1 g2) = case substValCoAtShift c u g of
    Refl -> case substValCoAtShift c u g1 of
        Refl -> case substValCoAtShift c u g2 of Refl -> Refl
substValCoAtShift c u (DCoEqCong _ g1 g2) = case substValCoAtShift c u g1 of
    Refl -> case substValCoAtShift c u g2 of Refl -> Refl
substValCoAtShift c u (DCoReifyCong _ g1 g2) = case substValCoAtShift c u g1 of
    Refl -> case substValCoAtShift c u g2 of Refl -> Refl
substValCoAtShift c u (DCoPiCong _ g1 g2) = case substValCoAtShift c u g1 of
    Refl -> case substValCoAtShift (Succ c) u g2 of Refl -> Refl
substValCoAtShift c u (DCoAbsCong _ t1 g2) = case substValAtShift c u t1 of
    Refl -> case substValCoAtShift (Succ c) u g2 of Refl -> Refl
substValCoAtShift c u (DCoAppCong g1 _ g2 g3) = case substValCoAtShift c u g1 of
    Refl -> case substValCoAtShift c u g2 of
        Refl -> case substValCoAtShift c u g3 of Refl -> Refl
substValCoAtShift c u (DCoAppCongIrrel g1 _ b1 b2 g3) = case substValCoAtShift c u g1 of
    Refl -> case substValAtShift c u b1 of
        Refl -> case substValAtShift c u b2 of
            Refl -> case substValCoAtShift c u g3 of Refl -> Refl
substValCoAtShift c u (DCoAllL0Cong g) = case substValCoAtShift (Succ c) u g of Refl -> Refl
substValCoAtShift c u (DCoTLamL0Cong g) = case substValCoAtShift (Succ c) u g of Refl -> Refl
substValCoAtShift c u (DCoTAppL0Cong g1 a1 a2 g3) = case substValCoAtShift c u g1 of
    Refl -> case substValAtShift c u a1 of
        Refl -> case substValAtShift c u a2 of
            Refl -> case substValCoAtShift c u g3 of Refl -> Refl
substValCoAtShift c u (DCoPiFst _ g) = case substValCoAtShift c u g of Refl -> Refl
substValCoAtShift c u (DCoPiSnd g _ g1 g2) = case substValCoAtShift c u g of
    Refl -> case substValCoAtShift c u g1 of
        Refl -> case substValCoAtShift c u g2 of Refl -> Refl
substValCoAtShift c u (DCoAllL0Inst g t1) = case substValCoAtShift c u g of
    Refl -> case substValAtShift c u t1 of Refl -> Refl
substValCoAtShift c u (DCoSuccCong g) = case substValCoAtShift c u g of Refl -> Refl
substValCoAtShift c u (DCoIndCong g1 g2 g3 mot g4) = case substValCoAtShift c u g1 of
    Refl -> case substValCoAtShift c u g2 of
        Refl -> case substValCoAtShift (Succ c) u g3 of
            Refl -> case substValAtShift c u mot of
                Refl -> case substValCoAtShift c u g4 of Refl -> Refl
substValCoAtShift c u (DCoForkCong g1 g2) = case substValCoAtShift c u g1 of
    Refl -> case substValCoAtShift c u g2 of Refl -> Refl
substValCoAtShift c u (DCoTreeIndCong g1 g2 g3 mot g4) = case substValCoAtShift c u g1 of
    Refl -> case substValCoAtShift c u g2 of
        Refl -> case substValCoAtShift (Succ (Succ c)) u g3 of
            Refl -> case substValAtShift c u mot of
                Refl -> case substValCoAtShift c u g4 of Refl -> Refl

-- | Applying a valuation to a freshly shifted term drops the head entry.
substValShiftZero ::
    foreach (a :: DTm) (xi :: DVal) (t :: DTm) ->
    ClosedDTm a ->
    substVal (a : xi) (shiftDTm Zero t) :~: substVal xi t
substValShiftZero a xi t clA =
    case substValAtCons Zero a xi (shiftDTm Zero t) clA of
        Refl -> case substValAtShift Zero xi t of
            Refl -> substShiftDTm Zero a (substVal xi t)

substValSubstZeroAt ::
    foreach (c :: Nat) (u :: DVal) (s :: DTm) (t :: DTm) ->
    ClosedVal u ->
    substValAt c u (substDTm Zero s t) :~: substDTm Zero (substValAt c u s) (substValAt (Succ c) u t)
substValSubstZeroAt c [] s t ClosedValNil =
    case substValAtNil c (substDTm Zero s t) of
        Refl -> case substValAtNil c s of
            Refl -> case substValAtNil (Succ c) t of Refl -> Refl
substValSubstZeroAt c (w : u) s t (ClosedValCons clW clU) =
    case substValAtCons c w u (substDTm Zero s t) clW of
        Refl -> case substValSubstZeroAt (Succ c) u s t clU of
            Refl -> case substSubstDTm Zero c LEZero w (substValAt (Succ c) u s) (substValAt (Succ (Succ c)) u t) of
                Refl -> case substValAtCons c w u s clW of
                    Refl -> case clW Zero of
                        Refl -> case substValAtCons (Succ c) w u t clW of Refl -> Refl

-- | Valuation application commutes with substitution at index 0.
substValSubstZero ::
    foreach (xi :: DVal) (a :: DTm) (b :: DTm) ->
    ClosedVal xi ->
    substVal xi (substDTm Zero a b) :~: substDTm Zero (substVal xi a) (substValAt (Succ Zero) xi b)
substValSubstZero = substValSubstZeroAt Zero

-- | Valuation application commutes with two-variable substitution 'substDTm2'.
substValSubst2 ::
    foreach (xi :: DVal) (l :: DTm) (r :: DTm) (body :: DTm) ->
    ClosedVal xi ->
    substVal xi (substDTm2 l r body)
        :~: substDTm2 (substVal xi l) (substVal xi r) (substValAt (Succ (Succ Zero)) xi body)
substValSubst2 xi l r body clXi =
    case substValSubstZero xi l (substDTm Zero (shiftDTm Zero r) body) clXi of
        Refl -> case substValSubstZeroAt (Succ Zero) xi (shiftDTm Zero r) body clXi of
            Refl -> case substValAtShift Zero xi r of
                Refl -> Refl

--------------------------------------------------------------------------------
-- Erased untyped language and runtime erasure
--------------------------------------------------------------------------------

{- | Erased untyped terms of System DE (ICFP 2023, Section 3.4, @lp.ott@
lines 452-475), extended with erased binary trees.
-}
data DErased
    = DEVar Nat
    | DEAbs DErased
    | DEApp DErased DErased
    | DEZero
    | DESucc DErased
    | DEInd DErased DErased DErased
    | DELeaf
    | DEFork DErased DErased
    | DETreeInd DErased DErased DErased
    | DEHole
    deriving (Eq, Show)

-- | Shift free de Bruijn variables in an erased term.
shiftDErased :: Nat -> DErased -> DErased
shiftDErased c (DEVar x) = DEVar (shiftVar c x)
shiftDErased c (DEAbs b) = DEAbs (shiftDErased (Succ c) b)
shiftDErased c (DEApp f x) = DEApp (shiftDErased c f) (shiftDErased c x)
shiftDErased _ DEZero = DEZero
shiftDErased c (DESucc a) = DESucc (shiftDErased c a)
shiftDErased c (DEInd a1 a2 a3) = DEInd (shiftDErased c a1) (shiftDErased c a2) (shiftDErased (Succ c) a3)
shiftDErased _ DELeaf = DELeaf
shiftDErased c (DEFork l r) = DEFork (shiftDErased c l) (shiftDErased c r)
shiftDErased c (DETreeInd t b s) = DETreeInd (shiftDErased c t) (shiftDErased c b) (shiftDErased (Succ (Succ c)) s)
shiftDErased _ DEHole = DEHole

-- | Variable substitution helper for erased terms.
substDEVar :: DErased -> Maybe Nat -> DErased
substDEVar s Nothing = s
substDEVar _ (Just y) = DEVar y

-- | Substitute an erased term for de Bruijn variable @c@.
substDErased :: Nat -> DErased -> DErased -> DErased
substDErased c s (DEVar x) = substDEVar s (thick c x)
substDErased c s (DEAbs b) = DEAbs (substDErased (Succ c) (shiftDErased Zero s) b)
substDErased c s (DEApp f x) = DEApp (substDErased c s f) (substDErased c s x)
substDErased _ _ DEZero = DEZero
substDErased c s (DESucc a) = DESucc (substDErased c s a)
substDErased c s (DEInd a1 a2 a3) = DEInd (substDErased c s a1) (substDErased c s a2) (substDErased (Succ c) (shiftDErased Zero s) a3)
substDErased _ _ DELeaf = DELeaf
substDErased c s (DEFork l r) = DEFork (substDErased c s l) (substDErased c s r)
substDErased c s (DETreeInd t b step) =
    DETreeInd (substDErased c s t) (substDErased c s b) (substDErased (Succ (Succ c)) (shiftDErased Zero (shiftDErased Zero s)) step)
substDErased _ _ DEHole = DEHole

-- | Instantiate the two binders of an erased 'DETreeInd' step.
substDErased2 :: DErased -> DErased -> DErased -> DErased
substDErased2 l r body = substDErased Zero l (substDErased Zero (shiftDErased Zero r) body)

-- | Erase types, coercions, casts, reified proofs, and irrelevant arguments.
eraseDTm :: DTm -> DErased
eraseDTm (DVar x) = DEVar x
eraseDTm DType = DEHole
eraseDTm DType0 = DEHole
eraseDTm DType1 = DEHole
eraseDTm (DPi _ _ _) = DEHole
eraseDTm (DAbs _ _ b) = DEAbs (eraseDTm b)
eraseDTm (DApp f (MkDelta RRel _) x) = DEApp (eraseDTm f) (eraseDTm x)
eraseDTm (DApp f (MkDelta RIrrel _) _) = DEApp (eraseDTm f) DEHole
eraseDTm (DAllL0 _) = DEHole
eraseDTm (DTLamL0 b) = DEAbs (eraseDTm b)
eraseDTm (DTAppL0 f _) = DEApp (eraseDTm f) DEHole
eraseDTm (DEq _ _ _) = DEHole
eraseDTm (DConv a _) = eraseDTm a
eraseDTm (DReify _ _) = DEHole
eraseDTm DVoid = DEHole
eraseDTm DNat = DEHole
eraseDTm DZero = DEZero
eraseDTm (DSucc a) = DESucc (eraseDTm a)
eraseDTm (DInd a1 a2 a3 _) = DEInd (eraseDTm a1) (eraseDTm a2) (eraseDTm a3)
eraseDTm DTree = DEHole
eraseDTm DLeaf = DELeaf
eraseDTm (DFork l r) = DEFork (eraseDTm l) (eraseDTm r)
eraseDTm (DTreeInd t b s _) = DETreeInd (eraseDTm t) (eraseDTm b) (eraseDTm s)

-- | Erasure commutes with shifting.
eraseDTmShift :: foreach (c :: Nat) (t :: DTm) -> eraseDTm (shiftDTm c t) :~: shiftDErased c (eraseDTm t)
eraseDTmShift _ (DVar _) = Refl
eraseDTmShift _ DType = Refl
eraseDTmShift _ DType0 = Refl
eraseDTmShift _ DType1 = Refl
eraseDTmShift _ (DPi _ _ _) = Refl
eraseDTmShift c (DAbs _ _ b) = case eraseDTmShift (Succ c) b of Refl -> Refl
eraseDTmShift c (DApp f (MkDelta RRel _) x) = case eraseDTmShift c f of
    Refl -> case eraseDTmShift c x of Refl -> Refl
eraseDTmShift c (DApp f (MkDelta RIrrel _) _) = case eraseDTmShift c f of Refl -> Refl
eraseDTmShift _ (DAllL0 _) = Refl
eraseDTmShift c (DTLamL0 b) = case eraseDTmShift (Succ c) b of Refl -> Refl
eraseDTmShift c (DTAppL0 f _) = case eraseDTmShift c f of Refl -> Refl
eraseDTmShift _ (DEq _ _ _) = Refl
eraseDTmShift c (DConv a _) = eraseDTmShift c a
eraseDTmShift _ (DReify _ _) = Refl
eraseDTmShift _ DVoid = Refl
eraseDTmShift _ DNat = Refl
eraseDTmShift _ DZero = Refl
eraseDTmShift c (DSucc a) = case eraseDTmShift c a of Refl -> Refl
eraseDTmShift c (DInd a1 a2 a3 _) = case eraseDTmShift c a1 of
    Refl -> case eraseDTmShift c a2 of
        Refl -> case eraseDTmShift (Succ c) a3 of Refl -> Refl
eraseDTmShift _ DTree = Refl
eraseDTmShift _ DLeaf = Refl
eraseDTmShift c (DFork l r) = case eraseDTmShift c l of
    Refl -> case eraseDTmShift c r of Refl -> Refl
eraseDTmShift c (DTreeInd t b s _) = case eraseDTmShift c t of
    Refl -> case eraseDTmShift c b of
        Refl -> case eraseDTmShift (Succ (Succ c)) s of Refl -> Refl

-- | Erasure commutes with substitution.
eraseDTmSubst :: foreach (c :: Nat) (s :: DTm) (t :: DTm) -> eraseDTm (substDTm c s t) :~: substDErased c (eraseDTm s) (eraseDTm t)
eraseDTmSubst c _ (DVar x) = case thick c x of
    Nothing -> Refl
    Just _ -> Refl
eraseDTmSubst _ _ DType = Refl
eraseDTmSubst _ _ DType0 = Refl
eraseDTmSubst _ _ DType1 = Refl
eraseDTmSubst _ _ (DPi _ _ _) = Refl
eraseDTmSubst c s (DAbs _ _ b) = case eraseDTmShift Zero s of
    Refl -> case eraseDTmSubst (Succ c) (shiftDTm Zero s) b of Refl -> Refl
eraseDTmSubst c s (DApp f (MkDelta RRel _) x) = case eraseDTmSubst c s f of
    Refl -> case eraseDTmSubst c s x of Refl -> Refl
eraseDTmSubst c s (DApp f (MkDelta RIrrel _) _) = case eraseDTmSubst c s f of Refl -> Refl
eraseDTmSubst _ _ (DAllL0 _) = Refl
eraseDTmSubst c s (DTLamL0 b) = case eraseDTmShift Zero s of
    Refl -> case eraseDTmSubst (Succ c) (shiftDTm Zero s) b of Refl -> Refl
eraseDTmSubst c s (DTAppL0 f _) = case eraseDTmSubst c s f of Refl -> Refl
eraseDTmSubst _ _ (DEq _ _ _) = Refl
eraseDTmSubst c s (DConv a _) = eraseDTmSubst c s a
eraseDTmSubst _ _ (DReify _ _) = Refl
eraseDTmSubst _ _ DVoid = Refl
eraseDTmSubst _ _ DNat = Refl
eraseDTmSubst _ _ DZero = Refl
eraseDTmSubst c s (DSucc a) = case eraseDTmSubst c s a of Refl -> Refl
eraseDTmSubst c s (DInd a1 a2 a3 _) = case eraseDTmSubst c s a1 of
    Refl -> case eraseDTmSubst c s a2 of
        Refl -> case eraseDTmShift Zero s of
            Refl -> case eraseDTmSubst (Succ c) (shiftDTm Zero s) a3 of Refl -> Refl
eraseDTmSubst _ _ DTree = Refl
eraseDTmSubst _ _ DLeaf = Refl
eraseDTmSubst c s (DFork l r) = case eraseDTmSubst c s l of
    Refl -> case eraseDTmSubst c s r of Refl -> Refl
eraseDTmSubst c s (DTreeInd t b step _) = case eraseDTmSubst c s t of
    Refl -> case eraseDTmSubst c s b of
        Refl -> case eraseDTmShift Zero s of
            Refl -> case eraseDTmShift Zero (shiftDTm Zero s) of
                Refl -> case eraseDTmSubst (Succ (Succ c)) (shiftDTm Zero (shiftDTm Zero s)) step of Refl -> Refl

-- | Erasure commutes with two-variable substitution 'substDTm2'.
eraseDTmSubst2 ::
    foreach (l :: DTm) (r :: DTm) (body :: DTm) ->
    eraseDTm (substDTm2 l r body) :~: substDErased2 (eraseDTm l) (eraseDTm r) (eraseDTm body)
eraseDTmSubst2 l r body =
    case eraseDTmSubst Zero l (substDTm Zero (shiftDTm Zero r) body) of
        Refl -> case eraseDTmSubst Zero (shiftDTm Zero r) body of
            Refl -> case eraseDTmShift Zero r of Refl -> Refl

-- | Type-level synonym for the erased runtime placeholder value.
type RHole = RCon (Succ (Succ Zero)) Zero [] []

-- | Distinct runtime placeholder value for erased types, proofs, and irrelevant arguments.
rHole :: RTerm
rHole = RCon (Succ (Succ Zero)) Zero [] []

{- | Erase a System DE term directly to the kernel's call-by-need runtime
language ('RTerm'), enabling exact call-by-need adequacy via
"DHCore.Dep.EraseThm.CallByNeed.Adequacy".
-}
eraseToRTerm :: DTm -> RTerm
eraseToRTerm (DVar x) = RVar x
eraseToRTerm DType = RCon (Succ (Succ Zero)) Zero [] []
eraseToRTerm DType0 = RCon (Succ (Succ Zero)) Zero [] []
eraseToRTerm DType1 = RCon (Succ (Succ Zero)) Zero [] []
eraseToRTerm (DPi _ _ _) = RCon (Succ (Succ Zero)) Zero [] []
eraseToRTerm (DAbs _ _ b) = RLam (eraseToRTerm b)
eraseToRTerm (DApp f (MkDelta RRel _) x) = RApp (eraseToRTerm f) (eraseToRTerm x)
eraseToRTerm (DApp f (MkDelta RIrrel _) _) = RApp (eraseToRTerm f) (RCon (Succ (Succ Zero)) Zero [] [])
eraseToRTerm (DAllL0 _) = RCon (Succ (Succ Zero)) Zero [] []
eraseToRTerm (DTLamL0 b) = RLam (eraseToRTerm b)
eraseToRTerm (DTAppL0 f _) = RApp (eraseToRTerm f) (RCon (Succ (Succ Zero)) Zero [] [])
eraseToRTerm (DEq _ _ _) = RCon (Succ (Succ Zero)) Zero [] []
eraseToRTerm (DConv a _) = eraseToRTerm a
eraseToRTerm (DReify _ _) = RCon (Succ (Succ Zero)) Zero [] []
eraseToRTerm DVoid = RCon (Succ (Succ Zero)) Zero [] []
eraseToRTerm DNat = RCon (Succ (Succ Zero)) Zero [] []
eraseToRTerm DZero = RCon Zero Zero [] []
eraseToRTerm (DSucc a) = RCon Zero (Succ Zero) (TagTm : []) (eraseToRTerm a : [])
eraseToRTerm (DInd a1 a2 a3 _) =
    RApp
        ( RFix
            ( RLam
                ( RCase
                    (RVar Zero)
                    ( shiftRTerm Zero (shiftRTerm Zero (eraseToRTerm a2))
                        : RLam
                            ( RApp
                                (shiftRTerm (Succ Zero) (shiftRTerm (Succ Zero) (eraseToRTerm a3)))
                                (RApp (RVar (Succ (Succ Zero))) (RVar Zero))
                            )
                        : []
                    )
                )
            )
        )
        (eraseToRTerm a1)
eraseToRTerm DTree = RCon (Succ (Succ Zero)) Zero [] []
eraseToRTerm DLeaf = RCon (Succ Zero) Zero [] []
eraseToRTerm (DFork l r) = RCon (Succ Zero) (Succ Zero) (TagTm : TagTm : []) (eraseToRTerm l : eraseToRTerm r : [])
eraseToRTerm (DTreeInd t b step _) =
    RApp
        ( RFix
            ( RLam
                ( RCase
                    (RVar Zero)
                    ( shiftRTerm Zero (shiftRTerm Zero (eraseToRTerm b))
                        : RLam
                            ( RLam
                                ( RApp
                                    ( RApp
                                        (shiftRTerm (Succ (Succ Zero)) (shiftRTerm (Succ (Succ Zero)) (eraseToRTerm step)))
                                        (RApp (RVar (Succ (Succ (Succ Zero)))) (RVar (Succ Zero)))
                                    )
                                    (RApp (RVar (Succ (Succ (Succ Zero)))) (RVar Zero))
                                )
                            )
                        : []
                    )
                )
            )
        )
        (eraseToRTerm t)

-- | Runtime erasure commutes with shifting.
eraseToRTermShift :: foreach (c :: Nat) (t :: DTm) -> eraseToRTerm (shiftDTm c t) :~: shiftRTerm c (eraseToRTerm t)
eraseToRTermShift _ (DVar _) = Refl
eraseToRTermShift _ DType = Refl
eraseToRTermShift _ DType0 = Refl
eraseToRTermShift _ DType1 = Refl
eraseToRTermShift _ (DPi _ _ _) = Refl
eraseToRTermShift c (DAbs _ _ b) = case eraseToRTermShift (Succ c) b of Refl -> Refl
eraseToRTermShift c (DApp f (MkDelta RRel _) x) = case eraseToRTermShift c f of
    Refl -> case eraseToRTermShift c x of Refl -> Refl
eraseToRTermShift c (DApp f (MkDelta RIrrel _) _) = case eraseToRTermShift c f of Refl -> Refl
eraseToRTermShift _ (DAllL0 _) = Refl
eraseToRTermShift c (DTLamL0 b) = case eraseToRTermShift (Succ c) b of Refl -> Refl
eraseToRTermShift c (DTAppL0 f _) = case eraseToRTermShift c f of Refl -> Refl
eraseToRTermShift _ (DEq _ _ _) = Refl
eraseToRTermShift c (DConv a _) = eraseToRTermShift c a
eraseToRTermShift _ (DReify _ _) = Refl
eraseToRTermShift _ DVoid = Refl
eraseToRTermShift _ DNat = Refl
eraseToRTermShift _ DZero = Refl
eraseToRTermShift c (DSucc a) = case eraseToRTermShift c a of Refl -> Refl
eraseToRTermShift c (DInd a1 a2 a3 _) = case eraseToRTermShift c a1 of
    Refl -> case eraseToRTermShift c a2 of
        Refl -> case shiftShiftRTerm (LEZero :: LE Zero c) (eraseToRTerm a2) of
            Refl -> case shiftShiftRTerm (LEZero :: LE Zero (Succ c)) (shiftRTerm Zero (eraseToRTerm a2)) of
                Refl -> case eraseToRTermShift (Succ c) a3 of
                    Refl -> case shiftShiftRTerm (LESucc (LEZero :: LE Zero c)) (eraseToRTerm a3) of
                        Refl -> case shiftShiftRTerm (LESucc (LEZero :: LE Zero (Succ c))) (shiftRTerm (Succ Zero) (eraseToRTerm a3)) of
                            Refl -> Refl
eraseToRTermShift _ DTree = Refl
eraseToRTermShift _ DLeaf = Refl
eraseToRTermShift c (DFork l r) = case eraseToRTermShift c l of
    Refl -> case eraseToRTermShift c r of Refl -> Refl
eraseToRTermShift c (DTreeInd t b step _) = case eraseToRTermShift c t of
    Refl -> case eraseToRTermShift c b of
        Refl -> case shiftShiftRTerm (LEZero :: LE Zero c) (eraseToRTerm b) of
            Refl -> case shiftShiftRTerm (LEZero :: LE Zero (Succ c)) (shiftRTerm Zero (eraseToRTerm b)) of
                Refl -> case eraseToRTermShift (Succ (Succ c)) step of
                    Refl -> case shiftShiftRTerm (LESucc (LESucc (LEZero :: LE Zero c))) (eraseToRTerm step) of
                        Refl -> case shiftShiftRTerm (LESucc (LESucc (LEZero :: LE Zero (Succ c)))) (shiftRTerm (Succ (Succ Zero)) (eraseToRTerm step)) of
                            Refl -> Refl

-- | Runtime erasure commutes with substitution.
eraseToRTermSubst :: foreach (c :: Nat) (s :: DTm) (t :: DTm) -> eraseToRTerm (substDTm c s t) :~: substRTerm c (eraseToRTerm s) (eraseToRTerm t)
eraseToRTermSubst c _ (DVar x) = case thick c x of
    Nothing -> Refl
    Just _ -> Refl
eraseToRTermSubst _ _ DType = Refl
eraseToRTermSubst _ _ DType0 = Refl
eraseToRTermSubst _ _ DType1 = Refl
eraseToRTermSubst _ _ (DPi _ _ _) = Refl
eraseToRTermSubst c s (DAbs _ _ b) = case eraseToRTermShift Zero s of
    Refl -> case eraseToRTermSubst (Succ c) (shiftDTm Zero s) b of Refl -> Refl
eraseToRTermSubst c s (DApp f (MkDelta RRel _) x) = case eraseToRTermSubst c s f of
    Refl -> case eraseToRTermSubst c s x of Refl -> Refl
eraseToRTermSubst c s (DApp f (MkDelta RIrrel _) _) = case eraseToRTermSubst c s f of Refl -> Refl
eraseToRTermSubst _ _ (DAllL0 _) = Refl
eraseToRTermSubst c s (DTLamL0 b) = case eraseToRTermShift Zero s of
    Refl -> case eraseToRTermSubst (Succ c) (shiftDTm Zero s) b of Refl -> Refl
eraseToRTermSubst c s (DTAppL0 f _) = case eraseToRTermSubst c s f of Refl -> Refl
eraseToRTermSubst _ _ (DEq _ _ _) = Refl
eraseToRTermSubst c s (DConv a _) = eraseToRTermSubst c s a
eraseToRTermSubst _ _ (DReify _ _) = Refl
eraseToRTermSubst _ _ DVoid = Refl
eraseToRTermSubst _ _ DNat = Refl
eraseToRTermSubst _ _ DZero = Refl
eraseToRTermSubst c s (DSucc a) = case eraseToRTermSubst c s a of Refl -> Refl
eraseToRTermSubst c s (DInd a1 a2 a3 _) = case eraseToRTermSubst c s a1 of
    Refl -> case eraseToRTermSubst c s a2 of
        Refl -> case shiftSubstRTerm Zero c LEZero (eraseToRTerm s) (eraseToRTerm a2) of
            Refl -> case shiftSubstRTerm Zero (Succ c) LEZero (shiftRTerm Zero (eraseToRTerm s)) (shiftRTerm Zero (eraseToRTerm a2)) of
                Refl -> case eraseToRTermShift Zero s of
                    Refl -> case eraseToRTermSubst (Succ c) (shiftDTm Zero s) a3 of
                        Refl -> case shiftSubstRTerm (Succ Zero) (Succ c) (LESucc LEZero) (shiftRTerm Zero (eraseToRTerm s)) (eraseToRTerm a3) of
                            Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) (eraseToRTerm s) of
                                Refl -> case shiftSubstRTerm (Succ Zero) (Succ (Succ c)) (LESucc LEZero) (shiftRTerm Zero (shiftRTerm Zero (eraseToRTerm s))) (shiftRTerm (Succ Zero) (eraseToRTerm a3)) of
                                    Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) (shiftRTerm Zero (eraseToRTerm s)) of
                                        Refl -> Refl
eraseToRTermSubst _ _ DTree = Refl
eraseToRTermSubst _ _ DLeaf = Refl
eraseToRTermSubst c s (DFork l r) = case eraseToRTermSubst c s l of
    Refl -> case eraseToRTermSubst c s r of Refl -> Refl
eraseToRTermSubst c s (DTreeInd t b step _) = case eraseToRTermSubst c s t of
    Refl -> case eraseToRTermSubst c s b of
        Refl -> case shiftSubstRTerm Zero c LEZero (eraseToRTerm s) (eraseToRTerm b) of
            Refl -> case shiftSubstRTerm Zero (Succ c) LEZero (shiftRTerm Zero (eraseToRTerm s)) (shiftRTerm Zero (eraseToRTerm b)) of
                Refl -> case eraseToRTermShift Zero s of
                    Refl -> case eraseToRTermShift Zero (shiftDTm Zero s) of
                        Refl -> case eraseToRTermSubst (Succ (Succ c)) (shiftDTm Zero (shiftDTm Zero s)) step of
                            Refl -> case shiftSubstRTerm (Succ (Succ Zero)) (Succ (Succ c)) (LESucc (LESucc LEZero)) (shiftRTerm Zero (shiftRTerm Zero (eraseToRTerm s))) (eraseToRTerm step) of
                                Refl -> case shiftShiftRTerm (LEZero :: LE Zero (Succ Zero)) (shiftRTerm Zero (eraseToRTerm s)) of
                                    Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) (eraseToRTerm s) of
                                        Refl -> case shiftSubstRTerm (Succ (Succ Zero)) (Succ (Succ (Succ c))) (LESucc (LESucc LEZero)) (shiftRTerm Zero (shiftRTerm Zero (shiftRTerm Zero (eraseToRTerm s)))) (shiftRTerm (Succ (Succ Zero)) (eraseToRTerm step)) of
                                            Refl -> case shiftShiftRTerm (LEZero :: LE Zero (Succ Zero)) (shiftRTerm Zero (shiftRTerm Zero (eraseToRTerm s))) of
                                                Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) (shiftRTerm Zero (eraseToRTerm s)) of
                                                    Refl -> Refl
