{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Mutual typing, scoped definitional equality, reduction, regularity,
substitution, parallel-reduction soundness, and type preservation for
Slice 10b (System DE with Variant A @-XLogicalTypes@ universe stratification).

Design authority: Yiyun Liu and Stephanie Weirich, "Dependently-Typed
Programming with Logical Equality Reflection" (ICFP 2023, Figures 3-6) and
@coq/lp.ott@ / @coq/LTy.v@ / @coq/preservation.v@, extended with binary trees
('DTree', 'DLeaf', 'DFork', 'DTreeInd'), 'DVoid', and Variant A predicative
stratification ('DType0', 'DType1', 'DAllL0', 'DTLamL0', 'DTAppL0').
-}
module DHCore.Dep.SystemDE.Typing (
    -- * Promoted term/type and context helpers
    addNat (..),
    maxNat (..),
    lenCtx (..),
    appCtx (..),
    shiftEntry (..),
    substEntry (..),
    shiftCtxAt (..),
    substCtxAt (..),
    RebindCast,
    rebindCo (..),
    NatStepCod,
    treeStepTy (..),
    allL0Depth (..),
    tyDepth (..),

    -- * Context membership, insertion, and ordering
    LookupDCtx (..),
    lookupDCtxUnique,
    lookupDCtxToECtx,
    DCtxIns (..),
    DCtxLe (..),
    dCtxLeRefl,
    dCtxLeMeet,

    -- * Mutual typing, definitional equality, and operational semantics
    DCtxOk (..),
    DIsPolyBody (..),
    DIsTypeAt (..),
    DIsDomL0 (..),
    DHasType (..),
    DCHasType (..),
    DDefEq (..),
    DABeta (..),
    DValue (..),
    DCoValue (..),
    DCoStep (..),
    DCoSteps (..),
    DRed (..),
    DReds (..),

    -- * Context well-formedness, uniqueness, grading, and Variant A special forms
    isType0Entry (..),
    ctxTyMask (..),
    LookupMask (..),
    MaskIns (..),
    typingCtxOk,
    defEqCtxOk,
    ctxOkMeetRel,
    typingUnique,
    defEqUnique,
    typingParGrade,
    cTypingParGrade,
    defEqParGrade,
    lenCtxMeetRel,
    lenCtxApp,
    dIsTypeAtPiDom,
    dIsTypeAtPiCod,
    dIsDomL0ToTypeAt,
    DTyFormL (..),
    typingRegL,
    IsL0Ty (..),
    IsL1Ty (..),
    noTypeInTypeL,
    noType0InType0L,
    noType1InType1L,
    isL0DepthZero,
    l0TyWeaken,
    l1TyWeaken,
    l0TySubstTerm,
    l0TySubstL0,
    l1TySubstTerm,
    l1TySubstL0,
    l0TyParPreserves,
    l1TyParPreserves,
    l0TyParStarPreserves,
    l1TyParStarPreserves,
    l0TySpecialForm,
    l1TySpecialForm,

    -- * Weakening, mode subsumption, and relevance resurrection
    weakenCtxOk,
    weakenPolyBody,
    weakenIsTypeAt,
    weakenTyping,
    weakenCHasType,
    weakenDefEqG0,
    weakenDefEqG,
    subModeTyping,
    subModeCHasType,
    subModeDefEq,
    subModeIsTypeAt,
    subModePolyBody,
    meetRelTyping,
    meetRelIsTypeAt,
    meetRelDefEq,

    -- * Substitution and closed valuations
    closedDTmOf,
    DCtxSubst (..),
    substCtxOk,
    substPolyBody,
    substIsTypeAt,
    substTyping,
    substTypingZero,
    substIsTypeAtZero,
    substPolyBodyZero,
    substCHasType,
    substDefEqG0,
    substDefEqG,
    ValTyped (..),
    valTypedClosed,
    valTypedPar,
    valTypedParMeet,
    substValTyping,
    substValIsTypeAt,
    substValPolyBody,
    substValDefEq,
    natStepCodInst,
    treeStepDomLInst,
    treeStepDomRInst,
    treeStepCodInst,

    -- * Parallel-reduction soundness and type preservation
    substVarZeroShiftOne,
    parRebindCast,
    aBetaJoins,
    coRedJoins,
    coRedsJoins,
    redJoins,
    redsJoins,
    preserveABeta,
    preserveCoRed,
    preserveCoReds,
    preserveRed,
    preserveReds,
    coRedsTrans,
    redsTrans,
) where

import DHCore.Arith (
    LE (..),
    LTNat,
    Tri (..),
    leSuccR,
    leTrans,
    ltLeTrans,
    ltSuccR,
    ltZeroSucc,
    shiftVarGe,
    shiftVarLt,
    thickEq,
    thickGt,
    thickLt,
    tri,
 )
import DHCore.Dep.SystemDE.Par (
    AbsParts (..),
    DCJoins (..),
    DCPar (..),
    DCParStar (..),
    DJoins,
    DPar (..),
    DParStar,
    DValPar (..),
    ECtxIns (..),
    ForkParts (..),
    JoinR (..),
    LookupECtx (..),
    StarR (..),
    SuccParts (..),
    TLamL0Parts (..),
    eCtxLeMeet,
    joinsAppCong,
    joinsConvL,
    joinsConvR,
    joinsMonoCtx,
    joinsRefl,
    joinsSym,
    joinsTAppL0Cong,
    joinsTrans,
    parGradeL,
    parGradeR,
    parMonoCtx,
    parShift,
    parStarAbsInv,
    parStarAppCong,
    parStarForkInv,
    parStarGradeR,
    parStarLeafInv,
    parStarShift,
    parStarSubst,
    parStarSubstFixed,
    parStarSuccInv,
    parStarTAppL0Cong,
    parStarTLamL0Inv,
    parStarTrans,
    parStarZeroInv,
    parSubst,
    parSubst2,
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
    ECtx,
    Mode (..),
    ModeLe (..),
    Rel (..),
    RelLe (..),
    allRelCtx (..),
    eraseCtx (..),
    eraseCtxMeetRel,
    meetCtxRel (..),
    meetCtxRelIdem,
    meetEntryRel (..),
    modeLeTrans,
    relLeTrans,
    shiftClosedDTm,
    shiftDCo (..),
    shiftDTm (..),
    shiftDTmN (..),
    shiftInstDCo,
    shiftInstDTm,
    shiftShiftDCo,
    shiftShiftDTm,
    shiftSubstDCo,
    shiftSubstDTm,
    substDCo (..),
    substDTm (..),
    substDTm2 (..),
    substDTm2Shift,
    substDTm2Subst,
    substShiftDCo,
    substShiftDTm,
    substShiftDTmZero,
    substSubstDCo,
    substSubstDTm,
    substVal (..),
    substValAt (..),
    substValAtCons,
    substValAtNil,
    substValCo (..),
    substValCoAt (..),
    substValCoAtCons,
    substValCoAtNil,
 )
import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2, Tuple3)

{- Note [Syntax-directed Variant A typing and scoped E_Reflect]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every term constructor in 'DTm' has a strictly unique syntactic type under
'DHasType' ('typingUnique'), and every coercion constructor in 'DCo' has
strictly unique endpoints under 'DDefEq' ('defEqUnique'):

  * Small logical types ('DVoid', 'DNat', 'DTree', 'DEq', and 'DPi' with
    @DType0@ codomain) inhabit 'DType0'.
  * Rank-1 predicative polymorphic types ('DAllL0') and the small universe
    itself ('DType0') inhabit 'DType1'.
  * Programmatic 'DType : DType' ('T_TypeP') and programmatic 'DPi' with
    @DType@ codomain ('T_PiP') exist strictly in 'ModeP'.
  * Type-position acceptability ('DIsTypeAt') and Rank-1 polymorphic bodies
    ('DIsPolyBody') avoid silent cumulativity inside 'DHasType', so
    'DType0' never inhabits 'DType0', 'DType1' never inhabits 'DType1', and
    every closed @ModeL@ term of type 'DType0' is a syntactic 'IsL0TyClosed'
    with @allL0Depth == Zero@.

Definitional equality @DDefEq g g0 m co a b@ mirrors @coq/lp.ott@
(G |- g : G0 theta a ~# b) in de Bruijn form: 'g0' holds the inner binders
opened by congruence rules, 'g' holds the outer context, and 'E_Reflect' may
only invoke a logical equality proof typed in 'g' (shifted past 'g0').
-}

--------------------------------------------------------------------------------
-- Promoted arithmetic, context, and syntactic helpers
--------------------------------------------------------------------------------

-- | Addition on Peano naturals.
addNat :: Nat -> Nat -> Nat
addNat Zero n = n
addNat (Succ m) n = Succ (addNat m n)

-- | Maximum of two Peano naturals.
maxNat :: Nat -> Nat -> Nat
maxNat Zero n = n
maxNat (Succ m) Zero = Succ m
maxNat (Succ m) (Succ n) = Succ (maxNat m n)

-- | Length of a typing context.
lenCtx :: DCtx -> Nat
lenCtx [] = Zero
lenCtx (_ : g) = Succ (lenCtx g)

-- | Append an inner context @g0@ in front of an outer context @g@.
appCtx :: DCtx -> DCtx -> DCtx
appCtx [] g = g
appCtx (e : g0) g = e : appCtx g0 g

-- | Shift the type inside one context entry at cutoff @c@.
shiftEntry :: Nat -> DCtxEntry -> DCtxEntry
shiftEntry c (MkDCtxEntry d ty) = MkDCtxEntry d (shiftDTm c ty)

-- | Substitute @s@ at cutoff @c@ into the type of one context entry.
substEntry :: Nat -> DTm -> DCtxEntry -> DCtxEntry
substEntry c s (MkDCtxEntry d ty) = MkDCtxEntry d (substDTm c s ty)

-- | Shift every entry type in an inner prefix context @g0@ above outer cutoff @c@.
shiftCtxAt :: Nat -> DCtx -> DCtx
shiftCtxAt _ [] = []
shiftCtxAt c (e : g0) = shiftEntry (addNat (lenCtx g0) c) e : shiftCtxAt c g0

-- | Substitute @s@ at outer cutoff @c@ into every entry type of inner prefix @g0@.
substCtxAt :: Nat -> DTm -> DCtx -> DCtx
substCtxAt _ _ [] = []
substCtxAt c s (e : g0) =
    substEntry (addNat (lenCtx g0) c) (shiftDTmN (lenCtx g0) Zero s) e : substCtxAt c s g0

-- | Rebind index 0 to @DConv (DVar Zero) (DCoSym (shiftDCo Zero g1))@ inside a term.
type RebindCast g1 body =
    substDTm Zero (DConv (DVar Zero) (DCoSym (shiftDCo Zero g1))) (shiftDTm (Succ Zero) body)

-- | Coercion witness for 'CR_AbsPush': @g m0 @ (refl 0) (sym (shift g1))@.
rebindCo :: DCo -> Mode -> DCo -> DCo
rebindCo g m0 g1 = DCoPiSnd (shiftDCo Zero g) m0 (DCoRefl (DVar Zero)) (DCoSym (shiftDCo Zero g1))

-- | Codomain of the 'DInd' step arrow inside @(ih : mot y) -> mot (Succ y)@.
type NatStepCod motBody =
    shiftDTm Zero (substDTm Zero (DSucc (DVar Zero)) (shiftDTm (Succ Zero) motBody))

-- | Full type of the 'DTreeInd' step branch in context @(r : Tree) : (l : Tree) : g@.
treeStepTy :: DTm -> DTm
treeStepTy motBody =
    DPi
        (MkDelta RRel ModeL)
        (shiftDTm Zero motBody)
        ( DPi
            (MkDelta RRel ModeL)
            (shiftDTm Zero (shiftDTm (Succ Zero) motBody))
            ( shiftDTm
                Zero
                ( shiftDTm
                    Zero
                    ( substDTm
                        Zero
                        (DFork (DVar (Succ Zero)) (DVar Zero))
                        (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody))
                    )
                )
            )
        )

-- | Count of nested 'DAllL0' quantifiers (always 'Zero' for @L0@ types).
allL0Depth :: DTm -> Nat
allL0Depth (DAllL0 b) = Succ (allL0Depth b)
allL0Depth _ = Zero

-- | Structural nesting depth of logical 'DPi' and 'DAllL0' type formers.
tyDepth :: DTm -> Nat
tyDepth (DPi (MkDelta _ ModeL) a b) = Succ (maxNat (tyDepth a) (tyDepth b))
tyDepth (DPi (MkDelta _ ModeP) _ b) = Succ (tyDepth b)
tyDepth (DAllL0 b) = Succ (tyDepth b)
tyDepth _ = Zero

--------------------------------------------------------------------------------
-- Auxiliary syntactic commutation lemmas
--------------------------------------------------------------------------------

lenCtxMeetRel :: foreach (g :: DCtx) -> lenCtx (meetCtxRel g) :~: lenCtx g
lenCtxMeetRel [] = Refl
lenCtxMeetRel (_ : g) = case lenCtxMeetRel g of Refl -> Refl

lenCtxShiftAt :: foreach (c :: Nat) (g :: DCtx) -> lenCtx (shiftCtxAt c g) :~: lenCtx g
lenCtxShiftAt _ [] = Refl
lenCtxShiftAt c (_ : g) = case lenCtxShiftAt c g of Refl -> Refl

lenCtxSubstAt :: foreach (c :: Nat) (s :: DTm) (g :: DCtx) -> lenCtx (substCtxAt c s g) :~: lenCtx g
lenCtxSubstAt _ _ [] = Refl
lenCtxSubstAt c s (_ : g) = case lenCtxSubstAt c s g of Refl -> Refl

meetCtxRelApp :: foreach (g0 :: DCtx) (g :: DCtx) -> meetCtxRel (appCtx g0 g) :~: appCtx (meetCtxRel g0) (meetCtxRel g)
meetCtxRelApp [] _ = Refl
meetCtxRelApp (_ : g0) g = case meetCtxRelApp g0 g of Refl -> Refl

meetCtxRelShiftAt ::
    foreach (c :: Nat) (g0 :: DCtx) ->
    meetCtxRel (shiftCtxAt c g0) :~: shiftCtxAt c (meetCtxRel g0)
meetCtxRelShiftAt _ [] = Refl
meetCtxRelShiftAt c (MkDCtxEntry (MkDelta _ _) _ : g0) =
    case lenCtxMeetRel g0 of
        Refl -> case meetCtxRelShiftAt c g0 of Refl -> Refl

meetCtxRelSubstAt ::
    foreach (c :: Nat) (s :: DTm) (g0 :: DCtx) ->
    meetCtxRel (substCtxAt c s g0) :~: substCtxAt c s (meetCtxRel g0)
meetCtxRelSubstAt _ _ [] = Refl
meetCtxRelSubstAt c s (MkDCtxEntry (MkDelta _ _) _ : g0) =
    case lenCtxMeetRel g0 of
        Refl -> case meetCtxRelSubstAt c s g0 of Refl -> Refl

shiftDTmNShiftAt ::
    foreach (k :: Nat) (c :: Nat) (t :: DTm) ->
    shiftDTm (addNat k c) (shiftDTmN k Zero t) :~: shiftDTmN k Zero (shiftDTm c t)
shiftDTmNShiftAt Zero _ _ = Refl
shiftDTmNShiftAt (Succ k) c t =
    case shiftShiftDTm (LEZero :: LE Zero (addNat k c)) (shiftDTmN k Zero t) of
        Refl -> case shiftDTmNShiftAt k c t of Refl -> Refl

shiftDTmNShiftTop ::
    foreach (c :: Nat) (k :: Nat) ->
    LE c k ->
    foreach (t :: DTm) ->
    shiftDTm c (shiftDTmN k Zero t) :~: shiftDTmN (Succ k) Zero t
shiftDTmNShiftTop Zero _ LEZero _ = Refl
shiftDTmNShiftTop (Succ c) (Succ k) (LESucc le) t =
    case shiftShiftDTm (LEZero :: LE Zero c) (shiftDTmN k Zero t) of
        Refl -> case shiftDTmNShiftTop c k le t of Refl -> Refl

shiftDTmNSubstAt ::
    foreach (k :: Nat) (c :: Nat) (s :: DTm) (t :: DTm) ->
    substDTm (addNat k c) (shiftDTmN k Zero s) (shiftDTmN k Zero t) :~: shiftDTmN k Zero (substDTm c s t)
shiftDTmNSubstAt Zero _ _ _ = Refl
shiftDTmNSubstAt (Succ k) c s t =
    case shiftSubstDTm Zero (addNat k c) LEZero (shiftDTmN k Zero s) (shiftDTmN k Zero t) of
        Refl -> case shiftDTmNSubstAt k c s t of Refl -> Refl

shiftDTmNSubstG0 ::
    foreach (c :: Nat) (k :: Nat) ->
    LE c k ->
    foreach (s :: DTm) (t :: DTm) ->
    substDTm c s (shiftDTmN (Succ k) Zero t) :~: shiftDTmN k Zero t
shiftDTmNSubstG0 c k le s t =
    case shiftDTmNShiftTop c k le t of
        Refl -> substShiftDTm c s (shiftDTmN k Zero t)

shiftDTmNInj :: foreach (k :: Nat) (c :: Nat) (a :: DTm) (b :: DTm) -> shiftDTmN k c a :~: shiftDTmN k c b -> a :~: b
shiftDTmNInj Zero _ _ _ Refl = Refl
shiftDTmNInj (Succ k) c a b eq =
    case substShiftDTm c DZero (shiftDTmN k c a) of
        Refl -> case substShiftDTm c DZero (shiftDTmN k c b) of
            Refl -> case eq of Refl -> shiftDTmNInj k c a b Refl

-- | Substituting @DVar Zero@ into a term shifted at cutoff 1 is the identity.
substVarZeroShiftOne :: foreach (t :: DTm) -> substDTm Zero (DVar Zero) (shiftDTm (Succ Zero) t) :~: t
substVarZeroShiftOne t = go Zero t
  where
    go :: foreach (c :: Nat) (e :: DTm) -> substDTm c (DVar c) (shiftDTm (Succ c) e) :~: e
    go c (DVar x) = goVar c x
    go _ DType = Refl
    go _ DType0 = Refl
    go _ DType1 = Refl
    go c (DPi _ a b) = case go c a of Refl -> case go (Succ c) b of Refl -> Refl
    go c (DAbs _ a b) = case go c a of Refl -> case go (Succ c) b of Refl -> Refl
    go c (DApp f _ x) = case go c f of Refl -> case go c x of Refl -> Refl
    go c (DAllL0 b) = case go (Succ c) b of Refl -> Refl
    go c (DTLamL0 b) = case go (Succ c) b of Refl -> Refl
    go c (DTAppL0 f a) = case go c f of Refl -> case go c a of Refl -> Refl
    go c (DEq _ a b) = case go c a of Refl -> case go c b of Refl -> Refl
    go c (DConv a g) = case go c a of Refl -> case goCo c g of Refl -> Refl
    go c (DReify _ g) = case goCo c g of Refl -> Refl
    go _ DVoid = Refl
    go _ DNat = Refl
    go _ DZero = Refl
    go c (DSucc a) = case go c a of Refl -> Refl
    go c (DInd a1 a2 a3 mot) = case go c a1 of
        Refl -> case go c a2 of
            Refl -> case go (Succ c) a3 of
                Refl -> case go c mot of Refl -> Refl
    go _ DTree = Refl
    go _ DLeaf = Refl
    go c (DFork l r) = case go c l of Refl -> case go c r of Refl -> Refl
    go c (DTreeInd tr b s mot) = case go c tr of
        Refl -> case go c b of
            Refl -> case go (Succ (Succ c)) s of
                Refl -> case go c mot of Refl -> Refl

    goCo :: foreach (c :: Nat) (g :: DCo) -> substDCo c (DVar c) (shiftDCo (Succ c) g) :~: g
    goCo c (DCoReflect a) = case go c a of Refl -> Refl
    goCo c (DCoRefl a) = case go c a of Refl -> Refl
    goCo c (DCoSym g) = case goCo c g of Refl -> Refl
    goCo c (DCoTrans g1 g2) = case goCo c g1 of Refl -> case goCo c g2 of Refl -> Refl
    goCo c (DCoRed a b) = case go c a of Refl -> case go c b of Refl -> Refl
    goCo c (DCoConvCong g g1 g2) = case goCo c g of
        Refl -> case goCo c g1 of
            Refl -> case goCo c g2 of Refl -> Refl
    goCo c (DCoEqCong _ g1 g2) = case goCo c g1 of Refl -> case goCo c g2 of Refl -> Refl
    goCo c (DCoReifyCong _ g1 g2) = case goCo c g1 of Refl -> case goCo c g2 of Refl -> Refl
    goCo c (DCoPiCong _ g1 g2) = case goCo c g1 of Refl -> case goCo (Succ c) g2 of Refl -> Refl
    goCo c (DCoAbsCong _ a g2) = case go c a of Refl -> case goCo (Succ c) g2 of Refl -> Refl
    goCo c (DCoAppCong g1 _ g2 g3) = case goCo c g1 of
        Refl -> case goCo c g2 of
            Refl -> case goCo c g3 of Refl -> Refl
    goCo c (DCoAppCongIrrel g1 _ b1 b2 g3) = case goCo c g1 of
        Refl -> case go c b1 of
            Refl -> case go c b2 of
                Refl -> case goCo c g3 of Refl -> Refl
    goCo c (DCoAllL0Cong g) = case goCo (Succ c) g of Refl -> Refl
    goCo c (DCoTLamL0Cong g) = case goCo (Succ c) g of Refl -> Refl
    goCo c (DCoTAppL0Cong g1 a1 a2 g3) = case goCo c g1 of
        Refl -> case go c a1 of
            Refl -> case go c a2 of
                Refl -> case goCo c g3 of Refl -> Refl
    goCo c (DCoPiFst _ g) = case goCo c g of Refl -> Refl
    goCo c (DCoPiSnd g _ g1 g2) = case goCo c g of
        Refl -> case goCo c g1 of
            Refl -> case goCo c g2 of Refl -> Refl
    goCo c (DCoAllL0Inst g a) = case goCo c g of Refl -> case go c a of Refl -> Refl
    goCo c (DCoSuccCong g) = case goCo c g of Refl -> Refl
    goCo c (DCoIndCong g1 g2 g3 mot g4) = case goCo c g1 of
        Refl -> case goCo c g2 of
            Refl -> case goCo (Succ c) g3 of
                Refl -> case go c mot of
                    Refl -> case goCo c g4 of Refl -> Refl
    goCo c (DCoForkCong g1 g2) = case goCo c g1 of Refl -> case goCo c g2 of Refl -> Refl
    goCo c (DCoTreeIndCong g1 g2 g3 mot g4) = case goCo c g1 of
        Refl -> case goCo c g2 of
            Refl -> case goCo (Succ (Succ c)) g3 of
                Refl -> case go c mot of
                    Refl -> case goCo c g4 of Refl -> Refl

    ltSuccSelf :: foreach (n :: Nat) -> LTNat n (Succ n)
    ltSuccSelf Zero = ltZeroSucc
    ltSuccSelf (Succ n) = LESucc (ltSuccSelf n)

    goVar :: foreach (c :: Nat) (x :: Nat) -> substDTm c (DVar c) (DVar (shiftVar (Succ c) x)) :~: DVar x
    goVar c x = case tri x c of
        TriLt lt -> case shiftVarLt (Succ c) x (ltSuccR lt) of
            Refl -> case thickLt c x lt of Refl -> Refl
        TriEq Refl -> case shiftVarLt (Succ c) c (ltSuccSelf c) of
            Refl -> case thickEq c of Refl -> Refl
        TriGt y Refl cy -> case shiftVarGe (Succ c) (Succ y) (LESucc cy) of
            Refl -> case thickGt c (Succ y) (leSuccR cy) of Refl -> Refl

rebindCastShift ::
    foreach (c :: Nat) (g1 :: DCo) (body :: DTm) ->
    shiftDTm (Succ c) (RebindCast g1 body) :~: RebindCast (shiftDCo c g1) (shiftDTm (Succ c) body)
rebindCastShift c g1 body =
    case shiftInstDTm Zero (Succ c) LEZero (DConv (DVar Zero) (DCoSym (shiftDCo Zero g1))) (shiftDTm (Succ Zero) body) of
        Refl -> case shiftShiftDCo (LEZero :: LE Zero c) g1 of
            Refl -> case shiftShiftDTm (LESucc (LEZero :: LE Zero c)) body of Refl -> Refl

rebindCastSubst ::
    foreach (c :: Nat) (s :: DTm) (g1 :: DCo) (body :: DTm) ->
    substDTm (Succ c) (shiftDTm Zero s) (RebindCast g1 body)
        :~: RebindCast (substDCo c s g1) (substDTm (Succ c) (shiftDTm Zero s) body)
rebindCastSubst c s g1 body =
    case substSubstDTm Zero (Succ c) LEZero (shiftDTm Zero s) (DConv (DVar Zero) (DCoSym (shiftDCo Zero g1))) (shiftDTm (Succ Zero) body) of
        Refl -> case shiftSubstDCo Zero c LEZero s g1 of
            Refl -> case shiftSubstDTm (Succ Zero) (Succ c) (LESucc LEZero) (shiftDTm Zero s) body of
                Refl -> case shiftShiftDTm (LEZero :: LE Zero Zero) s of Refl -> Refl

rebindCoShift ::
    foreach (c :: Nat) (g :: DCo) (m0 :: Mode) (g1 :: DCo) ->
    shiftDCo (Succ c) (rebindCo g m0 g1) :~: rebindCo (shiftDCo c g) m0 (shiftDCo c g1)
rebindCoShift c g _ g1 =
    case shiftShiftDCo (LEZero :: LE Zero c) g of
        Refl -> case shiftShiftDCo (LEZero :: LE Zero c) g1 of Refl -> Refl

rebindCoSubst ::
    foreach (c :: Nat) (s :: DTm) (g :: DCo) (m0 :: Mode) (g1 :: DCo) ->
    substDCo (Succ c) (shiftDTm Zero s) (rebindCo g m0 g1)
        :~: rebindCo (substDCo c s g) m0 (substDCo c s g1)
rebindCoSubst c s g _ g1 =
    case shiftSubstDCo Zero c LEZero s g of
        Refl -> case shiftSubstDCo Zero c LEZero s g1 of Refl -> Refl

natStepCodShift ::
    foreach (c :: Nat) (motBody :: DTm) ->
    shiftDTm (Succ (Succ c)) (NatStepCod motBody) :~: NatStepCod (shiftDTm (Succ c) motBody)
natStepCodShift c motBody =
    case shiftShiftDTm (LEZero :: LE Zero (Succ c)) (substDTm Zero (DSucc (DVar Zero)) (shiftDTm (Succ Zero) motBody)) of
        Refl -> case shiftInstDTm Zero (Succ c) LEZero (DSucc (DVar Zero)) (shiftDTm (Succ Zero) motBody) of
            Refl -> case shiftShiftDTm (LESucc (LEZero :: LE Zero c)) motBody of Refl -> Refl

natStepCodSubst ::
    foreach (c :: Nat) (s :: DTm) (motBody :: DTm) ->
    substDTm (Succ (Succ c)) (shiftDTm Zero (shiftDTm Zero s)) (NatStepCod motBody)
        :~: NatStepCod (substDTm (Succ c) (shiftDTm Zero s) motBody)
natStepCodSubst c s motBody =
    case shiftSubstDTm Zero (Succ c) LEZero (shiftDTm Zero s) (substDTm Zero (DSucc (DVar Zero)) (shiftDTm (Succ Zero) motBody)) of
        Refl -> case substSubstDTm Zero (Succ c) LEZero (shiftDTm Zero s) (DSucc (DVar Zero)) (shiftDTm (Succ Zero) motBody) of
            Refl -> case shiftSubstDTm (Succ Zero) (Succ c) (LESucc LEZero) (shiftDTm Zero s) motBody of
                Refl -> case shiftShiftDTm (LEZero :: LE Zero Zero) s of Refl -> Refl

natStepCodInst ::
    foreach (n :: DTm) (ih :: DTm) (motBody :: DTm) ->
    substDTm Zero ih (substDTm (Succ Zero) (shiftDTm Zero n) (NatStepCod motBody))
        :~: substDTm Zero (DSucc n) motBody
natStepCodInst n ih motBody =
    case shiftSubstDTm Zero Zero LEZero n (substDTm Zero (DSucc (DVar Zero)) (shiftDTm (Succ Zero) motBody)) of
        Refl -> case substShiftDTmZero ih (substDTm Zero n (substDTm Zero (DSucc (DVar Zero)) (shiftDTm (Succ Zero) motBody))) of
            Refl -> case substSubstDTm Zero Zero LEZero n (DSucc (DVar Zero)) (shiftDTm (Succ Zero) motBody) of
                Refl -> case substShiftDTm (Succ Zero) (shiftDTm Zero n) motBody of Refl -> Refl

treeStepTyShift ::
    foreach (c :: Nat) (motBody :: DTm) ->
    shiftDTm (Succ (Succ c)) (treeStepTy motBody) :~: treeStepTy (shiftDTm (Succ c) motBody)
treeStepTyShift c motBody =
    case shiftShiftDTm (LEZero :: LE Zero (Succ c)) motBody of
        Refl -> case shiftShiftDTm (LEZero :: LE Zero (Succ (Succ c))) (shiftDTm (Succ Zero) motBody) of
            Refl -> case shiftShiftDTm (LESucc (LEZero :: LE Zero c)) motBody of
                Refl -> case shiftShiftDTm (LEZero :: LE Zero (Succ (Succ (Succ c)))) (shiftDTm Zero (substDTm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody)))) of
                    Refl -> case shiftShiftDTm (LEZero :: LE Zero (Succ (Succ c))) (substDTm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody))) of
                        Refl -> case shiftInstDTm Zero (Succ (Succ c)) LEZero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody)) of
                            Refl -> case shiftShiftDTm (LESucc (LEZero :: LE Zero (Succ c))) (shiftDTm (Succ Zero) motBody) of
                                Refl -> Refl

treeStepTySubst ::
    foreach (c :: Nat) (s :: DTm) (motBody :: DTm) ->
    substDTm (Succ (Succ c)) (shiftDTm Zero (shiftDTm Zero s)) (treeStepTy motBody)
        :~: treeStepTy (substDTm (Succ c) (shiftDTm Zero s) motBody)
treeStepTySubst c s motBody =
    case shiftSubstDTm Zero (Succ c) LEZero (shiftDTm Zero s) motBody of
        Refl -> case shiftSubstDTm Zero (Succ (Succ c)) LEZero (shiftDTm Zero (shiftDTm Zero s)) (shiftDTm (Succ Zero) motBody) of
            Refl -> case shiftSubstDTm (Succ Zero) (Succ c) (LESucc LEZero) (shiftDTm Zero s) motBody of
                Refl -> case shiftShiftDTm (LEZero :: LE Zero Zero) s of
                    Refl -> case shiftSubstDTm Zero (Succ (Succ (Succ c))) LEZero (shiftDTm Zero (shiftDTm Zero (shiftDTm Zero s))) (shiftDTm Zero (substDTm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody)))) of
                        Refl -> case shiftSubstDTm Zero (Succ (Succ c)) LEZero (shiftDTm Zero (shiftDTm Zero s)) (substDTm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody))) of
                            Refl -> case substSubstDTm Zero (Succ (Succ c)) LEZero (shiftDTm Zero (shiftDTm Zero s)) (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody)) of
                                Refl -> case shiftSubstDTm (Succ Zero) (Succ (Succ c)) (LESucc LEZero) (shiftDTm Zero (shiftDTm Zero s)) (shiftDTm (Succ Zero) motBody) of
                                    Refl -> case shiftShiftDTm (LEZero :: LE Zero Zero) (shiftDTm Zero s) of Refl -> Refl

treeStepDomLInst ::
    foreach (l :: DTm) (r :: DTm) (motBody :: DTm) ->
    substDTm2 l r (shiftDTm Zero motBody) :~: substDTm Zero l motBody
treeStepDomLInst l r motBody = case substShiftDTmZero (shiftDTm Zero r) motBody of Refl -> Refl

treeStepDomRInst ::
    foreach (l :: DTm) (r :: DTm) (ihL :: DTm) (motBody :: DTm) ->
    substDTm Zero ihL (substDTm (Succ Zero) (shiftDTm Zero l) (substDTm (Succ Zero) (shiftDTm Zero (shiftDTm Zero r)) (shiftDTm Zero (shiftDTm (Succ Zero) motBody))))
        :~: substDTm Zero r motBody
treeStepDomRInst l r ihL motBody =
    case shiftSubstDTm Zero Zero LEZero (shiftDTm Zero r) (shiftDTm (Succ Zero) motBody) of
        Refl -> case shiftSubstDTm Zero Zero LEZero l (substDTm Zero (shiftDTm Zero r) (shiftDTm (Succ Zero) motBody)) of
            Refl -> case substShiftDTmZero ihL (substDTm Zero l (substDTm Zero (shiftDTm Zero r) (shiftDTm (Succ Zero) motBody))) of
                Refl -> case substSubstDTm Zero Zero LEZero l (shiftDTm Zero r) (shiftDTm (Succ Zero) motBody) of
                    Refl -> case substShiftDTmZero l r of
                        Refl -> case substShiftDTm (Succ Zero) (shiftDTm Zero l) motBody of Refl -> Refl

treeStepCodInst ::
    foreach (l :: DTm) (r :: DTm) (ihL :: DTm) (ihR :: DTm) (motBody :: DTm) ->
    substDTm
        Zero
        ihR
        ( substDTm
            (Succ Zero)
            (shiftDTm Zero ihL)
            ( substDTm
                (Succ (Succ Zero))
                (shiftDTm Zero (shiftDTm Zero l))
                ( substDTm
                    (Succ (Succ Zero))
                    (shiftDTm Zero (shiftDTm Zero (shiftDTm Zero r)))
                    ( shiftDTm
                        Zero
                        ( shiftDTm
                            Zero
                            ( substDTm
                                Zero
                                (DFork (DVar (Succ Zero)) (DVar Zero))
                                (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody))
                            )
                        )
                    )
                )
            )
        )
        :~: substDTm Zero (DFork l r) motBody
treeStepCodInst l r ihL ihR motBody =
    case shiftSubstDTm
        Zero
        (Succ Zero)
        LEZero
        (shiftDTm Zero (shiftDTm Zero r))
        (shiftDTm Zero (substDTm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody)))) of
        Refl -> case shiftSubstDTm
            Zero
            Zero
            LEZero
            (shiftDTm Zero r)
            (substDTm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody))) of
            Refl -> case shiftSubstDTm
                Zero
                (Succ Zero)
                LEZero
                (shiftDTm Zero l)
                (shiftDTm Zero (substDTm Zero (shiftDTm Zero r) (substDTm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody))))) of
                Refl -> case shiftSubstDTm
                    Zero
                    Zero
                    LEZero
                    l
                    (substDTm Zero (shiftDTm Zero r) (substDTm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody)))) of
                    Refl -> case shiftSubstDTm
                        Zero
                        Zero
                        LEZero
                        ihL
                        (shiftDTm Zero (substDTm Zero l (substDTm Zero (shiftDTm Zero r) (substDTm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody)))))) of
                        Refl -> case substShiftDTmZero ihL (substDTm Zero l (substDTm Zero (shiftDTm Zero r) (substDTm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody))))) of
                            Refl -> case substShiftDTmZero ihR (substDTm Zero l (substDTm Zero (shiftDTm Zero r) (substDTm Zero (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody))))) of
                                Refl -> case substSubstDTm Zero Zero LEZero (shiftDTm Zero r) (DFork (DVar (Succ Zero)) (DVar Zero)) (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody)) of
                                    Refl -> case substShiftDTm (Succ Zero) (shiftDTm Zero (shiftDTm Zero r)) (shiftDTm (Succ Zero) motBody) of
                                        Refl -> case substSubstDTm Zero Zero LEZero l (DFork (DVar Zero) (shiftDTm Zero r)) (shiftDTm (Succ Zero) motBody) of
                                            Refl -> case substShiftDTmZero l r of
                                                Refl -> case substShiftDTm (Succ Zero) (shiftDTm Zero l) motBody of Refl -> Refl

--------------------------------------------------------------------------------
-- Context membership, insertion, and ordering
--------------------------------------------------------------------------------

-- | Lookup of variable @x@ with mode @d@ and shifted type @ty@ in context @g@.
data LookupDCtx (g :: DCtx) (x :: Nat) (d :: Delta) (ty :: DTm) where
    LDHere :: foreach (ty :: DTm) -> LookupDCtx (MkDCtxEntry d ty : g) Zero d (shiftDTm Zero ty)
    LDThere ::
        forall d g x r1 m1 ty1.
        foreach (ty :: DTm) ->
        LookupDCtx g x d ty ->
        LookupDCtx (MkDCtxEntry (MkDelta r1 m1) ty1 : g) (Succ x) d (shiftDTm Zero ty)

-- | Context lookup is deterministic in both mode and type.
lookupDCtxUnique :: LookupDCtx g x d1 ty1 -> LookupDCtx g x d2 ty2 -> Tuple2 (d1 :~: d2) (ty1 :~: ty2)
lookupDCtxUnique (LDHere _) (LDHere _) = (Refl, Refl)
lookupDCtxUnique (LDThere _ lk1) (LDThere _ lk2) = case lookupDCtxUnique lk1 lk2 of
    (Refl, Refl) -> (Refl, Refl)

-- | Project a typing-context lookup to its erased relevance lookup.
lookupDCtxToECtx :: LookupDCtx g x (MkDelta r m) ty -> LookupECtx (eraseCtx g) x r
lookupDCtxToECtx (LDHere _) = LEHere
lookupDCtxToECtx (LDThere _ lk) = LEThere (lookupDCtxToECtx lk)

-- | Lookup transports across 'meetCtxRel' by resurrecting relevance to 'RRel'.
lookupDCtxMeetRel ::
    LookupDCtx g x (MkDelta r m) ty ->
    LookupDCtx (meetCtxRel g) x (MkDelta RRel m) ty
lookupDCtxMeetRel (LDHere ty) = LDHere ty
lookupDCtxMeetRel (LDThere ty lk) = LDThere ty (lookupDCtxMeetRel lk)

-- | Witness that @g'@ inserts entry @MkDCtxEntry d0 ty0@ into @g@ at position @c@.
data DCtxIns (c :: Nat) (d0 :: Delta) (ty0 :: DTm) (g :: DCtx) (g' :: DCtx) where
    DCInsZ :: DCtxIns Zero d0 ty0 g (MkDCtxEntry d0 ty0 : g)
    DCInsS ::
        DCtxIns c d0 ty0 g g' ->
        DCtxIns
            (Succ c)
            d0
            ty0
            (MkDCtxEntry (MkDelta r1 m1) ty : g)
            (MkDCtxEntry (MkDelta r1 m1) (shiftDTm c ty) : g')

-- | Project a typing-context insertion to an erased relevance insertion.
dCtxInsToECtx :: DCtxIns c (MkDelta r0 m0) ty0 g g' -> ECtxIns c r0 (eraseCtx g) (eraseCtx g')
dCtxInsToECtx DCInsZ = ECInsZ
dCtxInsToECtx (DCInsS ins) = ECInsS (dCtxInsToECtx ins)

-- | Resurrecting a context preserves insertion positions.
dCtxInsMeetRel ::
    DCtxIns c (MkDelta r0 m0) ty0 g g' ->
    DCtxIns c (MkDelta RRel m0) ty0 (meetCtxRel g) (meetCtxRel g')
dCtxInsMeetRel DCInsZ = DCInsZ
dCtxInsMeetRel (DCInsS ins) = DCInsS (dCtxInsMeetRel ins)

-- | Inserting a binder in @g@ extends across an inner prefix @g0@ shifted by @shiftCtxAt@.
dCtxInsAppG ::
    forall c d0 ty0 g g'.
    foreach (g0 :: DCtx) ->
    DCtxIns c d0 ty0 g g' ->
    DCtxIns (addNat (lenCtx g0) c) d0 ty0 (appCtx g0 g) (appCtx (shiftCtxAt c g0) g')
dCtxInsAppG [] ins = ins
dCtxInsAppG (MkDCtxEntry (MkDelta _ _) _ : g0) ins = DCInsS (dCtxInsAppG g0 ins)

-- | Inserting a binder inside @g0@ lifts directly to @appCtx g0 g@.
dCtxInsAppG0 ::
    forall g c d0 ty0 g0 g0'.
    DCtxIns c d0 ty0 g0 g0' ->
    DCtxIns c d0 ty0 (appCtx g0 g) (appCtx g0' g)
dCtxInsAppG0 DCInsZ = DCInsZ
dCtxInsAppG0 (DCInsS ins) = DCInsS (dCtxInsAppG0 @g ins)

-- | Weakening shifts lookups across a context insertion point.
lookupDCtxIns ::
    forall r0 m0 ty0 g g' x d ty.
    foreach (c :: Nat) ->
    DCtxIns c (MkDelta r0 m0) ty0 g g' ->
    LookupDCtx g x d ty ->
    LookupDCtx g' (shiftVar c x) d (shiftDTm c ty)
lookupDCtxIns Zero DCInsZ (LDHere ty1) = LDThere (shiftDTm Zero ty1) (LDHere ty1)
lookupDCtxIns Zero DCInsZ (LDThere ty1 lk) = LDThere (shiftDTm Zero ty1) (LDThere ty1 lk)
lookupDCtxIns (Succ c) (DCInsS _) (LDHere ty1) =
    case shiftShiftDTm (LEZero :: LE Zero c) ty1 of
        Refl -> LDHere (shiftDTm c ty1)
lookupDCtxIns (Succ c) (DCInsS ins) (LDThere ty1 lk) =
    case shiftShiftDTm (LEZero :: LE Zero c) ty1 of
        Refl -> LDThere (shiftDTm c ty1) (lookupDCtxIns c ins lk)

-- | Pointwise relevance ordering @g1 <= g2@ (smaller relevance, equal modes and types).
data DCtxLe (g1 :: DCtx) (g2 :: DCtx) where
    DCLeNil :: DCtxLe [] []
    DCLeCons ::
        RelLe r1 r2 ->
        DCtxLe g1 g2 ->
        DCtxLe (MkDCtxEntry (MkDelta r1 m) ty : g1) (MkDCtxEntry (MkDelta r2 m) ty : g2)

-- | Reflexivity of 'DCtxLe'.
dCtxLeRefl :: foreach (g :: DCtx) -> DCtxLe g g
dCtxLeRefl [] = DCLeNil
dCtxLeRefl (MkDCtxEntry (MkDelta _ _) _ : g) = DCLeCons RelLeRefl (dCtxLeRefl g)

-- | Resurrecting relevance yields a smaller context under 'DCtxLe'.
dCtxLeMeet :: foreach (g :: DCtx) -> DCtxLe (meetCtxRel g) g
dCtxLeMeet [] = DCLeNil
dCtxLeMeet (MkDCtxEntry (MkDelta RRel _) _ : g) = DCLeCons RelLeRefl (dCtxLeMeet g)
dCtxLeMeet (MkDCtxEntry (MkDelta RIrrel _) _ : g) = DCLeCons RelLeRI (dCtxLeMeet g)

dCtxLeMeetRel :: DCtxLe g1 g2 -> meetCtxRel g1 :~: meetCtxRel g2
dCtxLeMeetRel DCLeNil = Refl
dCtxLeMeetRel (DCLeCons _ rest) = case dCtxLeMeetRel rest of Refl -> Refl

dCtxLeLen :: DCtxLe g1 g2 -> lenCtx g1 :~: lenCtx g2
dCtxLeLen DCLeNil = Refl
dCtxLeLen (DCLeCons _ rest) = case dCtxLeLen rest of Refl -> Refl

dCtxLeApp :: DCtxLe g01 g02 -> DCtxLe g1 g2 -> DCtxLe (appCtx g01 g1) (appCtx g02 g2)
dCtxLeApp DCLeNil le = le
dCtxLeApp (DCLeCons rle rest) le = DCLeCons rle (dCtxLeApp rest le)

lookupDCtxLe :: DCtxLe g1 g2 -> LookupDCtx g2 x (MkDelta RRel m) ty -> LookupDCtx g1 x (MkDelta RRel m) ty
lookupDCtxLe le (LDHere ty1) = case le of
    DCLeCons RelLeRefl _ -> LDHere ty1
lookupDCtxLe le (LDThere ty1 lk) = case le of
    DCLeCons _ rest -> LDThere ty1 (lookupDCtxLe rest lk)

-- | Context substitution witness removing @MkDCtxEntry d0 ty0@ at position @c@.
data DCtxSubst (c :: Nat) (d0 :: Delta) (ty0 :: DTm) (s :: DTm) (g' :: DCtx) (g :: DCtx) where
    DCSubZ :: DCtxSubst Zero d0 ty0 s (MkDCtxEntry d0 ty0 : g) g
    DCSubS ::
        forall d0 ty0 c g' g r1 m1 ty.
        foreach (s :: DTm) ->
        DCtxSubst c d0 ty0 s g' g ->
        DCtxSubst
            (Succ c)
            d0
            ty0
            (shiftDTm Zero s)
            (MkDCtxEntry (MkDelta r1 m1) ty : g')
            (MkDCtxEntry (MkDelta r1 m1) (substDTm c s ty) : g)

dCtxSubstMeetRel ::
    DCtxSubst c (MkDelta r0 m0) ty0 s g' g ->
    DCtxSubst c (MkDelta RRel m0) ty0 s (meetCtxRel g') (meetCtxRel g)
dCtxSubstMeetRel DCSubZ = DCSubZ
dCtxSubstMeetRel (DCSubS s sub) = DCSubS s (dCtxSubstMeetRel sub)

dCtxSubstAppG ::
    forall c d0 ty0 g' g.
    foreach (g0 :: DCtx) (s :: DTm) ->
    DCtxSubst c d0 ty0 s g' g ->
    DCtxSubst (addNat (lenCtx g0) c) d0 ty0 (shiftDTmN (lenCtx g0) Zero s) (appCtx g0 g') (appCtx (substCtxAt c s g0) g)
dCtxSubstAppG [] _ sub = sub
dCtxSubstAppG (MkDCtxEntry (MkDelta _ _) _ : g0) s sub = DCSubS (shiftDTmN (lenCtx g0) Zero s) (dCtxSubstAppG g0 s sub)

dCtxSubstAppG0 ::
    forall g c d0 ty0 s g0' g0.
    DCtxSubst c d0 ty0 s g0' g0 ->
    DCtxSubst c d0 ty0 s (appCtx g0' g) (appCtx g0 g)
dCtxSubstAppG0 DCSubZ = DCSubZ
dCtxSubstAppG0 (DCSubS s sub) = DCSubS s (dCtxSubstAppG0 @g sub)

-- | Split a context lookup against a substitution point.
data DVarSplit (c :: Nat) (d0 :: Delta) (ty0 :: DTm) (s :: DTm) (g :: DCtx) (x :: Nat) (d :: Delta) (ty :: DTm) where
    DVarHere ::
        thick c x :~: Nothing ->
        d :~: d0 ->
        substDTm c s ty :~: shiftDTmN c Zero ty0 ->
        DVarSplit c d0 ty0 s g x d ty
    DVarOther ::
        forall c d0 ty0 s g x d ty.
        foreach (y :: Nat) ->
        thick c x :~: Just y ->
        LookupDCtx g y d (substDTm c s ty) ->
        DVarSplit c d0 ty0 s g x d ty

lookupDCtxSplit ::
    forall d0 ty0 s g' g d ty.
    foreach (c :: Nat) (x :: Nat) (s' :: DTm) ->
    s' :~: s ->
    DCtxSubst c d0 ty0 s g' g ->
    LookupDCtx g' x d ty ->
    DVarSplit c d0 ty0 s g x d ty
lookupDCtxSplit Zero Zero s' Refl DCSubZ (LDHere ty1) =
    case substShiftDTmZero s' ty1 of
        Refl -> DVarHere Refl Refl Refl
lookupDCtxSplit Zero (Succ x) s' Refl DCSubZ (LDThere ty1 lk) =
    case substShiftDTmZero s' ty1 of
        Refl -> DVarOther x Refl lk
lookupDCtxSplit (Succ c) Zero _ Refl (DCSubS s0 _) (LDHere ty1) =
    case shiftSubstDTm Zero c LEZero s0 ty1 of
        Refl -> DVarOther Zero Refl (LDHere (substDTm c s0 ty1))
lookupDCtxSplit (Succ c) (Succ x) _ Refl (DCSubS s0 sub) (LDThere ty1 lk) =
    case shiftSubstDTm Zero c LEZero s0 ty1 of
        Refl -> case lookupDCtxSplit c x s0 Refl sub lk of
            DVarHere eq1 eq2 eq3 -> case eq1 of
                Refl -> case eq3 of
                    Refl -> DVarHere Refl eq2 Refl
            DVarOther y eq1 lky -> case eq1 of
                Refl -> DVarOther (Succ y) Refl (LDThere (substDTm c s0 ty1) lky)

--------------------------------------------------------------------------------
-- Mutual typing, scoped definitional equality, and operational semantics
--------------------------------------------------------------------------------

-- | Well-formed typing contexts (@|- G@ in @lp.ott@).
data DCtxOk (g :: DCtx) where
    CtxNil :: DCtxOk []
    CtxCons ::
        DCtxOk g ->
        DIsTypeAt (meetCtxRel g) m0 a ->
        DCtxOk (MkDCtxEntry (MkDelta r0 m0) a : g)
    CtxConsL0Var ::
        DCtxOk g ->
        DCtxOk (MkDCtxEntry (MkDelta r0 ModeL) DType0 : g)

{- | Rank-1 predicative logical type bodies (either a small @L0@ type in
'DType0' or nested 'DAllL0' binders over @DType0@).
-}
data DIsPolyBody (g :: DCtx) (m :: Mode) (b :: DTm) where
    PolyBase :: DHasType g m b DType0 -> DIsPolyBody g m b
    PolyAll ::
        DIsPolyBody (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g) m b ->
        DIsPolyBody g m (DAllL0 b)

{- | Valid value-type classifier at mode @m@ (used for 'DCtxOk', 'T_Abs',
'T_Conv', and 'T_PiP' without silent subtyping inside 'DHasType').
-}
data DIsTypeAt (g :: DCtx) (m :: Mode) (a :: DTm) where
    IsTyPoly :: DIsPolyBody g m a -> DIsTypeAt g m a
    IsTyProg :: DHasType g ModeP a DType -> DIsTypeAt g ModeP a

-- | Valid domain type of a small ('DType0') dependent function type.
data DIsDomL0 (g :: DCtx) (m0 :: Mode) (a :: DTm) where
    DomL0 :: DHasType g ModeL a DType0 -> DIsDomL0 g ModeL a
    DomP :: DIsTypeAt g ModeP a -> DIsDomL0 g ModeP a

-- | Syntax-directed System DE typing judgment @g |- m a : ty@.
data DHasType (g :: DCtx) (m :: Mode) (a :: DTm) (ty :: DTm) where
    T_Var ::
        forall g m ty m0.
        foreach (x :: Nat) ->
        ModeLe m0 m ->
        DCtxOk g ->
        LookupDCtx g x (MkDelta RRel m0) ty ->
        DHasType g m (DVar x) ty
    T_TypeP :: DCtxOk g -> DHasType g ModeP DType DType
    T_Type0 :: DCtxOk g -> DHasType g m DType0 DType1
    T_Void :: DCtxOk g -> DHasType g m DVoid DType0
    T_Nat :: DCtxOk g -> DHasType g m DNat DType0
    T_Tree :: DCtxOk g -> DHasType g m DTree DType0
    T_Eq ::
        forall g m a b ty.
        foreach (m0 :: Mode) ->
        DHasType g m0 a ty ->
        DHasType g m0 b ty ->
        DHasType g m (DEq m0 a b) DType0
    T_PiL0 ::
        forall g m b.
        foreach (r0 :: Rel) (m0 :: Mode) (a :: DTm) ->
        DIsDomL0 g m0 a ->
        DHasType (MkDCtxEntry (MkDelta RRel m0) a : g) m b DType0 ->
        DHasType g m (DPi (MkDelta r0 m0) a b) DType0
    T_PiP ::
        forall g b.
        foreach (r0 :: Rel) (m0 :: Mode) (a :: DTm) ->
        DIsTypeAt g m0 a ->
        DHasType (MkDCtxEntry (MkDelta RRel m0) a : g) ModeP b DType ->
        DHasType g ModeP (DPi (MkDelta r0 m0) a b) DType
    T_Abs ::
        forall g m bTy body.
        foreach (r0 :: Rel) (m0 :: Mode) (a :: DTm) ->
        DIsTypeAt (meetCtxRel g) m (DPi (MkDelta r0 m0) a bTy) ->
        DHasType (MkDCtxEntry (MkDelta r0 m0) a : g) m body bTy ->
        DHasType g m (DAbs (MkDelta r0 m0) a body) (DPi (MkDelta r0 m0) a bTy)
    T_App ::
        forall g m f a.
        foreach (r0 :: Rel) (m0 :: Mode) (arg :: DTm) (bTy :: DTm) ->
        DHasType g m f (DPi (MkDelta r0 m0) a bTy) ->
        DCHasType g (MkDelta r0 m0) arg a ->
        DHasType g m (DApp f (MkDelta r0 m0) arg) (substDTm Zero arg bTy)
    T_AllL0 ::
        DIsPolyBody (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g) m b ->
        DHasType g m (DAllL0 b) DType1
    T_TLamL0 ::
        DIsPolyBody (MkDCtxEntry (MkDelta RRel ModeL) DType0 : meetCtxRel g) m bTy ->
        DHasType (MkDCtxEntry (MkDelta RIrrel ModeL) DType0 : g) m body bTy ->
        DHasType g m (DTLamL0 body) (DAllL0 bTy)
    T_TAppL0 ::
        forall g m f.
        foreach (tA :: DTm) (bTy :: DTm) ->
        DHasType g m f (DAllL0 bTy) ->
        DHasType (meetCtxRel g) ModeL tA DType0 ->
        DHasType g m (DTAppL0 f tA) (substDTm Zero tA bTy)
    T_Reify ::
        forall g m a b co.
        foreach (m0 :: Mode) ->
        DIsTypeAt (meetCtxRel g) m (DEq m0 a b) ->
        DDefEq g [] m0 co a b ->
        DHasType g m (DReify m0 co) (DEq m0 a b)
    T_Conv ::
        DHasType g m a ty1 ->
        DIsTypeAt (meetCtxRel g) m ty2 ->
        DDefEq (meetCtxRel g) [] m co ty1 ty2 ->
        DHasType g m (DConv a co) ty2
    T_Zero :: DCtxOk g -> DHasType g m DZero DNat
    T_Succ :: DHasType g m a DNat -> DHasType g m (DSucc a) DNat
    T_Ind ::
        forall g m a2 a3.
        foreach (a1 :: DTm) (motBody :: DTm) ->
        ModeLe ModeL m ->
        DHasType (MkDCtxEntry (MkDelta RRel ModeL) DNat : meetCtxRel g) ModeL motBody DType0 ->
        DHasType g ModeL a1 DNat ->
        DHasType g ModeL a2 (substDTm Zero DZero motBody) ->
        DHasType (MkDCtxEntry (MkDelta RRel ModeL) DNat : g) ModeL a3 (DPi (MkDelta RRel ModeL) motBody (NatStepCod motBody)) ->
        DHasType g m (DInd a1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) (substDTm Zero a1 motBody)
    T_Leaf :: DCtxOk g -> DHasType g m DLeaf DTree
    T_Fork :: DHasType g m l DTree -> DHasType g m r DTree -> DHasType g m (DFork l r) DTree
    T_TreeInd ::
        forall g m b step.
        foreach (t :: DTm) (motBody :: DTm) ->
        ModeLe ModeL m ->
        DHasType (MkDCtxEntry (MkDelta RRel ModeL) DTree : meetCtxRel g) ModeL motBody DType0 ->
        DHasType g ModeL t DTree ->
        DHasType g ModeL b (substDTm Zero DLeaf motBody) ->
        DHasType
            (MkDCtxEntry (MkDelta RRel ModeL) DTree : MkDCtxEntry (MkDelta RRel ModeL) DTree : g)
            ModeL
            step
            (treeStepTy motBody) ->
        DHasType g m (DTreeInd t b step (DPi (MkDelta RRel ModeL) DTree motBody)) (substDTm Zero t motBody)

-- | Relevance-guarded argument typing @g |-- (r, m) a : ty@.
data DCHasType (g :: DCtx) (d :: Delta) (a :: DTm) (ty :: DTm) where
    CT_Rel :: DHasType g m a ty -> DCHasType g (MkDelta RRel m) a ty
    CT_Irrel :: DHasType (meetCtxRel g) m a ty -> DCHasType g (MkDelta RIrrel m) a ty

-- | Scoped definitional equality @g; g0 |- m co : a ~# b@ (ICFP 2023, Figure 4).
data DDefEq (g :: DCtx) (g0 :: DCtx) (m :: Mode) (co :: DCo) (a :: DTm) (b :: DTm) where
    E_Reflect ::
        forall g m m0 ty.
        foreach (g0 :: DCtx) (a0 :: DTm) (a :: DTm) (b :: DTm) ->
        ModeLe m0 m ->
        DCtxOk (appCtx g0 g) ->
        DHasType g ModeL a0 (DEq m0 a b) ->
        DHasType g m a ty ->
        DHasType g m b ty ->
        DDefEq g g0 m (DCoReflect (shiftDTmN (lenCtx g0) Zero a0)) (shiftDTmN (lenCtx g0) Zero a) (shiftDTmN (lenCtx g0) Zero b)
    E_Refl ::
        DHasType (appCtx g0 g) m a ty ->
        DDefEq g g0 m (DCoRefl a) a a
    E_Sym ::
        DDefEq g g0 m co b a ->
        DDefEq g g0 m (DCoSym co) a b
    E_Trans ::
        DDefEq g g0 m co1 a mid ->
        DDefEq g g0 m co2 mid b ->
        DDefEq g g0 m (DCoTrans co1 co2) a b
    E_Red ::
        DABeta (appCtx g0 g) m a b ->
        DHasType (appCtx g0 g) m b ty ->
        DDefEq g g0 m (DCoRed a b) a b
    E_ConvCong ::
        DDefEq g g0 m co a1 a2 ->
        DHasType (appCtx g0 g) m (DConv a1 g1) ty ->
        DHasType (appCtx g0 g) m (DConv a2 g2) ty ->
        DDefEq g g0 m (DCoConvCong co g1 g2) (DConv a1 g1) (DConv a2 g2)
    E_EqCong ::
        forall g g0 m a1 a2 b1 b2 g1 g2.
        foreach (m0 :: Mode) ->
        DDefEq g g0 m0 g1 a1 a2 ->
        DDefEq g g0 m0 g2 b1 b2 ->
        DHasType (appCtx g0 g) m (DEq m0 a1 b1) DType0 ->
        DDefEq g g0 m (DCoEqCong m0 g1 g2) (DEq m0 a1 b1) (DEq m0 a2 b2)
    E_ReifyCong ::
        forall g g0 m a b g1 g2.
        foreach (m0 :: Mode) ->
        DCtxOk (appCtx g0 g) ->
        DDefEq (appCtx g0 g) [] m0 g1 a b ->
        DDefEq (appCtx g0 g) [] m0 g2 a b ->
        DDefEq g g0 m (DCoReifyCong m0 g1 g2) (DReify m0 g1) (DReify m0 g2)
    E_PiCong ::
        forall g g0 m a2 b1 g2.
        foreach (r0 :: Rel) (m0 :: Mode) (g1 :: DCo) (a1 :: DTm) (b2 :: DTm) ->
        DDefEq g g0 m0 g1 a1 a2 ->
        DDefEq g (MkDCtxEntry (MkDelta RRel m0) a1 : g0) m g2 b1 b2 ->
        DIsTypeAt (appCtx g0 g) m (DPi (MkDelta r0 m0) a1 b1) ->
        DIsTypeAt (appCtx g0 g) m (DPi (MkDelta r0 m0) a1 b2) ->
        DDefEq
            g
            g0
            m
            (DCoPiCong (MkDelta r0 m0) g1 g2)
            (DPi (MkDelta r0 m0) a1 b1)
            (DPi (MkDelta r0 m0) a2 (RebindCast g1 b2))
    E_AbsCong ::
        forall g g0 m a1 a2 g2 resTy.
        foreach (r0 :: Rel) (m0 :: Mode) (ty :: DTm) ->
        DIsTypeAt (meetCtxRel (appCtx g0 g)) m0 ty ->
        DDefEq g (MkDCtxEntry (MkDelta r0 m0) ty : g0) m g2 a1 a2 ->
        DHasType (appCtx g0 g) m (DAbs (MkDelta r0 m0) ty a2) resTy ->
        DDefEq g g0 m (DCoAbsCong (MkDelta r0 m0) ty g2) (DAbs (MkDelta r0 m0) ty a1) (DAbs (MkDelta r0 m0) ty a2)
    E_AppCong ::
        forall g g0 m a1 a2 b1 b2 g1 g2 g3 ty1 ty2.
        foreach (m0 :: Mode) ->
        DDefEq g g0 m g1 a1 a2 ->
        DDefEq g g0 m0 g2 b1 b2 ->
        DHasType (appCtx g0 g) m (DApp a1 (MkDelta RRel m0) b1) ty1 ->
        DHasType (appCtx g0 g) m (DApp a2 (MkDelta RRel m0) b2) ty2 ->
        DDefEq (meetCtxRel (appCtx g0 g)) [] m g3 ty1 ty2 ->
        DDefEq g g0 m (DCoAppCong g1 m0 g2 g3) (DConv (DApp a1 (MkDelta RRel m0) b1) g3) (DApp a2 (MkDelta RRel m0) b2)
    E_AppCongIrrel ::
        forall g g0 m a1 a2 b1 b2 g1 g3 tyA ty1 ty2.
        foreach (m0 :: Mode) ->
        DDefEq g g0 m g1 a1 a2 ->
        DHasType (meetCtxRel (appCtx g0 g)) m0 b1 tyA ->
        DHasType (meetCtxRel (appCtx g0 g)) m0 b2 tyA ->
        DHasType (appCtx g0 g) m (DApp a1 (MkDelta RIrrel m0) b1) ty1 ->
        DHasType (appCtx g0 g) m (DApp a2 (MkDelta RIrrel m0) b2) ty2 ->
        DDefEq (meetCtxRel (appCtx g0 g)) [] m g3 ty1 ty2 ->
        DDefEq
            g
            g0
            m
            (DCoAppCongIrrel g1 m0 b1 b2 g3)
            (DConv (DApp a1 (MkDelta RIrrel m0) b1) g3)
            (DApp a2 (MkDelta RIrrel m0) b2)
    E_AllL0Cong ::
        DDefEq g (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g0) m co b1 b2 ->
        DIsPolyBody (MkDCtxEntry (MkDelta RRel ModeL) DType0 : appCtx g0 g) m b1 ->
        DIsPolyBody (MkDCtxEntry (MkDelta RRel ModeL) DType0 : appCtx g0 g) m b2 ->
        DDefEq g g0 m (DCoAllL0Cong co) (DAllL0 b1) (DAllL0 b2)
    E_TLamL0Cong ::
        DDefEq g (MkDCtxEntry (MkDelta RIrrel ModeL) DType0 : g0) m co b1 b2 ->
        DHasType (appCtx g0 g) m (DTLamL0 b2) resTy ->
        DDefEq g g0 m (DCoTLamL0Cong co) (DTLamL0 b1) (DTLamL0 b2)
    E_TAppL0Cong ::
        DDefEq g g0 m g1 f1 f2 ->
        DHasType (meetCtxRel (appCtx g0 g)) ModeL a1 DType0 ->
        DHasType (meetCtxRel (appCtx g0 g)) ModeL a2 DType0 ->
        DHasType (appCtx g0 g) m (DTAppL0 f1 a1) ty1 ->
        DHasType (appCtx g0 g) m (DTAppL0 f2 a2) ty2 ->
        DDefEq (meetCtxRel (appCtx g0 g)) [] m g3 ty1 ty2 ->
        DDefEq g g0 m (DCoTAppL0Cong g1 a1 a2 g3) (DConv (DTAppL0 f1 a1) g3) (DTAppL0 f2 a2)
    E_PiFst ::
        forall g g0 m1 a1 a2 r0 m_dom b1 b2 co.
        foreach (m0 :: Mode) ->
        ModeLe m_dom m1 ->
        DDefEq g g0 m0 co (DPi (MkDelta r0 m_dom) a1 b1) (DPi (MkDelta r0 m_dom) a2 b2) ->
        DDefEq g g0 m1 (DCoPiFst m0 co) a1 a2
    E_PiSnd ::
        forall g g0 m m1 r1 ty1 ty2 co g1.
        foreach (m0 :: Mode) (a1 :: DTm) (a2 :: DTm) (b1 :: DTm) (b2 :: DTm) (g2 :: DCo) ->
        ModeLe m0 m ->
        DDefEq g g0 m0 co (DPi (MkDelta r1 m1) ty1 b1) (DPi (MkDelta r1 m1) ty2 b2) ->
        DDefEq g g0 m1 g1 a1 a2 ->
        DHasType (appCtx g0 g) m1 a2 ty2 ->
        DDefEq (appCtx g0 g) [] m1 g2 ty2 ty1 ->
        DHasType (appCtx g0 g) m1 (DConv a1 g2) ty1 ->
        DDefEq g g0 m (DCoPiSnd co m0 g1 g2) (substDTm Zero (DConv a1 g2) b1) (substDTm Zero a2 b2)
    E_AllL0Inst ::
        forall g g0 m co.
        foreach (a :: DTm) (b1 :: DTm) (b2 :: DTm) ->
        DDefEq g g0 m co (DAllL0 b1) (DAllL0 b2) ->
        DHasType (appCtx g0 g) ModeL a DType0 ->
        DDefEq g g0 m (DCoAllL0Inst co a) (substDTm Zero a b1) (substDTm Zero a b2)
    E_SuccCong ::
        DDefEq g g0 m co a b ->
        DHasType (appCtx g0 g) m a DNat ->
        DDefEq g g0 m (DCoSuccCong co) (DSucc a) (DSucc b)
    E_IndCong ::
        DDefEq g g0 ModeL g1 a1 b1 ->
        DDefEq g g0 ModeL g2 a2 b2 ->
        DDefEq g (MkDCtxEntry (MkDelta RRel ModeL) DNat : g0) ModeL g3 a3 b3 ->
        DHasType (appCtx g0 g) m (DInd a1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) ty1 ->
        DHasType (appCtx g0 g) m (DInd b1 b2 b3 (DPi (MkDelta RRel ModeL) DNat motBody)) ty2 ->
        DDefEq (meetCtxRel (appCtx g0 g)) [] m g4 ty1 ty2 ->
        DDefEq
            g
            g0
            m
            (DCoIndCong g1 g2 g3 (DPi (MkDelta RRel ModeL) DNat motBody) g4)
            (DConv (DInd a1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) g4)
            (DInd b1 b2 b3 (DPi (MkDelta RRel ModeL) DNat motBody))
    E_ForkCong ::
        DDefEq g g0 m g1 l1 l2 ->
        DDefEq g g0 m g2 r1 r2 ->
        DHasType (appCtx g0 g) m l1 DTree ->
        DHasType (appCtx g0 g) m r1 DTree ->
        DDefEq g g0 m (DCoForkCong g1 g2) (DFork l1 r1) (DFork l2 r2)
    E_TreeIndCong ::
        DDefEq g g0 ModeL g1 t1 t2 ->
        DDefEq g g0 ModeL g2 b1 b2 ->
        DDefEq g (MkDCtxEntry (MkDelta RRel ModeL) DTree : MkDCtxEntry (MkDelta RRel ModeL) DTree : g0) ModeL g3 s1 s2 ->
        DHasType (appCtx g0 g) m (DTreeInd t1 b1 s1 (DPi (MkDelta RRel ModeL) DTree motBody)) ty1 ->
        DHasType (appCtx g0 g) m (DTreeInd t2 b2 s2 (DPi (MkDelta RRel ModeL) DTree motBody)) ty2 ->
        DDefEq (meetCtxRel (appCtx g0 g)) [] m g4 ty1 ty2 ->
        DDefEq
            g
            g0
            m
            (DCoTreeIndCong g1 g2 g3 (DPi (MkDelta RRel ModeL) DTree motBody) g4)
            (DConv (DTreeInd t1 b1 s1 (DPi (MkDelta RRel ModeL) DTree motBody)) g4)
            (DTreeInd t2 b2 s2 (DPi (MkDelta RRel ModeL) DTree motBody))

-- | Primitive typed beta and coercion reductions @g |- m a > b@ (ICFP 2023, Figure 5).
data DABeta (g :: DCtx) (m :: Mode) (a :: DTm) (b :: DTm) where
    AB_ConvRefl ::
        DHasType g m (DConv a co) ty ->
        DDefEq (meetCtxRel g) [] m co tyA tyA ->
        DABeta g m (DConv a co) a
    AB_AppAbs ::
        forall g m d ty ty0.
        foreach (arg :: DTm) (body :: DTm) ->
        DHasType g m (DApp (DAbs d ty body) d arg) ty0 ->
        DABeta g m (DApp (DAbs d ty body) d arg) (substDTm Zero arg body)
    AB_TAppL0Beta ::
        forall g m ty0.
        foreach (tA :: DTm) (body :: DTm) ->
        DHasType g m (DTAppL0 (DTLamL0 body) tA) ty0 ->
        DABeta g m (DTAppL0 (DTLamL0 body) tA) (substDTm Zero tA body)
    AB_Combine ::
        DHasType g m (DConv (DConv a g1) g2) ty ->
        DABeta g m (DConv (DConv a g1) g2) (DConv a (DCoTrans g1 g2))
    AB_AbsPush ::
        forall g m ty.
        foreach (r0 :: Rel) (m_dom :: Mode) (m0 :: Mode) (co :: DCo) (ty1 :: DTm) (ty2 :: DTm) (b1 :: DTm) (b2 :: DTm) (a1 :: DTm) ->
        DHasType g m (DConv (DAbs (MkDelta r0 m_dom) ty1 a1) co) ty ->
        ModeLe m0 m ->
        DDefEq (meetCtxRel g) [] m0 co (DPi (MkDelta r0 m_dom) ty1 b1) (DPi (MkDelta r0 m_dom) ty2 b2) ->
        DABeta
            g
            m
            (DConv (DAbs (MkDelta r0 m_dom) ty1 a1) co)
            (DAbs (MkDelta r0 m_dom) ty2 (DConv (RebindCast (DCoPiFst m0 co) a1) (rebindCo co m0 (DCoPiFst m0 co))))
    AB_TLamL0Push ::
        forall g m m0 b1 ty.
        foreach (co :: DCo) (ty1 :: DTm) (ty2 :: DTm) ->
        DHasType g m (DConv (DTLamL0 b1) co) ty ->
        ModeLe m0 m ->
        DDefEq (meetCtxRel g) [] m0 co (DAllL0 ty1) (DAllL0 ty2) ->
        DABeta
            g
            m
            (DConv (DTLamL0 b1) co)
            (DTLamL0 (DConv b1 (DCoAllL0Inst (shiftDCo Zero co) (DVar Zero))))
    AB_IndZero ::
        DHasType g m (DInd DZero a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) ty ->
        DABeta g m (DInd DZero a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) a2
    AB_IndSucc ::
        forall g m motBody ty.
        foreach (n :: DTm) (a2 :: DTm) (a3 :: DTm) ->
        DHasType g m (DInd (DSucc n) a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) ty ->
        DABeta
            g
            m
            (DInd (DSucc n) a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody))
            (DApp (substDTm Zero n a3) (MkDelta RRel ModeL) (DInd n a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)))
    AB_TreeIndLeaf ::
        DHasType g m (DTreeInd DLeaf b step (DPi (MkDelta RRel ModeL) DTree motBody)) ty ->
        DABeta g m (DTreeInd DLeaf b step (DPi (MkDelta RRel ModeL) DTree motBody)) b
    AB_TreeIndFork ::
        forall g m motBody ty.
        foreach (l :: DTm) (r :: DTm) (b :: DTm) (step :: DTm) ->
        DHasType g m (DTreeInd (DFork l r) b step (DPi (MkDelta RRel ModeL) DTree motBody)) ty ->
        DABeta
            g
            m
            (DTreeInd (DFork l r) b step (DPi (MkDelta RRel ModeL) DTree motBody))
            ( DApp
                ( DApp
                    (substDTm2 l r step)
                    (MkDelta RRel ModeL)
                    (DTreeInd l b step (DPi (MkDelta RRel ModeL) DTree motBody))
                )
                (MkDelta RRel ModeL)
                (DTreeInd r b step (DPi (MkDelta RRel ModeL) DTree motBody))
            )

-- | Lazy WHNF values of System DE.
data DValue (v :: DTm) where
    V_Type :: DValue DType
    V_Type0 :: DValue DType0
    V_Type1 :: DValue DType1
    V_Void :: DValue DVoid
    V_Nat :: DValue DNat
    V_Tree :: DValue DTree
    V_Pi :: DValue (DPi d a b)
    V_AllL0 :: DValue (DAllL0 b)
    V_Eq :: DValue (DEq m a b)
    V_Abs :: DValue (DAbs d a b)
    V_TLamL0 :: DValue (DTLamL0 b)
    V_Reify :: DValue (DReify m g)
    V_Zero :: DValue DZero
    V_Succ :: DValue (DSucc a)
    V_Leaf :: DValue DLeaf
    V_Fork :: DValue (DFork l r)

-- | Coercion-wrapped WHNF values (@CoValue@ in @lp.ott@).
data DCoValue (v :: DTm) where
    CV_Val :: DValue v -> DCoValue v
    CV_Cast :: DCoValue v -> DCoValue (DConv v co)

-- | Single-step coercion reduction @g |- m a >c> b@ (erases to zero runtime steps).
data DCoStep (g :: DCtx) (m :: Mode) (a :: DTm) (b :: DTm) where
    CR_ConvRefl ::
        DDefEq (meetCtxRel g) [] m co ty ty ->
        DCoStep g m (DConv a co) a
    CR_Combine ::
        DCoStep g m (DConv (DConv a g1) g2) (DConv a (DCoTrans g1 g2))
    CR_AbsPush ::
        forall g m ty.
        foreach (r0 :: Rel) (m_dom :: Mode) (m0 :: Mode) (co :: DCo) (ty1 :: DTm) (ty2 :: DTm) (b1 :: DTm) (b2 :: DTm) (a1 :: DTm) ->
        DHasType g m (DConv (DAbs (MkDelta r0 m_dom) ty1 a1) co) ty ->
        ModeLe m0 m ->
        DDefEq (meetCtxRel g) [] m0 co (DPi (MkDelta r0 m_dom) ty1 b1) (DPi (MkDelta r0 m_dom) ty2 b2) ->
        DCoStep
            g
            m
            (DConv (DAbs (MkDelta r0 m_dom) ty1 a1) co)
            (DAbs (MkDelta r0 m_dom) ty2 (DConv (RebindCast (DCoPiFst m0 co) a1) (rebindCo co m0 (DCoPiFst m0 co))))
    CR_TLamL0Push ::
        forall g m m0 b1 ty.
        foreach (co :: DCo) (ty1 :: DTm) (ty2 :: DTm) ->
        DHasType g m (DConv (DTLamL0 b1) co) ty ->
        ModeLe m0 m ->
        DDefEq (meetCtxRel g) [] m0 co (DAllL0 ty1) (DAllL0 ty2) ->
        DCoStep
            g
            m
            (DConv (DTLamL0 b1) co)
            (DTLamL0 (DConv b1 (DCoAllL0Inst (shiftDCo Zero co) (DVar Zero))))
    CR_ConvCong ::
        DCoStep g m a b ->
        DCoStep g m (DConv a co) (DConv b co)

-- | Multi-step coercion reduction @g |- m a >c>* b@.
data DCoSteps (g :: DCtx) (m :: Mode) (a :: DTm) (b :: DTm) where
    CRs_Refl :: DCoSteps g m a a
    CRs_Step :: forall g m a c. foreach (b :: DTm) -> DCoStep g m a b -> DCoSteps g m b c -> DCoSteps g m a c

-- | Call-by-name head reduction @g |- m a ~> b@ (ICFP 2023, Figure 5, plus 'DAllL0' and 'DTree').
data DRed (g :: DCtx) (m :: Mode) (a :: DTm) (b :: DTm) where
    R_AppAbs ::
        forall g m f ty.
        foreach (r :: Rel) (m0 :: Mode) (arg :: DTm) (body :: DTm) ->
        DCoValue f ->
        DCoSteps g m f (DAbs (MkDelta r m0) ty body) ->
        DRed g m (DApp f (MkDelta r m0) arg) (substDTm Zero arg body)
    R_App ::
        DRed g m f f' ->
        DRed g m (DApp f d arg) (DApp f' d arg)
    R_TAppL0Beta ::
        forall g m f.
        foreach (tA :: DTm) (body :: DTm) ->
        DCoValue f ->
        DCoSteps g m f (DTLamL0 body) ->
        DRed g m (DTAppL0 f tA) (substDTm Zero tA body)
    R_TAppL0 ::
        DRed g m f f' ->
        DRed g m (DTAppL0 f tA) (DTAppL0 f' tA)
    R_Conv ::
        DRed g m a a' ->
        DRed g m (DConv a co) (DConv a' co)
    R_IndZero ::
        DCoValue a1 ->
        DCoSteps g ModeL a1 DZero ->
        DHasType g m (DInd a1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) ty0 ->
        DHasType g m (DInd DZero a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) ty1 ->
        DDefEq (meetCtxRel g) [] m co ty1 ty0 ->
        DRed g m (DInd a1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) (DConv a2 co)
    R_IndSucc ::
        forall g m a1 motBody ty0 ty1 co.
        foreach (n :: DTm) (a2 :: DTm) (a3 :: DTm) ->
        DCoValue a1 ->
        DCoSteps g ModeL a1 (DSucc n) ->
        DHasType g m (DInd a1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) ty0 ->
        DHasType g m (DInd (DSucc n) a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) ty1 ->
        DDefEq (meetCtxRel g) [] m co ty1 ty0 ->
        DRed
            g
            m
            (DInd a1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody))
            (DConv (DApp (substDTm Zero n a3) (MkDelta RRel ModeL) (DInd n a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody))) co)
    R_Ind ::
        DRed g ModeL a1 b1 ->
        DHasType g m (DInd a1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) ty0 ->
        DHasType g m (DInd b1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) ty1 ->
        DDefEq (meetCtxRel g) [] m co ty1 ty0 ->
        DRed g m (DInd a1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) (DConv (DInd b1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) co)
    R_TreeIndLeaf ::
        DCoValue t ->
        DCoSteps g ModeL t DLeaf ->
        DHasType g m (DTreeInd t b step (DPi (MkDelta RRel ModeL) DTree motBody)) ty0 ->
        DHasType g m (DTreeInd DLeaf b step (DPi (MkDelta RRel ModeL) DTree motBody)) ty1 ->
        DDefEq (meetCtxRel g) [] m co ty1 ty0 ->
        DRed g m (DTreeInd t b step (DPi (MkDelta RRel ModeL) DTree motBody)) (DConv b co)
    R_TreeIndFork ::
        forall g m t motBody ty0 ty1 co.
        foreach (l :: DTm) (r :: DTm) (b :: DTm) (step :: DTm) ->
        DCoValue t ->
        DCoSteps g ModeL t (DFork l r) ->
        DHasType g m (DTreeInd t b step (DPi (MkDelta RRel ModeL) DTree motBody)) ty0 ->
        DHasType g m (DTreeInd (DFork l r) b step (DPi (MkDelta RRel ModeL) DTree motBody)) ty1 ->
        DDefEq (meetCtxRel g) [] m co ty1 ty0 ->
        DRed
            g
            m
            (DTreeInd t b step (DPi (MkDelta RRel ModeL) DTree motBody))
            ( DConv
                ( DApp
                    ( DApp
                        (substDTm2 l r step)
                        (MkDelta RRel ModeL)
                        (DTreeInd l b step (DPi (MkDelta RRel ModeL) DTree motBody))
                    )
                    (MkDelta RRel ModeL)
                    (DTreeInd r b step (DPi (MkDelta RRel ModeL) DTree motBody))
                )
                co
            )
    R_TreeInd ::
        DRed g ModeL t t' ->
        DHasType g m (DTreeInd t b step (DPi (MkDelta RRel ModeL) DTree motBody)) ty0 ->
        DHasType g m (DTreeInd t' b step (DPi (MkDelta RRel ModeL) DTree motBody)) ty1 ->
        DDefEq (meetCtxRel g) [] m co ty1 ty0 ->
        DRed
            g
            m
            (DTreeInd t b step (DPi (MkDelta RRel ModeL) DTree motBody))
            (DConv (DTreeInd t' b step (DPi (MkDelta RRel ModeL) DTree motBody)) co)

-- | Multi-step call-by-name head reduction @g |- m a ~>* b@.
data DReds (g :: DCtx) (m :: Mode) (a :: DTm) (b :: DTm) where
    Rs_Refl :: DReds g m a a
    Rs_Step :: forall g m a c. foreach (b :: DTm) -> DRed g m a b -> DReds g m b c -> DReds g m a c

-- | Transitivity of multi-step coercion reduction.
coRedsTrans :: DCoSteps g m a b -> DCoSteps g m b c -> DCoSteps g m a c
coRedsTrans CRs_Refl q = q
coRedsTrans (CRs_Step mid p rest) q = CRs_Step mid p (coRedsTrans rest q)

-- | Transitivity of multi-step head reduction.
redsTrans :: DReds g m a b -> DReds g m b c -> DReds g m a c
redsTrans Rs_Refl q = q
redsTrans (Rs_Step mid p rest) q = Rs_Step mid p (redsTrans rest q)

--------------------------------------------------------------------------------
-- Context extraction, uniqueness, parallel grading, and Variant A special forms
--------------------------------------------------------------------------------

-- | Every typing derivation implies its context is well-formed.
typingCtxOk :: DHasType g m a ty -> DCtxOk g
typingCtxOk (T_Var _ _ ok _) = ok
typingCtxOk (T_TypeP ok) = ok
typingCtxOk (T_Type0 ok) = ok
typingCtxOk (T_Void ok) = ok
typingCtxOk (T_Nat ok) = ok
typingCtxOk (T_Tree ok) = ok
typingCtxOk (T_Eq _ d _) = typingCtxOk d
typingCtxOk (T_PiL0 _ _ _ _ d) = case typingCtxOk d of
    CtxCons ok _ -> ok
    CtxConsL0Var ok -> ok
typingCtxOk (T_PiP _ _ _ _ d) = case typingCtxOk d of
    CtxCons ok _ -> ok
    CtxConsL0Var ok -> ok
typingCtxOk (T_Abs _ _ _ _ d) = case typingCtxOk d of
    CtxCons ok _ -> ok
    CtxConsL0Var ok -> ok
typingCtxOk (T_App _ _ _ _ d _) = typingCtxOk d
typingCtxOk (T_AllL0 d) = case polyBodyCtxOk d of
    CtxCons ok _ -> ok
    CtxConsL0Var ok -> ok
typingCtxOk (T_TLamL0 _ d) = case typingCtxOk d of
    CtxCons ok _ -> ok
    CtxConsL0Var ok -> ok
typingCtxOk (T_TAppL0 _ _ d _) = typingCtxOk d
typingCtxOk (T_Reify _ _ d) = defEqCtxOk d
typingCtxOk (T_Conv d _ _) = typingCtxOk d
typingCtxOk (T_Zero ok) = ok
typingCtxOk (T_Succ d) = typingCtxOk d
typingCtxOk (T_Ind _ _ _ _ d _ _) = typingCtxOk d
typingCtxOk (T_Leaf ok) = ok
typingCtxOk (T_Fork d _) = typingCtxOk d
typingCtxOk (T_TreeInd _ _ _ _ d _ _) = typingCtxOk d

polyBodyCtxOk :: DIsPolyBody g m b -> DCtxOk g
polyBodyCtxOk (PolyBase d) = typingCtxOk d
polyBodyCtxOk (PolyAll d) = case polyBodyCtxOk d of
    CtxCons ok _ -> ok
    CtxConsL0Var ok -> ok

-- | Every definitional equality derivation implies @appCtx g0 g@ is well-formed.
defEqCtxOk :: DDefEq g g0 m co a b -> DCtxOk (appCtx g0 g)
defEqCtxOk (E_Reflect _ _ _ _ _ ok _ _ _) = ok
defEqCtxOk (E_Refl d) = typingCtxOk d
defEqCtxOk (E_Sym d) = defEqCtxOk d
defEqCtxOk (E_Trans d _) = defEqCtxOk d
defEqCtxOk (E_Red _ d) = typingCtxOk d
defEqCtxOk (E_ConvCong d _ _) = defEqCtxOk d
defEqCtxOk (E_EqCong _ _ _ d) = typingCtxOk d
defEqCtxOk (E_ReifyCong _ ok _ _) = ok
defEqCtxOk (E_PiCong _ _ _ _ _ d _ _ _) = defEqCtxOk d
defEqCtxOk (E_AbsCong _ _ _ _ _ d) = typingCtxOk d
defEqCtxOk (E_AppCong _ d _ _ _ _) = defEqCtxOk d
defEqCtxOk (E_AppCongIrrel _ d _ _ _ _ _) = defEqCtxOk d
defEqCtxOk (E_AllL0Cong d _ _) = case defEqCtxOk d of
    CtxCons ok _ -> ok
    CtxConsL0Var ok -> ok
defEqCtxOk (E_TLamL0Cong _ d) = typingCtxOk d
defEqCtxOk (E_TAppL0Cong d _ _ _ _ _) = defEqCtxOk d
defEqCtxOk (E_PiFst _ _ d) = defEqCtxOk d
defEqCtxOk (E_PiSnd _ _ _ _ _ _ _ d _ _ _ _) = defEqCtxOk d
defEqCtxOk (E_AllL0Inst _ _ _ d _) = defEqCtxOk d
defEqCtxOk (E_SuccCong d _) = defEqCtxOk d
defEqCtxOk (E_IndCong d _ _ _ _ _) = defEqCtxOk d
defEqCtxOk (E_ForkCong d _ _ _) = defEqCtxOk d
defEqCtxOk (E_TreeIndCong d _ _ _ _ _) = defEqCtxOk d

-- | Resurrecting a well-formed context yields a well-formed context.
ctxOkMeetRel :: foreach (g :: DCtx) -> DCtxOk g -> DCtxOk (meetCtxRel g)
ctxOkMeetRel [] CtxNil = CtxNil
ctxOkMeetRel (MkDCtxEntry (MkDelta _ _) _ : g) (CtxCons ok ty) =
    case meetCtxRelIdem g of
        Refl -> CtxCons (ctxOkMeetRel g ok) ty
ctxOkMeetRel (MkDCtxEntry (MkDelta _ _) _ : g) (CtxConsL0Var ok) =
    CtxConsL0Var (ctxOkMeetRel g ok)

-- | Every term has a strictly unique syntactic type under 'DHasType'.
typingUnique :: DHasType g m1 a ty1 -> DHasType g m2 a ty2 -> ty1 :~: ty2
typingUnique (T_Var _ _ _ lk1) (T_Var _ _ _ lk2) = case lookupDCtxUnique lk1 lk2 of
    (_, Refl) -> Refl
typingUnique (T_TypeP _) (T_TypeP _) = Refl
typingUnique (T_Type0 _) (T_Type0 _) = Refl
typingUnique (T_Void _) (T_Void _) = Refl
typingUnique (T_Nat _) (T_Nat _) = Refl
typingUnique (T_Tree _) (T_Tree _) = Refl
typingUnique (T_Eq _ _ _) (T_Eq _ _ _) = Refl
typingUnique (T_PiL0 _ _ _ _ _) (T_PiL0 _ _ _ _ _) = Refl
typingUnique (T_PiL0 _ _ _ _ d1) (T_PiP _ _ _ _ d2) = case typingUnique d1 d2 of {}
typingUnique (T_PiP _ _ _ _ d1) (T_PiL0 _ _ _ _ d2) = case typingUnique d1 d2 of {}
typingUnique (T_PiP _ _ _ _ _) (T_PiP _ _ _ _ _) = Refl
typingUnique (T_Abs _ _ _ _ d1) (T_Abs _ _ _ _ d2) = case typingUnique d1 d2 of Refl -> Refl
typingUnique (T_App _ _ _ _ f1 _) (T_App _ _ _ _ f2 _) = case typingUnique f1 f2 of Refl -> Refl
typingUnique (T_AllL0 _) (T_AllL0 _) = Refl
typingUnique (T_TLamL0 _ d1) (T_TLamL0 _ d2) = case typingUnique d1 d2 of Refl -> Refl
typingUnique (T_TAppL0 _ _ f1 _) (T_TAppL0 _ _ f2 _) = case typingUnique f1 f2 of Refl -> Refl
typingUnique (T_Reify _ _ g1) (T_Reify _ _ g2) = case defEqUnique g1 g2 of
    (Refl, Refl) -> Refl
typingUnique (T_Conv _ _ g1) (T_Conv _ _ g2) = case defEqUnique g1 g2 of
    (_, Refl) -> Refl
typingUnique (T_Zero _) (T_Zero _) = Refl
typingUnique (T_Succ _) (T_Succ _) = Refl
typingUnique (T_Ind _ _ _ _ _ _ _) (T_Ind _ _ _ _ _ _ _) = Refl
typingUnique (T_Leaf _) (T_Leaf _) = Refl
typingUnique (T_Fork _ _) (T_Fork _ _) = Refl
typingUnique (T_TreeInd _ _ _ _ _ _ _) (T_TreeInd _ _ _ _ _ _ _) = Refl

-- | Every coercion has strictly unique endpoints under 'DDefEq'.
defEqUnique :: DDefEq g g0 m1 co a1 b1 -> DDefEq g g0 m2 co a2 b2 -> Tuple2 (a1 :~: a2) (b1 :~: b2)
defEqUnique (E_Reflect g0 a01 _ _ _ _ d1 _ _) (E_Reflect _ a02 _ _ _ _ d2 _ _) =
    case shiftDTmNInj (lenCtx g0) Zero a01 a02 Refl of
        Refl -> case typingUnique d1 d2 of
            Refl -> (Refl, Refl)
defEqUnique (E_Refl _) (E_Refl _) = (Refl, Refl)
defEqUnique (E_Sym d1) (E_Sym d2) = case defEqUnique d1 d2 of (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_Trans d11 d12) (E_Trans d21 d22) = case defEqUnique d11 d21 of
    (Refl, _) -> case defEqUnique d12 d22 of
        (_, Refl) -> (Refl, Refl)
defEqUnique (E_Red _ _) (E_Red _ _) = (Refl, Refl)
defEqUnique (E_ConvCong d1 _ _) (E_ConvCong d2 _ _) = case defEqUnique d1 d2 of
    (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_EqCong _ d11 d12 _) (E_EqCong _ d21 d22 _) = case defEqUnique d11 d21 of
    (Refl, Refl) -> case defEqUnique d12 d22 of
        (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_ReifyCong _ _ _ _) (E_ReifyCong _ _ _ _) = (Refl, Refl)
defEqUnique (E_PiCong _ _ _ _ _ d11 d12 _ _) (E_PiCong _ _ _ _ _ d21 d22 _ _) = case defEqUnique d11 d21 of
    (Refl, Refl) -> case defEqUnique d12 d22 of
        (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_AbsCong _ _ _ _ d1 _) (E_AbsCong _ _ _ _ d2 _) = case defEqUnique d1 d2 of
    (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_AppCong _ d11 d12 _ _ _) (E_AppCong _ d21 d22 _ _ _) = case defEqUnique d11 d21 of
    (Refl, Refl) -> case defEqUnique d12 d22 of
        (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_AppCongIrrel _ d1 _ _ _ _ _) (E_AppCongIrrel _ d2 _ _ _ _ _) = case defEqUnique d1 d2 of
    (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_AllL0Cong d1 _ _) (E_AllL0Cong d2 _ _) = case defEqUnique d1 d2 of
    (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_TLamL0Cong d1 _) (E_TLamL0Cong d2 _) = case defEqUnique d1 d2 of
    (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_TAppL0Cong d1 _ _ _ _ _) (E_TAppL0Cong d2 _ _ _ _ _) = case defEqUnique d1 d2 of
    (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_PiFst _ _ d1) (E_PiFst _ _ d2) = case defEqUnique d1 d2 of
    (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_PiSnd _ _ _ _ _ _ _ d11 d12 _ _ _) (E_PiSnd _ _ _ _ _ _ _ d21 d22 _ _ _) = case defEqUnique d11 d21 of
    (Refl, Refl) -> case defEqUnique d12 d22 of
        (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_AllL0Inst _ _ _ d1 _) (E_AllL0Inst _ _ _ d2 _) = case defEqUnique d1 d2 of
    (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_SuccCong d1 _) (E_SuccCong d2 _) = case defEqUnique d1 d2 of
    (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_IndCong d11 d12 d13 _ _ _) (E_IndCong d21 d22 d23 _ _ _) = case defEqUnique d11 d21 of
    (Refl, Refl) -> case defEqUnique d12 d22 of
        (Refl, Refl) -> case defEqUnique d13 d23 of
            (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_ForkCong d11 d12 _ _) (E_ForkCong d21 d22 _ _) = case defEqUnique d11 d21 of
    (Refl, Refl) -> case defEqUnique d12 d22 of
        (Refl, Refl) -> (Refl, Refl)
defEqUnique (E_TreeIndCong d11 d12 d13 _ _ _) (E_TreeIndCong d21 d22 d23 _ _ _) = case defEqUnique d11 d21 of
    (Refl, Refl) -> case defEqUnique d12 d22 of
        (Refl, Refl) -> case defEqUnique d13 d23 of
            (Refl, Refl) -> (Refl, Refl)

-- | Every well-typed term is well-graded under mode-aware parallel reduction.
typingParGrade :: DHasType g m a ty -> DPar (eraseCtx g) a a
typingParGrade (T_Var x _ _ lk) = P_Var x (lookupDCtxToECtx lk)
typingParGrade (T_TypeP _) = P_Type
typingParGrade (T_Type0 _) = P_Type0
typingParGrade (T_Void _) = P_Void
typingParGrade (T_Nat _) = P_Nat
typingParGrade (T_Tree _) = P_Tree
typingParGrade (T_Eq m0 d1 d2) = P_Eq m0 (typingParGrade d1) (typingParGrade d2)
typingParGrade (T_PiL0 r0 m0 _ dom cod) = P_Pi (MkDelta r0 m0) (domL0ParGrade dom) (typingParGrade cod)
typingParGrade (T_PiP r0 m0 _ dom cod) = P_Pi (MkDelta r0 m0) (isTypeAtParGrade dom) (typingParGrade cod)
typingParGrade (T_Abs r0 m0 _ _ body) = P_Abs r0 m0 (typingParGrade body)
typingParGrade (T_App r0 m0 _ _ df dx) = P_AppCong r0 m0 (typingParGrade df) (cTypingParGrade dx)
typingParGrade (T_AllL0 d) = P_AllL0 (polyBodyParGrade d)
typingParGrade (T_TLamL0 _ body) = P_TLamL0 (typingParGrade body)
typingParGrade (T_TAppL0 _ _ df _) = P_TAppL0Cong (typingParGrade df)
typingParGrade (T_Reify m0 _ _) = P_Reify m0
typingParGrade (T_Conv d _ _) = P_ConvCong (typingParGrade d)
typingParGrade (T_Zero _) = P_Zero
typingParGrade (T_Succ d) = P_Succ (typingParGrade d)
typingParGrade (T_Ind _ _ _ _ d1 d2 d3) = P_IndCong (typingParGrade d1) (typingParGrade d2) (typingParGrade d3)
typingParGrade (T_Leaf _) = P_Leaf
typingParGrade (T_Fork d1 d2) = P_Fork (typingParGrade d1) (typingParGrade d2)
typingParGrade (T_TreeInd _ _ _ _ d1 d2 d3) = P_TreeIndCong (typingParGrade d1) (typingParGrade d2) (typingParGrade d3)

polyBodyParGrade :: DIsPolyBody g m b -> DPar (eraseCtx g) b b
polyBodyParGrade (PolyBase d) = typingParGrade d
polyBodyParGrade (PolyAll d) = P_AllL0 (polyBodyParGrade d)

isTypeAtParGrade :: DIsTypeAt g m a -> DPar (eraseCtx g) a a
isTypeAtParGrade (IsTyPoly d) = polyBodyParGrade d
isTypeAtParGrade (IsTyProg d) = typingParGrade d

domL0ParGrade :: DIsDomL0 g m0 a -> DPar (eraseCtx g) a a
domL0ParGrade (DomL0 d) = typingParGrade d
domL0ParGrade (DomP d) = isTypeAtParGrade d

-- | Guarded argument typing implies guarded parallel-reduction grading.
cTypingParGrade :: DCHasType g (MkDelta r m) a ty -> DCPar (eraseCtx g) r a a
cTypingParGrade (CT_Rel d) = CP_Rel (typingParGrade d)
cTypingParGrade (CT_Irrel _) = CP_Irrel

-- | Flag indicating whether a context entry binds a logical @L0@ type variable.
isType0Entry :: DCtxEntry -> Bool
isType0Entry (MkDCtxEntry (MkDelta _ ModeL) DType0) = True
isType0Entry _ = False

-- | Project a typing context to its boolean mask of @L0@ type-variable positions.
ctxTyMask :: DCtx -> List Bool
ctxTyMask [] = []
ctxTyMask (e : g) = isType0Entry e : ctxTyMask g

-- | Lookup of a boolean flag at position @x@ in a type-variable mask.
data LookupMask (ms :: List Bool) (x :: Nat) (b :: Bool) where
    LMHere :: LookupMask (b : ms) Zero b
    LMThere :: LookupMask ms x b -> LookupMask (b0 : ms) (Succ x) b

-- | Insertion of a boolean flag @b0@ into a mask at position @c@.
data MaskIns (c :: Nat) (b0 :: Bool) (ms :: List Bool) (ms' :: List Bool) where
    MInsZ :: MaskIns Zero b0 ms (b0 : ms)
    MInsS :: MaskIns c b0 ms ms' -> MaskIns (Succ c) b0 (b : ms) (b : ms')

lookupMaskIns ::
    forall c b0 ms ms' x b.
    MaskIns c b0 ms ms' ->
    LookupMask ms x b ->
    LookupMask ms' (shiftVar c x) b
lookupMaskIns MInsZ lk = LMThere lk
lookupMaskIns (MInsS _) LMHere = LMHere
lookupMaskIns (MInsS ins) (LMThere lk) = LMThere (lookupMaskIns ins lk)

data MaskSplit (c :: Nat) (b0 :: Bool) (ms :: List Bool) (x :: Nat) where
    MVarHere :: thick c x :~: Nothing -> b0 :~: True -> MaskSplit c b0 ms x
    MVarOther :: forall c b0 ms x. foreach (y :: Nat) -> thick c x :~: Just y -> LookupMask ms y True -> MaskSplit c b0 ms x

lookupMaskSplit ::
    forall c b0 ms ms'.
    foreach (x :: Nat) ->
    MaskIns c b0 ms ms' ->
    LookupMask ms' x True ->
    MaskSplit c b0 ms x
lookupMaskSplit Zero MInsZ LMHere = MVarHere Refl Refl
lookupMaskSplit (Succ x) MInsZ (LMThere lk) = MVarOther x Refl lk
lookupMaskSplit Zero (MInsS _) LMHere = MVarOther Zero Refl LMHere
lookupMaskSplit (Succ x) (MInsS ins) (LMThere lk) = case lookupMaskSplit x ins lk of
    MVarHere eq1 eq2 -> case eq1 of Refl -> MVarHere Refl eq2
    MVarOther y eq1 lky -> case eq1 of Refl -> MVarOther (Succ y) Refl (LMThere lky)

-- | First-order syntactic predicate for small logical (@L0@) types over mask @ms@.
data IsL0Ty (ms :: List Bool) (a :: DTm) where
    L0Var :: foreach (x :: Nat) -> LookupMask ms x True -> IsL0Ty ms (DVar x)
    L0Void :: IsL0Ty ms DVoid
    L0Nat :: IsL0Ty ms DNat
    L0Tree :: IsL0Ty ms DTree
    L0Eq :: IsL0Ty ms (DEq m a b)
    L0PiL ::
        IsL0Ty ms a ->
        IsL0Ty (False : ms) b ->
        IsL0Ty ms (DPi (MkDelta r ModeL) a b)
    L0PiP ::
        IsL0Ty (False : ms) b ->
        IsL0Ty ms (DPi (MkDelta r ModeP) a b)

-- | First-order syntactic predicate for Rank-1 predicative logical (@L1@) types over mask @ms@.
data IsL1Ty (ms :: List Bool) (a :: DTm) where
    L1Base :: IsL0Ty ms a -> IsL1Ty ms a
    L1AllL0 ::
        IsL1Ty (True : ms) b ->
        IsL1Ty ms (DAllL0 b)

-- | @Type : Type@ is uninhabited in the logical fragment ('ModeL').
noTypeInTypeL :: DHasType g ModeL DType DType -> Void
noTypeInTypeL d = case d of {}

-- | @Type_0 : Type_0@ is uninhabited in the logical fragment ('ModeL').
noType0InType0L :: DHasType g ModeL DType0 DType0 -> Void
noType0InType0L d = case d of {}

-- | @Type_1 : Type_1@ is uninhabited in the logical fragment ('ModeL').
noType1InType1L :: DHasType g ModeL DType1 DType1 -> Void
noType1InType1L d = case d of {}

-- | Every @L0@ type has zero 'DAllL0' quantifiers.
isL0DepthZero :: IsL0Ty ms a -> allL0Depth a :~: Zero
isL0DepthZero (L0Var _ _) = Refl
isL0DepthZero L0Void = Refl
isL0DepthZero L0Nat = Refl
isL0DepthZero L0Tree = Refl
isL0DepthZero L0Eq = Refl
isL0DepthZero (L0PiL _ _) = Refl
isL0DepthZero (L0PiP _) = Refl

-- | Weakening preserves 'IsL0Ty' and 'tyDepth'.
l0TyWeaken ::
    forall b0 ms ms' a.
    foreach (c :: Nat) ->
    MaskIns c b0 ms ms' ->
    IsL0Ty ms a ->
    Tuple2 (IsL0Ty ms' (shiftDTm c a)) (tyDepth (shiftDTm c a) :~: tyDepth a)
l0TyWeaken c ins (L0Var x lk) = (L0Var (shiftVar c x) (lookupMaskIns ins lk), Refl)
l0TyWeaken _ _ L0Void = (L0Void, Refl)
l0TyWeaken _ _ L0Nat = (L0Nat, Refl)
l0TyWeaken _ _ L0Tree = (L0Tree, Refl)
l0TyWeaken _ _ L0Eq = (L0Eq, Refl)
l0TyWeaken c ins (L0PiL la lb) = case l0TyWeaken c ins la of
    (la', Refl) -> case l0TyWeaken (Succ c) (MInsS ins) lb of
        (lb', Refl) -> (L0PiL la' lb', Refl)
l0TyWeaken c ins (L0PiP lb) = case l0TyWeaken (Succ c) (MInsS ins) lb of
    (lb', Refl) -> (L0PiP lb', Refl)

-- | Weakening preserves 'IsL1Ty', 'allL0Depth', and 'tyDepth'.
l1TyWeaken ::
    forall b0 ms ms' a.
    foreach (c :: Nat) ->
    MaskIns c b0 ms ms' ->
    IsL1Ty ms a ->
    Tuple3 (IsL1Ty ms' (shiftDTm c a)) (allL0Depth (shiftDTm c a) :~: allL0Depth a) (tyDepth (shiftDTm c a) :~: tyDepth a)
l1TyWeaken c ins (L1Base l0) = case l0TyWeaken c ins l0 of
    (l0', eqD) -> case isL0DepthZero l0 of
        Refl -> case isL0DepthZero l0' of
            Refl -> (L1Base l0', Refl, eqD)
l1TyWeaken c ins (L1AllL0 lb) = case l1TyWeaken (Succ c) (MInsS ins) lb of
    (lb', Refl, Refl) -> (L1AllL0 lb', Refl, Refl)

-- | Substituting a term for a non-@DType0@ ('False') binder preserves 'IsL0Ty' and 'tyDepth'.
l0TySubstTerm ::
    forall ms ms' a.
    foreach (c :: Nat) (s :: DTm) ->
    MaskIns c False ms ms' ->
    IsL0Ty ms' a ->
    Tuple2 (IsL0Ty ms (substDTm c s a)) (tyDepth (substDTm c s a) :~: tyDepth a)
l0TySubstTerm c _ ins (L0Var x lk) = case lookupMaskSplit x ins lk of
    MVarHere _ eq2 -> case eq2 of {}
    MVarOther y eq1 lky -> case eq1 of Refl -> (L0Var y lky, Refl)
l0TySubstTerm _ _ _ L0Void = (L0Void, Refl)
l0TySubstTerm _ _ _ L0Nat = (L0Nat, Refl)
l0TySubstTerm _ _ _ L0Tree = (L0Tree, Refl)
l0TySubstTerm _ _ _ L0Eq = (L0Eq, Refl)
l0TySubstTerm c s ins (L0PiL la lb) = case l0TySubstTerm c s ins la of
    (la', Refl) -> case l0TySubstTerm (Succ c) (shiftDTm Zero s) (MInsS ins) lb of
        (lb', Refl) -> (L0PiL la' lb', Refl)
l0TySubstTerm c s ins (L0PiP lb) = case l0TySubstTerm (Succ c) (shiftDTm Zero s) (MInsS ins) lb of
    (lb', Refl) -> (L0PiP lb', Refl)

-- | Substituting a term for a non-@DType0@ ('False') binder preserves 'IsL1Ty', 'allL0Depth', and 'tyDepth'.
l1TySubstTerm ::
    forall ms ms' a.
    foreach (c :: Nat) (s :: DTm) ->
    MaskIns c False ms ms' ->
    IsL1Ty ms' a ->
    Tuple3 (IsL1Ty ms (substDTm c s a)) (allL0Depth (substDTm c s a) :~: allL0Depth a) (tyDepth (substDTm c s a) :~: tyDepth a)
l1TySubstTerm c s ins (L1Base l0) = case l0TySubstTerm c s ins l0 of
    (l0', eqD) -> case isL0DepthZero l0 of
        Refl -> case isL0DepthZero l0' of
            Refl -> (L1Base l0', Refl, eqD)
l1TySubstTerm c s ins (L1AllL0 lb) = case l1TySubstTerm (Succ c) (shiftDTm Zero s) (MInsS ins) lb of
    (lb', Refl, Refl) -> (L1AllL0 lb', Refl, Refl)

-- | Substituting an @L0@ type for a @DType0@ ('True') binder preserves 'IsL0Ty'.
l0TySubstL0 ::
    forall ms ms' a.
    foreach (c :: Nat) (s :: DTm) ->
    MaskIns c True ms ms' ->
    IsL0Ty ms s ->
    IsL0Ty ms' a ->
    IsL0Ty ms (substDTm c s a)
l0TySubstL0 c _ ins ls (L0Var x lk) = case lookupMaskSplit x ins lk of
    MVarHere eq1 _ -> case eq1 of Refl -> ls
    MVarOther y eq1 lky -> case eq1 of Refl -> L0Var y lky
l0TySubstL0 _ _ _ _ L0Void = L0Void
l0TySubstL0 _ _ _ _ L0Nat = L0Nat
l0TySubstL0 _ _ _ _ L0Tree = L0Tree
l0TySubstL0 _ _ _ _ L0Eq = L0Eq
l0TySubstL0 c s ins ls (L0PiL la lb) =
    L0PiL
        (l0TySubstL0 c s ins ls la)
        (l0TySubstL0 (Succ c) (shiftDTm Zero s) (MInsS ins) (fst (l0TyWeaken Zero MInsZ ls)) lb)
l0TySubstL0 c s ins ls (L0PiP lb) =
    L0PiP (l0TySubstL0 (Succ c) (shiftDTm Zero s) (MInsS ins) (fst (l0TyWeaken Zero MInsZ ls)) lb)

-- | Substituting an @L0@ type for a @DType0@ ('True') binder preserves 'IsL1Ty' and 'allL0Depth'.
l1TySubstL0 ::
    forall ms ms' a.
    foreach (c :: Nat) (s :: DTm) ->
    MaskIns c True ms ms' ->
    IsL0Ty ms s ->
    IsL1Ty ms' a ->
    Tuple2 (IsL1Ty ms (substDTm c s a)) (allL0Depth (substDTm c s a) :~: allL0Depth a)
l1TySubstL0 c s ins ls (L1Base l0) = case isL0DepthZero l0 of
    Refl -> case isL0DepthZero (l0TySubstL0 c s ins ls l0) of
        Refl -> (L1Base (l0TySubstL0 c s ins ls l0), Refl)
l1TySubstL0 c s ins ls (L1AllL0 lb) =
    case l1TySubstL0 (Succ c) (shiftDTm Zero s) (MInsS ins) (fst (l0TyWeaken Zero MInsZ ls)) lb of
        (lb', Refl) -> (L1AllL0 lb', Refl)

-- | One parallel reduction step preserves 'IsL0Ty' and 'tyDepth'.
l0TyParPreserves ::
    IsL0Ty ms a ->
    DPar w a b ->
    Tuple2 (IsL0Ty ms b) (tyDepth a :~: tyDepth b)
l0TyParPreserves (L0Var x lk) (P_Var _ _) = (L0Var x lk, Refl)
l0TyParPreserves L0Void P_Void = (L0Void, Refl)
l0TyParPreserves L0Nat P_Nat = (L0Nat, Refl)
l0TyParPreserves L0Tree P_Tree = (L0Tree, Refl)
l0TyParPreserves L0Eq (P_Eq _ _ _) = (L0Eq, Refl)
l0TyParPreserves (L0PiL la lb) (P_Pi _ pa pb) = case l0TyParPreserves la pa of
    (la', Refl) -> case l0TyParPreserves lb pb of
        (lb', Refl) -> (L0PiL la' lb', Refl)
l0TyParPreserves (L0PiP lb) (P_Pi _ _ pb) = case l0TyParPreserves lb pb of
    (lb', Refl) -> (L0PiP lb', Refl)

-- | Multi-step parallel reduction preserves 'IsL0Ty' and 'tyDepth'.
l0TyParStarPreserves ::
    IsL0Ty ms a ->
    DParStar w a b ->
    Tuple2 (IsL0Ty ms b) (tyDepth a :~: tyDepth b)
l0TyParStarPreserves l0 StarRRefl = (l0, Refl)
l0TyParStarPreserves l0 (StarRStep _ p rest) = case l0TyParPreserves l0 p of
    (l1, Refl) -> l0TyParStarPreserves l1 rest

-- | One parallel reduction step preserves 'IsL1Ty', 'allL0Depth', and 'tyDepth'.
l1TyParPreserves ::
    IsL1Ty ms a ->
    DPar w a b ->
    Tuple3 (IsL1Ty ms b) (allL0Depth a :~: allL0Depth b) (tyDepth a :~: tyDepth b)
l1TyParPreserves (L1Base l0) p = case l0TyParPreserves l0 p of
    (l0', eqD) -> case isL0DepthZero l0 of
        Refl -> case isL0DepthZero l0' of
            Refl -> (L1Base l0', Refl, eqD)
l1TyParPreserves (L1AllL0 lb) (P_AllL0 pb) = case l1TyParPreserves lb pb of
    (lb', Refl, Refl) -> (L1AllL0 lb', Refl, Refl)

-- | Multi-step parallel reduction preserves 'IsL1Ty', 'allL0Depth', and 'tyDepth'.
l1TyParStarPreserves ::
    IsL1Ty ms a ->
    DParStar w a b ->
    Tuple3 (IsL1Ty ms b) (allL0Depth a :~: allL0Depth b) (tyDepth a :~: tyDepth b)
l1TyParStarPreserves l1 StarRRefl = (l1, Refl, Refl)
l1TyParStarPreserves l1 (StarRStep _ p rest) = case l1TyParPreserves l1 p of
    (l1', Refl, Refl) -> l1TyParStarPreserves l1' rest

--------------------------------------------------------------------------------
-- Variant A special-form theorem and logical regularity
--------------------------------------------------------------------------------

-- | Syntactic shape of the type of any logical ('ModeL') typing derivation.
data DTyFormL (g :: DCtx) (ty :: DTm) where
    TF_L1 :: IsL1Ty (ctxTyMask g) ty -> DTyFormL g ty
    TF_Type0 :: DTyFormL g DType0
    TF_Type1 :: DTyFormL g DType1

ctxTyMaskMeetRel :: foreach (g :: DCtx) -> ctxTyMask (meetCtxRel g) :~: ctxTyMask g
ctxTyMaskMeetRel [] = Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DType0 : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DVar _) : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DType : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DType1 : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DPi _ _ _) : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DAbs _ _ _) : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DApp _ _ _) : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DAllL0 _) : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DTLamL0 _) : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DTAppL0 _ _) : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DEq _ _ _) : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DConv _ _) : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DReify _ _) : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DVoid : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DNat : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DZero : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DSucc _) : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DInd _ _ _ _) : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DTree : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) DLeaf : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DFork _ _) : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeL) (DTreeInd _ _ _ _) : g) = case ctxTyMaskMeetRel g of Refl -> Refl
ctxTyMaskMeetRel (MkDCtxEntry (MkDelta _ ModeP) _ : g) = case ctxTyMaskMeetRel g of Refl -> Refl

isL0NotType0Entry :: IsL0Ty ms a -> isType0Entry (MkDCtxEntry (MkDelta RRel ModeL) a) :~: False
isL0NotType0Entry (L0Var _ _) = Refl
isL0NotType0Entry L0Void = Refl
isL0NotType0Entry L0Nat = Refl
isL0NotType0Entry L0Tree = Refl
isL0NotType0Entry L0Eq = Refl
isL0NotType0Entry (L0PiL _ _) = Refl
isL0NotType0Entry (L0PiP _) = Refl

isL1NotType0 :: IsL1Ty ms a -> a :~: DType0 -> Void
isL1NotType0 (L1Base (L0Var _ _)) eq = case eq of {}
isL1NotType0 (L1Base L0Void) eq = case eq of {}
isL1NotType0 (L1Base L0Nat) eq = case eq of {}
isL1NotType0 (L1Base L0Tree) eq = case eq of {}
isL1NotType0 (L1Base L0Eq) eq = case eq of {}
isL1NotType0 (L1Base (L0PiL _ _)) eq = case eq of {}
isL1NotType0 (L1Base (L0PiP _)) eq = case eq of {}
isL1NotType0 (L1AllL0 _) eq = case eq of {}

shiftZeroIsType0 :: foreach (u :: DTm) -> shiftDTm Zero u :~: DType0 -> u :~: DType0
shiftZeroIsType0 DType0 Refl = Refl
shiftZeroIsType0 (DVar _) eq = case eq of {}
shiftZeroIsType0 DType eq = case eq of {}
shiftZeroIsType0 DType1 eq = case eq of {}
shiftZeroIsType0 (DPi _ _ _) eq = case eq of {}
shiftZeroIsType0 (DAbs _ _ _) eq = case eq of {}
shiftZeroIsType0 (DApp _ _ _) eq = case eq of {}
shiftZeroIsType0 (DAllL0 _) eq = case eq of {}
shiftZeroIsType0 (DTLamL0 _) eq = case eq of {}
shiftZeroIsType0 (DTAppL0 _ _) eq = case eq of {}
shiftZeroIsType0 (DEq _ _ _) eq = case eq of {}
shiftZeroIsType0 (DConv _ _) eq = case eq of {}
shiftZeroIsType0 (DReify _ _) eq = case eq of {}
shiftZeroIsType0 DVoid eq = case eq of {}
shiftZeroIsType0 DNat eq = case eq of {}
shiftZeroIsType0 DZero eq = case eq of {}
shiftZeroIsType0 (DSucc _) eq = case eq of {}
shiftZeroIsType0 (DInd _ _ _ _) eq = case eq of {}
shiftZeroIsType0 DTree eq = case eq of {}
shiftZeroIsType0 DLeaf eq = case eq of {}
shiftZeroIsType0 (DFork _ _) eq = case eq of {}
shiftZeroIsType0 (DTreeInd _ _ _ _) eq = case eq of {}

lookupDCtxToMask :: LookupDCtx g x (MkDelta RRel ModeL) DType0 -> LookupMask (ctxTyMask g) x True
lookupDCtxToMask (LDHere ty1) = case shiftZeroIsType0 ty1 Refl of Refl -> LMHere
lookupDCtxToMask (LDThere ty1 lk) = case shiftZeroIsType0 ty1 Refl of Refl -> LMThere (lookupDCtxToMask lk)

ctxOkLookupRegL ::
    foreach (g :: DCtx) ->
    DCtxOk g ->
    LookupDCtx g x (MkDelta r ModeL) ty ->
    DTyFormL g ty
ctxOkLookupRegL (MkDCtxEntry _ _ : g) (CtxCons _ (IsTyPoly poly)) (LDHere _) =
    case ctxTyMaskMeetRel g of
        Refl -> case l1TyWeaken Zero MInsZ (l1TySpecialForm (meetCtxRel g) poly) of
            (l1', _, _) -> TF_L1 l1'
ctxOkLookupRegL (MkDCtxEntry _ _ : _) (CtxConsL0Var _) (LDHere _) = TF_Type0
ctxOkLookupRegL (MkDCtxEntry _ _ : g) (CtxCons ok _) (LDThere _ lk) =
    case ctxOkLookupRegL g ok lk of
        TF_L1 l1 -> case l1TyWeaken Zero MInsZ l1 of (l1', _, _) -> TF_L1 l1'
        TF_Type0 -> TF_Type0
        TF_Type1 -> TF_Type1
ctxOkLookupRegL (MkDCtxEntry _ _ : g) (CtxConsL0Var ok) (LDThere _ lk) =
    case ctxOkLookupRegL g ok lk of
        TF_L1 l1 -> case l1TyWeaken Zero MInsZ l1 of (l1', _, _) -> TF_L1 l1'
        TF_Type0 -> TF_Type0
        TF_Type1 -> TF_Type1

-- | Every logical ('ModeL') term has a well-shaped Variant A type ('IsL1Ty', 'DType0', or 'DType1').
typingRegL :: foreach (g :: DCtx) -> DHasType g ModeL a ty -> DTyFormL g ty
typingRegL g (T_Var _ ModeLeRefl ok lk) = ctxOkLookupRegL g ok lk
typingRegL _ (T_Type0 _) = TF_Type1
typingRegL _ (T_Void _) = TF_Type0
typingRegL _ (T_Nat _) = TF_Type0
typingRegL _ (T_Tree _) = TF_Type0
typingRegL _ (T_Eq _ _ _) = TF_Type0
typingRegL _ (T_PiL0 _ _ _ _ _) = TF_Type0
typingRegL g (T_Abs _ _ _ (IsTyPoly poly) _) = case ctxTyMaskMeetRel g of
    Refl -> TF_L1 (l1TySpecialForm (meetCtxRel g) poly)
typingRegL g (T_App _ _ arg _ df _) = case typingRegL g df of
    TF_L1 (L1Base (L0PiL _ lb)) -> case l0TySubstTerm Zero arg MInsZ lb of
        (lb', _) -> TF_L1 (L1Base lb')
    TF_L1 (L1Base (L0PiP lb)) -> case l0TySubstTerm Zero arg MInsZ lb of
        (lb', _) -> TF_L1 (L1Base lb')
typingRegL _ (T_AllL0 _) = TF_Type1
typingRegL g (T_TLamL0 poly _) = case ctxTyMaskMeetRel g of
    Refl -> TF_L1 (L1AllL0 (l1TySpecialForm (MkDCtxEntry (MkDelta RRel ModeL) DType0 : meetCtxRel g) poly))
typingRegL g (T_TAppL0 tA _ df dtA) = case typingRegL g df of
    TF_L1 (L1AllL0 lb) -> case ctxTyMaskMeetRel g of
        Refl -> case l1TySubstL0 Zero tA MInsZ (l0TySpecialForm (meetCtxRel g) dtA) lb of
            (lb', _) -> TF_L1 lb'
    TF_L1 (L1Base l0) -> case l0 of {}
typingRegL _ (T_Reify _ _ _) = TF_L1 (L1Base L0Eq)
typingRegL g (T_Conv _ (IsTyPoly poly) _) = case ctxTyMaskMeetRel g of
    Refl -> TF_L1 (l1TySpecialForm (meetCtxRel g) poly)
typingRegL _ (T_Zero _) = TF_L1 (L1Base L0Nat)
typingRegL _ (T_Succ _) = TF_L1 (L1Base L0Nat)
typingRegL g (T_Ind a1 _ _ dMot _ _ _) = case ctxTyMaskMeetRel g of
    Refl -> case l0TySubstTerm Zero a1 MInsZ (l0TySpecialForm (MkDCtxEntry (MkDelta RRel ModeL) DNat : meetCtxRel g) dMot) of
        (lm, _) -> TF_L1 (L1Base lm)
typingRegL _ (T_Leaf _) = TF_L1 (L1Base L0Tree)
typingRegL _ (T_Fork _ _) = TF_L1 (L1Base L0Tree)
typingRegL g (T_TreeInd t _ _ dMot _ _ _) = case ctxTyMaskMeetRel g of
    Refl -> case l0TySubstTerm Zero t MInsZ (l0TySpecialForm (MkDCtxEntry (MkDelta RRel ModeL) DTree : meetCtxRel g) dMot) of
        (lm, _) -> TF_L1 (L1Base lm)

-- | Special-form theorem for small logical types (generalizes @LTy.L_typing_special_form@ to Variant A).
l0TySpecialForm :: foreach (g :: DCtx) -> DHasType g ModeL a DType0 -> IsL0Ty (ctxTyMask g) a
l0TySpecialForm _ (T_Var x ModeLeRefl _ lk) = L0Var x (lookupDCtxToMask lk)
l0TySpecialForm _ (T_Void _) = L0Void
l0TySpecialForm _ (T_Nat _) = L0Nat
l0TySpecialForm _ (T_Tree _) = L0Tree
l0TySpecialForm _ (T_Eq _ _ _) = L0Eq
l0TySpecialForm g (T_PiL0 _ ModeL a (DomL0 da) db) =
    case isL0NotType0Entry (l0TySpecialForm g da) of
        Refl -> L0PiL (l0TySpecialForm g da) (l0TySpecialForm (MkDCtxEntry (MkDelta RRel ModeL) a : g) db)
l0TySpecialForm g (T_PiL0 _ ModeP a _ db) =
    L0PiP (l0TySpecialForm (MkDCtxEntry (MkDelta RRel ModeP) a : g) db)
l0TySpecialForm g (T_App _ _ arg _ df _) = case typingRegL g df of
    TF_L1 (L1Base (L0PiL _ lb)) -> case l0TySubstTerm Zero arg MInsZ lb of
        (lb', _) -> case isL1NotType0 (L1Base lb') Refl of {}
    TF_L1 (L1Base (L0PiP lb)) -> case l0TySubstTerm Zero arg MInsZ lb of
        (lb', _) -> case isL1NotType0 (L1Base lb') Refl of {}
l0TySpecialForm g (T_TAppL0 tA _ df dtA) = case typingRegL g df of
    TF_L1 (L1AllL0 lb) -> case ctxTyMaskMeetRel g of
        Refl -> case l1TySubstL0 Zero tA MInsZ (l0TySpecialForm (meetCtxRel g) dtA) lb of
            (lb', _) -> case isL1NotType0 lb' Refl of {}
    TF_L1 (L1Base l0) -> case l0 of {}
l0TySpecialForm g (T_Conv _ (IsTyPoly poly) _) = case ctxTyMaskMeetRel g of
    Refl -> case isL1NotType0 (l1TySpecialForm (meetCtxRel g) poly) Refl of {}
l0TySpecialForm g (T_Ind a1 _ _ dMot _ _ _) = case ctxTyMaskMeetRel g of
    Refl -> case l0TySubstTerm Zero a1 MInsZ (l0TySpecialForm (MkDCtxEntry (MkDelta RRel ModeL) DNat : meetCtxRel g) dMot) of
        (lm, _) -> case isL1NotType0 (L1Base lm) Refl of {}
l0TySpecialForm g (T_TreeInd t _ _ dMot _ _ _) = case ctxTyMaskMeetRel g of
    Refl -> case l0TySubstTerm Zero t MInsZ (l0TySpecialForm (MkDCtxEntry (MkDelta RRel ModeL) DTree : meetCtxRel g) dMot) of
        (lm, _) -> case isL1NotType0 (L1Base lm) Refl of {}

-- | Special-form theorem for Rank-1 predicative logical types.
l1TySpecialForm :: foreach (g :: DCtx) -> DIsPolyBody g ModeL a -> IsL1Ty (ctxTyMask g) a
l1TySpecialForm g (PolyBase d) = L1Base (l0TySpecialForm g d)
l1TySpecialForm g (PolyAll d) = L1AllL0 (l1TySpecialForm (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g) d)

--------------------------------------------------------------------------------
-- Mode subsumption, relevance narrowing, and weakening
--------------------------------------------------------------------------------

-- | Mode subsumption (@ModeL <= ModeP@) on Rank-1 polymorphic bodies.
subModePolyBody :: ModeLe m1 m2 -> DIsPolyBody g m1 b -> DIsPolyBody g m2 b
subModePolyBody le (PolyBase d) = PolyBase (subModeTyping le d)
subModePolyBody le (PolyAll d) = PolyAll (subModePolyBody le d)

-- | Mode subsumption (@ModeL <= ModeP@) on value-type acceptability.
subModeIsTypeAt :: ModeLe m1 m2 -> DIsTypeAt g m1 a -> DIsTypeAt g m2 a
subModeIsTypeAt le (IsTyPoly d) = IsTyPoly (subModePolyBody le d)
subModeIsTypeAt ModeLeRefl (IsTyProg d) = IsTyProg d

-- | Mode subsumption (@ModeL <= ModeP@) on guarded argument typing.
subModeCHasType :: ModeLe m1 m2 -> DCHasType g (MkDelta r m1) a ty -> DCHasType g (MkDelta r m2) a ty
subModeCHasType le (CT_Rel d) = CT_Rel (subModeTyping le d)
subModeCHasType le (CT_Irrel d) = CT_Irrel (subModeTyping le d)

-- | Mode subsumption (@ModeL <= ModeP@) on typing derivations (ICFP 2023, Lemma A.2).
subModeTyping :: ModeLe m1 m2 -> DHasType g m1 a ty -> DHasType g m2 a ty
subModeTyping le (T_Var x le0 ok lk) = T_Var x (modeLeTrans le0 le) ok lk
subModeTyping ModeLeRefl (T_TypeP ok) = T_TypeP ok
subModeTyping _ (T_Type0 ok) = T_Type0 ok
subModeTyping _ (T_Void ok) = T_Void ok
subModeTyping _ (T_Nat ok) = T_Nat ok
subModeTyping _ (T_Tree ok) = T_Tree ok
subModeTyping _ (T_Eq m0 d1 d2) = T_Eq m0 d1 d2
subModeTyping le (T_PiL0 r0 m0 a dom cod) = T_PiL0 r0 m0 a dom (subModeTyping le cod)
subModeTyping ModeLeRefl (T_PiP r0 m0 a dom cod) = T_PiP r0 m0 a dom cod
subModeTyping le (T_Abs r0 m0 a tyPi body) = T_Abs r0 m0 a (subModeIsTypeAt le tyPi) (subModeTyping le body)
subModeTyping le (T_App r0 m0 arg bTy df dx) = T_App r0 m0 arg bTy (subModeTyping le df) dx
subModeTyping le (T_AllL0 d) = T_AllL0 (subModePolyBody le d)
subModeTyping le (T_TLamL0 tyB body) = T_TLamL0 (subModePolyBody le tyB) (subModeTyping le body)
subModeTyping le (T_TAppL0 tA bTy df dtA) = T_TAppL0 tA bTy (subModeTyping le df) dtA
subModeTyping le (T_Reify m0 tyEq d) = T_Reify m0 (subModeIsTypeAt le tyEq) d
subModeTyping le (T_Conv d ty2 co) = T_Conv (subModeTyping le d) (subModeIsTypeAt le ty2) (subModeDefEq le co)
subModeTyping _ (T_Zero ok) = T_Zero ok
subModeTyping le (T_Succ d) = T_Succ (subModeTyping le d)
subModeTyping le (T_Ind a1 motBody leM dMot d1 d2 d3) = T_Ind a1 motBody (modeLeTrans leM le) dMot d1 d2 d3
subModeTyping _ (T_Leaf ok) = T_Leaf ok
subModeTyping le (T_Fork d1 d2) = T_Fork (subModeTyping le d1) (subModeTyping le d2)
subModeTyping le (T_TreeInd t motBody leM dMot dt db ds) = T_TreeInd t motBody (modeLeTrans leM le) dMot dt db ds

-- | Mode subsumption on definitional equality derivations.
subModeDefEq :: ModeLe m1 m2 -> DDefEq g g0 m1 co a b -> DDefEq g g0 m2 co a b
subModeDefEq le (E_Reflect g0 a0 a b le0 ok da0 da db) =
    E_Reflect g0 a0 a b (modeLeTrans le0 le) ok da0 (subModeTyping le da) (subModeTyping le db)
subModeDefEq le (E_Refl d) = E_Refl (subModeTyping le d)
subModeDefEq le (E_Sym d) = E_Sym (subModeDefEq le d)
subModeDefEq le (E_Trans d1 d2) = E_Trans (subModeDefEq le d1) (subModeDefEq le d2)
subModeDefEq le (E_Red ab d) = E_Red (subModeABeta le ab) (subModeTyping le d)
subModeDefEq le (E_ConvCong d d1 d2) = E_ConvCong (subModeDefEq le d) (subModeTyping le d1) (subModeTyping le d2)
subModeDefEq le (E_EqCong m0 d1 d2 dEq) = E_EqCong m0 d1 d2 (subModeTyping le dEq)
subModeDefEq _ (E_ReifyCong m0 ok d1 d2) = E_ReifyCong m0 ok d1 d2
subModeDefEq le (E_PiCong r0 m0 g1 a1 b2 d1 d2 t1 t2) =
    E_PiCong r0 m0 g1 a1 b2 d1 (subModeDefEq le d2) (subModeIsTypeAt le t1) (subModeIsTypeAt le t2)
subModeDefEq le (E_AbsCong r0 m0 ty dTy d dAbs) = E_AbsCong r0 m0 ty dTy (subModeDefEq le d) (subModeTyping le dAbs)
subModeDefEq le (E_AppCong m0 d1 d2 t1 t2 d3) =
    E_AppCong m0 (subModeDefEq le d1) d2 (subModeTyping le t1) (subModeTyping le t2) (subModeDefEq le d3)
subModeDefEq le (E_AppCongIrrel m0 d1 b1 b2 t1 t2 d3) =
    E_AppCongIrrel m0 (subModeDefEq le d1) b1 b2 (subModeTyping le t1) (subModeTyping le t2) (subModeDefEq le d3)
subModeDefEq le (E_AllL0Cong d b1 b2) = E_AllL0Cong (subModeDefEq le d) (subModePolyBody le b1) (subModePolyBody le b2)
subModeDefEq le (E_TLamL0Cong d dLam) = E_TLamL0Cong (subModeDefEq le d) (subModeTyping le dLam)
subModeDefEq le (E_TAppL0Cong d1 a1 a2 t1 t2 d3) =
    E_TAppL0Cong (subModeDefEq le d1) a1 a2 (subModeTyping le t1) (subModeTyping le t2) (subModeDefEq le d3)
subModeDefEq le (E_PiFst m0 le0 d) = E_PiFst m0 (modeLeTrans le0 le) d
subModeDefEq le (E_PiSnd m0 a1 a2 b1 b2 g2 le0 d d1 da2 dg2 dconv) =
    E_PiSnd m0 a1 a2 b1 b2 g2 (modeLeTrans le0 le) d d1 da2 dg2 dconv
subModeDefEq le (E_AllL0Inst a b1 b2 d da) = E_AllL0Inst a b1 b2 (subModeDefEq le d) da
subModeDefEq le (E_SuccCong d da) = E_SuccCong (subModeDefEq le d) (subModeTyping le da)
subModeDefEq le (E_IndCong d1 d2 d3 t1 t2 d4) =
    E_IndCong d1 d2 d3 (subModeTyping le t1) (subModeTyping le t2) (subModeDefEq le d4)
subModeDefEq le (E_ForkCong d1 d2 dl dr) =
    E_ForkCong (subModeDefEq le d1) (subModeDefEq le d2) (subModeTyping le dl) (subModeTyping le dr)
subModeDefEq le (E_TreeIndCong d1 d2 d3 t1 t2 d4) =
    E_TreeIndCong d1 d2 d3 (subModeTyping le t1) (subModeTyping le t2) (subModeDefEq le d4)

subModeABeta :: ModeLe m1 m2 -> DABeta g m1 a b -> DABeta g m2 a b
subModeABeta le (AB_ConvRefl d co) = AB_ConvRefl (subModeTyping le d) (subModeDefEq le co)
subModeABeta le (AB_AppAbs arg body d) = AB_AppAbs arg body (subModeTyping le d)
subModeABeta le (AB_TAppL0Beta tA body d) = AB_TAppL0Beta tA body (subModeTyping le d)
subModeABeta le (AB_Combine d) = AB_Combine (subModeTyping le d)
subModeABeta le (AB_AbsPush r0 mDom m0 co ty1 ty2 b1 b2 a1 d le0 dco) =
    AB_AbsPush r0 mDom m0 co ty1 ty2 b1 b2 a1 (subModeTyping le d) (modeLeTrans le0 le) dco
subModeABeta le (AB_TLamL0Push co ty1 ty2 d le0 dco) =
    AB_TLamL0Push co ty1 ty2 (subModeTyping le d) (modeLeTrans le0 le) dco
subModeABeta le (AB_IndZero d) = AB_IndZero (subModeTyping le d)
subModeABeta le (AB_IndSucc n a2 a3 d) = AB_IndSucc n a2 a3 (subModeTyping le d)
subModeABeta le (AB_TreeIndLeaf d) = AB_TreeIndLeaf (subModeTyping le d)
subModeABeta le (AB_TreeIndFork l r b step d) = AB_TreeIndFork l r b step (subModeTyping le d)

narrowCtxOk :: DCtxLe g1 g2 -> DCtxOk g2 -> DCtxOk g1
narrowCtxOk DCLeNil CtxNil = CtxNil
narrowCtxOk (DCLeCons _ rest) (CtxCons ok tyA) = case dCtxLeMeetRel rest of
    Refl -> CtxCons (narrowCtxOk rest ok) tyA
narrowCtxOk (DCLeCons _ rest) (CtxConsL0Var ok) = CtxConsL0Var (narrowCtxOk rest ok)

narrowPolyBody :: DCtxLe g1 g2 -> DIsPolyBody g2 m b -> DIsPolyBody g1 m b
narrowPolyBody le (PolyBase d) = PolyBase (narrowCtxTyping le d)
narrowPolyBody le (PolyAll d) = PolyAll (narrowPolyBody (DCLeCons RelLeRefl le) d)

narrowIsTypeAt :: DCtxLe g1 g2 -> DIsTypeAt g2 m a -> DIsTypeAt g1 m a
narrowIsTypeAt le (IsTyPoly d) = IsTyPoly (narrowPolyBody le d)
narrowIsTypeAt le (IsTyProg d) = IsTyProg (narrowCtxTyping le d)

narrowIsDomL0 :: DCtxLe g1 g2 -> DIsDomL0 g2 m0 a -> DIsDomL0 g1 m0 a
narrowIsDomL0 le (DomL0 d) = DomL0 (narrowCtxTyping le d)
narrowIsDomL0 le (DomP d) = DomP (narrowIsTypeAt le d)

narrowCHasType :: DCtxLe g1 g2 -> DCHasType g2 d a ty -> DCHasType g1 d a ty
narrowCHasType le (CT_Rel d) = CT_Rel (narrowCtxTyping le d)
narrowCHasType le (CT_Irrel d) = case dCtxLeMeetRel le of Refl -> CT_Irrel d

narrowCtxTyping :: DCtxLe g1 g2 -> DHasType g2 m a ty -> DHasType g1 m a ty
narrowCtxTyping le (T_Var x le0 ok lk) = T_Var x le0 (narrowCtxOk le ok) (lookupDCtxLe le lk)
narrowCtxTyping le (T_TypeP ok) = T_TypeP (narrowCtxOk le ok)
narrowCtxTyping le (T_Type0 ok) = T_Type0 (narrowCtxOk le ok)
narrowCtxTyping le (T_Void ok) = T_Void (narrowCtxOk le ok)
narrowCtxTyping le (T_Nat ok) = T_Nat (narrowCtxOk le ok)
narrowCtxTyping le (T_Tree ok) = T_Tree (narrowCtxOk le ok)
narrowCtxTyping le (T_Eq m0 d1 d2) = T_Eq m0 (narrowCtxTyping le d1) (narrowCtxTyping le d2)
narrowCtxTyping le (T_PiL0 r0 m0 a dom cod) =
    T_PiL0 r0 m0 a (narrowIsDomL0 le dom) (narrowCtxTyping (DCLeCons RelLeRefl le) cod)
narrowCtxTyping le (T_PiP r0 m0 a dom cod) =
    T_PiP r0 m0 a (narrowIsTypeAt le dom) (narrowCtxTyping (DCLeCons RelLeRefl le) cod)
narrowCtxTyping le (T_Abs r0 m0 a tyPi body) = case dCtxLeMeetRel le of
    Refl -> T_Abs r0 m0 a tyPi (narrowCtxTyping (DCLeCons RelLeRefl le) body)
narrowCtxTyping le (T_App r0 m0 arg bTy df dx) =
    T_App r0 m0 arg bTy (narrowCtxTyping le df) (narrowCHasType le dx)
narrowCtxTyping le (T_AllL0 d) = T_AllL0 (narrowPolyBody (DCLeCons RelLeRefl le) d)
narrowCtxTyping le (T_TLamL0 tyB body) = case dCtxLeMeetRel le of
    Refl -> T_TLamL0 tyB (narrowCtxTyping (DCLeCons RelLeRefl le) body)
narrowCtxTyping le (T_TAppL0 tA bTy df dtA) = case dCtxLeMeetRel le of
    Refl -> T_TAppL0 tA bTy (narrowCtxTyping le df) dtA
narrowCtxTyping le (T_Reify m0 tyEq d) = case dCtxLeMeetRel le of
    Refl -> T_Reify m0 tyEq (narrowCtxDefEq [] le DCLeNil d)
narrowCtxTyping le (T_Conv d ty2 co) = case dCtxLeMeetRel le of
    Refl -> T_Conv (narrowCtxTyping le d) ty2 co
narrowCtxTyping le (T_Zero ok) = T_Zero (narrowCtxOk le ok)
narrowCtxTyping le (T_Succ d) = T_Succ (narrowCtxTyping le d)
narrowCtxTyping le (T_Ind a1 motBody leM dMot d1 d2 d3) = case dCtxLeMeetRel le of
    Refl ->
        T_Ind
            a1
            motBody
            leM
            dMot
            (narrowCtxTyping le d1)
            (narrowCtxTyping le d2)
            (narrowCtxTyping (DCLeCons RelLeRefl le) d3)
narrowCtxTyping le (T_Leaf ok) = T_Leaf (narrowCtxOk le ok)
narrowCtxTyping le (T_Fork d1 d2) = T_Fork (narrowCtxTyping le d1) (narrowCtxTyping le d2)
narrowCtxTyping le (T_TreeInd t motBody leM dMot dt db ds) = case dCtxLeMeetRel le of
    Refl ->
        T_TreeInd
            t
            motBody
            leM
            dMot
            (narrowCtxTyping le dt)
            (narrowCtxTyping le db)
            (narrowCtxTyping (DCLeCons RelLeRefl (DCLeCons RelLeRefl le)) ds)

narrowCtxDefEq ::
    foreach (g01 :: DCtx) ->
    DCtxLe g1 g2 ->
    DCtxLe g01 g02 ->
    DDefEq g2 g02 m co a b ->
    DDefEq g1 g01 m co a b
narrowCtxDefEq g01 le le0 (E_Reflect _ a0 a b leM ok da0 da db) =
    case dCtxLeLen le0 of
        Refl ->
            E_Reflect
                g01
                a0
                a
                b
                leM
                (narrowCtxOk (dCtxLeApp le0 le) ok)
                (narrowCtxTyping le da0)
                (narrowCtxTyping le da)
                (narrowCtxTyping le db)
narrowCtxDefEq _ le le0 (E_Refl d) = E_Refl (narrowCtxTyping (dCtxLeApp le0 le) d)
narrowCtxDefEq g01 le le0 (E_Sym d) = E_Sym (narrowCtxDefEq g01 le le0 d)
narrowCtxDefEq g01 le le0 (E_Trans d1 d2) = E_Trans (narrowCtxDefEq g01 le le0 d1) (narrowCtxDefEq g01 le le0 d2)
narrowCtxDefEq _ le le0 (E_Red ab d) =
    E_Red (narrowABeta (dCtxLeApp le0 le) ab) (narrowCtxTyping (dCtxLeApp le0 le) d)
narrowCtxDefEq g01 le le0 (E_ConvCong d d1 d2) =
    E_ConvCong
        (narrowCtxDefEq g01 le le0 d)
        (narrowCtxTyping (dCtxLeApp le0 le) d1)
        (narrowCtxTyping (dCtxLeApp le0 le) d2)
narrowCtxDefEq g01 le le0 (E_EqCong m0 d1 d2 dEq) =
    E_EqCong m0 (narrowCtxDefEq g01 le le0 d1) (narrowCtxDefEq g01 le le0 d2) (narrowCtxTyping (dCtxLeApp le0 le) dEq)
narrowCtxDefEq _ le le0 (E_ReifyCong m0 ok d1 d2) =
    E_ReifyCong
        m0
        (narrowCtxOk (dCtxLeApp le0 le) ok)
        (narrowCtxDefEq [] (dCtxLeApp le0 le) DCLeNil d1)
        (narrowCtxDefEq [] (dCtxLeApp le0 le) DCLeNil d2)
narrowCtxDefEq g01 le le0 (E_PiCong r0 m0 g1 a1 b2 d1 d2 t1 t2) =
    E_PiCong
        r0
        m0
        g1
        a1
        b2
        (narrowCtxDefEq g01 le le0 d1)
        (narrowCtxDefEq (MkDCtxEntry (MkDelta RRel m0) a1 : g01) le (DCLeCons RelLeRefl le0) d2)
        (narrowIsTypeAt (dCtxLeApp le0 le) t1)
        (narrowIsTypeAt (dCtxLeApp le0 le) t2)
narrowCtxDefEq g01 le le0 (E_AbsCong r0 m0 ty dTy d dAbs) =
    case dCtxLeMeetRel (dCtxLeApp le0 le) of
        Refl ->
            E_AbsCong
                r0
                m0
                ty
                dTy
                (narrowCtxDefEq (MkDCtxEntry (MkDelta r0 m0) ty : g01) le (DCLeCons RelLeRefl le0) d)
                (narrowCtxTyping (dCtxLeApp le0 le) dAbs)
narrowCtxDefEq g01 le le0 (E_AppCong m0 d1 d2 t1 t2 d3) =
    case dCtxLeMeetRel (dCtxLeApp le0 le) of
        Refl ->
            E_AppCong
                m0
                (narrowCtxDefEq g01 le le0 d1)
                (narrowCtxDefEq g01 le le0 d2)
                (narrowCtxTyping (dCtxLeApp le0 le) t1)
                (narrowCtxTyping (dCtxLeApp le0 le) t2)
                d3
narrowCtxDefEq g01 le le0 (E_AppCongIrrel m0 d1 b1 b2 t1 t2 d3) =
    case dCtxLeMeetRel (dCtxLeApp le0 le) of
        Refl ->
            E_AppCongIrrel
                m0
                (narrowCtxDefEq g01 le le0 d1)
                b1
                b2
                (narrowCtxTyping (dCtxLeApp le0 le) t1)
                (narrowCtxTyping (dCtxLeApp le0 le) t2)
                d3
narrowCtxDefEq g01 le le0 (E_AllL0Cong d b1 b2) =
    E_AllL0Cong
        (narrowCtxDefEq (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g01) le (DCLeCons RelLeRefl le0) d)
        (narrowPolyBody (DCLeCons RelLeRefl (dCtxLeApp le0 le)) b1)
        (narrowPolyBody (DCLeCons RelLeRefl (dCtxLeApp le0 le)) b2)
narrowCtxDefEq g01 le le0 (E_TLamL0Cong d dLam) =
    E_TLamL0Cong
        (narrowCtxDefEq (MkDCtxEntry (MkDelta RIrrel ModeL) DType0 : g01) le (DCLeCons RelLeRefl le0) d)
        (narrowCtxTyping (dCtxLeApp le0 le) dLam)
narrowCtxDefEq g01 le le0 (E_TAppL0Cong d1 a1 a2 t1 t2 d3) =
    case dCtxLeMeetRel (dCtxLeApp le0 le) of
        Refl ->
            E_TAppL0Cong
                (narrowCtxDefEq g01 le le0 d1)
                a1
                a2
                (narrowCtxTyping (dCtxLeApp le0 le) t1)
                (narrowCtxTyping (dCtxLeApp le0 le) t2)
                d3
narrowCtxDefEq g01 le le0 (E_PiFst m0 leM d) = E_PiFst m0 leM (narrowCtxDefEq g01 le le0 d)
narrowCtxDefEq g01 le le0 (E_PiSnd m0 a1 a2 b1 b2 g2 leM d d1 da2 dg2 dconv) =
    E_PiSnd
        m0
        a1
        a2
        b1
        b2
        g2
        leM
        (narrowCtxDefEq g01 le le0 d)
        (narrowCtxDefEq g01 le le0 d1)
        (narrowCtxTyping (dCtxLeApp le0 le) da2)
        (narrowCtxDefEq [] (dCtxLeApp le0 le) DCLeNil dg2)
        (narrowCtxTyping (dCtxLeApp le0 le) dconv)
narrowCtxDefEq g01 le le0 (E_AllL0Inst a b1 b2 d da) =
    E_AllL0Inst a b1 b2 (narrowCtxDefEq g01 le le0 d) (narrowCtxTyping (dCtxLeApp le0 le) da)
narrowCtxDefEq g01 le le0 (E_SuccCong d da) =
    E_SuccCong (narrowCtxDefEq g01 le le0 d) (narrowCtxTyping (dCtxLeApp le0 le) da)
narrowCtxDefEq g01 le le0 (E_IndCong d1 d2 d3 t1 t2 d4) =
    case dCtxLeMeetRel (dCtxLeApp le0 le) of
        Refl ->
            E_IndCong
                (narrowCtxDefEq g01 le le0 d1)
                (narrowCtxDefEq g01 le le0 d2)
                (narrowCtxDefEq (MkDCtxEntry (MkDelta RRel ModeL) DNat : g01) le (DCLeCons RelLeRefl le0) d3)
                (narrowCtxTyping (dCtxLeApp le0 le) t1)
                (narrowCtxTyping (dCtxLeApp le0 le) t2)
                d4
narrowCtxDefEq g01 le le0 (E_ForkCong d1 d2 dl dr) =
    E_ForkCong
        (narrowCtxDefEq g01 le le0 d1)
        (narrowCtxDefEq g01 le le0 d2)
        (narrowCtxTyping (dCtxLeApp le0 le) dl)
        (narrowCtxTyping (dCtxLeApp le0 le) dr)
narrowCtxDefEq g01 le le0 (E_TreeIndCong d1 d2 d3 t1 t2 d4) =
    case dCtxLeMeetRel (dCtxLeApp le0 le) of
        Refl ->
            E_TreeIndCong
                (narrowCtxDefEq g01 le le0 d1)
                (narrowCtxDefEq g01 le le0 d2)
                ( narrowCtxDefEq
                    (MkDCtxEntry (MkDelta RRel ModeL) DTree : MkDCtxEntry (MkDelta RRel ModeL) DTree : g01)
                    le
                    (DCLeCons RelLeRefl (DCLeCons RelLeRefl le0))
                    d3
                )
                (narrowCtxTyping (dCtxLeApp le0 le) t1)
                (narrowCtxTyping (dCtxLeApp le0 le) t2)
                d4

narrowABeta :: DCtxLe g1 g2 -> DABeta g2 m a b -> DABeta g1 m a b
narrowABeta le (AB_ConvRefl d co) = case dCtxLeMeetRel le of
    Refl -> AB_ConvRefl (narrowCtxTyping le d) co
narrowABeta le (AB_AppAbs arg body d) = AB_AppAbs arg body (narrowCtxTyping le d)
narrowABeta le (AB_TAppL0Beta tA body d) = AB_TAppL0Beta tA body (narrowCtxTyping le d)
narrowABeta le (AB_Combine d) = AB_Combine (narrowCtxTyping le d)
narrowABeta le (AB_AbsPush r0 mDom m0 co ty1 ty2 b1 b2 a1 d le0 dco) = case dCtxLeMeetRel le of
    Refl -> AB_AbsPush r0 mDom m0 co ty1 ty2 b1 b2 a1 (narrowCtxTyping le d) le0 dco
narrowABeta le (AB_TLamL0Push co ty1 ty2 d le0 dco) = case dCtxLeMeetRel le of
    Refl -> AB_TLamL0Push co ty1 ty2 (narrowCtxTyping le d) le0 dco
narrowABeta le (AB_IndZero d) = AB_IndZero (narrowCtxTyping le d)
narrowABeta le (AB_IndSucc n a2 a3 d) = AB_IndSucc n a2 a3 (narrowCtxTyping le d)
narrowABeta le (AB_TreeIndLeaf d) = AB_TreeIndLeaf (narrowCtxTyping le d)
narrowABeta le (AB_TreeIndFork l r b step d) = AB_TreeIndFork l r b step (narrowCtxTyping le d)

-- | Resurrect all binders in a typing derivation to 'RRel'.
meetRelTyping :: foreach (g :: DCtx) -> DHasType g m a ty -> DHasType (meetCtxRel g) m a ty
meetRelTyping g = narrowCtxTyping (dCtxLeMeet g)

-- | Resurrect all binders in a value-type acceptability derivation to 'RRel'.
meetRelIsTypeAt :: foreach (g :: DCtx) -> DIsTypeAt g m a -> DIsTypeAt (meetCtxRel g) m a
meetRelIsTypeAt g = narrowIsTypeAt (dCtxLeMeet g)

-- | Resurrect all binders in a definitional equality derivation to 'RRel'.
meetRelDefEq :: foreach (g :: DCtx) (g0 :: DCtx) -> DDefEq g g0 m co a b -> DDefEq (meetCtxRel g) (meetCtxRel g0) m co a b
meetRelDefEq g g0 = narrowCtxDefEq (meetCtxRel g0) (dCtxLeMeet g) (dCtxLeMeet g0)

--------------------------------------------------------------------------------
-- Weakening (ICFP 2023, Lemma A.1)
--------------------------------------------------------------------------------

dIsTypeAtPiDom :: DIsTypeAt g m (DPi (MkDelta r0 m0) a b) -> DIsTypeAt g m0 a
dIsTypeAtPiDom (IsTyPoly (PolyBase (T_PiL0 _ ModeL _ (DomL0 da) _))) = IsTyPoly (PolyBase da)
dIsTypeAtPiDom (IsTyPoly (PolyBase (T_PiL0 _ ModeP _ (DomP da) _))) = da
dIsTypeAtPiDom (IsTyProg (T_PiP _ _ _ da _)) = da

dIsTypeAtPiCod :: DIsTypeAt g m (DPi (MkDelta r0 m0) a b) -> DIsTypeAt (MkDCtxEntry (MkDelta RRel m0) a : g) m b
dIsTypeAtPiCod (IsTyPoly (PolyBase (T_PiL0 _ _ _ _ db))) = IsTyPoly (PolyBase db)
dIsTypeAtPiCod (IsTyProg (T_PiP _ _ _ _ db)) = IsTyProg db

dIsDomL0ToTypeAt :: DIsDomL0 g m0 a -> DIsTypeAt g m0 a
dIsDomL0ToTypeAt (DomL0 d) = IsTyPoly (PolyBase d)
dIsDomL0ToTypeAt (DomP d) = d

dCtxInsLen :: DCtxIns c d0 ty0 g0 g0' -> Tuple2 (lenCtx g0' :~: Succ (lenCtx g0)) (LE c (lenCtx g0))
dCtxInsLen DCInsZ = (Refl, LEZero)
dCtxInsLen (DCInsS ins) = case dCtxInsLen ins of
    (Refl, le) -> (Refl, LESucc le)

-- | Context weakening helper: inserting a well-formed entry preserves 'DCtxOk'.
weakenCtxOk ::
    forall d0 ty0 g.
    foreach (c :: Nat) (g' :: DCtx) ->
    DCtxIns c d0 ty0 g g' ->
    DCtxOk g' ->
    DCtxOk g'
weakenCtxOk _ _ _ ok' = ok'

weakenPolyBody ::
    forall r0 m0 ty0 g m b.
    foreach (c :: Nat) (g' :: DCtx) ->
    DCtxIns c (MkDelta r0 m0) ty0 g g' ->
    DCtxOk g' ->
    DIsPolyBody g m b ->
    DIsPolyBody g' m (shiftDTm c b)
weakenPolyBody c g' ins ok' (PolyBase d) = PolyBase (weakenTyping c g' ins ok' d)
weakenPolyBody c g' ins ok' (PolyAll d) =
    PolyAll (weakenPolyBody (Succ c) (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g') (DCInsS ins) (CtxConsL0Var ok') d)

weakenIsTypeAt ::
    forall r0 m0 ty0 g m a.
    foreach (c :: Nat) (g' :: DCtx) ->
    DCtxIns c (MkDelta r0 m0) ty0 g g' ->
    DCtxOk g' ->
    DIsTypeAt g m a ->
    DIsTypeAt g' m (shiftDTm c a)
weakenIsTypeAt c g' ins ok' (IsTyPoly d) = IsTyPoly (weakenPolyBody c g' ins ok' d)
weakenIsTypeAt c g' ins ok' (IsTyProg d) = IsTyProg (weakenTyping c g' ins ok' d)

weakenIsDomL0 ::
    forall r0 m0 ty0 g m1 a.
    foreach (c :: Nat) (g' :: DCtx) ->
    DCtxIns c (MkDelta r0 m0) ty0 g g' ->
    DCtxOk g' ->
    DIsDomL0 g m1 a ->
    DIsDomL0 g' m1 (shiftDTm c a)
weakenIsDomL0 c g' ins ok' (DomL0 d) = DomL0 (weakenTyping c g' ins ok' d)
weakenIsDomL0 c g' ins ok' (DomP d) = DomP (weakenIsTypeAt c g' ins ok' d)

-- | Weakening of guarded argument typing derivations.
weakenCHasType ::
    forall r0 m0 ty0 g d a ty.
    foreach (c :: Nat) (g' :: DCtx) ->
    DCtxIns c (MkDelta r0 m0) ty0 g g' ->
    DCtxOk g' ->
    DCHasType g d a ty ->
    DCHasType g' d (shiftDTm c a) (shiftDTm c ty)
weakenCHasType c g' ins ok' (CT_Rel d) = CT_Rel (weakenTyping c g' ins ok' d)
weakenCHasType c g' ins ok' (CT_Irrel d) =
    CT_Irrel (weakenTyping c (meetCtxRel g') (dCtxInsMeetRel ins) (ctxOkMeetRel g' ok') d)

-- | Weakening of typing derivations (ICFP 2023, Lemma A.1).
weakenTyping ::
    forall r0 m0 ty0 g m a ty.
    foreach (c :: Nat) (g' :: DCtx) ->
    DCtxIns c (MkDelta r0 m0) ty0 g g' ->
    DCtxOk g' ->
    DHasType g m a ty ->
    DHasType g' m (shiftDTm c a) (shiftDTm c ty)
weakenTyping c _ ins ok' (T_Var x le _ lk) = T_Var (shiftVar c x) le ok' (lookupDCtxIns c ins lk)
weakenTyping _ _ _ ok' (T_TypeP _) = T_TypeP ok'
weakenTyping _ _ _ ok' (T_Type0 _) = T_Type0 ok'
weakenTyping _ _ _ ok' (T_Void _) = T_Void ok'
weakenTyping _ _ _ ok' (T_Nat _) = T_Nat ok'
weakenTyping _ _ _ ok' (T_Tree _) = T_Tree ok'
weakenTyping c g' ins ok' (T_Eq m0 d1 d2) =
    T_Eq m0 (weakenTyping c g' ins ok' d1) (weakenTyping c g' ins ok' d2)
weakenTyping c g' ins ok' (T_PiL0 r0 m0 a dom cod) =
    T_PiL0
        r0
        m0
        (shiftDTm c a)
        (weakenIsDomL0 c g' ins ok' dom)
        ( weakenTyping
            (Succ c)
            (MkDCtxEntry (MkDelta RRel m0) (shiftDTm c a) : g')
            (DCInsS ins)
            (CtxCons ok' (meetRelIsTypeAt g' (dIsDomL0ToTypeAt (weakenIsDomL0 c g' ins ok' dom))))
            cod
        )
weakenTyping c g' ins ok' (T_PiP r0 m0 a dom cod) =
    T_PiP
        r0
        m0
        (shiftDTm c a)
        (weakenIsTypeAt c g' ins ok' dom)
        ( weakenTyping
            (Succ c)
            (MkDCtxEntry (MkDelta RRel m0) (shiftDTm c a) : g')
            (DCInsS ins)
            (CtxCons ok' (meetRelIsTypeAt g' (weakenIsTypeAt c g' ins ok' dom)))
            cod
        )
weakenTyping c g' ins ok' (T_Abs r0 m0 a tyPi body) =
    T_Abs
        r0
        m0
        (shiftDTm c a)
        (weakenIsTypeAt c (meetCtxRel g') (dCtxInsMeetRel ins) (ctxOkMeetRel g' ok') tyPi)
        ( weakenTyping
            (Succ c)
            (MkDCtxEntry (MkDelta r0 m0) (shiftDTm c a) : g')
            (DCInsS ins)
            (CtxCons ok' (dIsTypeAtPiDom (weakenIsTypeAt c (meetCtxRel g') (dCtxInsMeetRel ins) (ctxOkMeetRel g' ok') tyPi)))
            body
        )
weakenTyping c g' ins ok' (T_App r0 m0 arg bTy df dx) =
    case shiftInstDTm Zero c LEZero arg bTy of
        Refl ->
            T_App
                r0
                m0
                (shiftDTm c arg)
                (shiftDTm (Succ c) bTy)
                (weakenTyping c g' ins ok' df)
                (weakenCHasType c g' ins ok' dx)
weakenTyping c g' ins ok' (T_AllL0 d) =
    T_AllL0 (weakenPolyBody (Succ c) (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g') (DCInsS ins) (CtxConsL0Var ok') d)
weakenTyping c g' ins ok' (T_TLamL0 tyB body) =
    T_TLamL0
        ( weakenPolyBody
            (Succ c)
            (MkDCtxEntry (MkDelta RRel ModeL) DType0 : meetCtxRel g')
            (DCInsS (dCtxInsMeetRel ins))
            (CtxConsL0Var (ctxOkMeetRel g' ok'))
            tyB
        )
        (weakenTyping (Succ c) (MkDCtxEntry (MkDelta RIrrel ModeL) DType0 : g') (DCInsS ins) (CtxConsL0Var ok') body)
weakenTyping c g' ins ok' (T_TAppL0 tA bTy df dtA) =
    case shiftInstDTm Zero c LEZero tA bTy of
        Refl ->
            T_TAppL0
                (shiftDTm c tA)
                (shiftDTm (Succ c) bTy)
                (weakenTyping c g' ins ok' df)
                (weakenTyping c (meetCtxRel g') (dCtxInsMeetRel ins) (ctxOkMeetRel g' ok') dtA)
weakenTyping c g' ins ok' (T_Reify m0 tyEq d) =
    T_Reify
        m0
        (weakenIsTypeAt c (meetCtxRel g') (dCtxInsMeetRel ins) (ctxOkMeetRel g' ok') tyEq)
        (weakenDefEqG c [] g' ins ok' d)
weakenTyping c g' ins ok' (T_Conv d ty2 co) =
    T_Conv
        (weakenTyping c g' ins ok' d)
        (weakenIsTypeAt c (meetCtxRel g') (dCtxInsMeetRel ins) (ctxOkMeetRel g' ok') ty2)
        (weakenDefEqG c [] (meetCtxRel g') (dCtxInsMeetRel ins) (ctxOkMeetRel g' ok') co)
weakenTyping _ _ _ ok' (T_Zero _) = T_Zero ok'
weakenTyping c g' ins ok' (T_Succ d) = T_Succ (weakenTyping c g' ins ok' d)
weakenTyping c g' ins ok' (T_Ind a1 motBody leM dMot d1 d2 d3) =
    case shiftInstDTm Zero c LEZero a1 motBody of
        Refl -> case shiftInstDTm Zero c LEZero DZero motBody of
            Refl -> case natStepCodShift c motBody of
                Refl ->
                    T_Ind
                        (shiftDTm c a1)
                        (shiftDTm (Succ c) motBody)
                        leM
                        ( weakenTyping
                            (Succ c)
                            (MkDCtxEntry (MkDelta RRel ModeL) DNat : meetCtxRel g')
                            (DCInsS (dCtxInsMeetRel ins))
                            (CtxCons (ctxOkMeetRel g' ok') (case meetCtxRelIdem g' of Refl -> IsTyPoly (PolyBase (T_Nat (ctxOkMeetRel g' ok')))))
                            dMot
                        )
                        (weakenTyping c g' ins ok' d1)
                        (weakenTyping c g' ins ok' d2)
                        ( weakenTyping
                            (Succ c)
                            (MkDCtxEntry (MkDelta RRel ModeL) DNat : g')
                            (DCInsS ins)
                            (CtxCons ok' (IsTyPoly (PolyBase (T_Nat (ctxOkMeetRel g' ok')))))
                            d3
                        )
weakenTyping _ _ _ ok' (T_Leaf _) = T_Leaf ok'
weakenTyping c g' ins ok' (T_Fork d1 d2) =
    T_Fork (weakenTyping c g' ins ok' d1) (weakenTyping c g' ins ok' d2)
weakenTyping c g' ins ok' (T_TreeInd t motBody leM dMot dt db ds) =
    case shiftInstDTm Zero c LEZero t motBody of
        Refl -> case shiftInstDTm Zero c LEZero DLeaf motBody of
            Refl -> case treeStepTyShift c motBody of
                Refl ->
                    T_TreeInd
                        (shiftDTm c t)
                        (shiftDTm (Succ c) motBody)
                        leM
                        ( weakenTyping
                            (Succ c)
                            (MkDCtxEntry (MkDelta RRel ModeL) DTree : meetCtxRel g')
                            (DCInsS (dCtxInsMeetRel ins))
                            (CtxCons (ctxOkMeetRel g' ok') (case meetCtxRelIdem g' of Refl -> IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel g' ok')))))
                            dMot
                        )
                        (weakenTyping c g' ins ok' dt)
                        (weakenTyping c g' ins ok' db)
                        ( weakenTyping
                            (Succ (Succ c))
                            (MkDCtxEntry (MkDelta RRel ModeL) DTree : MkDCtxEntry (MkDelta RRel ModeL) DTree : g')
                            (DCInsS (DCInsS ins))
                            ( CtxCons
                                (CtxCons ok' (IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel g' ok')))))
                                (IsTyPoly (PolyBase (T_Tree (CtxCons (ctxOkMeetRel g' ok') (case meetCtxRelIdem g' of Refl -> IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel g' ok'))))))))
                            )
                            ds
                        )

-- | Weakening inside the inner congruence context @g0@ of 'DDefEq'.
weakenDefEqG0 ::
    forall r0 m0 ty0 g0 m co a b.
    foreach (c :: Nat) (g0' :: DCtx) (g :: DCtx) ->
    DCtxIns c (MkDelta r0 m0) ty0 g0 g0' ->
    DCtxOk (appCtx g0' g) ->
    DDefEq g g0 m co a b ->
    DDefEq g g0' m (shiftDCo c co) (shiftDTm c a) (shiftDTm c b)
weakenDefEqG0 c g0' _ ins ok' (E_Reflect g0 a0 a b le _ da0 da db) =
    case dCtxInsLen ins of
        (Refl, leC) -> case shiftDTmNShiftTop c (lenCtx g0) leC a0 of
            Refl -> case shiftDTmNShiftTop c (lenCtx g0) leC a of
                Refl -> case shiftDTmNShiftTop c (lenCtx g0) leC b of
                    Refl -> E_Reflect g0' a0 a b le ok' da0 da db
weakenDefEqG0 c g0' g ins ok' (E_Refl d) =
    E_Refl (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' d)
weakenDefEqG0 c g0' g ins ok' (E_Sym d) = E_Sym (weakenDefEqG0 c g0' g ins ok' d)
weakenDefEqG0 c g0' g ins ok' (E_Trans d1 d2) =
    E_Trans (weakenDefEqG0 c g0' g ins ok' d1) (weakenDefEqG0 c g0' g ins ok' d2)
weakenDefEqG0 c g0' g ins ok' (E_Red ab d) =
    E_Red
        (weakenABeta c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' ab)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' d)
weakenDefEqG0 c g0' g ins ok' (E_ConvCong d d1 d2) =
    E_ConvCong
        (weakenDefEqG0 c g0' g ins ok' d)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' d1)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' d2)
weakenDefEqG0 c g0' g ins ok' (E_EqCong m0 d1 d2 dEq) =
    E_EqCong
        m0
        (weakenDefEqG0 c g0' g ins ok' d1)
        (weakenDefEqG0 c g0' g ins ok' d2)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' dEq)
weakenDefEqG0 c g0' g ins ok' (E_ReifyCong m0 _ d1 d2) =
    E_ReifyCong
        m0
        ok'
        (weakenDefEqG c [] (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' d1)
        (weakenDefEqG c [] (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' d2)
weakenDefEqG0 c g0' g ins ok' (E_PiCong r0 m0 g1 a1 b2 d1 d2 t1 t2) =
    case rebindCastShift c g1 b2 of
        Refl ->
            E_PiCong
                r0
                m0
                (shiftDCo c g1)
                (shiftDTm c a1)
                (shiftDTm (Succ c) b2)
                (weakenDefEqG0 c g0' g ins ok' d1)
                ( weakenDefEqG0
                    (Succ c)
                    (MkDCtxEntry (MkDelta RRel m0) (shiftDTm c a1) : g0')
                    g
                    (DCInsS ins)
                    (CtxCons ok' (meetRelIsTypeAt (appCtx g0' g) (dIsTypeAtPiDom (weakenIsTypeAt c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' t1))))
                    d2
                )
                (weakenIsTypeAt c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' t1)
                (weakenIsTypeAt c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' t2)
weakenDefEqG0 c g0' g ins ok' (E_AbsCong r0 m0 ty dTy d dAbs) =
    E_AbsCong
        r0
        m0
        (shiftDTm c ty)
        (weakenIsTypeAt c (meetCtxRel (appCtx g0' g)) (dCtxInsMeetRel (dCtxInsAppG0 @g ins)) (ctxOkMeetRel (appCtx g0' g) ok') dTy)
        ( weakenDefEqG0
            (Succ c)
            (MkDCtxEntry (MkDelta r0 m0) (shiftDTm c ty) : g0')
            g
            (DCInsS ins)
            (CtxCons ok' (weakenIsTypeAt c (meetCtxRel (appCtx g0' g)) (dCtxInsMeetRel (dCtxInsAppG0 @g ins)) (ctxOkMeetRel (appCtx g0' g) ok') dTy))
            d
        )
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' dAbs)
weakenDefEqG0 c g0' g ins ok' (E_AppCong m0 d1 d2 t1 t2 d3) =
    E_AppCong
        m0
        (weakenDefEqG0 c g0' g ins ok' d1)
        (weakenDefEqG0 c g0' g ins ok' d2)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' t1)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' t2)
        (weakenDefEqG c [] (meetCtxRel (appCtx g0' g)) (dCtxInsMeetRel (dCtxInsAppG0 @g ins)) (ctxOkMeetRel (appCtx g0' g) ok') d3)
weakenDefEqG0 c g0' g ins ok' (E_AppCongIrrel m0 d1 b1 b2 t1 t2 d3) =
    E_AppCongIrrel
        m0
        (weakenDefEqG0 c g0' g ins ok' d1)
        (weakenTyping c (meetCtxRel (appCtx g0' g)) (dCtxInsMeetRel (dCtxInsAppG0 @g ins)) (ctxOkMeetRel (appCtx g0' g) ok') b1)
        (weakenTyping c (meetCtxRel (appCtx g0' g)) (dCtxInsMeetRel (dCtxInsAppG0 @g ins)) (ctxOkMeetRel (appCtx g0' g) ok') b2)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' t1)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' t2)
        (weakenDefEqG c [] (meetCtxRel (appCtx g0' g)) (dCtxInsMeetRel (dCtxInsAppG0 @g ins)) (ctxOkMeetRel (appCtx g0' g) ok') d3)
weakenDefEqG0 c g0' g ins ok' (E_AllL0Cong d b1 b2) =
    E_AllL0Cong
        (weakenDefEqG0 (Succ c) (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g0') g (DCInsS ins) (CtxConsL0Var ok') d)
        (weakenPolyBody (Succ c) (MkDCtxEntry (MkDelta RRel ModeL) DType0 : appCtx g0' g) (DCInsS (dCtxInsAppG0 @g ins)) (CtxConsL0Var ok') b1)
        (weakenPolyBody (Succ c) (MkDCtxEntry (MkDelta RRel ModeL) DType0 : appCtx g0' g) (DCInsS (dCtxInsAppG0 @g ins)) (CtxConsL0Var ok') b2)
weakenDefEqG0 c g0' g ins ok' (E_TLamL0Cong d dLam) =
    E_TLamL0Cong
        (weakenDefEqG0 (Succ c) (MkDCtxEntry (MkDelta RIrrel ModeL) DType0 : g0') g (DCInsS ins) (CtxConsL0Var ok') d)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' dLam)
weakenDefEqG0 c g0' g ins ok' (E_TAppL0Cong d1 a1 a2 t1 t2 d3) =
    E_TAppL0Cong
        (weakenDefEqG0 c g0' g ins ok' d1)
        (weakenTyping c (meetCtxRel (appCtx g0' g)) (dCtxInsMeetRel (dCtxInsAppG0 @g ins)) (ctxOkMeetRel (appCtx g0' g) ok') a1)
        (weakenTyping c (meetCtxRel (appCtx g0' g)) (dCtxInsMeetRel (dCtxInsAppG0 @g ins)) (ctxOkMeetRel (appCtx g0' g) ok') a2)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' t1)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' t2)
        (weakenDefEqG c [] (meetCtxRel (appCtx g0' g)) (dCtxInsMeetRel (dCtxInsAppG0 @g ins)) (ctxOkMeetRel (appCtx g0' g) ok') d3)
weakenDefEqG0 c g0' g ins ok' (E_PiFst m0 leM d) = E_PiFst m0 leM (weakenDefEqG0 c g0' g ins ok' d)
weakenDefEqG0 c g0' g ins ok' (E_PiSnd m0 a1 a2 b1 b2 g2 leM d d1 da2 dg2 dconv) =
    case shiftInstDTm Zero c LEZero (DConv a1 g2) b1 of
        Refl -> case shiftInstDTm Zero c LEZero a2 b2 of
            Refl ->
                E_PiSnd
                    m0
                    (shiftDTm c a1)
                    (shiftDTm c a2)
                    (shiftDTm (Succ c) b1)
                    (shiftDTm (Succ c) b2)
                    (shiftDCo c g2)
                    leM
                    (weakenDefEqG0 c g0' g ins ok' d)
                    (weakenDefEqG0 c g0' g ins ok' d1)
                    (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' da2)
                    (weakenDefEqG c [] (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' dg2)
                    (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' dconv)
weakenDefEqG0 c g0' g ins ok' (E_AllL0Inst a b1 b2 d da) =
    case shiftInstDTm Zero c LEZero a b1 of
        Refl -> case shiftInstDTm Zero c LEZero a b2 of
            Refl ->
                E_AllL0Inst
                    (shiftDTm c a)
                    (shiftDTm (Succ c) b1)
                    (shiftDTm (Succ c) b2)
                    (weakenDefEqG0 c g0' g ins ok' d)
                    (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' da)
weakenDefEqG0 c g0' g ins ok' (E_SuccCong d da) =
    E_SuccCong
        (weakenDefEqG0 c g0' g ins ok' d)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' da)
weakenDefEqG0 c g0' g ins ok' (E_IndCong d1 d2 d3 t1 t2 d4) =
    E_IndCong
        (weakenDefEqG0 c g0' g ins ok' d1)
        (weakenDefEqG0 c g0' g ins ok' d2)
        ( weakenDefEqG0
            (Succ c)
            (MkDCtxEntry (MkDelta RRel ModeL) DNat : g0')
            g
            (DCInsS ins)
            (CtxCons ok' (IsTyPoly (PolyBase (T_Nat (ctxOkMeetRel (appCtx g0' g) ok')))))
            d3
        )
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' t1)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' t2)
        (weakenDefEqG c [] (meetCtxRel (appCtx g0' g)) (dCtxInsMeetRel (dCtxInsAppG0 @g ins)) (ctxOkMeetRel (appCtx g0' g) ok') d4)
weakenDefEqG0 c g0' g ins ok' (E_ForkCong d1 d2 dl dr) =
    E_ForkCong
        (weakenDefEqG0 c g0' g ins ok' d1)
        (weakenDefEqG0 c g0' g ins ok' d2)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' dl)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' dr)
weakenDefEqG0 c g0' g ins ok' (E_TreeIndCong d1 d2 d3 t1 t2 d4) =
    E_TreeIndCong
        (weakenDefEqG0 c g0' g ins ok' d1)
        (weakenDefEqG0 c g0' g ins ok' d2)
        ( weakenDefEqG0
            (Succ (Succ c))
            (MkDCtxEntry (MkDelta RRel ModeL) DTree : MkDCtxEntry (MkDelta RRel ModeL) DTree : g0')
            g
            (DCInsS (DCInsS ins))
            ( CtxCons
                (CtxCons ok' (IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel (appCtx g0' g) ok')))))
                (IsTyPoly (PolyBase (T_Tree (CtxCons (ctxOkMeetRel (appCtx g0' g) ok') (case meetCtxRelIdem (appCtx g0' g) of Refl -> IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel (appCtx g0' g) ok'))))))))
            )
            d3
        )
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' t1)
        (weakenTyping c (appCtx g0' g) (dCtxInsAppG0 @g ins) ok' t2)
        (weakenDefEqG c [] (meetCtxRel (appCtx g0' g)) (dCtxInsMeetRel (dCtxInsAppG0 @g ins)) (ctxOkMeetRel (appCtx g0' g) ok') d4)

ctxOkDropPrefix :: foreach (g0 :: DCtx) -> DCtxOk (appCtx g0 g) -> DCtxOk g
ctxOkDropPrefix [] ok = ok
ctxOkDropPrefix (_ : g0) (CtxCons ok _) = ctxOkDropPrefix g0 ok
ctxOkDropPrefix (_ : g0) (CtxConsL0Var ok) = ctxOkDropPrefix g0 ok

-- | Weakening inside the outer reflection context @g@ of 'DDefEq'.
weakenDefEqG ::
    forall r0 m0 ty0 g m co a b.
    foreach (c :: Nat) (g0 :: DCtx) (g' :: DCtx) ->
    DCtxIns c (MkDelta r0 m0) ty0 g g' ->
    DCtxOk (appCtx (shiftCtxAt c g0) g') ->
    DDefEq g g0 m co a b ->
    DDefEq g' (shiftCtxAt c g0) m (shiftDCo (addNat (lenCtx g0) c) co) (shiftDTm (addNat (lenCtx g0) c) a) (shiftDTm (addNat (lenCtx g0) c) b)
weakenDefEqG c g0 g' ins ok' (E_Reflect _ a0 a b le _ da0 da db) =
    case lenCtxShiftAt c g0 of
        Refl -> case shiftDTmNShiftAt (lenCtx g0) c a0 of
            Refl -> case shiftDTmNShiftAt (lenCtx g0) c a of
                Refl -> case shiftDTmNShiftAt (lenCtx g0) c b of
                    Refl ->
                        E_Reflect
                            (shiftCtxAt c g0)
                            (shiftDTm c a0)
                            (shiftDTm c a)
                            (shiftDTm c b)
                            le
                            ok'
                            (weakenTyping c g' ins (ctxOkDropPrefix (shiftCtxAt c g0) ok') da0)
                            (weakenTyping c g' ins (ctxOkDropPrefix (shiftCtxAt c g0) ok') da)
                            (weakenTyping c g' ins (ctxOkDropPrefix (shiftCtxAt c g0) ok') db)
weakenDefEqG c g0 g' ins ok' (E_Refl d) =
    E_Refl (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' d)
weakenDefEqG c g0 g' ins ok' (E_Sym d) = E_Sym (weakenDefEqG c g0 g' ins ok' d)
weakenDefEqG c g0 g' ins ok' (E_Trans d1 d2) =
    E_Trans (weakenDefEqG c g0 g' ins ok' d1) (weakenDefEqG c g0 g' ins ok' d2)
weakenDefEqG c g0 g' ins ok' (E_Red ab d) =
    E_Red
        (weakenABeta (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' ab)
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' d)
weakenDefEqG c g0 g' ins ok' (E_ConvCong d d1 d2) =
    E_ConvCong
        (weakenDefEqG c g0 g' ins ok' d)
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' d1)
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' d2)
weakenDefEqG c g0 g' ins ok' (E_EqCong m0 d1 d2 dEq) =
    E_EqCong
        m0
        (weakenDefEqG c g0 g' ins ok' d1)
        (weakenDefEqG c g0 g' ins ok' d2)
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' dEq)
weakenDefEqG c g0 g' ins ok' (E_ReifyCong m0 _ d1 d2) =
    E_ReifyCong
        m0
        ok'
        (weakenDefEqG (addNat (lenCtx g0) c) [] (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' d1)
        (weakenDefEqG (addNat (lenCtx g0) c) [] (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' d2)
weakenDefEqG c g0 g' ins ok' (E_PiCong r0 m0 g1 a1 b2 d1 d2 t1 t2) =
    case rebindCastShift (addNat (lenCtx g0) c) g1 b2 of
        Refl ->
            E_PiCong
                r0
                m0
                (shiftDCo (addNat (lenCtx g0) c) g1)
                (shiftDTm (addNat (lenCtx g0) c) a1)
                (shiftDTm (Succ (addNat (lenCtx g0) c)) b2)
                (weakenDefEqG c g0 g' ins ok' d1)
                ( weakenDefEqG
                    c
                    (MkDCtxEntry (MkDelta RRel m0) a1 : g0)
                    g'
                    ins
                    ( CtxCons
                        ok'
                        ( meetRelIsTypeAt
                            (appCtx (shiftCtxAt c g0) g')
                            (dIsTypeAtPiDom (weakenIsTypeAt (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' t1))
                        )
                    )
                    d2
                )
                (weakenIsTypeAt (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' t1)
                (weakenIsTypeAt (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' t2)
weakenDefEqG c g0 g' ins ok' (E_AbsCong r0 m0 ty dTy d dAbs) =
    E_AbsCong
        r0
        m0
        (shiftDTm (addNat (lenCtx g0) c) ty)
        ( weakenIsTypeAt
            (addNat (lenCtx g0) c)
            (meetCtxRel (appCtx (shiftCtxAt c g0) g'))
            (dCtxInsMeetRel (dCtxInsAppG g0 ins))
            (ctxOkMeetRel (appCtx (shiftCtxAt c g0) g') ok')
            dTy
        )
        ( weakenDefEqG
            c
            (MkDCtxEntry (MkDelta r0 m0) ty : g0)
            g'
            ins
            ( CtxCons
                ok'
                ( weakenIsTypeAt
                    (addNat (lenCtx g0) c)
                    (meetCtxRel (appCtx (shiftCtxAt c g0) g'))
                    (dCtxInsMeetRel (dCtxInsAppG g0 ins))
                    (ctxOkMeetRel (appCtx (shiftCtxAt c g0) g') ok')
                    dTy
                )
            )
            d
        )
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' dAbs)
weakenDefEqG c g0 g' ins ok' (E_AppCong m0 d1 d2 t1 t2 d3) =
    E_AppCong
        m0
        (weakenDefEqG c g0 g' ins ok' d1)
        (weakenDefEqG c g0 g' ins ok' d2)
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' t1)
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' t2)
        ( weakenDefEqG
            (addNat (lenCtx g0) c)
            []
            (meetCtxRel (appCtx (shiftCtxAt c g0) g'))
            (dCtxInsMeetRel (dCtxInsAppG g0 ins))
            (ctxOkMeetRel (appCtx (shiftCtxAt c g0) g') ok')
            d3
        )
weakenDefEqG c g0 g' ins ok' (E_AppCongIrrel m0 d1 b1 b2 t1 t2 d3) =
    E_AppCongIrrel
        m0
        (weakenDefEqG c g0 g' ins ok' d1)
        ( weakenTyping
            (addNat (lenCtx g0) c)
            (meetCtxRel (appCtx (shiftCtxAt c g0) g'))
            (dCtxInsMeetRel (dCtxInsAppG g0 ins))
            (ctxOkMeetRel (appCtx (shiftCtxAt c g0) g') ok')
            b1
        )
        ( weakenTyping
            (addNat (lenCtx g0) c)
            (meetCtxRel (appCtx (shiftCtxAt c g0) g'))
            (dCtxInsMeetRel (dCtxInsAppG g0 ins))
            (ctxOkMeetRel (appCtx (shiftCtxAt c g0) g') ok')
            b2
        )
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' t1)
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' t2)
        ( weakenDefEqG
            (addNat (lenCtx g0) c)
            []
            (meetCtxRel (appCtx (shiftCtxAt c g0) g'))
            (dCtxInsMeetRel (dCtxInsAppG g0 ins))
            (ctxOkMeetRel (appCtx (shiftCtxAt c g0) g') ok')
            d3
        )
weakenDefEqG c g0 g' ins ok' (E_AllL0Cong d b1 b2) =
    E_AllL0Cong
        (weakenDefEqG c (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g0) g' ins (CtxConsL0Var ok') d)
        ( weakenPolyBody
            (Succ (addNat (lenCtx g0) c))
            (MkDCtxEntry (MkDelta RRel ModeL) DType0 : appCtx (shiftCtxAt c g0) g')
            (DCInsS (dCtxInsAppG g0 ins))
            (CtxConsL0Var ok')
            b1
        )
        ( weakenPolyBody
            (Succ (addNat (lenCtx g0) c))
            (MkDCtxEntry (MkDelta RRel ModeL) DType0 : appCtx (shiftCtxAt c g0) g')
            (DCInsS (dCtxInsAppG g0 ins))
            (CtxConsL0Var ok')
            b2
        )
weakenDefEqG c g0 g' ins ok' (E_TLamL0Cong d dLam) =
    E_TLamL0Cong
        (weakenDefEqG c (MkDCtxEntry (MkDelta RIrrel ModeL) DType0 : g0) g' ins (CtxConsL0Var ok') d)
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' dLam)
weakenDefEqG c g0 g' ins ok' (E_TAppL0Cong d1 a1 a2 t1 t2 d3) =
    E_TAppL0Cong
        (weakenDefEqG c g0 g' ins ok' d1)
        ( weakenTyping
            (addNat (lenCtx g0) c)
            (meetCtxRel (appCtx (shiftCtxAt c g0) g'))
            (dCtxInsMeetRel (dCtxInsAppG g0 ins))
            (ctxOkMeetRel (appCtx (shiftCtxAt c g0) g') ok')
            a1
        )
        ( weakenTyping
            (addNat (lenCtx g0) c)
            (meetCtxRel (appCtx (shiftCtxAt c g0) g'))
            (dCtxInsMeetRel (dCtxInsAppG g0 ins))
            (ctxOkMeetRel (appCtx (shiftCtxAt c g0) g') ok')
            a2
        )
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' t1)
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' t2)
        ( weakenDefEqG
            (addNat (lenCtx g0) c)
            []
            (meetCtxRel (appCtx (shiftCtxAt c g0) g'))
            (dCtxInsMeetRel (dCtxInsAppG g0 ins))
            (ctxOkMeetRel (appCtx (shiftCtxAt c g0) g') ok')
            d3
        )
weakenDefEqG c g0 g' ins ok' (E_PiFst m0 leM d) = E_PiFst m0 leM (weakenDefEqG c g0 g' ins ok' d)
weakenDefEqG c g0 g' ins ok' (E_PiSnd m0 a1 a2 b1 b2 g2 leM d d1 da2 dg2 dconv) =
    case shiftInstDTm Zero (addNat (lenCtx g0) c) LEZero (DConv a1 g2) b1 of
        Refl -> case shiftInstDTm Zero (addNat (lenCtx g0) c) LEZero a2 b2 of
            Refl ->
                E_PiSnd
                    m0
                    (shiftDTm (addNat (lenCtx g0) c) a1)
                    (shiftDTm (addNat (lenCtx g0) c) a2)
                    (shiftDTm (Succ (addNat (lenCtx g0) c)) b1)
                    (shiftDTm (Succ (addNat (lenCtx g0) c)) b2)
                    (shiftDCo (addNat (lenCtx g0) c) g2)
                    leM
                    (weakenDefEqG c g0 g' ins ok' d)
                    (weakenDefEqG c g0 g' ins ok' d1)
                    (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' da2)
                    (weakenDefEqG (addNat (lenCtx g0) c) [] (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' dg2)
                    (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' dconv)
weakenDefEqG c g0 g' ins ok' (E_AllL0Inst a b1 b2 d da) =
    case shiftInstDTm Zero (addNat (lenCtx g0) c) LEZero a b1 of
        Refl -> case shiftInstDTm Zero (addNat (lenCtx g0) c) LEZero a b2 of
            Refl ->
                E_AllL0Inst
                    (shiftDTm (addNat (lenCtx g0) c) a)
                    (shiftDTm (Succ (addNat (lenCtx g0) c)) b1)
                    (shiftDTm (Succ (addNat (lenCtx g0) c)) b2)
                    (weakenDefEqG c g0 g' ins ok' d)
                    (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' da)
weakenDefEqG c g0 g' ins ok' (E_SuccCong d da) =
    E_SuccCong
        (weakenDefEqG c g0 g' ins ok' d)
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' da)
weakenDefEqG c g0 g' ins ok' (E_IndCong d1 d2 d3 t1 t2 d4) =
    E_IndCong
        (weakenDefEqG c g0 g' ins ok' d1)
        (weakenDefEqG c g0 g' ins ok' d2)
        ( weakenDefEqG
            c
            (MkDCtxEntry (MkDelta RRel ModeL) DNat : g0)
            g'
            ins
            (CtxCons ok' (IsTyPoly (PolyBase (T_Nat (ctxOkMeetRel (appCtx (shiftCtxAt c g0) g') ok')))))
            d3
        )
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' t1)
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' t2)
        ( weakenDefEqG
            (addNat (lenCtx g0) c)
            []
            (meetCtxRel (appCtx (shiftCtxAt c g0) g'))
            (dCtxInsMeetRel (dCtxInsAppG g0 ins))
            (ctxOkMeetRel (appCtx (shiftCtxAt c g0) g') ok')
            d4
        )
weakenDefEqG c g0 g' ins ok' (E_ForkCong d1 d2 dl dr) =
    E_ForkCong
        (weakenDefEqG c g0 g' ins ok' d1)
        (weakenDefEqG c g0 g' ins ok' d2)
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' dl)
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' dr)
weakenDefEqG c g0 g' ins ok' (E_TreeIndCong d1 d2 d3 t1 t2 d4) =
    E_TreeIndCong
        (weakenDefEqG c g0 g' ins ok' d1)
        (weakenDefEqG c g0 g' ins ok' d2)
        ( weakenDefEqG
            c
            (MkDCtxEntry (MkDelta RRel ModeL) DTree : MkDCtxEntry (MkDelta RRel ModeL) DTree : g0)
            g'
            ins
            ( CtxCons
                (CtxCons ok' (IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel (appCtx (shiftCtxAt c g0) g') ok')))))
                ( IsTyPoly
                    ( PolyBase
                        ( T_Tree
                            ( CtxCons
                                (ctxOkMeetRel (appCtx (shiftCtxAt c g0) g') ok')
                                ( case meetCtxRelIdem (appCtx (shiftCtxAt c g0) g') of
                                    Refl -> IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel (appCtx (shiftCtxAt c g0) g') ok')))
                                )
                            )
                        )
                    )
                )
            )
            d3
        )
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' t1)
        (weakenTyping (addNat (lenCtx g0) c) (appCtx (shiftCtxAt c g0) g') (dCtxInsAppG g0 ins) ok' t2)
        ( weakenDefEqG
            (addNat (lenCtx g0) c)
            []
            (meetCtxRel (appCtx (shiftCtxAt c g0) g'))
            (dCtxInsMeetRel (dCtxInsAppG g0 ins))
            (ctxOkMeetRel (appCtx (shiftCtxAt c g0) g') ok')
            d4
        )

weakenABeta ::
    forall r0 m0 ty0 g m a b.
    foreach (c :: Nat) (g' :: DCtx) ->
    DCtxIns c (MkDelta r0 m0) ty0 g g' ->
    DCtxOk g' ->
    DABeta g m a b ->
    DABeta g' m (shiftDTm c a) (shiftDTm c b)
weakenABeta c g' ins ok' (AB_ConvRefl d co) =
    AB_ConvRefl
        (weakenTyping c g' ins ok' d)
        (weakenDefEqG c [] (meetCtxRel g') (dCtxInsMeetRel ins) (ctxOkMeetRel g' ok') co)
weakenABeta c g' ins ok' (AB_AppAbs arg body d) =
    case shiftInstDTm Zero c LEZero arg body of
        Refl -> AB_AppAbs (shiftDTm c arg) (shiftDTm (Succ c) body) (weakenTyping c g' ins ok' d)
weakenABeta c g' ins ok' (AB_TAppL0Beta tA body d) =
    case shiftInstDTm Zero c LEZero tA body of
        Refl -> AB_TAppL0Beta (shiftDTm c tA) (shiftDTm (Succ c) body) (weakenTyping c g' ins ok' d)
weakenABeta c g' ins ok' (AB_Combine d) = AB_Combine (weakenTyping c g' ins ok' d)
weakenABeta c g' ins ok' (AB_AbsPush r0 mDom m0 co ty1 ty2 b1 b2 a1 d le dco) =
    case rebindCastShift c (DCoPiFst m0 co) a1 of
        Refl -> case rebindCoShift c co m0 (DCoPiFst m0 co) of
            Refl ->
                AB_AbsPush
                    r0
                    mDom
                    m0
                    (shiftDCo c co)
                    (shiftDTm c ty1)
                    (shiftDTm c ty2)
                    (shiftDTm (Succ c) b1)
                    (shiftDTm (Succ c) b2)
                    (shiftDTm (Succ c) a1)
                    (weakenTyping c g' ins ok' d)
                    le
                    (weakenDefEqG c [] (meetCtxRel g') (dCtxInsMeetRel ins) (ctxOkMeetRel g' ok') dco)
weakenABeta c g' ins ok' (AB_TLamL0Push co ty1 ty2 d le dco) =
    case shiftShiftDCo (LEZero :: LE Zero c) co of
        Refl ->
            AB_TLamL0Push
                (shiftDCo c co)
                (shiftDTm (Succ c) ty1)
                (shiftDTm (Succ c) ty2)
                (weakenTyping c g' ins ok' d)
                le
                (weakenDefEqG c [] (meetCtxRel g') (dCtxInsMeetRel ins) (ctxOkMeetRel g' ok') dco)
weakenABeta c g' ins ok' (AB_IndZero d) = AB_IndZero (weakenTyping c g' ins ok' d)
weakenABeta c g' ins ok' (AB_IndSucc n a2 a3 d) =
    case shiftInstDTm Zero c LEZero n a3 of
        Refl -> AB_IndSucc (shiftDTm c n) (shiftDTm c a2) (shiftDTm (Succ c) a3) (weakenTyping c g' ins ok' d)
weakenABeta c g' ins ok' (AB_TreeIndLeaf d) = AB_TreeIndLeaf (weakenTyping c g' ins ok' d)
weakenABeta c g' ins ok' (AB_TreeIndFork l r b step d) =
    case substDTm2Shift c l r step of
        Refl -> AB_TreeIndFork (shiftDTm c l) (shiftDTm c r) (shiftDTm c b) (shiftDTm (Succ (Succ c)) step) (weakenTyping c g' ins ok' d)

--------------------------------------------------------------------------------
-- Closedness of empty-context derivations
--------------------------------------------------------------------------------

lookupDCtxLt :: LookupDCtx g x d ty -> LTNat x (lenCtx g)
lookupDCtxLt (LDHere _) = ltZeroSucc
lookupDCtxLt (LDThere _ lk) = LESucc (lookupDCtxLt lk)

lenCtxApp :: forall g. foreach (g0 :: DCtx) -> lenCtx (appCtx g0 g) :~: addNat (lenCtx g0) (lenCtx g)
lenCtxApp [] = Refl
lenCtxApp (_ : g0) = case lenCtxApp @g g0 of Refl -> Refl

data SubAdd (k :: Nat) (m :: Nat) (c :: Nat) where
    MkSubAdd :: forall k m c. foreach (c' :: Nat) -> addNat k c' :~: c -> LE m c' -> SubAdd k m c

subAdd :: forall m. foreach (k :: Nat) (c :: Nat) -> LE (addNat k m) c -> SubAdd k m c
subAdd Zero c le = MkSubAdd c Refl le
subAdd (Succ k) (Succ c1) (LESucc le) = case subAdd @m k c1 le of
    MkSubAdd c' Refl le' -> MkSubAdd c' Refl le'

polyBodyShiftAt ::
    forall g m b.
    foreach (c :: Nat) ->
    LE (lenCtx g) c ->
    DIsPolyBody g m b ->
    shiftDTm c b :~: b
polyBodyShiftAt c le (PolyBase d) = typingShiftAt c le d
polyBodyShiftAt c le (PolyAll d) = case polyBodyShiftAt (Succ c) (LESucc le) d of Refl -> Refl

isTypeAtShiftAt ::
    forall g m a.
    foreach (c :: Nat) ->
    LE (lenCtx g) c ->
    DIsTypeAt g m a ->
    shiftDTm c a :~: a
isTypeAtShiftAt c le (IsTyPoly d) = polyBodyShiftAt c le d
isTypeAtShiftAt c le (IsTyProg d) = typingShiftAt c le d

isDomL0ShiftAt ::
    forall g m0 a.
    foreach (c :: Nat) ->
    LE (lenCtx g) c ->
    DIsDomL0 g m0 a ->
    shiftDTm c a :~: a
isDomL0ShiftAt c le (DomL0 d) = typingShiftAt c le d
isDomL0ShiftAt c le (DomP d) = isTypeAtShiftAt c le d

typingShiftAt ::
    forall g m a ty.
    foreach (c :: Nat) ->
    LE (lenCtx g) c ->
    DHasType g m a ty ->
    shiftDTm c a :~: a
typingShiftAt c le (T_Var x _ _ lk) = case shiftVarLt c x (ltLeTrans (lookupDCtxLt lk) le) of Refl -> Refl
typingShiftAt _ _ (T_TypeP _) = Refl
typingShiftAt _ _ (T_Type0 _) = Refl
typingShiftAt _ _ (T_Void _) = Refl
typingShiftAt _ _ (T_Nat _) = Refl
typingShiftAt _ _ (T_Tree _) = Refl
typingShiftAt c le (T_Eq _ d1 d2) = case typingShiftAt c le d1 of
    Refl -> case typingShiftAt c le d2 of Refl -> Refl
typingShiftAt c le (T_PiL0 _ _ _ dom cod) = case isDomL0ShiftAt c le dom of
    Refl -> case typingShiftAt (Succ c) (LESucc le) cod of Refl -> Refl
typingShiftAt c le (T_PiP _ _ _ dom cod) = case isTypeAtShiftAt c le dom of
    Refl -> case typingShiftAt (Succ c) (LESucc le) cod of Refl -> Refl
typingShiftAt c le (T_Abs _ _ _ tyPi body) =
    case typingShiftAt (Succ c) (LESucc le) body of
        Refl -> case typingCtxOk body of
            CtxCons ok _ -> case ctxOkLenMeetRel ok of
                Refl -> case tyPi of
                    IsTyPoly (PolyBase (T_PiL0 _ _ _ dom _)) -> case isDomL0ShiftAt c le dom of Refl -> Refl
                    IsTyProg (T_PiP _ _ _ dom _) -> case isTypeAtShiftAt c le dom of Refl -> Refl
            CtxConsL0Var ok -> case ctxOkLenMeetRel ok of
                Refl -> case tyPi of
                    IsTyPoly (PolyBase (T_PiL0 _ _ _ dom _)) -> case isDomL0ShiftAt c le dom of Refl -> Refl
                    IsTyProg (T_PiP _ _ _ dom _) -> case isTypeAtShiftAt c le dom of Refl -> Refl
typingShiftAt c le (T_App _ _ _ _ df dx) = case typingShiftAt c le df of
    Refl -> case dx of
        CT_Rel d -> case typingShiftAt c le d of Refl -> Refl
        CT_Irrel d -> case ctxOkLenMeetRel (typingCtxOk df) of
            Refl -> case typingShiftAt c le d of Refl -> Refl
typingShiftAt c le (T_AllL0 d) = case polyBodyShiftAt (Succ c) (LESucc le) d of Refl -> Refl
typingShiftAt c le (T_TLamL0 _ body) = case typingShiftAt (Succ c) (LESucc le) body of Refl -> Refl
typingShiftAt c le (T_TAppL0 _ _ df dtA) = case typingShiftAt c le df of
    Refl -> case ctxOkLenMeetRel (typingCtxOk df) of
        Refl -> case typingShiftAt c le dtA of Refl -> Refl
typingShiftAt c le (T_Reify _ _ d) = case defEqShiftAt c le d of Refl -> Refl
typingShiftAt c le (T_Conv d _ co) = case typingShiftAt c le d of
    Refl -> case ctxOkLenMeetRel (typingCtxOk d) of
        Refl -> case defEqShiftAt c le co of Refl -> Refl
typingShiftAt _ _ (T_Zero _) = Refl
typingShiftAt c le (T_Succ d) = case typingShiftAt c le d of Refl -> Refl
typingShiftAt c le (T_Ind _ _ _ dMot d1 d2 d3) =
    case typingShiftAt c le d1 of
        Refl -> case typingShiftAt c le d2 of
            Refl -> case typingShiftAt (Succ c) (LESucc le) d3 of
                Refl -> case ctxOkLenMeetRel (typingCtxOk d1) of
                    Refl -> case typingShiftAt (Succ c) (LESucc le) dMot of Refl -> Refl
typingShiftAt _ _ (T_Leaf _) = Refl
typingShiftAt c le (T_Fork d1 d2) = case typingShiftAt c le d1 of
    Refl -> case typingShiftAt c le d2 of Refl -> Refl
typingShiftAt c le (T_TreeInd _ _ _ dMot dt db ds) =
    case typingShiftAt c le dt of
        Refl -> case typingShiftAt c le db of
            Refl -> case typingShiftAt (Succ (Succ c)) (LESucc (LESucc le)) ds of
                Refl -> case ctxOkLenMeetRel (typingCtxOk dt) of
                    Refl -> case typingShiftAt (Succ c) (LESucc le) dMot of Refl -> Refl

ctxOkLenMeetRel :: DCtxOk g -> lenCtx (meetCtxRel g) :~: lenCtx g
ctxOkLenMeetRel CtxNil = Refl
ctxOkLenMeetRel (CtxCons ok _) = case ctxOkLenMeetRel ok of Refl -> Refl
ctxOkLenMeetRel (CtxConsL0Var ok) = case ctxOkLenMeetRel ok of Refl -> Refl

aBetaShiftAt ::
    forall g m a b.
    foreach (c :: Nat) ->
    LE (lenCtx g) c ->
    DABeta g m a b ->
    shiftDTm c a :~: a
aBetaShiftAt c le (AB_ConvRefl d _) = typingShiftAt c le d
aBetaShiftAt c le (AB_AppAbs _ _ d) = typingShiftAt c le d
aBetaShiftAt c le (AB_TAppL0Beta _ _ d) = typingShiftAt c le d
aBetaShiftAt c le (AB_Combine d) = typingShiftAt c le d
aBetaShiftAt c le (AB_AbsPush _ _ _ _ _ _ _ _ _ d _ _) = typingShiftAt c le d
aBetaShiftAt c le (AB_TLamL0Push _ _ _ d _ _) = typingShiftAt c le d
aBetaShiftAt c le (AB_IndZero d) = typingShiftAt c le d
aBetaShiftAt c le (AB_IndSucc _ _ _ d) = typingShiftAt c le d
aBetaShiftAt c le (AB_TreeIndLeaf d) = typingShiftAt c le d
aBetaShiftAt c le (AB_TreeIndFork _ _ _ _ d) = typingShiftAt c le d

defEqShiftAt ::
    forall g g0 m co a b.
    foreach (c :: Nat) ->
    LE (lenCtx (appCtx g0 g)) c ->
    DDefEq g g0 m co a b ->
    shiftDCo c co :~: co
defEqShiftAt c le (E_Reflect g0 a0 _ _ _ _ da0 _ _) =
    case lenCtxApp @g g0 of
        Refl -> case subAdd @(lenCtx g) (lenCtx g0) c le of
            MkSubAdd c' Refl le' -> case shiftDTmNShiftAt (lenCtx g0) c' a0 of
                Refl -> case typingShiftAt c' le' da0 of
                    Refl -> Refl
defEqShiftAt c le (E_Refl d) = case typingShiftAt c le d of Refl -> Refl
defEqShiftAt c le (E_Sym d) = case defEqShiftAt c le d of Refl -> Refl
defEqShiftAt c le (E_Trans d1 d2) = case defEqShiftAt c le d1 of
    Refl -> case defEqShiftAt c le d2 of Refl -> Refl
defEqShiftAt c le (E_Red ab d) = case aBetaShiftAt c le ab of
    Refl -> case typingShiftAt c le d of Refl -> Refl
defEqShiftAt c le (E_ConvCong d d1 d2) = case defEqShiftAt c le d of
    Refl -> case typingShiftAt c le d1 of
        Refl -> case typingShiftAt c le d2 of Refl -> Refl
defEqShiftAt c le (E_EqCong _ d1 d2 _) = case defEqShiftAt c le d1 of
    Refl -> case defEqShiftAt c le d2 of Refl -> Refl
defEqShiftAt c le (E_ReifyCong _ _ d1 d2) = case defEqShiftAt c le d1 of
    Refl -> case defEqShiftAt c le d2 of Refl -> Refl
defEqShiftAt c le (E_PiCong _ _ _ _ _ d1 d2 _ _) = case defEqShiftAt c le d1 of
    Refl -> case defEqShiftAt (Succ c) (LESucc le) d2 of Refl -> Refl
defEqShiftAt c le (E_AbsCong _ _ _ dTy d dAbs) =
    case ctxOkLenMeetRel (typingCtxOk dAbs) of
        Refl -> case isTypeAtShiftAt c le dTy of
            Refl -> case defEqShiftAt (Succ c) (LESucc le) d of Refl -> Refl
defEqShiftAt c le (E_AppCong _ d1 d2 t1 _ d3) = case defEqShiftAt c le d1 of
    Refl -> case defEqShiftAt c le d2 of
        Refl -> case ctxOkLenMeetRel (typingCtxOk t1) of
            Refl -> case defEqShiftAt c le d3 of Refl -> Refl
defEqShiftAt c le (E_AppCongIrrel _ d1 b1 b2 t1 _ d3) = case defEqShiftAt c le d1 of
    Refl -> case ctxOkLenMeetRel (typingCtxOk t1) of
        Refl -> case typingShiftAt c le b1 of
            Refl -> case typingShiftAt c le b2 of
                Refl -> case defEqShiftAt c le d3 of Refl -> Refl
defEqShiftAt c le (E_AllL0Cong d _ _) = case defEqShiftAt (Succ c) (LESucc le) d of Refl -> Refl
defEqShiftAt c le (E_TLamL0Cong d _) = case defEqShiftAt (Succ c) (LESucc le) d of Refl -> Refl
defEqShiftAt c le (E_TAppL0Cong d1 a1 a2 t1 _ d3) = case defEqShiftAt c le d1 of
    Refl -> case ctxOkLenMeetRel (typingCtxOk t1) of
        Refl -> case typingShiftAt c le a1 of
            Refl -> case typingShiftAt c le a2 of
                Refl -> case defEqShiftAt c le d3 of Refl -> Refl
defEqShiftAt c le (E_PiFst _ _ d) = case defEqShiftAt c le d of Refl -> Refl
defEqShiftAt c le (E_PiSnd _ _ _ _ _ _ _ d d1 _ dg2 _) = case defEqShiftAt c le d of
    Refl -> case defEqShiftAt c le d1 of
        Refl -> case defEqShiftAt c le dg2 of Refl -> Refl
defEqShiftAt c le (E_AllL0Inst _ _ _ d da) = case defEqShiftAt c le d of
    Refl -> case typingShiftAt c le da of Refl -> Refl
defEqShiftAt c le (E_SuccCong d _) = case defEqShiftAt c le d of Refl -> Refl
defEqShiftAt c le (E_IndCong d1 d2 d3 t1 _ d4) = case defEqShiftAt c le d1 of
    Refl -> case defEqShiftAt c le d2 of
        Refl -> case defEqShiftAt (Succ c) (LESucc le) d3 of
            Refl -> case typingShiftAt c le t1 of
                Refl -> case ctxOkLenMeetRel (typingCtxOk t1) of
                    Refl -> case defEqShiftAt c le d4 of Refl -> Refl
defEqShiftAt c le (E_ForkCong d1 d2 _ _) = case defEqShiftAt c le d1 of
    Refl -> case defEqShiftAt c le d2 of Refl -> Refl
defEqShiftAt c le (E_TreeIndCong d1 d2 d3 t1 _ d4) = case defEqShiftAt c le d1 of
    Refl -> case defEqShiftAt c le d2 of
        Refl -> case defEqShiftAt (Succ (Succ c)) (LESucc (LESucc le)) d3 of
            Refl -> case typingShiftAt c le t1 of
                Refl -> case ctxOkLenMeetRel (typingCtxOk t1) of
                    Refl -> case defEqShiftAt c le d4 of Refl -> Refl

-- | Every well-typed term in the empty context is closed.
closedDTmOf :: DHasType [] m a ty -> ClosedDTm a
closedDTmOf d c = typingShiftAt c LEZero d

--------------------------------------------------------------------------------
-- Substitution (ICFP 2023, Lemma A.3) and closed valuations
--------------------------------------------------------------------------------

addNatZeroR :: foreach (n :: Nat) -> addNat n Zero :~: n
addNatZeroR Zero = Refl
addNatZeroR (Succ n) = case addNatZeroR n of Refl -> Refl

addNatSuccR :: foreach (n :: Nat) (m :: Nat) -> addNat n (Succ m) :~: Succ (addNat n m)
addNatSuccR Zero _ = Refl
addNatSuccR (Succ n) m = case addNatSuccR n m of Refl -> Refl

shiftDTmNAdd ::
    forall t.
    foreach (k1 :: Nat) (k2 :: Nat) ->
    shiftDTmN k1 Zero (shiftDTmN k2 Zero t) :~: shiftDTmN (addNat k1 k2) Zero t
shiftDTmNAdd Zero _ = Refl
shiftDTmNAdd (Succ k1) k2 = case shiftDTmNAdd @t k1 k2 of Refl -> Refl

dCtxSubstLen :: DCtxSubst c d0 ty0 s g0' g0 -> Tuple2 (lenCtx g0' :~: Succ (lenCtx g0)) (LE c (lenCtx g0))
dCtxSubstLen DCSubZ = (Refl, LEZero)
dCtxSubstLen (DCSubS _ sub) = case dCtxSubstLen sub of
    (Refl, le) -> (Refl, LESucc le)

cHasTypeMeetRel ::
    foreach (g :: DCtx) ->
    DCHasType g (MkDelta r0 m0) s ty0 ->
    DCHasType (meetCtxRel g) (MkDelta RRel m0) s ty0
cHasTypeMeetRel g (CT_Rel d) = CT_Rel (meetRelTyping g d)
cHasTypeMeetRel _ (CT_Irrel d) = CT_Rel d

weakenCHasTypePrefix ::
    forall d0 tyS s.
    foreach (g0 :: DCtx) (g :: DCtx) ->
    DCtxOk (appCtx g0 g) ->
    DCHasType g d0 s tyS ->
    DCHasType (appCtx g0 g) d0 (shiftDTmN (lenCtx g0) Zero s) (shiftDTmN (lenCtx g0) Zero tyS)
weakenCHasTypePrefix [] _ _ ds = ds
weakenCHasTypePrefix (e : g0) g ok ds = case ok of
    CtxCons ok0 _ ->
        weakenCHasType Zero (e : appCtx g0 g) DCInsZ ok (weakenCHasTypePrefix g0 g ok0 ds)
    CtxConsL0Var ok0 ->
        weakenCHasType Zero (e : appCtx g0 g) DCInsZ ok (weakenCHasTypePrefix g0 g ok0 ds)

-- | Substitute a well-typed term into a Rank-1 polymorphic body.
substPolyBody ::
    forall r0 m0 ty0 s g' m b.
    foreach (c :: Nat) (g :: DCtx) (s' :: DTm) ->
    s' :~: s ->
    DCtxSubst c (MkDelta r0 m0) ty0 s g' g ->
    DCHasType g (MkDelta r0 m0) s (shiftDTmN c Zero ty0) ->
    DCtxOk g ->
    DIsPolyBody g' m b ->
    DIsPolyBody g m (substDTm c s b)
substPolyBody c g s' Refl sub ds ok (PolyBase d) = PolyBase (substTyping c g s' Refl sub ds ok d)
substPolyBody c g s' Refl sub ds ok (PolyAll d) =
    PolyAll
        ( substPolyBody
            (Succ c)
            (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g)
            (shiftDTm Zero s')
            Refl
            (DCSubS s' sub)
            (weakenCHasType Zero (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g) DCInsZ (CtxConsL0Var ok) ds)
            (CtxConsL0Var ok)
            d
        )

-- | Substitute a well-typed term into a value-type acceptability derivation.
substIsTypeAt ::
    forall r0 m0 ty0 s g' m a.
    foreach (c :: Nat) (g :: DCtx) (s' :: DTm) ->
    s' :~: s ->
    DCtxSubst c (MkDelta r0 m0) ty0 s g' g ->
    DCHasType g (MkDelta r0 m0) s (shiftDTmN c Zero ty0) ->
    DCtxOk g ->
    DIsTypeAt g' m a ->
    DIsTypeAt g m (substDTm c s a)
substIsTypeAt c g s' Refl sub ds ok (IsTyPoly d) = IsTyPoly (substPolyBody c g s' Refl sub ds ok d)
substIsTypeAt c g s' Refl sub ds ok (IsTyProg d) = IsTyProg (substTyping c g s' Refl sub ds ok d)

substIsDomL0 ::
    forall r0 m0 ty0 s g' m1 a.
    foreach (c :: Nat) (g :: DCtx) (s' :: DTm) ->
    s' :~: s ->
    DCtxSubst c (MkDelta r0 m0) ty0 s g' g ->
    DCHasType g (MkDelta r0 m0) s (shiftDTmN c Zero ty0) ->
    DCtxOk g ->
    DIsDomL0 g' m1 a ->
    DIsDomL0 g m1 (substDTm c s a)
substIsDomL0 c g s' Refl sub ds ok (DomL0 d) = DomL0 (substTyping c g s' Refl sub ds ok d)
substIsDomL0 c g s' Refl sub ds ok (DomP d) = DomP (substIsTypeAt c g s' Refl sub ds ok d)

-- | Substitute a well-typed term into a guarded argument typing derivation.
substCHasType ::
    forall r0 m0 ty0 s g' d a ty.
    foreach (c :: Nat) (g :: DCtx) (s' :: DTm) ->
    s' :~: s ->
    DCtxSubst c (MkDelta r0 m0) ty0 s g' g ->
    DCHasType g (MkDelta r0 m0) s (shiftDTmN c Zero ty0) ->
    DCtxOk g ->
    DCHasType g' d a ty ->
    DCHasType g d (substDTm c s a) (substDTm c s ty)
substCHasType c g s' Refl sub ds ok (CT_Rel d) = CT_Rel (substTyping c g s' Refl sub ds ok d)
substCHasType c g s' Refl sub ds ok (CT_Irrel d) =
    CT_Irrel (substTyping c (meetCtxRel g) s' Refl (dCtxSubstMeetRel sub) (cHasTypeMeetRel g ds) (ctxOkMeetRel g ok) d)

-- | Substitution into a typing derivation (ICFP 2023, Lemma A.3).
substTyping ::
    forall r0 m0 ty0 s g' m a ty.
    foreach (c :: Nat) (g :: DCtx) (s' :: DTm) ->
    s' :~: s ->
    DCtxSubst c (MkDelta r0 m0) ty0 s g' g ->
    DCHasType g (MkDelta r0 m0) s (shiftDTmN c Zero ty0) ->
    DCtxOk g ->
    DHasType g' m a ty ->
    DHasType g m (substDTm c s a) (substDTm c s ty)
substTyping c g s' Refl sub ds ok (T_Var x leM _ lk) =
    case lookupDCtxSplit c x s' Refl sub lk of
        DVarHere eq1 eq2 eq3 -> case eq1 of
            Refl -> case eq2 of
                Refl -> case eq3 of
                    Refl -> case ds of
                        CT_Rel d -> subModeTyping leM d
        DVarOther y eq1 lky -> case eq1 of
            Refl -> T_Var y leM ok lky
substTyping _ _ _ Refl _ _ ok (T_TypeP _) = T_TypeP ok
substTyping _ _ _ Refl _ _ ok (T_Type0 _) = T_Type0 ok
substTyping _ _ _ Refl _ _ ok (T_Void _) = T_Void ok
substTyping _ _ _ Refl _ _ ok (T_Nat _) = T_Nat ok
substTyping _ _ _ Refl _ _ ok (T_Tree _) = T_Tree ok
substTyping c g s' Refl sub ds ok (T_Eq m1 d1 d2) =
    T_Eq m1 (substTyping c g s' Refl sub ds ok d1) (substTyping c g s' Refl sub ds ok d2)
substTyping c g s' Refl sub ds ok (T_PiL0 r1 m1 a dom cod) =
    T_PiL0
        r1
        m1
        (substDTm c s' a)
        (substIsDomL0 c g s' Refl sub ds ok dom)
        ( substTyping
            (Succ c)
            (MkDCtxEntry (MkDelta RRel m1) (substDTm c s' a) : g)
            (shiftDTm Zero s')
            Refl
            (DCSubS s' sub)
            ( weakenCHasType
                Zero
                (MkDCtxEntry (MkDelta RRel m1) (substDTm c s' a) : g)
                DCInsZ
                (CtxCons ok (meetRelIsTypeAt g (dIsDomL0ToTypeAt (substIsDomL0 c g s' Refl sub ds ok dom))))
                ds
            )
            (CtxCons ok (meetRelIsTypeAt g (dIsDomL0ToTypeAt (substIsDomL0 c g s' Refl sub ds ok dom))))
            cod
        )
substTyping c g s' Refl sub ds ok (T_PiP r1 m1 a dom cod) =
    T_PiP
        r1
        m1
        (substDTm c s' a)
        (substIsTypeAt c g s' Refl sub ds ok dom)
        ( substTyping
            (Succ c)
            (MkDCtxEntry (MkDelta RRel m1) (substDTm c s' a) : g)
            (shiftDTm Zero s')
            Refl
            (DCSubS s' sub)
            ( weakenCHasType
                Zero
                (MkDCtxEntry (MkDelta RRel m1) (substDTm c s' a) : g)
                DCInsZ
                (CtxCons ok (meetRelIsTypeAt g (substIsTypeAt c g s' Refl sub ds ok dom)))
                ds
            )
            (CtxCons ok (meetRelIsTypeAt g (substIsTypeAt c g s' Refl sub ds ok dom)))
            cod
        )
substTyping c g s' Refl sub ds ok (T_Abs r1 m1 a tyPi body) =
    T_Abs
        r1
        m1
        (substDTm c s' a)
        (substIsTypeAt c (meetCtxRel g) s' Refl (dCtxSubstMeetRel sub) (cHasTypeMeetRel g ds) (ctxOkMeetRel g ok) tyPi)
        ( substTyping
            (Succ c)
            (MkDCtxEntry (MkDelta r1 m1) (substDTm c s' a) : g)
            (shiftDTm Zero s')
            Refl
            (DCSubS s' sub)
            ( weakenCHasType
                Zero
                (MkDCtxEntry (MkDelta r1 m1) (substDTm c s' a) : g)
                DCInsZ
                (CtxCons ok (dIsTypeAtPiDom (substIsTypeAt c (meetCtxRel g) s' Refl (dCtxSubstMeetRel sub) (cHasTypeMeetRel g ds) (ctxOkMeetRel g ok) tyPi)))
                ds
            )
            (CtxCons ok (dIsTypeAtPiDom (substIsTypeAt c (meetCtxRel g) s' Refl (dCtxSubstMeetRel sub) (cHasTypeMeetRel g ds) (ctxOkMeetRel g ok) tyPi)))
            body
        )
substTyping c g s' Refl sub ds ok (T_App r1 m1 arg bTy df dx) =
    case substSubstDTm Zero c LEZero s' arg bTy of
        Refl ->
            T_App
                r1
                m1
                (substDTm c s' arg)
                (substDTm (Succ c) (shiftDTm Zero s') bTy)
                (substTyping c g s' Refl sub ds ok df)
                (substCHasType c g s' Refl sub ds ok dx)
substTyping c g s' Refl sub ds ok (T_AllL0 d) =
    T_AllL0
        ( substPolyBody
            (Succ c)
            (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g)
            (shiftDTm Zero s')
            Refl
            (DCSubS s' sub)
            (weakenCHasType Zero (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g) DCInsZ (CtxConsL0Var ok) ds)
            (CtxConsL0Var ok)
            d
        )
substTyping c g s' Refl sub ds ok (T_TLamL0 tyB body) =
    T_TLamL0
        ( substPolyBody
            (Succ c)
            (MkDCtxEntry (MkDelta RRel ModeL) DType0 : meetCtxRel g)
            (shiftDTm Zero s')
            Refl
            (DCSubS s' (dCtxSubstMeetRel sub))
            (weakenCHasType Zero (MkDCtxEntry (MkDelta RRel ModeL) DType0 : meetCtxRel g) DCInsZ (CtxConsL0Var (ctxOkMeetRel g ok)) (cHasTypeMeetRel g ds))
            (CtxConsL0Var (ctxOkMeetRel g ok))
            tyB
        )
        ( substTyping
            (Succ c)
            (MkDCtxEntry (MkDelta RIrrel ModeL) DType0 : g)
            (shiftDTm Zero s')
            Refl
            (DCSubS s' sub)
            (weakenCHasType Zero (MkDCtxEntry (MkDelta RIrrel ModeL) DType0 : g) DCInsZ (CtxConsL0Var ok) ds)
            (CtxConsL0Var ok)
            body
        )
substTyping c g s' Refl sub ds ok (T_TAppL0 tA bTy df dtA) =
    case substSubstDTm Zero c LEZero s' tA bTy of
        Refl ->
            T_TAppL0
                (substDTm c s' tA)
                (substDTm (Succ c) (shiftDTm Zero s') bTy)
                (substTyping c g s' Refl sub ds ok df)
                (substTyping c (meetCtxRel g) s' Refl (dCtxSubstMeetRel sub) (cHasTypeMeetRel g ds) (ctxOkMeetRel g ok) dtA)
substTyping c g s' Refl sub ds ok (T_Reify m1 tyEq d) =
    T_Reify
        m1
        (substIsTypeAt c (meetCtxRel g) s' Refl (dCtxSubstMeetRel sub) (cHasTypeMeetRel g ds) (ctxOkMeetRel g ok) tyEq)
        (substDefEqG c [] g s' Refl sub ds ok d)
substTyping c g s' Refl sub ds ok (T_Conv d ty2 co) =
    T_Conv
        (substTyping c g s' Refl sub ds ok d)
        (substIsTypeAt c (meetCtxRel g) s' Refl (dCtxSubstMeetRel sub) (cHasTypeMeetRel g ds) (ctxOkMeetRel g ok) ty2)
        (substDefEqG c [] (meetCtxRel g) s' Refl (dCtxSubstMeetRel sub) (cHasTypeMeetRel g ds) (ctxOkMeetRel g ok) co)
substTyping _ _ _ Refl _ _ ok (T_Zero _) = T_Zero ok
substTyping c g s' Refl sub ds ok (T_Succ d) = T_Succ (substTyping c g s' Refl sub ds ok d)
substTyping c g s' Refl sub ds ok (T_Ind a1 motBody leM dMot d1 d2 d3) =
    case substSubstDTm Zero c LEZero s' a1 motBody of
        Refl -> case substSubstDTm Zero c LEZero s' DZero motBody of
            Refl -> case natStepCodSubst c s' motBody of
                Refl ->
                    T_Ind
                        (substDTm c s' a1)
                        (substDTm (Succ c) (shiftDTm Zero s') motBody)
                        leM
                        ( substTyping
                            (Succ c)
                            (MkDCtxEntry (MkDelta RRel ModeL) DNat : meetCtxRel g)
                            (shiftDTm Zero s')
                            Refl
                            (DCSubS s' (dCtxSubstMeetRel sub))
                            ( weakenCHasType
                                Zero
                                (MkDCtxEntry (MkDelta RRel ModeL) DNat : meetCtxRel g)
                                DCInsZ
                                (CtxCons (ctxOkMeetRel g ok) (case meetCtxRelIdem g of Refl -> IsTyPoly (PolyBase (T_Nat (ctxOkMeetRel g ok)))))
                                (cHasTypeMeetRel g ds)
                            )
                            (CtxCons (ctxOkMeetRel g ok) (case meetCtxRelIdem g of Refl -> IsTyPoly (PolyBase (T_Nat (ctxOkMeetRel g ok)))))
                            dMot
                        )
                        (substTyping c g s' Refl sub ds ok d1)
                        (substTyping c g s' Refl sub ds ok d2)
                        ( substTyping
                            (Succ c)
                            (MkDCtxEntry (MkDelta RRel ModeL) DNat : g)
                            (shiftDTm Zero s')
                            Refl
                            (DCSubS s' sub)
                            ( weakenCHasType
                                Zero
                                (MkDCtxEntry (MkDelta RRel ModeL) DNat : g)
                                DCInsZ
                                (CtxCons ok (IsTyPoly (PolyBase (T_Nat (ctxOkMeetRel g ok)))))
                                ds
                            )
                            (CtxCons ok (IsTyPoly (PolyBase (T_Nat (ctxOkMeetRel g ok)))))
                            d3
                        )
substTyping _ _ _ Refl _ _ ok (T_Leaf _) = T_Leaf ok
substTyping c g s' Refl sub ds ok (T_Fork d1 d2) =
    T_Fork (substTyping c g s' Refl sub ds ok d1) (substTyping c g s' Refl sub ds ok d2)
substTyping c g s' Refl sub ds ok (T_TreeInd t motBody leM dMot dt db ds0) =
    case substSubstDTm Zero c LEZero s' t motBody of
        Refl -> case substSubstDTm Zero c LEZero s' DLeaf motBody of
            Refl -> case treeStepTySubst c s' motBody of
                Refl ->
                    T_TreeInd
                        (substDTm c s' t)
                        (substDTm (Succ c) (shiftDTm Zero s') motBody)
                        leM
                        ( substTyping
                            (Succ c)
                            (MkDCtxEntry (MkDelta RRel ModeL) DTree : meetCtxRel g)
                            (shiftDTm Zero s')
                            Refl
                            (DCSubS s' (dCtxSubstMeetRel sub))
                            ( weakenCHasType
                                Zero
                                (MkDCtxEntry (MkDelta RRel ModeL) DTree : meetCtxRel g)
                                DCInsZ
                                (CtxCons (ctxOkMeetRel g ok) (case meetCtxRelIdem g of Refl -> IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel g ok)))))
                                (cHasTypeMeetRel g ds)
                            )
                            (CtxCons (ctxOkMeetRel g ok) (case meetCtxRelIdem g of Refl -> IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel g ok)))))
                            dMot
                        )
                        (substTyping c g s' Refl sub ds ok dt)
                        (substTyping c g s' Refl sub ds ok db)
                        ( substTyping
                            (Succ (Succ c))
                            (MkDCtxEntry (MkDelta RRel ModeL) DTree : MkDCtxEntry (MkDelta RRel ModeL) DTree : g)
                            (shiftDTm Zero (shiftDTm Zero s'))
                            Refl
                            (DCSubS (shiftDTm Zero s') (DCSubS s' sub))
                            ( weakenCHasType
                                Zero
                                (MkDCtxEntry (MkDelta RRel ModeL) DTree : MkDCtxEntry (MkDelta RRel ModeL) DTree : g)
                                DCInsZ
                                ( CtxCons
                                    (CtxCons ok (IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel g ok)))))
                                    (IsTyPoly (PolyBase (T_Tree (CtxCons (ctxOkMeetRel g ok) (case meetCtxRelIdem g of Refl -> IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel g ok))))))))
                                )
                                ( weakenCHasType
                                    Zero
                                    (MkDCtxEntry (MkDelta RRel ModeL) DTree : g)
                                    DCInsZ
                                    (CtxCons ok (IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel g ok)))))
                                    ds
                                )
                            )
                            ( CtxCons
                                (CtxCons ok (IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel g ok)))))
                                (IsTyPoly (PolyBase (T_Tree (CtxCons (ctxOkMeetRel g ok) (case meetCtxRelIdem g of Refl -> IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel g ok))))))))
                            )
                            ds0
                        )

-- | Substitution inside the inner congruence context @g0@ of 'DDefEq'.
substDefEqG0 ::
    forall r0 m0 ty0 s g0' m co a b.
    foreach (c :: Nat) (g0 :: DCtx) (g :: DCtx) (s' :: DTm) ->
    s' :~: s ->
    DCtxSubst c (MkDelta r0 m0) ty0 s g0' g0 ->
    DCHasType (appCtx g0 g) (MkDelta r0 m0) s (shiftDTmN c Zero ty0) ->
    DCtxOk (appCtx g0 g) ->
    DDefEq g g0' m co a b ->
    DDefEq g g0 m (substDCo c s co) (substDTm c s a) (substDTm c s b)
substDefEqG0 c g0 _ s' Refl sub _ ok (E_Reflect _ a0 a b le _ da0 da db) =
    case dCtxSubstLen sub of
        (Refl, leC) -> case shiftDTmNSubstG0 c (lenCtx g0) leC s' a0 of
            Refl -> case shiftDTmNSubstG0 c (lenCtx g0) leC s' a of
                Refl -> case shiftDTmNSubstG0 c (lenCtx g0) leC s' b of
                    Refl -> E_Reflect g0 a0 a b le ok da0 da db
substDefEqG0 c g0 g s' Refl sub ds ok (E_Refl d) =
    E_Refl (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok d)
substDefEqG0 c g0 g s' Refl sub ds ok (E_Sym d) = E_Sym (substDefEqG0 c g0 g s' Refl sub ds ok d)
substDefEqG0 c g0 g s' Refl sub ds ok (E_Trans d1 d2) =
    E_Trans (substDefEqG0 c g0 g s' Refl sub ds ok d1) (substDefEqG0 c g0 g s' Refl sub ds ok d2)
substDefEqG0 c g0 g s' Refl sub ds ok (E_Red ab d) =
    E_Red
        (substABeta c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok ab)
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok d)
substDefEqG0 c g0 g s' Refl sub ds ok (E_ConvCong d d1 d2) =
    E_ConvCong
        (substDefEqG0 c g0 g s' Refl sub ds ok d)
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok d1)
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok d2)
substDefEqG0 c g0 g s' Refl sub ds ok (E_EqCong m1 d1 d2 dEq) =
    E_EqCong
        m1
        (substDefEqG0 c g0 g s' Refl sub ds ok d1)
        (substDefEqG0 c g0 g s' Refl sub ds ok d2)
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok dEq)
substDefEqG0 c g0 g s' Refl sub ds ok (E_ReifyCong m1 _ d1 d2) =
    E_ReifyCong
        m1
        ok
        (substDefEqG c [] (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok d1)
        (substDefEqG c [] (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok d2)
substDefEqG0 c g0 g s' Refl sub ds ok (E_PiCong r1 m1 g1 a1 b2 d1 d2 t1 t2) =
    case rebindCastSubst c s' g1 b2 of
        Refl ->
            E_PiCong
                r1
                m1
                (substDCo c s' g1)
                (substDTm c s' a1)
                (substDTm (Succ c) (shiftDTm Zero s') b2)
                (substDefEqG0 c g0 g s' Refl sub ds ok d1)
                ( substDefEqG0
                    (Succ c)
                    (MkDCtxEntry (MkDelta RRel m1) (substDTm c s' a1) : g0)
                    g
                    (shiftDTm Zero s')
                    Refl
                    (DCSubS s' sub)
                    ( weakenCHasType
                        Zero
                        (MkDCtxEntry (MkDelta RRel m1) (substDTm c s' a1) : appCtx g0 g)
                        DCInsZ
                        (CtxCons ok (meetRelIsTypeAt (appCtx g0 g) (dIsTypeAtPiDom (substIsTypeAt c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok t1))))
                        ds
                    )
                    (CtxCons ok (meetRelIsTypeAt (appCtx g0 g) (dIsTypeAtPiDom (substIsTypeAt c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok t1))))
                    d2
                )
                (substIsTypeAt c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok t1)
                (substIsTypeAt c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok t2)
substDefEqG0 c g0 g s' Refl sub ds ok (E_AbsCong r1 m1 ty dTy d dAbs) =
    E_AbsCong
        r1
        m1
        (substDTm c s' ty)
        (substIsTypeAt c (meetCtxRel (appCtx g0 g)) s' Refl (dCtxSubstMeetRel (dCtxSubstAppG0 @g sub)) (cHasTypeMeetRel (appCtx g0 g) ds) (ctxOkMeetRel (appCtx g0 g) ok) dTy)
        ( substDefEqG0
            (Succ c)
            (MkDCtxEntry (MkDelta r1 m1) (substDTm c s' ty) : g0)
            g
            (shiftDTm Zero s')
            Refl
            (DCSubS s' sub)
            ( weakenCHasType
                Zero
                (MkDCtxEntry (MkDelta r1 m1) (substDTm c s' ty) : appCtx g0 g)
                DCInsZ
                (CtxCons ok (substIsTypeAt c (meetCtxRel (appCtx g0 g)) s' Refl (dCtxSubstMeetRel (dCtxSubstAppG0 @g sub)) (cHasTypeMeetRel (appCtx g0 g) ds) (ctxOkMeetRel (appCtx g0 g) ok) dTy))
                ds
            )
            (CtxCons ok (substIsTypeAt c (meetCtxRel (appCtx g0 g)) s' Refl (dCtxSubstMeetRel (dCtxSubstAppG0 @g sub)) (cHasTypeMeetRel (appCtx g0 g) ds) (ctxOkMeetRel (appCtx g0 g) ok) dTy))
            d
        )
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok dAbs)
substDefEqG0 c g0 g s' Refl sub ds ok (E_AppCong m1 d1 d2 t1 t2 d3) =
    E_AppCong
        m1
        (substDefEqG0 c g0 g s' Refl sub ds ok d1)
        (substDefEqG0 c g0 g s' Refl sub ds ok d2)
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok t1)
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok t2)
        (substDefEqG c [] (meetCtxRel (appCtx g0 g)) s' Refl (dCtxSubstMeetRel (dCtxSubstAppG0 @g sub)) (cHasTypeMeetRel (appCtx g0 g) ds) (ctxOkMeetRel (appCtx g0 g) ok) d3)
substDefEqG0 c g0 g s' Refl sub ds ok (E_AppCongIrrel m1 d1 b1 b2 t1 t2 d3) =
    E_AppCongIrrel
        m1
        (substDefEqG0 c g0 g s' Refl sub ds ok d1)
        (substTyping c (meetCtxRel (appCtx g0 g)) s' Refl (dCtxSubstMeetRel (dCtxSubstAppG0 @g sub)) (cHasTypeMeetRel (appCtx g0 g) ds) (ctxOkMeetRel (appCtx g0 g) ok) b1)
        (substTyping c (meetCtxRel (appCtx g0 g)) s' Refl (dCtxSubstMeetRel (dCtxSubstAppG0 @g sub)) (cHasTypeMeetRel (appCtx g0 g) ds) (ctxOkMeetRel (appCtx g0 g) ok) b2)
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok t1)
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok t2)
        (substDefEqG c [] (meetCtxRel (appCtx g0 g)) s' Refl (dCtxSubstMeetRel (dCtxSubstAppG0 @g sub)) (cHasTypeMeetRel (appCtx g0 g) ds) (ctxOkMeetRel (appCtx g0 g) ok) d3)
substDefEqG0 c g0 g s' Refl sub ds ok (E_AllL0Cong d b1 b2) =
    E_AllL0Cong
        ( substDefEqG0
            (Succ c)
            (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g0)
            g
            (shiftDTm Zero s')
            Refl
            (DCSubS s' sub)
            (weakenCHasType Zero (MkDCtxEntry (MkDelta RRel ModeL) DType0 : appCtx g0 g) DCInsZ (CtxConsL0Var ok) ds)
            (CtxConsL0Var ok)
            d
        )
        ( substPolyBody
            (Succ c)
            (MkDCtxEntry (MkDelta RRel ModeL) DType0 : appCtx g0 g)
            (shiftDTm Zero s')
            Refl
            (DCSubS s' (dCtxSubstAppG0 @g sub))
            (weakenCHasType Zero (MkDCtxEntry (MkDelta RRel ModeL) DType0 : appCtx g0 g) DCInsZ (CtxConsL0Var ok) ds)
            (CtxConsL0Var ok)
            b1
        )
        ( substPolyBody
            (Succ c)
            (MkDCtxEntry (MkDelta RRel ModeL) DType0 : appCtx g0 g)
            (shiftDTm Zero s')
            Refl
            (DCSubS s' (dCtxSubstAppG0 @g sub))
            (weakenCHasType Zero (MkDCtxEntry (MkDelta RRel ModeL) DType0 : appCtx g0 g) DCInsZ (CtxConsL0Var ok) ds)
            (CtxConsL0Var ok)
            b2
        )
substDefEqG0 c g0 g s' Refl sub ds ok (E_TLamL0Cong d dLam) =
    E_TLamL0Cong
        ( substDefEqG0
            (Succ c)
            (MkDCtxEntry (MkDelta RIrrel ModeL) DType0 : g0)
            g
            (shiftDTm Zero s')
            Refl
            (DCSubS s' sub)
            (weakenCHasType Zero (MkDCtxEntry (MkDelta RIrrel ModeL) DType0 : appCtx g0 g) DCInsZ (CtxConsL0Var ok) ds)
            (CtxConsL0Var ok)
            d
        )
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok dLam)
substDefEqG0 c g0 g s' Refl sub ds ok (E_TAppL0Cong d1 a1 a2 t1 t2 d3) =
    E_TAppL0Cong
        (substDefEqG0 c g0 g s' Refl sub ds ok d1)
        (substTyping c (meetCtxRel (appCtx g0 g)) s' Refl (dCtxSubstMeetRel (dCtxSubstAppG0 @g sub)) (cHasTypeMeetRel (appCtx g0 g) ds) (ctxOkMeetRel (appCtx g0 g) ok) a1)
        (substTyping c (meetCtxRel (appCtx g0 g)) s' Refl (dCtxSubstMeetRel (dCtxSubstAppG0 @g sub)) (cHasTypeMeetRel (appCtx g0 g) ds) (ctxOkMeetRel (appCtx g0 g) ok) a2)
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok t1)
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok t2)
        (substDefEqG c [] (meetCtxRel (appCtx g0 g)) s' Refl (dCtxSubstMeetRel (dCtxSubstAppG0 @g sub)) (cHasTypeMeetRel (appCtx g0 g) ds) (ctxOkMeetRel (appCtx g0 g) ok) d3)
substDefEqG0 c g0 g s' Refl sub ds ok (E_PiFst m0 leM d) = E_PiFst m0 leM (substDefEqG0 c g0 g s' Refl sub ds ok d)
substDefEqG0 c g0 g s' Refl sub ds ok (E_PiSnd m0 a1 a2 b1 b2 g2 leM d d1 da2 dg2 dconv) =
    case substSubstDTm Zero c LEZero s' (DConv a1 g2) b1 of
        Refl -> case substSubstDTm Zero c LEZero s' a2 b2 of
            Refl ->
                E_PiSnd
                    m0
                    (substDTm c s' a1)
                    (substDTm c s' a2)
                    (substDTm (Succ c) (shiftDTm Zero s') b1)
                    (substDTm (Succ c) (shiftDTm Zero s') b2)
                    (substDCo c s' g2)
                    leM
                    (substDefEqG0 c g0 g s' Refl sub ds ok d)
                    (substDefEqG0 c g0 g s' Refl sub ds ok d1)
                    (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok da2)
                    (substDefEqG c [] (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok dg2)
                    (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok dconv)
substDefEqG0 c g0 g s' Refl sub ds ok (E_AllL0Inst a b1 b2 d da) =
    case substSubstDTm Zero c LEZero s' a b1 of
        Refl -> case substSubstDTm Zero c LEZero s' a b2 of
            Refl ->
                E_AllL0Inst
                    (substDTm c s' a)
                    (substDTm (Succ c) (shiftDTm Zero s') b1)
                    (substDTm (Succ c) (shiftDTm Zero s') b2)
                    (substDefEqG0 c g0 g s' Refl sub ds ok d)
                    (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok da)
substDefEqG0 c g0 g s' Refl sub ds ok (E_SuccCong d da) =
    E_SuccCong
        (substDefEqG0 c g0 g s' Refl sub ds ok d)
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok da)
substDefEqG0 c g0 g s' Refl sub ds ok (E_IndCong d1 d2 d3 t1 t2 d4) =
    E_IndCong
        (substDefEqG0 c g0 g s' Refl sub ds ok d1)
        (substDefEqG0 c g0 g s' Refl sub ds ok d2)
        ( substDefEqG0
            (Succ c)
            (MkDCtxEntry (MkDelta RRel ModeL) DNat : g0)
            g
            (shiftDTm Zero s')
            Refl
            (DCSubS s' sub)
            ( weakenCHasType
                Zero
                (MkDCtxEntry (MkDelta RRel ModeL) DNat : appCtx g0 g)
                DCInsZ
                (CtxCons ok (IsTyPoly (PolyBase (T_Nat (ctxOkMeetRel (appCtx g0 g) ok)))))
                ds
            )
            (CtxCons ok (IsTyPoly (PolyBase (T_Nat (ctxOkMeetRel (appCtx g0 g) ok)))))
            d3
        )
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok t1)
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok t2)
        (substDefEqG c [] (meetCtxRel (appCtx g0 g)) s' Refl (dCtxSubstMeetRel (dCtxSubstAppG0 @g sub)) (cHasTypeMeetRel (appCtx g0 g) ds) (ctxOkMeetRel (appCtx g0 g) ok) d4)
substDefEqG0 c g0 g s' Refl sub ds ok (E_ForkCong d1 d2 dl dr) =
    E_ForkCong
        (substDefEqG0 c g0 g s' Refl sub ds ok d1)
        (substDefEqG0 c g0 g s' Refl sub ds ok d2)
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok dl)
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok dr)
substDefEqG0 c g0 g s' Refl sub ds ok (E_TreeIndCong d1 d2 d3 t1 t2 d4) =
    E_TreeIndCong
        (substDefEqG0 c g0 g s' Refl sub ds ok d1)
        (substDefEqG0 c g0 g s' Refl sub ds ok d2)
        ( substDefEqG0
            (Succ (Succ c))
            (MkDCtxEntry (MkDelta RRel ModeL) DTree : MkDCtxEntry (MkDelta RRel ModeL) DTree : g0)
            g
            (shiftDTm Zero (shiftDTm Zero s'))
            Refl
            (DCSubS (shiftDTm Zero s') (DCSubS s' sub))
            ( weakenCHasType
                Zero
                (MkDCtxEntry (MkDelta RRel ModeL) DTree : MkDCtxEntry (MkDelta RRel ModeL) DTree : appCtx g0 g)
                DCInsZ
                ( CtxCons
                    (CtxCons ok (IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel (appCtx g0 g) ok)))))
                    (IsTyPoly (PolyBase (T_Tree (CtxCons (ctxOkMeetRel (appCtx g0 g) ok) (case meetCtxRelIdem (appCtx g0 g) of Refl -> IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel (appCtx g0 g) ok))))))))
                )
                ( weakenCHasType
                    Zero
                    (MkDCtxEntry (MkDelta RRel ModeL) DTree : appCtx g0 g)
                    DCInsZ
                    (CtxCons ok (IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel (appCtx g0 g) ok)))))
                    ds
                )
            )
            ( CtxCons
                (CtxCons ok (IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel (appCtx g0 g) ok)))))
                (IsTyPoly (PolyBase (T_Tree (CtxCons (ctxOkMeetRel (appCtx g0 g) ok) (case meetCtxRelIdem (appCtx g0 g) of Refl -> IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel (appCtx g0 g) ok))))))))
            )
            d3
        )
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok t1)
        (substTyping c (appCtx g0 g) s' Refl (dCtxSubstAppG0 @g sub) ds ok t2)
        (substDefEqG c [] (meetCtxRel (appCtx g0 g)) s' Refl (dCtxSubstMeetRel (dCtxSubstAppG0 @g sub)) (cHasTypeMeetRel (appCtx g0 g) ds) (ctxOkMeetRel (appCtx g0 g) ok) d4)

weakenCHasTypeForSubstG ::
    forall r0 m0 ty0 s g'.
    foreach (c :: Nat) (g0 :: DCtx) (g :: DCtx) (s' :: DTm) ->
    s' :~: s ->
    DCtxSubst c (MkDelta r0 m0) ty0 s g' g ->
    DCtxOk (appCtx (substCtxAt c s g0) g) ->
    DCHasType g (MkDelta r0 m0) s (shiftDTmN c Zero ty0) ->
    DCHasType (appCtx (substCtxAt c s g0) g) (MkDelta r0 m0) (shiftDTmN (lenCtx g0) Zero s) (shiftDTmN (addNat (lenCtx g0) c) Zero ty0)
weakenCHasTypeForSubstG c g0 g s' Refl _ ok' ds =
    case lenCtxSubstAt c s' g0 of
        Refl -> case shiftDTmNAdd @ty0 (lenCtx g0) c of
            Refl -> weakenCHasTypePrefix (substCtxAt c s' g0) g ok' ds

-- | Substitution inside the outer reflection context @g@ of 'DDefEq'.
substDefEqG ::
    forall r0 m0 ty0 s g' m co a b.
    foreach (c :: Nat) (g0 :: DCtx) (g :: DCtx) (s' :: DTm) ->
    s' :~: s ->
    DCtxSubst c (MkDelta r0 m0) ty0 s g' g ->
    DCHasType g (MkDelta r0 m0) s (shiftDTmN c Zero ty0) ->
    DCtxOk (appCtx (substCtxAt c s g0) g) ->
    DDefEq g' g0 m co a b ->
    DDefEq
        g
        (substCtxAt c s g0)
        m
        (substDCo (addNat (lenCtx g0) c) (shiftDTmN (lenCtx g0) Zero s) co)
        (substDTm (addNat (lenCtx g0) c) (shiftDTmN (lenCtx g0) Zero s) a)
        (substDTm (addNat (lenCtx g0) c) (shiftDTmN (lenCtx g0) Zero s) b)
substDefEqG c g0 g s' Refl sub ds ok' (E_Reflect _ a0 a b le _ da0 da db) =
    case lenCtxSubstAt c s' g0 of
        Refl -> case shiftDTmNSubstAt (lenCtx g0) c s' a0 of
            Refl -> case shiftDTmNSubstAt (lenCtx g0) c s' a of
                Refl -> case shiftDTmNSubstAt (lenCtx g0) c s' b of
                    Refl ->
                        E_Reflect
                            (substCtxAt c s' g0)
                            (substDTm c s' a0)
                            (substDTm c s' a)
                            (substDTm c s' b)
                            le
                            ok'
                            (substTyping c g s' Refl sub ds (ctxOkDropPrefix (substCtxAt c s' g0) ok') da0)
                            (substTyping c g s' Refl sub ds (ctxOkDropPrefix (substCtxAt c s' g0) ok') da)
                            (substTyping c g s' Refl sub ds (ctxOkDropPrefix (substCtxAt c s' g0) ok') db)
substDefEqG c g0 g s' Refl sub ds ok' (E_Refl d) =
    E_Refl
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            d
        )
substDefEqG c g0 g s' Refl sub ds ok' (E_Sym d) = E_Sym (substDefEqG c g0 g s' Refl sub ds ok' d)
substDefEqG c g0 g s' Refl sub ds ok' (E_Trans d1 d2) =
    E_Trans (substDefEqG c g0 g s' Refl sub ds ok' d1) (substDefEqG c g0 g s' Refl sub ds ok' d2)
substDefEqG c g0 g s' Refl sub ds ok' (E_Red ab d) =
    E_Red
        ( substABeta
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            ab
        )
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            d
        )
substDefEqG c g0 g s' Refl sub ds ok' (E_ConvCong d d1 d2) =
    E_ConvCong
        (substDefEqG c g0 g s' Refl sub ds ok' d)
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            d1
        )
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            d2
        )
substDefEqG c g0 g s' Refl sub ds ok' (E_EqCong m1 d1 d2 dEq) =
    E_EqCong
        m1
        (substDefEqG c g0 g s' Refl sub ds ok' d1)
        (substDefEqG c g0 g s' Refl sub ds ok' d2)
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            dEq
        )
substDefEqG c g0 g s' Refl sub ds ok' (E_ReifyCong m1 _ d1 d2) =
    E_ReifyCong
        m1
        ok'
        ( substDefEqG
            (addNat (lenCtx g0) c)
            []
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            d1
        )
        ( substDefEqG
            (addNat (lenCtx g0) c)
            []
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            d2
        )
substDefEqG c g0 g s' Refl sub ds ok' (E_PiCong r1 m1 g1 a1 b2 d1 d2 t1 t2) =
    case rebindCastSubst (addNat (lenCtx g0) c) (shiftDTmN (lenCtx g0) Zero s') g1 b2 of
        Refl ->
            E_PiCong
                r1
                m1
                (substDCo (addNat (lenCtx g0) c) (shiftDTmN (lenCtx g0) Zero s') g1)
                (substDTm (addNat (lenCtx g0) c) (shiftDTmN (lenCtx g0) Zero s') a1)
                (substDTm (Succ (addNat (lenCtx g0) c)) (shiftDTm Zero (shiftDTmN (lenCtx g0) Zero s')) b2)
                (substDefEqG c g0 g s' Refl sub ds ok' d1)
                ( substDefEqG
                    c
                    (MkDCtxEntry (MkDelta RRel m1) a1 : g0)
                    g
                    s'
                    Refl
                    sub
                    ds
                    ( CtxCons
                        ok'
                        ( meetRelIsTypeAt
                            (appCtx (substCtxAt c s' g0) g)
                            ( dIsTypeAtPiDom
                                ( substIsTypeAt
                                    (addNat (lenCtx g0) c)
                                    (appCtx (substCtxAt c s' g0) g)
                                    (shiftDTmN (lenCtx g0) Zero s')
                                    Refl
                                    (dCtxSubstAppG g0 s' sub)
                                    (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
                                    ok'
                                    t1
                                )
                            )
                        )
                    )
                    d2
                )
                ( substIsTypeAt
                    (addNat (lenCtx g0) c)
                    (appCtx (substCtxAt c s' g0) g)
                    (shiftDTmN (lenCtx g0) Zero s')
                    Refl
                    (dCtxSubstAppG g0 s' sub)
                    (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
                    ok'
                    t1
                )
                ( substIsTypeAt
                    (addNat (lenCtx g0) c)
                    (appCtx (substCtxAt c s' g0) g)
                    (shiftDTmN (lenCtx g0) Zero s')
                    Refl
                    (dCtxSubstAppG g0 s' sub)
                    (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
                    ok'
                    t2
                )
substDefEqG c g0 g s' Refl sub ds ok' (E_AbsCong r1 m1 ty dTy d dAbs) =
    E_AbsCong
        r1
        m1
        (substDTm (addNat (lenCtx g0) c) (shiftDTmN (lenCtx g0) Zero s') ty)
        ( substIsTypeAt
            (addNat (lenCtx g0) c)
            (meetCtxRel (appCtx (substCtxAt c s' g0) g))
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstMeetRel (dCtxSubstAppG g0 s' sub))
            (cHasTypeMeetRel (appCtx (substCtxAt c s' g0) g) (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds))
            (ctxOkMeetRel (appCtx (substCtxAt c s' g0) g) ok')
            dTy
        )
        ( substDefEqG
            c
            (MkDCtxEntry (MkDelta r1 m1) ty : g0)
            g
            s'
            Refl
            sub
            ds
            ( CtxCons
                ok'
                ( substIsTypeAt
                    (addNat (lenCtx g0) c)
                    (meetCtxRel (appCtx (substCtxAt c s' g0) g))
                    (shiftDTmN (lenCtx g0) Zero s')
                    Refl
                    (dCtxSubstMeetRel (dCtxSubstAppG g0 s' sub))
                    (cHasTypeMeetRel (appCtx (substCtxAt c s' g0) g) (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds))
                    (ctxOkMeetRel (appCtx (substCtxAt c s' g0) g) ok')
                    dTy
                )
            )
            d
        )
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            dAbs
        )
substDefEqG c g0 g s' Refl sub ds ok' (E_AppCong m1 d1 d2 t1 t2 d3) =
    E_AppCong
        m1
        (substDefEqG c g0 g s' Refl sub ds ok' d1)
        (substDefEqG c g0 g s' Refl sub ds ok' d2)
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            t1
        )
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            t2
        )
        ( substDefEqG
            (addNat (lenCtx g0) c)
            []
            (meetCtxRel (appCtx (substCtxAt c s' g0) g))
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstMeetRel (dCtxSubstAppG g0 s' sub))
            (cHasTypeMeetRel (appCtx (substCtxAt c s' g0) g) (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds))
            (ctxOkMeetRel (appCtx (substCtxAt c s' g0) g) ok')
            d3
        )
substDefEqG c g0 g s' Refl sub ds ok' (E_AppCongIrrel m1 d1 b1 b2 t1 t2 d3) =
    E_AppCongIrrel
        m1
        (substDefEqG c g0 g s' Refl sub ds ok' d1)
        ( substTyping
            (addNat (lenCtx g0) c)
            (meetCtxRel (appCtx (substCtxAt c s' g0) g))
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstMeetRel (dCtxSubstAppG g0 s' sub))
            (cHasTypeMeetRel (appCtx (substCtxAt c s' g0) g) (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds))
            (ctxOkMeetRel (appCtx (substCtxAt c s' g0) g) ok')
            b1
        )
        ( substTyping
            (addNat (lenCtx g0) c)
            (meetCtxRel (appCtx (substCtxAt c s' g0) g))
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstMeetRel (dCtxSubstAppG g0 s' sub))
            (cHasTypeMeetRel (appCtx (substCtxAt c s' g0) g) (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds))
            (ctxOkMeetRel (appCtx (substCtxAt c s' g0) g) ok')
            b2
        )
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            t1
        )
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            t2
        )
        ( substDefEqG
            (addNat (lenCtx g0) c)
            []
            (meetCtxRel (appCtx (substCtxAt c s' g0) g))
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstMeetRel (dCtxSubstAppG g0 s' sub))
            (cHasTypeMeetRel (appCtx (substCtxAt c s' g0) g) (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds))
            (ctxOkMeetRel (appCtx (substCtxAt c s' g0) g) ok')
            d3
        )
substDefEqG c g0 g s' Refl sub ds ok' (E_AllL0Cong d b1 b2) =
    E_AllL0Cong
        (substDefEqG c (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g0) g s' Refl sub ds (CtxConsL0Var ok') d)
        ( substPolyBody
            (Succ (addNat (lenCtx g0) c))
            (MkDCtxEntry (MkDelta RRel ModeL) DType0 : appCtx (substCtxAt c s' g0) g)
            (shiftDTm Zero (shiftDTmN (lenCtx g0) Zero s'))
            Refl
            (DCSubS (shiftDTmN (lenCtx g0) Zero s') (dCtxSubstAppG g0 s' sub))
            ( weakenCHasType
                Zero
                (MkDCtxEntry (MkDelta RRel ModeL) DType0 : appCtx (substCtxAt c s' g0) g)
                DCInsZ
                (CtxConsL0Var ok')
                (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            )
            (CtxConsL0Var ok')
            b1
        )
        ( substPolyBody
            (Succ (addNat (lenCtx g0) c))
            (MkDCtxEntry (MkDelta RRel ModeL) DType0 : appCtx (substCtxAt c s' g0) g)
            (shiftDTm Zero (shiftDTmN (lenCtx g0) Zero s'))
            Refl
            (DCSubS (shiftDTmN (lenCtx g0) Zero s') (dCtxSubstAppG g0 s' sub))
            ( weakenCHasType
                Zero
                (MkDCtxEntry (MkDelta RRel ModeL) DType0 : appCtx (substCtxAt c s' g0) g)
                DCInsZ
                (CtxConsL0Var ok')
                (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            )
            (CtxConsL0Var ok')
            b2
        )
substDefEqG c g0 g s' Refl sub ds ok' (E_TLamL0Cong d dLam) =
    E_TLamL0Cong
        (substDefEqG c (MkDCtxEntry (MkDelta RIrrel ModeL) DType0 : g0) g s' Refl sub ds (CtxConsL0Var ok') d)
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            dLam
        )
substDefEqG c g0 g s' Refl sub ds ok' (E_TAppL0Cong d1 a1 a2 t1 t2 d3) =
    E_TAppL0Cong
        (substDefEqG c g0 g s' Refl sub ds ok' d1)
        ( substTyping
            (addNat (lenCtx g0) c)
            (meetCtxRel (appCtx (substCtxAt c s' g0) g))
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstMeetRel (dCtxSubstAppG g0 s' sub))
            (cHasTypeMeetRel (appCtx (substCtxAt c s' g0) g) (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds))
            (ctxOkMeetRel (appCtx (substCtxAt c s' g0) g) ok')
            a1
        )
        ( substTyping
            (addNat (lenCtx g0) c)
            (meetCtxRel (appCtx (substCtxAt c s' g0) g))
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstMeetRel (dCtxSubstAppG g0 s' sub))
            (cHasTypeMeetRel (appCtx (substCtxAt c s' g0) g) (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds))
            (ctxOkMeetRel (appCtx (substCtxAt c s' g0) g) ok')
            a2
        )
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            t1
        )
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            t2
        )
        ( substDefEqG
            (addNat (lenCtx g0) c)
            []
            (meetCtxRel (appCtx (substCtxAt c s' g0) g))
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstMeetRel (dCtxSubstAppG g0 s' sub))
            (cHasTypeMeetRel (appCtx (substCtxAt c s' g0) g) (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds))
            (ctxOkMeetRel (appCtx (substCtxAt c s' g0) g) ok')
            d3
        )
substDefEqG c g0 g s' Refl sub ds ok' (E_PiFst m0 leM d) = E_PiFst m0 leM (substDefEqG c g0 g s' Refl sub ds ok' d)
substDefEqG c g0 g s' Refl sub ds ok' (E_PiSnd m0 a1 a2 b1 b2 g2 leM d d1 da2 dg2 dconv) =
    case substSubstDTm Zero (addNat (lenCtx g0) c) LEZero (shiftDTmN (lenCtx g0) Zero s') (DConv a1 g2) b1 of
        Refl -> case substSubstDTm Zero (addNat (lenCtx g0) c) LEZero (shiftDTmN (lenCtx g0) Zero s') a2 b2 of
            Refl ->
                E_PiSnd
                    m0
                    (substDTm (addNat (lenCtx g0) c) (shiftDTmN (lenCtx g0) Zero s') a1)
                    (substDTm (addNat (lenCtx g0) c) (shiftDTmN (lenCtx g0) Zero s') a2)
                    (substDTm (Succ (addNat (lenCtx g0) c)) (shiftDTm Zero (shiftDTmN (lenCtx g0) Zero s')) b1)
                    (substDTm (Succ (addNat (lenCtx g0) c)) (shiftDTm Zero (shiftDTmN (lenCtx g0) Zero s')) b2)
                    (substDCo (addNat (lenCtx g0) c) (shiftDTmN (lenCtx g0) Zero s') g2)
                    leM
                    (substDefEqG c g0 g s' Refl sub ds ok' d)
                    (substDefEqG c g0 g s' Refl sub ds ok' d1)
                    ( substTyping
                        (addNat (lenCtx g0) c)
                        (appCtx (substCtxAt c s' g0) g)
                        (shiftDTmN (lenCtx g0) Zero s')
                        Refl
                        (dCtxSubstAppG g0 s' sub)
                        (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
                        ok'
                        da2
                    )
                    ( substDefEqG
                        (addNat (lenCtx g0) c)
                        []
                        (appCtx (substCtxAt c s' g0) g)
                        (shiftDTmN (lenCtx g0) Zero s')
                        Refl
                        (dCtxSubstAppG g0 s' sub)
                        (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
                        ok'
                        dg2
                    )
                    ( substTyping
                        (addNat (lenCtx g0) c)
                        (appCtx (substCtxAt c s' g0) g)
                        (shiftDTmN (lenCtx g0) Zero s')
                        Refl
                        (dCtxSubstAppG g0 s' sub)
                        (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
                        ok'
                        dconv
                    )
substDefEqG c g0 g s' Refl sub ds ok' (E_AllL0Inst a b1 b2 d da) =
    case substSubstDTm Zero (addNat (lenCtx g0) c) LEZero (shiftDTmN (lenCtx g0) Zero s') a b1 of
        Refl -> case substSubstDTm Zero (addNat (lenCtx g0) c) LEZero (shiftDTmN (lenCtx g0) Zero s') a b2 of
            Refl ->
                E_AllL0Inst
                    (substDTm (addNat (lenCtx g0) c) (shiftDTmN (lenCtx g0) Zero s') a)
                    (substDTm (Succ (addNat (lenCtx g0) c)) (shiftDTm Zero (shiftDTmN (lenCtx g0) Zero s')) b1)
                    (substDTm (Succ (addNat (lenCtx g0) c)) (shiftDTm Zero (shiftDTmN (lenCtx g0) Zero s')) b2)
                    (substDefEqG c g0 g s' Refl sub ds ok' d)
                    ( substTyping
                        (addNat (lenCtx g0) c)
                        (appCtx (substCtxAt c s' g0) g)
                        (shiftDTmN (lenCtx g0) Zero s')
                        Refl
                        (dCtxSubstAppG g0 s' sub)
                        (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
                        ok'
                        da
                    )
substDefEqG c g0 g s' Refl sub ds ok' (E_SuccCong d da) =
    E_SuccCong
        (substDefEqG c g0 g s' Refl sub ds ok' d)
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            da
        )
substDefEqG c g0 g s' Refl sub ds ok' (E_IndCong d1 d2 d3 t1 t2 d4) =
    E_IndCong
        (substDefEqG c g0 g s' Refl sub ds ok' d1)
        (substDefEqG c g0 g s' Refl sub ds ok' d2)
        ( substDefEqG
            c
            (MkDCtxEntry (MkDelta RRel ModeL) DNat : g0)
            g
            s'
            Refl
            sub
            ds
            (CtxCons ok' (IsTyPoly (PolyBase (T_Nat (ctxOkMeetRel (appCtx (substCtxAt c s' g0) g) ok')))))
            d3
        )
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            t1
        )
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            t2
        )
        ( substDefEqG
            (addNat (lenCtx g0) c)
            []
            (meetCtxRel (appCtx (substCtxAt c s' g0) g))
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstMeetRel (dCtxSubstAppG g0 s' sub))
            (cHasTypeMeetRel (appCtx (substCtxAt c s' g0) g) (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds))
            (ctxOkMeetRel (appCtx (substCtxAt c s' g0) g) ok')
            d4
        )
substDefEqG c g0 g s' Refl sub ds ok' (E_ForkCong d1 d2 dl dr) =
    E_ForkCong
        (substDefEqG c g0 g s' Refl sub ds ok' d1)
        (substDefEqG c g0 g s' Refl sub ds ok' d2)
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            dl
        )
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            dr
        )
substDefEqG c g0 g s' Refl sub ds ok' (E_TreeIndCong d1 d2 d3 t1 t2 d4) =
    E_TreeIndCong
        (substDefEqG c g0 g s' Refl sub ds ok' d1)
        (substDefEqG c g0 g s' Refl sub ds ok' d2)
        ( substDefEqG
            c
            (MkDCtxEntry (MkDelta RRel ModeL) DTree : MkDCtxEntry (MkDelta RRel ModeL) DTree : g0)
            g
            s'
            Refl
            sub
            ds
            ( CtxCons
                (CtxCons ok' (IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel (appCtx (substCtxAt c s' g0) g) ok')))))
                ( IsTyPoly
                    ( PolyBase
                        ( T_Tree
                            ( CtxCons
                                (ctxOkMeetRel (appCtx (substCtxAt c s' g0) g) ok')
                                ( case meetCtxRelIdem (appCtx (substCtxAt c s' g0) g) of
                                    Refl -> IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel (appCtx (substCtxAt c s' g0) g) ok')))
                                )
                            )
                        )
                    )
                )
            )
            d3
        )
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            t1
        )
        ( substTyping
            (addNat (lenCtx g0) c)
            (appCtx (substCtxAt c s' g0) g)
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstAppG g0 s' sub)
            (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds)
            ok'
            t2
        )
        ( substDefEqG
            (addNat (lenCtx g0) c)
            []
            (meetCtxRel (appCtx (substCtxAt c s' g0) g))
            (shiftDTmN (lenCtx g0) Zero s')
            Refl
            (dCtxSubstMeetRel (dCtxSubstAppG g0 s' sub))
            (cHasTypeMeetRel (appCtx (substCtxAt c s' g0) g) (weakenCHasTypeForSubstG c g0 g s' Refl sub ok' ds))
            (ctxOkMeetRel (appCtx (substCtxAt c s' g0) g) ok')
            d4
        )

substABeta ::
    forall r0 m0 ty0 s g' m a b.
    foreach (c :: Nat) (g :: DCtx) (s' :: DTm) ->
    s' :~: s ->
    DCtxSubst c (MkDelta r0 m0) ty0 s g' g ->
    DCHasType g (MkDelta r0 m0) s (shiftDTmN c Zero ty0) ->
    DCtxOk g ->
    DABeta g' m a b ->
    DABeta g m (substDTm c s a) (substDTm c s b)
substABeta c g s' Refl sub ds ok (AB_ConvRefl d co) =
    AB_ConvRefl
        (substTyping c g s' Refl sub ds ok d)
        (substDefEqG c [] (meetCtxRel g) s' Refl (dCtxSubstMeetRel sub) (cHasTypeMeetRel g ds) (ctxOkMeetRel g ok) co)
substABeta c g s' Refl sub ds ok (AB_AppAbs arg body d) =
    case substSubstDTm Zero c LEZero s' arg body of
        Refl ->
            AB_AppAbs
                (substDTm c s' arg)
                (substDTm (Succ c) (shiftDTm Zero s') body)
                (substTyping c g s' Refl sub ds ok d)
substABeta c g s' Refl sub ds ok (AB_TAppL0Beta tA body d) =
    case substSubstDTm Zero c LEZero s' tA body of
        Refl ->
            AB_TAppL0Beta
                (substDTm c s' tA)
                (substDTm (Succ c) (shiftDTm Zero s') body)
                (substTyping c g s' Refl sub ds ok d)
substABeta c g s' Refl sub ds ok (AB_Combine d) = AB_Combine (substTyping c g s' Refl sub ds ok d)
substABeta c g s' Refl sub ds ok (AB_AbsPush r1 mDom m1 co ty1 ty2 b1 b2 a1 d le dco) =
    case rebindCastSubst c s' (DCoPiFst m1 co) a1 of
        Refl -> case rebindCoSubst c s' co m1 (DCoPiFst m1 co) of
            Refl ->
                AB_AbsPush
                    r1
                    mDom
                    m1
                    (substDCo c s' co)
                    (substDTm c s' ty1)
                    (substDTm c s' ty2)
                    (substDTm (Succ c) (shiftDTm Zero s') b1)
                    (substDTm (Succ c) (shiftDTm Zero s') b2)
                    (substDTm (Succ c) (shiftDTm Zero s') a1)
                    (substTyping c g s' Refl sub ds ok d)
                    le
                    (substDefEqG c [] (meetCtxRel g) s' Refl (dCtxSubstMeetRel sub) (cHasTypeMeetRel g ds) (ctxOkMeetRel g ok) dco)
substABeta c g s' Refl sub ds ok (AB_TLamL0Push co ty1 ty2 d le dco) =
    case shiftSubstDCo Zero c LEZero s' co of
        Refl ->
            AB_TLamL0Push
                (substDCo c s' co)
                (substDTm (Succ c) (shiftDTm Zero s') ty1)
                (substDTm (Succ c) (shiftDTm Zero s') ty2)
                (substTyping c g s' Refl sub ds ok d)
                le
                (substDefEqG c [] (meetCtxRel g) s' Refl (dCtxSubstMeetRel sub) (cHasTypeMeetRel g ds) (ctxOkMeetRel g ok) dco)
substABeta c g s' Refl sub ds ok (AB_IndZero d) = AB_IndZero (substTyping c g s' Refl sub ds ok d)
substABeta c g s' Refl sub ds ok (AB_IndSucc n a2 a3 d) =
    case substSubstDTm Zero c LEZero s' n a3 of
        Refl ->
            AB_IndSucc
                (substDTm c s' n)
                (substDTm c s' a2)
                (substDTm (Succ c) (shiftDTm Zero s') a3)
                (substTyping c g s' Refl sub ds ok d)
substABeta c g s' Refl sub ds ok (AB_TreeIndLeaf d) = AB_TreeIndLeaf (substTyping c g s' Refl sub ds ok d)
substABeta c g s' Refl sub ds ok (AB_TreeIndFork l r b step d) =
    case substDTm2Subst c s' l r step of
        Refl ->
            AB_TreeIndFork
                (substDTm c s' l)
                (substDTm c s' r)
                (substDTm c s' b)
                (substDTm (Succ (Succ c)) (shiftDTm Zero (shiftDTm Zero s')) step)
                (substTyping c g s' Refl sub ds ok d)

-- | Context substitution into an inner prefix @g0@ preserves 'DCtxOk'.
substCtxOk ::
    forall r0 m0 ty0 s.
    foreach (g0 :: DCtx) (g :: DCtx) (s' :: DTm) ->
    s' :~: s ->
    DCtxOk g ->
    DCHasType g (MkDelta r0 m0) s ty0 ->
    DCtxOk (appCtx g0 (MkDCtxEntry (MkDelta r0 m0) ty0 : g)) ->
    DCtxOk (appCtx (substCtxAt Zero s g0) g)
substCtxOk [] _ _ Refl okG _ _ = okG
substCtxOk (MkDCtxEntry (MkDelta r m) ty : g0) g s' Refl okG ds (CtxCons okRest tyA) =
    case addNatZeroR (lenCtx g0) of
        Refl ->
            case substCtxOk g0 g s' Refl okG ds okRest of
                okRec ->
                    CtxCons
                        okRec
                        ( substIsTypeAt
                            (lenCtx g0)
                            (meetCtxRel (appCtx (substCtxAt Zero s' g0) g))
                            (shiftDTmN (lenCtx g0) Zero s')
                            Refl
                            (dCtxSubstMeetRel (dCtxSubstAppG g0 s' (DCSubZ :: DCtxSubst Zero (MkDelta r0 m0) ty0 s (MkDCtxEntry (MkDelta r0 m0) ty0 : g) g)))
                            (cHasTypeMeetRel (appCtx (substCtxAt Zero s' g0) g) (weakenCHasTypeForSubstG Zero g0 g s' Refl (DCSubZ :: DCtxSubst Zero (MkDelta r0 m0) ty0 s (MkDCtxEntry (MkDelta r0 m0) ty0 : g) g) okRec ds))
                            (ctxOkMeetRel (appCtx (substCtxAt Zero s' g0) g) okRec)
                            tyA
                        )
substCtxOk (MkDCtxEntry (MkDelta _ ModeL) DType0 : g0) g s' Refl okG ds (CtxConsL0Var okRest) =
    CtxConsL0Var (substCtxOk g0 g s' Refl okG ds okRest)

-- | Top-level single-variable substitution at index 0 on typing derivations.
substTypingZero ::
    forall r0 m0 ty0 s g m a ty.
    foreach (g' :: DCtx) (s' :: DTm) ->
    g' :~: g ->
    s' :~: s ->
    DCHasType g (MkDelta r0 m0) s ty0 ->
    DHasType (MkDCtxEntry (MkDelta r0 m0) ty0 : g) m a ty ->
    DHasType g m (substDTm Zero s a) (substDTm Zero s ty)
substTypingZero g s' Refl Refl ds d = case typingCtxOk d of
    CtxCons ok _ -> substTyping Zero g s' Refl DCSubZ ds ok d
    CtxConsL0Var ok -> substTyping Zero g s' Refl DCSubZ ds ok d

-- | Top-level single-variable substitution at index 0 on value-type acceptability.
substIsTypeAtZero ::
    forall r0 m0 ty0 s g m a.
    foreach (g' :: DCtx) (s' :: DTm) ->
    g' :~: g ->
    s' :~: s ->
    DCHasType g (MkDelta r0 m0) s ty0 ->
    DCtxOk g ->
    DIsTypeAt (MkDCtxEntry (MkDelta r0 m0) ty0 : g) m a ->
    DIsTypeAt g m (substDTm Zero s a)
substIsTypeAtZero g s' Refl Refl ds ok d = substIsTypeAt Zero g s' Refl DCSubZ ds ok d

-- | Top-level single-variable substitution at index 0 on Rank-1 polymorphic bodies.
substPolyBodyZero ::
    forall r0 m0 ty0 s g m b.
    foreach (g' :: DCtx) (s' :: DTm) ->
    g' :~: g ->
    s' :~: s ->
    DCHasType g (MkDelta r0 m0) s ty0 ->
    DIsPolyBody (MkDCtxEntry (MkDelta r0 m0) ty0 : g) m b ->
    DIsPolyBody g m (substDTm Zero s b)
substPolyBodyZero g s' Refl Refl ds d = case polyBodyCtxOk d of
    CtxCons ok _ -> substPolyBody Zero g s' Refl DCSubZ ds ok d
    CtxConsL0Var ok -> substPolyBody Zero g s' Refl DCSubZ ds ok d

-- | Closed well-typed valuation matching a typing context @g@.
data ValTyped (g :: DCtx) (xi :: DVal) where
    VTNil :: ValTyped [] []
    VTCons ::
        foreach (r0 :: Rel) (m0 :: Mode) (a :: DTm) (ty :: DTm) (g :: DCtx) (xi :: DVal) ->
        ClosedDTm a ->
        DHasType [] m0 a (substVal xi ty) ->
        ValTyped g xi ->
        ValTyped (MkDCtxEntry (MkDelta r0 m0) ty : g) (a : xi)

-- | Every well-typed valuation is closed.
valTypedClosed :: ValTyped g xi -> ClosedVal xi
valTypedClosed VTNil = ClosedValNil
valTypedClosed (VTCons _ _ _ _ _ _ cl _ rest) = ClosedValCons cl (valTypedClosed rest)

-- | Every well-typed valuation is well-graded for parallel reduction.
valTypedPar :: ValTyped g xi -> DValPar (eraseCtx g) xi
valTypedPar VTNil = DValParNil
valTypedPar (VTCons RRel _ a _ _ xi cl d rest) = DValParCons RRel a xi cl (CP_Rel (typingParGrade d)) (valTypedPar rest)
valTypedPar (VTCons RIrrel _ a _ _ xi cl _ rest) = DValParCons RIrrel a xi cl CP_Irrel (valTypedPar rest)

-- | Every well-typed valuation is well-graded after resurrecting relevance.
valTypedParMeet :: ValTyped g xi -> DValPar (eraseCtx (meetCtxRel g)) xi
valTypedParMeet VTNil = DValParNil
valTypedParMeet (VTCons _ _ a _ _ xi cl d rest) = DValParCons RRel a xi cl (CP_Rel (typingParGrade d)) (valTypedParMeet rest)

snocDCtx :: DCtx -> DCtxEntry -> DCtx
snocDCtx [] e = [e]
snocDCtx (e0 : g0) e = e0 : snocDCtx g0 e

substValCtxAt :: Nat -> DVal -> DCtx -> DCtx
substValCtxAt _ _ [] = []
substValCtxAt c xi (MkDCtxEntry d ty : g0) =
    MkDCtxEntry d (substValAt (addNat (lenCtx g0) c) xi ty) : substValCtxAt c xi g0

appCtxNilR :: foreach (g0 :: DCtx) -> appCtx g0 [] :~: g0
appCtxNilR [] = Refl
appCtxNilR (_ : g0) = case appCtxNilR g0 of Refl -> Refl

appCtxSnoc :: foreach (g0 :: DCtx) (e :: DCtxEntry) (g :: DCtx) -> appCtx g0 (e : g) :~: appCtx (snocDCtx g0 e) g
appCtxSnoc [] _ _ = Refl
appCtxSnoc (_ : g0) e g = case appCtxSnoc g0 e g of Refl -> Refl

lenCtxSnoc :: foreach (g0 :: DCtx) (e :: DCtxEntry) -> lenCtx (snocDCtx g0 e) :~: Succ (lenCtx g0)
lenCtxSnoc [] _ = Refl
lenCtxSnoc (_ : g0) e = case lenCtxSnoc g0 e of Refl -> Refl

lenCtxSubstValCtxAt :: foreach (c :: Nat) (xi :: DVal) (g0 :: DCtx) -> lenCtx (substValCtxAt c xi g0) :~: lenCtx g0
lenCtxSubstValCtxAt _ _ [] = Refl
lenCtxSubstValCtxAt c xi (MkDCtxEntry _ _ : g0) = case lenCtxSubstValCtxAt c xi g0 of Refl -> Refl

substValCtxAtNil :: foreach (c :: Nat) (g0 :: DCtx) -> substValCtxAt c [] g0 :~: g0
substValCtxAtNil _ [] = Refl
substValCtxAtNil c (MkDCtxEntry _ ty : g0) =
    case substValAtNil (addNat (lenCtx g0) c) ty of
        Refl -> case substValCtxAtNil c g0 of Refl -> Refl

substValCtxAtSnoc ::
    foreach (xi :: DVal) (g0 :: DCtx) (d0 :: Delta) (ty0 :: DTm) ->
    substValCtxAt Zero xi (snocDCtx g0 (MkDCtxEntry d0 ty0))
        :~: appCtx (substValCtxAt (Succ Zero) xi g0) [MkDCtxEntry d0 (substVal xi ty0)]
substValCtxAtSnoc _ [] _ _ = Refl
substValCtxAtSnoc xi (MkDCtxEntry _ _ : g0) d0 ty0 =
    case lenCtxSnoc g0 (MkDCtxEntry d0 ty0) of
        Refl -> case addNatZeroR (lenCtx g0) of
            Refl -> case addNatSuccR (lenCtx g0) Zero of
                Refl -> case substValCtxAtSnoc xi g0 d0 ty0 of Refl -> Refl

shiftClosedDTmN :: foreach (k :: Nat) (a :: DTm) -> ClosedDTm a -> shiftDTmN k Zero a :~: a
shiftClosedDTmN Zero _ _ = Refl
shiftClosedDTmN (Succ k) a clA = case shiftClosedDTmN k a clA of
    Refl -> shiftClosedDTm Zero a clA

substCtxSubstValCtxAt ::
    foreach (g0 :: DCtx) (v :: DTm) (xi :: DVal) ->
    ClosedDTm v ->
    substCtxAt Zero v (substValCtxAt (Succ Zero) xi g0) :~: substValCtxAt Zero (v : xi) g0
substCtxSubstValCtxAt [] _ _ _ = Refl
substCtxSubstValCtxAt (MkDCtxEntry _ ty : g0) v xi clV =
    case lenCtxSubstValCtxAt (Succ Zero) xi g0 of
        Refl -> case addNatZeroR (lenCtx g0) of
            Refl -> case addNatSuccR (lenCtx g0) Zero of
                Refl -> case shiftClosedDTmN (lenCtx g0) v clV of
                    Refl -> case substValAtCons (lenCtx g0) v xi ty clV of
                        Refl -> case substCtxSubstValCtxAt g0 v xi clV of Refl -> Refl

cHasTypeClosed :: foreach (r0 :: Rel) -> DHasType [] m0 a ty -> DCHasType [] (MkDelta r0 m0) a ty
cHasTypeClosed RRel d = CT_Rel d
cHasTypeClosed RIrrel d = CT_Irrel d

substValTypingAt ::
    forall g xi m a ty.
    foreach (g0 :: DCtx) (a' :: DTm) (ty' :: DTm) ->
    a' :~: a ->
    ty' :~: ty ->
    ValTyped g xi ->
    DHasType (appCtx g0 g) m a ty ->
    DHasType (substValCtxAt Zero xi g0) m (substValAt (lenCtx g0) xi a) (substValAt (lenCtx g0) xi ty)
substValTypingAt g0 a' ty' Refl Refl VTNil d =
    case appCtxNilR g0 of
        Refl -> case substValCtxAtNil Zero g0 of
            Refl -> case substValAtNil (lenCtx g0) a' of
                Refl -> case substValAtNil (lenCtx g0) ty' of
                    Refl -> d
substValTypingAt g0 a' ty' Refl Refl (VTCons r0 m0 v ty0 gRest xiRest clV dv vtRest) d =
    case appCtxSnoc g0 (MkDCtxEntry (MkDelta r0 m0) ty0) gRest of
        Refl -> case substValTypingAt (snocDCtx g0 (MkDCtxEntry (MkDelta r0 m0) ty0)) a' ty' Refl Refl vtRest d of
            d1 -> case lenCtxSnoc g0 (MkDCtxEntry (MkDelta r0 m0) ty0) of
                Refl -> case substValCtxAtSnoc xiRest g0 (MkDelta r0 m0) ty0 of
                    Refl -> case substCtxOk (substValCtxAt (Succ Zero) xiRest g0) [] v Refl CtxNil (cHasTypeClosed r0 dv) (typingCtxOk d1) of
                        okOut ->
                            case lenCtxSubstValCtxAt (Succ Zero) xiRest g0 of
                                Refl -> case addNatZeroR (lenCtx g0) of
                                    Refl -> case shiftClosedDTmN (lenCtx g0) v clV of
                                        Refl -> case substValAtCons (lenCtx g0) v xiRest a' clV of
                                            Refl -> case substValAtCons (lenCtx g0) v xiRest ty' clV of
                                                Refl -> case appCtxNilR (substCtxAt Zero v (substValCtxAt (Succ Zero) xiRest g0)) of
                                                    Refl -> case substCtxSubstValCtxAt g0 v xiRest clV of
                                                        Refl ->
                                                            substTyping
                                                                (lenCtx g0)
                                                                (substValCtxAt Zero (v : xiRest) g0)
                                                                v
                                                                Refl
                                                                (dCtxSubstAppG (substValCtxAt (Succ Zero) xiRest g0) v (DCSubZ :: DCtxSubst Zero (MkDelta r0 m0) (substVal xiRest ty0) v [MkDCtxEntry (MkDelta r0 m0) (substVal xiRest ty0)] []))
                                                                (weakenCHasTypeForSubstG Zero (substValCtxAt (Succ Zero) xiRest g0) [] v Refl (DCSubZ :: DCtxSubst Zero (MkDelta r0 m0) (substVal xiRest ty0) v [MkDCtxEntry (MkDelta r0 m0) (substVal xiRest ty0)] []) okOut (cHasTypeClosed r0 dv))
                                                                okOut
                                                                d1

-- | Apply a closed well-typed valuation to a typing derivation.
substValTyping ::
    forall g xi m a ty.
    foreach (a' :: DTm) (ty' :: DTm) ->
    a' :~: a ->
    ty' :~: ty ->
    ValTyped g xi ->
    DHasType g m a ty ->
    DHasType [] m (substVal xi a) (substVal xi ty)
substValTyping a' ty' Refl Refl vt d = substValTypingAt [] a' ty' Refl Refl vt d

-- | Apply a closed well-typed valuation to a Rank-1 polymorphic body.
substValPolyBody ::
    forall g xi m b.
    foreach (b' :: DTm) ->
    b' :~: b ->
    ValTyped g xi ->
    DIsPolyBody g m b ->
    DIsPolyBody [] m (substVal xi b)
substValPolyBody b' Refl vt (PolyBase d) = PolyBase (substValTyping b' DType0 Refl Refl vt d)
substValPolyBody (DAllL0 body) Refl vt (PolyAll d) =
    PolyAll (substValPolyBodyAt [MkDCtxEntry (MkDelta RRel ModeL) DType0] body Refl vt d)
  where
    substValPolyBodyAt ::
        forall g1 xi1 m1 b1.
        foreach (g0 :: DCtx) (b0 :: DTm) ->
        b0 :~: b1 ->
        ValTyped g1 xi1 ->
        DIsPolyBody (appCtx g0 g1) m1 b1 ->
        DIsPolyBody (substValCtxAt Zero xi1 g0) m1 (substValAt (lenCtx g0) xi1 b1)
    substValPolyBodyAt g0 b0 Refl vt0 (PolyBase db) = PolyBase (substValTypingAt g0 b0 DType0 Refl Refl vt0 db)
    substValPolyBodyAt g0 (DAllL0 bInner) Refl vt0 (PolyAll db) =
        PolyAll (substValPolyBodyAt (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g0) bInner Refl vt0 db)

-- | Apply a closed well-typed valuation to a value-type acceptability derivation.
substValIsTypeAt ::
    forall g xi m a.
    foreach (a' :: DTm) ->
    a' :~: a ->
    ValTyped g xi ->
    DIsTypeAt g m a ->
    DIsTypeAt [] m (substVal xi a)
substValIsTypeAt a' Refl vt (IsTyPoly d) = IsTyPoly (substValPolyBody a' Refl vt d)
substValIsTypeAt a' Refl vt (IsTyProg d) = IsTyProg (substValTyping a' DType Refl Refl vt d)

substValDefEqAtMid ::
    forall g xi m co a b.
    foreach (gMid :: DCtx) (co' :: DCo) (a' :: DTm) (b' :: DTm) ->
    co' :~: co ->
    a' :~: a ->
    b' :~: b ->
    ValTyped g xi ->
    DDefEq (appCtx gMid g) [] m co a b ->
    DDefEq
        (substValCtxAt Zero xi gMid)
        []
        m
        (substValCoAt (lenCtx gMid) xi co)
        (substValAt (lenCtx gMid) xi a)
        (substValAt (lenCtx gMid) xi b)
substValDefEqAtMid gMid co' a' b' Refl Refl Refl VTNil d =
    case appCtxNilR gMid of
        Refl -> case substValCtxAtNil Zero gMid of
            Refl -> case substValCoAtNil (lenCtx gMid) co' of
                Refl -> case substValAtNil (lenCtx gMid) a' of
                    Refl -> case substValAtNil (lenCtx gMid) b' of
                        Refl -> d
substValDefEqAtMid gMid co' a' b' Refl Refl Refl (VTCons r0 m0 v ty0 gRest xiRest clV dv vtRest) d =
    case appCtxSnoc gMid (MkDCtxEntry (MkDelta r0 m0) ty0) gRest of
        Refl -> case substValDefEqAtMid (snocDCtx gMid (MkDCtxEntry (MkDelta r0 m0) ty0)) co' a' b' Refl Refl Refl vtRest d of
            d1 -> case lenCtxSnoc gMid (MkDCtxEntry (MkDelta r0 m0) ty0) of
                Refl -> case substValCtxAtSnoc xiRest gMid (MkDelta r0 m0) ty0 of
                    Refl -> case substCtxOk (substValCtxAt (Succ Zero) xiRest gMid) [] v Refl CtxNil (cHasTypeClosed r0 dv) (defEqCtxOk d1) of
                        okOut ->
                            case lenCtxSubstValCtxAt (Succ Zero) xiRest gMid of
                                Refl -> case addNatZeroR (lenCtx gMid) of
                                    Refl -> case shiftClosedDTmN (lenCtx gMid) v clV of
                                        Refl -> case substValCoAtCons (lenCtx gMid) v xiRest co' clV of
                                            Refl -> case substValAtCons (lenCtx gMid) v xiRest a' clV of
                                                Refl -> case substValAtCons (lenCtx gMid) v xiRest b' clV of
                                                    Refl -> case appCtxNilR (substCtxAt Zero v (substValCtxAt (Succ Zero) xiRest gMid)) of
                                                        Refl -> case substCtxSubstValCtxAt gMid v xiRest clV of
                                                            Refl ->
                                                                substDefEqG
                                                                    (lenCtx gMid)
                                                                    []
                                                                    (substValCtxAt Zero (v : xiRest) gMid)
                                                                    v
                                                                    Refl
                                                                    (dCtxSubstAppG (substValCtxAt (Succ Zero) xiRest gMid) v (DCSubZ :: DCtxSubst Zero (MkDelta r0 m0) (substVal xiRest ty0) v [MkDCtxEntry (MkDelta r0 m0) (substVal xiRest ty0)] []))
                                                                    (weakenCHasTypeForSubstG Zero (substValCtxAt (Succ Zero) xiRest gMid) [] v Refl (DCSubZ :: DCtxSubst Zero (MkDelta r0 m0) (substVal xiRest ty0) v [MkDCtxEntry (MkDelta r0 m0) (substVal xiRest ty0)] []) okOut (cHasTypeClosed r0 dv))
                                                                    okOut
                                                                    d1

-- | Apply a closed well-typed valuation to a closed-scope definitional equality derivation.
substValDefEq ::
    forall g xi m co a b.
    foreach (co' :: DCo) (a' :: DTm) (b' :: DTm) ->
    co' :~: co ->
    a' :~: a ->
    b' :~: b ->
    ValTyped g xi ->
    DDefEq g [] m co a b ->
    DDefEq [] [] m (substValCo xi co) (substVal xi a) (substVal xi b)
substValDefEq co' a' b' Refl Refl Refl vt d = substValDefEqAtMid [] co' a' b' Refl Refl Refl vt d

--------------------------------------------------------------------------------
-- Type preservation (ICFP 2023, Theorem 4.10) and parallel-reduction soundness
--------------------------------------------------------------------------------

preserveAbsPush ::
    forall m ty.
    foreach (g :: DCtx) (r0 :: Rel) (mDom :: Mode) (m0 :: Mode) (co :: DCo) (ty1 :: DTm) (ty2 :: DTm) (b1 :: DTm) (b2 :: DTm) (a1 :: DTm) ->
    DHasType g m (DConv (DAbs (MkDelta r0 mDom) ty1 a1) co) ty ->
    ModeLe m0 m ->
    DDefEq (meetCtxRel g) [] m0 co (DPi (MkDelta r0 mDom) ty1 b1) (DPi (MkDelta r0 mDom) ty2 b2) ->
    DHasType g m (DAbs (MkDelta r0 mDom) ty2 (DConv (RebindCast (DCoPiFst m0 co) a1) (rebindCo co m0 (DCoPiFst m0 co)))) ty
preserveAbsPush g r0 mDom m0 co ty1 ty2 b1 b2 a1 (T_Conv (T_Abs _ _ _ tyPi1 dBody) tyPi2 dCoMain) leM dco =
    case defEqUnique dCoMain (subModeDefEq leM dco) of
        (Refl, Refl) ->
            case ctxOkPop (typingCtxOk dBody) of
                okG ->
                    case meetCtxRelIdem g of
                        Refl ->
                            case CtxCons okG (dIsTypeAtPiDom tyPi2) of
                                okG' ->
                                    case CtxCons (ctxOkMeetRel g okG) (dIsTypeAtPiDom tyPi2) of
                                        okMeetG' ->
                                            case E_PiFst m0 ModeLeRefl dco of
                                                dg1 ->
                                                    case weakenDefEqG Zero [] (MkDCtxEntry (MkDelta RRel mDom) ty2 : meetCtxRel g) DCInsZ okMeetG' dg1 of
                                                        dg1W ->
                                                            case E_Sym dg1W of
                                                                dg1Sym ->
                                                                    case weakenIsTypeAt Zero (MkDCtxEntry (MkDelta RRel mDom) ty2 : meetCtxRel g) DCInsZ okMeetG' (dIsTypeAtPiDom tyPi1) of
                                                                        dTy1W ->
                                                                            case T_Conv (T_Var Zero ModeLeRefl okMeetG' (LDHere ty2)) dTy1W dg1Sym of
                                                                                dCastMeet ->
                                                                                    case dCastArg r0 okG' dTy1W dg1Sym dCastMeet of
                                                                                        dCast ->
                                                                                            case weakenTyping (Succ Zero) (MkDCtxEntry (MkDelta r0 mDom) (shiftDTm Zero ty1) : MkDCtxEntry (MkDelta r0 mDom) ty2 : g) (DCInsS DCInsZ) (CtxCons okG' dTy1W) dBody of
                                                                                                dBodyW ->
                                                                                                    case substTyping Zero (MkDCtxEntry (MkDelta r0 mDom) ty2 : g) (DConv (DVar Zero) (DCoSym (shiftDCo Zero (DCoPiFst m0 co)))) Refl DCSubZ dCast okG' dBodyW of
                                                                                                        dBodyS ->
                                                                                                            case weakenDefEqG Zero [] (MkDCtxEntry (MkDelta RRel mDom) ty2 : meetCtxRel g) DCInsZ okMeetG' dco of
                                                                                                                dcoW ->
                                                                                                                    case substVarZeroShiftOne b2 of
                                                                                                                        Refl ->
                                                                                                                            T_Abs
                                                                                                                                r0
                                                                                                                                mDom
                                                                                                                                ty2
                                                                                                                                tyPi2
                                                                                                                                ( T_Conv
                                                                                                                                    dBodyS
                                                                                                                                    (dIsTypeAtPiCod tyPi2)
                                                                                                                                    ( E_PiSnd
                                                                                                                                        m0
                                                                                                                                        (DVar Zero)
                                                                                                                                        (DVar Zero)
                                                                                                                                        (shiftDTm (Succ Zero) b1)
                                                                                                                                        (shiftDTm (Succ Zero) b2)
                                                                                                                                        (DCoSym (shiftDCo Zero (DCoPiFst m0 co)))
                                                                                                                                        leM
                                                                                                                                        dcoW
                                                                                                                                        (E_Refl (T_Var Zero ModeLeRefl okMeetG' (LDHere ty2)))
                                                                                                                                        (T_Var Zero ModeLeRefl okMeetG' (LDHere ty2))
                                                                                                                                        dg1Sym
                                                                                                                                        dCastMeet
                                                                                                                                    )
                                                                                                                                )
  where
    ctxOkPop :: DCtxOk (e : g1) -> DCtxOk g1
    ctxOkPop (CtxCons ok _) = ok
    ctxOkPop (CtxConsL0Var ok) = ok

    dCastArg ::
        foreach (r1 :: Rel) ->
        DCtxOk (MkDCtxEntry (MkDelta r1 mDom) ty2 : g) ->
        DIsTypeAt (MkDCtxEntry (MkDelta RRel mDom) ty2 : meetCtxRel g) mDom (shiftDTm Zero ty1) ->
        DDefEq (MkDCtxEntry (MkDelta RRel mDom) ty2 : meetCtxRel g) [] mDom (DCoSym (shiftDCo Zero (DCoPiFst m0 co))) (shiftDTm Zero ty2) (shiftDTm Zero ty1) ->
        DHasType (MkDCtxEntry (MkDelta RRel mDom) ty2 : meetCtxRel g) mDom (DConv (DVar Zero) (DCoSym (shiftDCo Zero (DCoPiFst m0 co)))) (shiftDTm Zero ty1) ->
        DCHasType (MkDCtxEntry (MkDelta r1 mDom) ty2 : g) (MkDelta r1 mDom) (DConv (DVar Zero) (DCoSym (shiftDCo Zero (DCoPiFst m0 co)))) (shiftDTm Zero ty1)
    dCastArg RRel ok1 dTy1W0 dg1Sym0 _ =
        CT_Rel (T_Conv (T_Var Zero ModeLeRefl ok1 (LDHere ty2)) dTy1W0 dg1Sym0)
    dCastArg RIrrel _ _ _ dCastM = CT_Irrel dCastM

preserveTLamL0Push ::
    forall m m0 b1 ty.
    foreach (g :: DCtx) (co :: DCo) (ty1 :: DTm) (ty2 :: DTm) ->
    DHasType g m (DConv (DTLamL0 b1) co) ty ->
    ModeLe m0 m ->
    DDefEq (meetCtxRel g) [] m0 co (DAllL0 ty1) (DAllL0 ty2) ->
    DHasType g m (DTLamL0 (DConv b1 (DCoAllL0Inst (shiftDCo Zero co) (DVar Zero)))) ty
preserveTLamL0Push g co ty1 ty2 (T_Conv (T_TLamL0 _ dBody) tyAll2 dCoMain) leM dco =
    case defEqUnique dCoMain (subModeDefEq leM dco) of
        (Refl, Refl) ->
            case dIsTypeAtAllL0 tyAll2 of
                dPoly2 ->
                    case ctxOkPop (typingCtxOk dBody) of
                        okG ->
                            case CtxConsL0Var (ctxOkMeetRel g okG) of
                                okMeetG' ->
                                    case weakenDefEqG Zero [] (MkDCtxEntry (MkDelta RRel ModeL) DType0 : meetCtxRel g) DCInsZ okMeetG' (subModeDefEq leM dco) of
                                        dcoW ->
                                            case meetCtxRelIdem g of
                                                Refl ->
                                                    case substVarZeroShiftOne ty1 of
                                                        Refl -> case substVarZeroShiftOne ty2 of
                                                            Refl ->
                                                                T_TLamL0
                                                                    dPoly2
                                                                    ( T_Conv
                                                                        dBody
                                                                        (IsTyPoly dPoly2)
                                                                        ( E_AllL0Inst
                                                                            (DVar Zero)
                                                                            (shiftDTm (Succ Zero) ty1)
                                                                            (shiftDTm (Succ Zero) ty2)
                                                                            dcoW
                                                                            (T_Var Zero ModeLeRefl okMeetG' (LDHere DType0))
                                                                        )
                                                                    )
  where
    ctxOkPop :: DCtxOk (e : g1) -> DCtxOk g1
    ctxOkPop (CtxCons ok _) = ok
    ctxOkPop (CtxConsL0Var ok) = ok

    dIsTypeAtAllL0 :: DIsTypeAt g1 m1 (DAllL0 t2) -> DIsPolyBody (MkDCtxEntry (MkDelta RRel ModeL) DType0 : g1) m1 t2
    dIsTypeAtAllL0 (IsTyPoly (PolyAll d)) = d
    dIsTypeAtAllL0 (IsTyPoly (PolyBase d)) = case d of {}
    dIsTypeAtAllL0 (IsTyProg d) = case d of {}

-- | Primitive beta and coercion reductions preserve typing.
preserveABeta ::
    foreach (g :: DCtx) ->
    DHasType g m a ty ->
    DABeta g m a b ->
    DHasType g m b ty
preserveABeta _ d (AB_ConvRefl _ coEq) = case d of
    T_Conv da _ coMain -> case defEqUnique coMain coEq of
        (Refl, Refl) -> da
preserveABeta g d (AB_AppAbs arg _ _) = case d of
    T_App _ _ _ _ (T_Abs _ _ _ _ dBody) dArg -> substTypingZero g arg Refl Refl dArg dBody
preserveABeta g d (AB_TAppL0Beta tA _ _) = case d of
    T_TAppL0 _ _ (T_TLamL0 _ dBody) dtA -> substTypingZero g tA Refl Refl (CT_Irrel dtA) dBody
preserveABeta _ d (AB_Combine _) = case d of
    T_Conv (T_Conv da _ co1) ty2 co2 -> T_Conv da ty2 (E_Trans co1 co2)
preserveABeta g d (AB_AbsPush r0 mDom m0 co ty1 ty2 b1 b2 a1 _ leM dco) =
    preserveAbsPush g r0 mDom m0 co ty1 ty2 b1 b2 a1 d leM dco
preserveABeta g d (AB_TLamL0Push co ty1 ty2 _ leM dco) =
    preserveTLamL0Push g co ty1 ty2 d leM dco
preserveABeta _ d (AB_IndZero _) = case d of
    T_Ind _ _ leM _ _ da2 _ -> subModeTyping leM da2
preserveABeta g d (AB_IndSucc n a2 a3 _) = case d of
    T_Ind _ motBody leM dMot (T_Succ dn) da2 da3 ->
        case substTypingZero g n Refl Refl (CT_Rel dn) da3 of
            da3n ->
                case natStepCodInst n (DInd n a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) motBody of
                    Refl ->
                        subModeTyping
                            leM
                            ( T_App
                                RRel
                                ModeL
                                (DInd n a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody))
                                (substDTm (Succ Zero) (shiftDTm Zero n) (shiftDTm Zero (substDTm Zero (DSucc (DVar Zero)) (shiftDTm (Succ Zero) motBody))))
                                da3n
                                (CT_Rel (T_Ind n motBody ModeLeRefl dMot dn da2 da3))
                            )
preserveABeta _ d (AB_TreeIndLeaf _) = case d of
    T_TreeInd _ _ leM _ _ db _ -> subModeTyping leM db
preserveABeta g d (AB_TreeIndFork l r b step _) = case d of
    T_TreeInd _ motBody leM dMot (T_Fork dl dr) db ds ->
        case typingCtxOk dl of
            okG ->
                case CtxCons okG (IsTyPoly (PolyBase (T_Tree (ctxOkMeetRel g okG)))) of
                    okG1 ->
                        case weakenTyping Zero (MkDCtxEntry (MkDelta RRel ModeL) DTree : g) DCInsZ okG1 dr of
                            drW ->
                                case substTypingZero (MkDCtxEntry (MkDelta RRel ModeL) DTree : g) (shiftDTm Zero r) Refl Refl (CT_Rel drW) ds of
                                    ds1 ->
                                        case substTypingZero g l Refl Refl (CT_Rel dl) ds1 of
                                            ds2 ->
                                                case treeStepDomLInst l r motBody of
                                                    Refl ->
                                                        case T_TreeInd l motBody ModeLeRefl dMot dl db ds of
                                                            ihL ->
                                                                case T_TreeInd r motBody ModeLeRefl dMot dr db ds of
                                                                    ihR ->
                                                                        case treeStepDomRInst l r (DTreeInd l b step (DPi (MkDelta RRel ModeL) DTree motBody)) motBody of
                                                                            Refl ->
                                                                                case treeStepCodInst
                                                                                    l
                                                                                    r
                                                                                    (DTreeInd l b step (DPi (MkDelta RRel ModeL) DTree motBody))
                                                                                    (DTreeInd r b step (DPi (MkDelta RRel ModeL) DTree motBody))
                                                                                    motBody of
                                                                                    Refl ->
                                                                                        subModeTyping
                                                                                            leM
                                                                                            ( T_App
                                                                                                RRel
                                                                                                ModeL
                                                                                                (DTreeInd r b step (DPi (MkDelta RRel ModeL) DTree motBody))
                                                                                                ( substDTm
                                                                                                    (Succ Zero)
                                                                                                    (shiftDTm Zero (DTreeInd l b step (DPi (MkDelta RRel ModeL) DTree motBody)))
                                                                                                    ( substDTm
                                                                                                        (Succ (Succ Zero))
                                                                                                        (shiftDTm Zero (shiftDTm Zero l))
                                                                                                        ( substDTm
                                                                                                            (Succ (Succ Zero))
                                                                                                            (shiftDTm Zero (shiftDTm Zero (shiftDTm Zero r)))
                                                                                                            ( shiftDTm
                                                                                                                Zero
                                                                                                                ( shiftDTm
                                                                                                                    Zero
                                                                                                                    ( substDTm
                                                                                                                        Zero
                                                                                                                        (DFork (DVar (Succ Zero)) (DVar Zero))
                                                                                                                        (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody))
                                                                                                                    )
                                                                                                                )
                                                                                                            )
                                                                                                        )
                                                                                                    )
                                                                                                )
                                                                                                ( T_App
                                                                                                    RRel
                                                                                                    ModeL
                                                                                                    (DTreeInd l b step (DPi (MkDelta RRel ModeL) DTree motBody))
                                                                                                    ( substDTm
                                                                                                        (Succ Zero)
                                                                                                        (shiftDTm Zero l)
                                                                                                        ( substDTm
                                                                                                            (Succ Zero)
                                                                                                            (shiftDTm Zero (shiftDTm Zero r))
                                                                                                            ( DPi
                                                                                                                (MkDelta RRel ModeL)
                                                                                                                (shiftDTm Zero (shiftDTm (Succ Zero) motBody))
                                                                                                                ( shiftDTm
                                                                                                                    Zero
                                                                                                                    ( shiftDTm
                                                                                                                        Zero
                                                                                                                        ( substDTm
                                                                                                                            Zero
                                                                                                                            (DFork (DVar (Succ Zero)) (DVar Zero))
                                                                                                                            (shiftDTm (Succ Zero) (shiftDTm (Succ Zero) motBody))
                                                                                                                        )
                                                                                                                    )
                                                                                                                )
                                                                                                            )
                                                                                                        )
                                                                                                    )
                                                                                                    ds2
                                                                                                    (CT_Rel ihL)
                                                                                                )
                                                                                                (CT_Rel ihR)
                                                                                            )

-- | Single-step coercion reduction preserves typing.
preserveCoRed ::
    foreach (g :: DCtx) ->
    DHasType g m a ty ->
    DCoStep g m a b ->
    DHasType g m b ty
preserveCoRed _ d (CR_ConvRefl coEq) = case d of
    T_Conv da _ coMain -> case defEqUnique coMain coEq of
        (Refl, Refl) -> da
preserveCoRed _ d CR_Combine = case d of
    T_Conv (T_Conv da _ co1) ty2 co2 -> T_Conv da ty2 (E_Trans co1 co2)
preserveCoRed g d (CR_AbsPush r0 mDom m0 co ty1 ty2 b1 b2 a1 _ leM dco) =
    preserveAbsPush g r0 mDom m0 co ty1 ty2 b1 b2 a1 d leM dco
preserveCoRed g d (CR_TLamL0Push co ty1 ty2 _ leM dco) =
    preserveTLamL0Push g co ty1 ty2 d leM dco
preserveCoRed g d (CR_ConvCong cr) = case d of
    T_Conv da ty2 co -> T_Conv (preserveCoRed g da cr) ty2 co

-- | Multi-step coercion reduction preserves typing.
preserveCoReds ::
    foreach (g :: DCtx) ->
    DHasType g m a ty ->
    DCoSteps g m a b ->
    DHasType g m b ty
preserveCoReds _ d CRs_Refl = d
preserveCoReds g d (CRs_Step _ cr rest) = preserveCoReds g (preserveCoRed g d cr) rest

indTargetTyOk ::
    foreach (g :: DCtx) ->
    DHasType g m (DInd a1 a2 a3 (DPi (MkDelta RRel ModeL) DNat motBody)) ty ->
    DIsTypeAt (meetCtxRel g) m ty
indTargetTyOk g (T_Ind a1 _ leM dMot da1 _ _) =
    IsTyPoly
        ( PolyBase
            ( subModeTyping
                leM
                (substTypingZero (meetCtxRel g) a1 Refl Refl (CT_Rel (meetRelTyping g da1)) dMot)
            )
        )

treeIndTargetTyOk ::
    foreach (g :: DCtx) ->
    DHasType g m (DTreeInd t b step (DPi (MkDelta RRel ModeL) DTree motBody)) ty ->
    DIsTypeAt (meetCtxRel g) m ty
treeIndTargetTyOk g (T_TreeInd t _ leM dMot dt _ _) =
    IsTyPoly
        ( PolyBase
            ( subModeTyping
                leM
                (substTypingZero (meetCtxRel g) t Refl Refl (CT_Rel (meetRelTyping g dt)) dMot)
            )
        )

-- | Single-step call-by-name head reduction preserves typing (ICFP 2023, Theorem 4.10).
preserveRed ::
    foreach (g :: DCtx) ->
    DHasType g m a ty ->
    DRed g m a b ->
    DHasType g m b ty
preserveRed g d (R_AppAbs _ _ arg _ _ crs) = case d of
    T_App _ _ _ _ df dx -> case preserveCoReds g df crs of
        T_Abs _ _ _ _ dBody -> substTypingZero g arg Refl Refl dx dBody
preserveRed g d (R_App rStep) = case d of
    T_App r0 m0 arg bTy df dx -> T_App r0 m0 arg bTy (preserveRed g df rStep) dx
preserveRed g d (R_TAppL0Beta tA _ _ crs) = case d of
    T_TAppL0 _ _ df dtA -> case preserveCoReds g df crs of
        T_TLamL0 _ dBody -> substTypingZero g tA Refl Refl (CT_Irrel dtA) dBody
preserveRed g d (R_TAppL0 rStep) = case d of
    T_TAppL0 tA bTy df dtA -> T_TAppL0 tA bTy (preserveRed g df rStep) dtA
preserveRed g d (R_Conv rStep) = case d of
    T_Conv da ty2 co -> T_Conv (preserveRed g da rStep) ty2 co
preserveRed g d (R_IndZero _ _ d0 d1 co) = case typingUnique d d0 of
    Refl -> case d1 of
        T_Ind _ _ leM _ _ da2 _ -> T_Conv (subModeTyping leM da2) (indTargetTyOk g d0) co
preserveRed g d (R_IndSucc n a2 a3 _ _ d0 d1 co) = case typingUnique d d0 of
    Refl -> T_Conv (preserveABeta g d1 (AB_IndSucc n a2 a3 d1)) (indTargetTyOk g d0) co
preserveRed g d (R_Ind _ d0 d1 co) = case typingUnique d d0 of
    Refl -> T_Conv d1 (indTargetTyOk g d0) co
preserveRed g d (R_TreeIndLeaf _ _ d0 d1 co) = case typingUnique d d0 of
    Refl -> case d1 of
        T_TreeInd _ _ leM _ _ db _ -> T_Conv (subModeTyping leM db) (treeIndTargetTyOk g d0) co
preserveRed g d (R_TreeIndFork l r b step _ _ d0 d1 co) = case typingUnique d d0 of
    Refl -> T_Conv (preserveABeta g d1 (AB_TreeIndFork l r b step d1)) (treeIndTargetTyOk g d0) co
preserveRed g d (R_TreeInd _ d0 d1 co) = case typingUnique d d0 of
    Refl -> T_Conv d1 (treeIndTargetTyOk g d0) co

-- | Multi-step call-by-name head reduction preserves typing.
preserveReds ::
    foreach (g :: DCtx) ->
    DHasType g m a ty ->
    DReds g m a b ->
    DHasType g m b ty
preserveReds _ d Rs_Refl = d
preserveReds g d (Rs_Step _ rStep rest) = preserveReds g (preserveRed g d rStep) rest

-- | Rebinding index 0 to @DConv (DVar Zero) (DCoSym (shiftDCo Zero g1))@ erases under 'DPar'.
parRebindCast ::
    foreach (r :: Rel) (g1 :: DCo) (b1 :: DTm) (b2 :: DTm) ->
    DPar (r : w) b1 b2 ->
    DPar (r : w) (RebindCast g1 b1) b2
parRebindCast r g1 _ b2 p =
    case substVarZeroShiftOne b2 of
        Refl ->
            parSubst
                Zero
                (DVar Zero)
                ECInsZ
                (parShift (Succ Zero) (ECInsS ECInsZ) p)
                (cparCast r g1)
  where
    cparCast :: foreach (r0 :: Rel) (g0 :: DCo) -> DCPar (r0 : w) r0 (DConv (DVar Zero) (DCoSym (shiftDCo Zero g0))) (DVar Zero)
    cparCast RRel _ = CP_Rel (P_Conv (P_Var Zero LEHere))
    cparCast RIrrel _ = CP_Irrel

parStarIndCong ::
    foreach (a2 :: DTm) (a3 :: DTm) (mot :: DTm) ->
    DPar w a2 a2 ->
    DPar (RRel : w) a3 a3 ->
    DParStar w a1 b1 ->
    DParStar w (DInd a1 a2 a3 mot) (DInd b1 a2 a3 mot)
parStarIndCong _ _ _ _ _ StarRRefl = StarRRefl
parStarIndCong a2 a3 mot pa2 pa3 (StarRStep mid p rest) =
    StarRStep (DInd mid a2 a3 mot) (P_IndCong p pa2 pa3) (parStarIndCong a2 a3 mot pa2 pa3 rest)

parStarTreeIndCong ::
    foreach (b :: DTm) (step :: DTm) (mot :: DTm) ->
    DPar w b b ->
    DPar (RRel : RRel : w) step step ->
    DParStar w t1 t2 ->
    DParStar w (DTreeInd t1 b step mot) (DTreeInd t2 b step mot)
parStarTreeIndCong _ _ _ _ _ StarRRefl = StarRRefl
parStarTreeIndCong b step mot pb pstep (StarRStep mid p rest) =
    StarRStep (DTreeInd mid b step mot) (P_TreeIndCong p pb pstep) (parStarTreeIndCong b step mot pb pstep rest)

parStarSubst2Arg ::
    foreach (l1 :: DTm) (l2 :: DTm) (r1 :: DTm) (r2 :: DTm) (step :: DTm) ->
    DPar (RRel : RRel : w) step step ->
    DPar w l1 l1 ->
    DPar w r1 r1 ->
    DParStar w l1 l2 ->
    DParStar w r1 r2 ->
    DParStar w (substDTm2 l1 r1 step) (substDTm2 l2 r2 step)
parStarSubst2Arg l1 l2 r1 r2 step pstep pl1 pr1 pl pr =
    parStarSubst
        Zero
        (substDTm Zero (shiftDTm Zero r2) step)
        l1
        l2
        Refl
        ECInsZ
        (parSubst Zero (shiftDTm Zero r1) ECInsZ pstep (CP_Rel (parShift Zero ECInsZ pr1)))
        ( parStarSubst
            Zero
            step
            (shiftDTm Zero r1)
            (shiftDTm Zero r2)
            Refl
            ECInsZ
            pstep
            StarRRefl
            (CP_Rel (parShift Zero ECInsZ pr1))
            (CPS_Rel (parStarShift Zero ECInsZ pr))
        )
        (CP_Rel pl1)
        (CPS_Rel pl)

data DTmWrap (t :: DTm) where
    MkDTmWrap :: foreach (t :: DTm) -> DTmWrap t

data IndWrap (a1 :: DTm) (a2 :: DTm) (a3 :: DTm) (mot :: DTm) where
    MkIndWrap :: foreach (a1 :: DTm) (a2 :: DTm) (a3 :: DTm) (mot :: DTm) -> IndWrap a1 a2 a3 mot

unwrapDAppF :: foreach (a :: DTm) -> a :~: DApp f d x -> DTmWrap f
unwrapDAppF (DApp f _ _) Refl = MkDTmWrap f

unwrapDTAppL0F :: foreach (a :: DTm) -> a :~: DTAppL0 f x -> DTmWrap f
unwrapDTAppL0F (DTAppL0 f _) Refl = MkDTmWrap f

unwrapDConvA :: foreach (a :: DTm) -> a :~: DConv a0 co -> DTmWrap a0
unwrapDConvA (DConv a0 _) Refl = MkDTmWrap a0

unwrapDConvConvA :: foreach (a :: DTm) -> a :~: DConv (DConv a0 g1) g2 -> DTmWrap a0
unwrapDConvConvA (DConv (DConv a0 _) _) Refl = MkDTmWrap a0

unwrapDConvTLam :: foreach (a :: DTm) -> a :~: DConv (DTLamL0 b1) co -> DTmWrap b1
unwrapDConvTLam (DConv (DTLamL0 b1) _) Refl = MkDTmWrap b1

unwrapDAbsBody :: foreach (c :: DTm) -> c :~: DAbs d ty b0 -> DTmWrap b0
unwrapDAbsBody (DAbs _ _ b0) Refl = MkDTmWrap b0

unwrapDTLamL0Body :: foreach (c :: DTm) -> c :~: DTLamL0 b0 -> DTmWrap b0
unwrapDTLamL0Body (DTLamL0 b0) Refl = MkDTmWrap b0

unwrapDInd :: foreach (a :: DTm) -> a :~: DInd a1 a2 a3 mot -> IndWrap a1 a2 a3 mot
unwrapDInd (DInd a1 a2 a3 mot) Refl = MkIndWrap a1 a2 a3 mot

unwrapDTreeInd :: foreach (a :: DTm) -> a :~: DTreeInd t b step mot -> IndWrap t b step mot
unwrapDTreeInd (DTreeInd t b step mot) Refl = MkIndWrap t b step mot

unwrapDConvIndA1 :: foreach (b :: DTm) -> b :~: DConv (DInd b1 a2 a3 mot) co -> DTmWrap b1
unwrapDConvIndA1 (DConv (DInd b1 _ _ _) _) Refl = MkDTmWrap b1

unwrapDConvTreeIndT :: foreach (b :: DTm) -> b :~: DConv (DTreeInd t' b0 step mot) co -> DTmWrap t'
unwrapDConvTreeIndT (DConv (DTreeInd t' _ _ _) _) Refl = MkDTmWrap t'

-- | Every primitive beta or coercion reduction is joinable under 'DPar'.
aBetaJoins ::
    foreach (a :: DTm) (b :: DTm) ->
    DABeta g m a b ->
    DJoins (eraseCtx g) a b
aBetaJoins _ b (AB_ConvRefl (T_Conv da _ _) _) =
    MkJoinR b (StarRStep b (P_Conv (typingParGrade da)) StarRRefl) StarRRefl
aBetaJoins _ b (AB_AppAbs arg body (T_App r0 m0 _ _ (T_Abs _ _ _ _ dBody) dArg)) =
    MkJoinR b (StarRStep b (P_AppAbs r0 m0 arg body (P_Abs r0 m0 (typingParGrade dBody)) (cTypingParGrade dArg)) StarRRefl) StarRRefl
aBetaJoins _ b (AB_TAppL0Beta tA body (T_TAppL0 _ _ (T_TLamL0 _ dBody) _)) =
    MkJoinR b (StarRStep b (P_TAppL0Beta tA body (P_TLamL0 (typingParGrade dBody))) StarRRefl) StarRRefl
aBetaJoins a _ (AB_Combine (T_Conv (T_Conv da _ _) _ _)) = case unwrapDConvConvA a Refl of
    MkDTmWrap a0 ->
        MkJoinR
            a0
            (StarRStep a0 (P_Conv (P_Conv (typingParGrade da))) StarRRefl)
            (StarRStep a0 (P_Conv (typingParGrade da)) StarRRefl)
aBetaJoins _ _ (AB_AbsPush r0 mDom m0 co _ ty2 _ _ a1 (T_Conv (T_Abs _ _ _ _ dBody) _ _) _ _) =
    MkJoinR
        (DAbs (MkDelta r0 mDom) ty2 a1)
        (StarRStep (DAbs (MkDelta r0 mDom) ty2 a1) (P_Conv (P_Abs r0 mDom (typingParGrade dBody))) StarRRefl)
        (StarRStep (DAbs (MkDelta r0 mDom) ty2 a1) (P_Abs r0 mDom (P_Conv (parRebindCast r0 (DCoPiFst m0 co) a1 a1 (typingParGrade dBody)))) StarRRefl)
aBetaJoins a _ (AB_TLamL0Push _ _ _ (T_Conv (T_TLamL0 _ dBody) _ _) _ _) = case unwrapDConvTLam a Refl of
    MkDTmWrap b1 ->
        MkJoinR
            (DTLamL0 b1)
            (StarRStep (DTLamL0 b1) (P_Conv (P_TLamL0 (typingParGrade dBody))) StarRRefl)
            (StarRStep (DTLamL0 b1) (P_TLamL0 (P_Conv (typingParGrade dBody))) StarRRefl)
aBetaJoins _ b (AB_IndZero (T_Ind _ _ _ _ _ da2 da3)) =
    MkJoinR b (StarRStep b (P_IndZero P_Zero (typingParGrade da2) (typingParGrade da3)) StarRRefl) StarRRefl
aBetaJoins _ b (AB_IndSucc n _ a3 (T_Ind _ _ _ _ (T_Succ dn) da2 da3)) =
    MkJoinR b (StarRStep b (P_IndSucc n a3 (P_Succ (typingParGrade dn)) (typingParGrade da2) (typingParGrade da3)) StarRRefl) StarRRefl
aBetaJoins _ b (AB_TreeIndLeaf (T_TreeInd _ _ _ _ _ db ds)) =
    MkJoinR b (StarRStep b (P_TreeIndLeaf P_Leaf (typingParGrade db) (typingParGrade ds)) StarRRefl) StarRRefl
aBetaJoins _ b (AB_TreeIndFork l r _ step (T_TreeInd _ _ _ _ (T_Fork dl dr) db ds)) =
    MkJoinR b (StarRStep b (P_TreeIndFork l r step (P_Fork (typingParGrade dl) (typingParGrade dr)) (typingParGrade db) (typingParGrade ds)) StarRRefl) StarRRefl

-- | Every single-step coercion reduction is joinable under 'DPar'.
coRedJoins ::
    foreach (g :: DCtx) (a :: DTm) (b :: DTm) ->
    DHasType g m a ty ->
    DCoStep g m a b ->
    DJoins (eraseCtx g) a b
coRedJoins _ _ b d (CR_ConvRefl _) = case d of
    T_Conv da _ _ -> MkJoinR b (StarRStep b (P_Conv (typingParGrade da)) StarRRefl) StarRRefl
coRedJoins _ a _ d CR_Combine = case d of
    T_Conv (T_Conv da _ _) _ _ -> case unwrapDConvConvA a Refl of
        MkDTmWrap a0 ->
            MkJoinR
                a0
                (StarRStep a0 (P_Conv (P_Conv (typingParGrade da))) StarRRefl)
                (StarRStep a0 (P_Conv (typingParGrade da)) StarRRefl)
coRedJoins _ _ _ d (CR_AbsPush r0 mDom m0 co _ ty2 _ _ a1 _ _ _) = case d of
    T_Conv (T_Abs _ _ _ _ dBody) _ _ ->
        MkJoinR
            (DAbs (MkDelta r0 mDom) ty2 a1)
            (StarRStep (DAbs (MkDelta r0 mDom) ty2 a1) (P_Conv (P_Abs r0 mDom (typingParGrade dBody))) StarRRefl)
            (StarRStep (DAbs (MkDelta r0 mDom) ty2 a1) (P_Abs r0 mDom (P_Conv (parRebindCast r0 (DCoPiFst m0 co) a1 a1 (typingParGrade dBody)))) StarRRefl)
coRedJoins _ a _ d (CR_TLamL0Push _ _ _ _ _ _) = case d of
    T_Conv (T_TLamL0 _ dBody) _ _ -> case unwrapDConvTLam a Refl of
        MkDTmWrap b1 ->
            MkJoinR
                (DTLamL0 b1)
                (StarRStep (DTLamL0 b1) (P_Conv (P_TLamL0 (typingParGrade dBody))) StarRRefl)
                (StarRStep (DTLamL0 b1) (P_TLamL0 (P_Conv (typingParGrade dBody))) StarRRefl)
coRedJoins g a b d (CR_ConvCong cr) = case d of
    T_Conv da _ _ -> case unwrapDConvA a Refl of
        MkDTmWrap a0 -> case unwrapDConvA b Refl of
            MkDTmWrap b0 ->
                joinsConvL
                    a0
                    (typingParGrade da)
                    (joinsConvR b0 (typingParGrade (preserveCoRed g da cr)) (coRedJoins g a0 b0 da cr))

-- | Every multi-step coercion reduction is joinable under 'DPar'.
coRedsJoins ::
    foreach (g :: DCtx) (a :: DTm) (b :: DTm) ->
    DHasType g m a ty ->
    DCoSteps g m a b ->
    DJoins (eraseCtx g) a b
coRedsJoins _ a _ _ CRs_Refl = joinsRefl a
coRedsJoins g a b d (CRs_Step mid cr rest) =
    joinsTrans
        (coRedJoins g a mid d cr)
        (coRedsJoins g mid b (preserveCoRed g d cr) rest)

-- | Every single-step call-by-name head reduction is joinable under 'DPar'.
redJoins ::
    foreach (g :: DCtx) (a :: DTm) (b :: DTm) ->
    DHasType g m a ty ->
    DRed g m a b ->
    DJoins (eraseCtx g) a b
redJoins g a _ d (R_AppAbs _ _ _ body _ crs) = case d of
    T_App r0 m0 arg _ df dx -> case unwrapDAppF a Refl of
        MkDTmWrap f -> case preserveCoReds g df crs of
            T_Abs _ _ ty0 _ dBody ->
                case coRedsJoins g f (DAbs (MkDelta r0 m0) ty0 body) df crs of
                    MkJoinR c pf pAbs -> case parStarAbsInv pAbs of
                        MkAbsParts pBody -> case unwrapDAbsBody c Refl of
                            MkDTmWrap body' ->
                                MkJoinR
                                    (substDTm Zero arg body')
                                    ( parStarTrans
                                        (parStarAppCong r0 m0 c arg arg (typingParGrade df) (cTypingParGrade dx) pf (cparStarRefl r0))
                                        (StarRStep (substDTm Zero arg body') (P_AppAbs r0 m0 arg body' (P_Abs r0 m0 (parStarGradeR (typingParGrade dBody) pBody)) (cTypingParGrade dx)) StarRRefl)
                                    )
                                    (parStarSubstFixed Zero arg ECInsZ pBody (cTypingParGrade dx))
  where
    cparStarRefl :: foreach (r1 :: Rel) -> DCParStar w1 r1 u u
    cparStarRefl RRel = CPS_Rel StarRRefl
    cparStarRefl RIrrel = CPS_Irrel
redJoins g a b d (R_App rStep) = case d of
    T_App r0 m0 arg _ df dx -> case unwrapDAppF a Refl of
        MkDTmWrap f -> case unwrapDAppF b Refl of
            MkDTmWrap f' ->
                joinsAppCong
                    r0
                    m0
                    arg
                    arg
                    (typingParGrade df)
                    (typingParGrade (preserveRed g df rStep))
                    (cTypingParGrade dx)
                    (cTypingParGrade dx)
                    (redJoins g f f' df rStep)
                    (cjoinsRefl r0 arg)
  where
    cjoinsRefl :: foreach (r1 :: Rel) (x :: DTm) -> DCJoins w1 r1 x x
    cjoinsRefl RRel x = CJ_Rel (joinsRefl x)
    cjoinsRefl RIrrel _ = CJ_Irrel
redJoins g a _ d (R_TAppL0Beta _ body _ crs) = case d of
    T_TAppL0 tA _ df _ -> case unwrapDTAppL0F a Refl of
        MkDTmWrap f -> case preserveCoReds g df crs of
            T_TLamL0 _ dBody ->
                case coRedsJoins g f (DTLamL0 body) df crs of
                    MkJoinR c pf pLam -> case parStarTLamL0Inv pLam of
                        MkTLamL0Parts pBody -> case unwrapDTLamL0Body c Refl of
                            MkDTmWrap body' ->
                                MkJoinR
                                    (substDTm Zero tA body')
                                    ( parStarTrans
                                        (parStarTAppL0Cong f tA (typingParGrade df) pf)
                                        (StarRStep (substDTm Zero tA body') (P_TAppL0Beta tA body' (P_TLamL0 (parStarGradeR (typingParGrade dBody) pBody))) StarRRefl)
                                    )
                                    (parStarSubstFixed Zero tA ECInsZ pBody CP_Irrel)
redJoins g a b d (R_TAppL0 rStep) = case d of
    T_TAppL0 _ _ df _ -> case unwrapDTAppL0F a Refl of
        MkDTmWrap f -> case unwrapDTAppL0F b Refl of
            MkDTmWrap f' ->
                joinsTAppL0Cong f f' (typingParGrade df) (typingParGrade (preserveRed g df rStep)) (redJoins g f f' df rStep)
redJoins g a b d (R_Conv rStep) = case d of
    T_Conv da _ _ -> case unwrapDConvA a Refl of
        MkDTmWrap a0 -> case unwrapDConvA b Refl of
            MkDTmWrap b0 ->
                joinsConvL
                    a0
                    (typingParGrade da)
                    (joinsConvR b0 (typingParGrade (preserveRed g da rStep)) (redJoins g a0 b0 da rStep))
redJoins g a _ d (R_IndZero _ crs _ _ _) = case d of
    T_Ind _ _ _ _ da1 da2 da3 -> case unwrapDInd a Refl of
        MkIndWrap a1 a2 a3 mot ->
            case coRedsJoins g a1 DZero da1 crs of
                MkJoinR _ pa1 pZero -> case parStarZeroInv pZero of
                    Refl ->
                        MkJoinR
                            a2
                            ( parStarTrans
                                (parStarIndCong a2 a3 mot (typingParGrade da2) (typingParGrade da3) pa1)
                                (StarRStep a2 (P_IndZero P_Zero (typingParGrade da2) (typingParGrade da3)) StarRRefl)
                            )
                            (StarRStep a2 (P_Conv (typingParGrade da2)) StarRRefl)
redJoins g a _ d (R_IndSucc n _ _ _ crs _ (T_Ind _ _ _ _ (T_Succ dn) _ _) _) = case d of
    T_Ind _ _ _ _ da1 da2 da3 -> case unwrapDInd a Refl of
        MkIndWrap a1 a2 a3 mot ->
            case coRedsJoins g a1 (DSucc n) da1 crs of
                MkJoinR _ pa1 pSucc -> case parStarSuccInv n pSucc of
                    MkSuccParts n' pn ->
                        MkJoinR
                            (DApp (substDTm Zero n' a3) (MkDelta RRel ModeL) (DInd n' a2 a3 mot))
                            ( parStarTrans
                                (parStarIndCong a2 a3 mot (typingParGrade da2) (typingParGrade da3) pa1)
                                (StarRStep (DApp (substDTm Zero n' a3) (MkDelta RRel ModeL) (DInd n' a2 a3 mot)) (P_IndSucc n' a3 (P_Succ (parStarGradeR (typingParGrade dn) pn)) (typingParGrade da2) (typingParGrade da3)) StarRRefl)
                            )
                            ( StarRStep
                                (DApp (substDTm Zero n a3) (MkDelta RRel ModeL) (DInd n a2 a3 mot))
                                (P_Conv (P_AppCong RRel ModeL (parSubstZero n (typingParGrade da3) (CP_Rel (typingParGrade dn))) (CP_Rel (P_IndCong (typingParGrade dn) (typingParGrade da2) (typingParGrade da3)))))
                                ( parStarAppCong
                                    RRel
                                    ModeL
                                    (substDTm Zero n' a3)
                                    (DInd n a2 a3 mot)
                                    (DInd n' a2 a3 mot)
                                    (parSubstZero n (typingParGrade da3) (CP_Rel (typingParGrade dn)))
                                    (CP_Rel (P_IndCong (typingParGrade dn) (typingParGrade da2) (typingParGrade da3)))
                                    (parStarSubst Zero a3 n n' Refl ECInsZ (typingParGrade da3) StarRRefl (CP_Rel (typingParGrade dn)) (CPS_Rel pn))
                                    (CPS_Rel (parStarIndCong a2 a3 mot (typingParGrade da2) (typingParGrade da3) pn))
                                )
                            )
redJoins g a b d (R_Ind rStep _ d1 _) = case d of
    T_Ind _ _ _ _ da1 da2 da3 -> case unwrapDInd a Refl of
        MkIndWrap a1 a2 a3 mot -> case unwrapDConvIndA1 b Refl of
            MkDTmWrap b1 ->
                case redJoins g a1 b1 da1 rStep of
                    MkJoinR c pa1 pb1 ->
                        MkJoinR
                            (DInd c a2 a3 mot)
                            (parStarIndCong a2 a3 mot (typingParGrade da2) (typingParGrade da3) pa1)
                            ( StarRStep
                                (DInd b1 a2 a3 mot)
                                (P_Conv (typingParGrade d1))
                                (parStarIndCong a2 a3 mot (typingParGrade da2) (typingParGrade da3) pb1)
                            )
redJoins g a _ d (R_TreeIndLeaf _ crs _ _ _) = case d of
    T_TreeInd _ _ _ _ dt db ds -> case unwrapDTreeInd a Refl of
        MkIndWrap t b step mot ->
            case coRedsJoins g t DLeaf dt crs of
                MkJoinR _ pt pLeaf -> case parStarLeafInv pLeaf of
                    Refl ->
                        MkJoinR
                            b
                            ( parStarTrans
                                (parStarTreeIndCong b step mot (typingParGrade db) (typingParGrade ds) pt)
                                (StarRStep b (P_TreeIndLeaf P_Leaf (typingParGrade db) (typingParGrade ds)) StarRRefl)
                            )
                            (StarRStep b (P_Conv (typingParGrade db)) StarRRefl)
redJoins g a _ d (R_TreeIndFork l r _ _ _ crs _ (T_TreeInd _ _ _ _ (T_Fork dl dr) _ _) _) = case d of
    T_TreeInd _ _ _ _ dt db ds -> case unwrapDTreeInd a Refl of
        MkIndWrap t b step mot ->
            case coRedsJoins g t (DFork l r) dt crs of
                MkJoinR _ pt pFork -> case parStarForkInv l r pFork of
                    MkForkParts l' r' pl pr ->
                        MkJoinR
                            (DApp (DApp (substDTm2 l' r' step) (MkDelta RRel ModeL) (DTreeInd l' b step mot)) (MkDelta RRel ModeL) (DTreeInd r' b step mot))
                            ( parStarTrans
                                (parStarTreeIndCong b step mot (typingParGrade db) (typingParGrade ds) pt)
                                ( StarRStep
                                    (DApp (DApp (substDTm2 l' r' step) (MkDelta RRel ModeL) (DTreeInd l' b step mot)) (MkDelta RRel ModeL) (DTreeInd r' b step mot))
                                    ( P_TreeIndFork
                                        l'
                                        r'
                                        step
                                        (P_Fork (parStarGradeR (typingParGrade dl) pl) (parStarGradeR (typingParGrade dr) pr))
                                        (typingParGrade db)
                                        (typingParGrade ds)
                                    )
                                    StarRRefl
                                )
                            )
                            ( StarRStep
                                (DApp (DApp (substDTm2 l r step) (MkDelta RRel ModeL) (DTreeInd l b step mot)) (MkDelta RRel ModeL) (DTreeInd r b step mot))
                                ( P_Conv
                                    ( P_AppCong
                                        RRel
                                        ModeL
                                        ( P_AppCong
                                            RRel
                                            ModeL
                                            (parSubst2 l r (typingParGrade ds) (CP_Rel (typingParGrade dl)) (CP_Rel (typingParGrade dr)))
                                            (CP_Rel (P_TreeIndCong (typingParGrade dl) (typingParGrade db) (typingParGrade ds)))
                                        )
                                        (CP_Rel (P_TreeIndCong (typingParGrade dr) (typingParGrade db) (typingParGrade ds)))
                                    )
                                )
                                ( parStarAppCong
                                    RRel
                                    ModeL
                                    (DApp (substDTm2 l' r' step) (MkDelta RRel ModeL) (DTreeInd l' b step mot))
                                    (DTreeInd r b step mot)
                                    (DTreeInd r' b step mot)
                                    ( P_AppCong
                                        RRel
                                        ModeL
                                        (parSubst2 l r (typingParGrade ds) (CP_Rel (typingParGrade dl)) (CP_Rel (typingParGrade dr)))
                                        (CP_Rel (P_TreeIndCong (typingParGrade dl) (typingParGrade db) (typingParGrade ds)))
                                    )
                                    (CP_Rel (P_TreeIndCong (typingParGrade dr) (typingParGrade db) (typingParGrade ds)))
                                    ( parStarAppCong
                                        RRel
                                        ModeL
                                        (substDTm2 l' r' step)
                                        (DTreeInd l b step mot)
                                        (DTreeInd l' b step mot)
                                        (parSubst2 l r (typingParGrade ds) (CP_Rel (typingParGrade dl)) (CP_Rel (typingParGrade dr)))
                                        (CP_Rel (P_TreeIndCong (typingParGrade dl) (typingParGrade db) (typingParGrade ds)))
                                        (parStarSubst2Arg l l' r r' step (typingParGrade ds) (typingParGrade dl) (typingParGrade dr) pl pr)
                                        (CPS_Rel (parStarTreeIndCong b step mot (typingParGrade db) (typingParGrade ds) pl))
                                    )
                                    (CPS_Rel (parStarTreeIndCong b step mot (typingParGrade db) (typingParGrade ds) pr))
                                )
                            )
redJoins g a b d (R_TreeInd rStep _ d1 _) = case d of
    T_TreeInd _ _ _ _ dt db ds -> case unwrapDTreeInd a Refl of
        MkIndWrap t b0 step mot -> case unwrapDConvTreeIndT b Refl of
            MkDTmWrap t' ->
                case redJoins g t t' dt rStep of
                    MkJoinR c pt pt' ->
                        MkJoinR
                            (DTreeInd c b0 step mot)
                            (parStarTreeIndCong b0 step mot (typingParGrade db) (typingParGrade ds) pt)
                            ( StarRStep
                                (DTreeInd t' b0 step mot)
                                (P_Conv (typingParGrade d1))
                                (parStarTreeIndCong b0 step mot (typingParGrade db) (typingParGrade ds) pt')
                            )

-- | Every multi-step call-by-name head reduction is joinable under 'DPar'.
redsJoins ::
    foreach (g :: DCtx) (a :: DTm) (b :: DTm) ->
    DHasType g m a ty ->
    DReds g m a b ->
    DJoins (eraseCtx g) a b
redsJoins _ a _ _ Rs_Refl = joinsRefl a
redsJoins g a b d (Rs_Step mid rStep rest) =
    joinsTrans
        (redJoins g a mid d rStep)
        (redsJoins g mid b (preserveRed g d rStep) rest)

parShiftN ::
    forall g a.
    foreach (g0 :: DCtx) ->
    DPar (eraseCtx g) a a ->
    DPar (eraseCtx (appCtx g0 g)) (shiftDTmN (lenCtx g0) Zero a) (shiftDTmN (lenCtx g0) Zero a)
parShiftN [] p = p
parShiftN (MkDCtxEntry (MkDelta _ _) _ : g0) p = parShift Zero ECInsZ (parShiftN @g g0 p)

aBetaParGradeL :: DABeta g m a b -> DPar (eraseCtx g) a a
aBetaParGradeL (AB_ConvRefl d _) = typingParGrade d
aBetaParGradeL (AB_AppAbs _ _ d) = typingParGrade d
aBetaParGradeL (AB_TAppL0Beta _ _ d) = typingParGrade d
aBetaParGradeL (AB_Combine d) = typingParGrade d
aBetaParGradeL (AB_AbsPush _ _ _ _ _ _ _ _ _ d _ _) = typingParGrade d
aBetaParGradeL (AB_TLamL0Push _ _ _ d _ _) = typingParGrade d
aBetaParGradeL (AB_IndZero d) = typingParGrade d
aBetaParGradeL (AB_IndSucc _ _ _ d) = typingParGrade d
aBetaParGradeL (AB_TreeIndLeaf d) = typingParGrade d
aBetaParGradeL (AB_TreeIndFork _ _ _ _ d) = typingParGrade d

-- | Both endpoints of any definitional equality derivation are reflexive under 'DPar'.
defEqParGrade ::
    forall g g0 m co a b.
    DDefEq g g0 m co a b ->
    Tuple2 (DPar (eraseCtx (appCtx g0 g)) a a) (DPar (eraseCtx (appCtx g0 g)) b b)
defEqParGrade (E_Reflect g0 _ _ _ _ _ _ da db) =
    (parShiftN @g g0 (typingParGrade da), parShiftN @g g0 (typingParGrade db))
defEqParGrade (E_Refl d) = (typingParGrade d, typingParGrade d)
defEqParGrade (E_Sym d) = case defEqParGrade d of (pa, pb) -> (pb, pa)
defEqParGrade (E_Trans d1 d2) = case defEqParGrade d1 of
    (pa, _) -> case defEqParGrade d2 of (_, pb) -> (pa, pb)
defEqParGrade (E_Red ab d) = (aBetaParGradeL ab, typingParGrade d)
defEqParGrade (E_ConvCong _ d1 d2) = (typingParGrade d1, typingParGrade d2)
defEqParGrade (E_EqCong m0 d1 d2 _) = case defEqParGrade d1 of
    (pa1, pa2) -> case defEqParGrade d2 of
        (pb1, pb2) -> (P_Eq m0 pa1 pb1, P_Eq m0 pa2 pb2)
defEqParGrade (E_ReifyCong m0 _ _ _) = (P_Reify m0, P_Reify m0)
defEqParGrade (E_PiCong r0 m0 g1 _ _ d1 d2 _ _) = case defEqParGrade d1 of
    (pa1, pa2) -> case defEqParGrade d2 of
        (pb1, pb2) ->
            ( P_Pi (MkDelta r0 m0) pa1 pb1
            , P_Pi
                (MkDelta r0 m0)
                pa2
                ( parSubstZero
                    (DConv (DVar Zero) (DCoSym (shiftDCo Zero g1)))
                    (parShift (Succ Zero) (ECInsS ECInsZ) pb2)
                    ( CP_Rel
                        ( P_ConvCong (P_Var Zero LEHere) ::
                            DPar
                                (RRel : eraseCtx (appCtx g0 g))
                                (DConv (DVar Zero) (DCoSym (shiftDCo Zero g1)))
                                (DConv (DVar Zero) (DCoSym (shiftDCo Zero g1)))
                        )
                    )
                )
            )
defEqParGrade (E_AbsCong r0 m0 _ _ d _) = case defEqParGrade d of
    (pa1, pa2) -> (P_Abs r0 m0 pa1, P_Abs r0 m0 pa2)
defEqParGrade (E_AppCong _ _ _ t1 t2 _) = (P_ConvCong (typingParGrade t1), typingParGrade t2)
defEqParGrade (E_AppCongIrrel _ _ _ _ t1 t2 _) = (P_ConvCong (typingParGrade t1), typingParGrade t2)
defEqParGrade (E_AllL0Cong d _ _) = case defEqParGrade d of (pb1, pb2) -> (P_AllL0 pb1, P_AllL0 pb2)
defEqParGrade (E_TLamL0Cong d _) = case defEqParGrade d of (pb1, pb2) -> (P_TLamL0 pb1, P_TLamL0 pb2)
defEqParGrade (E_TAppL0Cong _ _ _ t1 t2 _) = (P_ConvCong (typingParGrade t1), typingParGrade t2)
defEqParGrade (E_PiFst _ _ d) = case defEqParGrade d of
    (P_Pi _ pa1 _, P_Pi _ pa2 _) -> (pa1, pa2)
defEqParGrade (E_PiSnd _ a1 a2 _ _ g2 _ d _ da2 _ dconv) = case defEqParGrade d of
    (P_Pi _ _ pb1, P_Pi _ _ pb2) ->
        ( parSubstZero (DConv a1 g2) pb1 (CP_Rel (typingParGrade dconv))
        , parSubstZero a2 pb2 (CP_Rel (typingParGrade da2))
        )
defEqParGrade (E_AllL0Inst a _ _ d da) = case defEqParGrade d of
    (P_AllL0 pb1, P_AllL0 pb2) ->
        ( parSubstZero a pb1 (CP_Rel (typingParGrade da))
        , parSubstZero a pb2 (CP_Rel (typingParGrade da))
        )
defEqParGrade (E_SuccCong d _) = case defEqParGrade d of (pa, pb) -> (P_Succ pa, P_Succ pb)
defEqParGrade (E_IndCong _ _ _ t1 t2 _) = (P_ConvCong (typingParGrade t1), typingParGrade t2)
defEqParGrade (E_ForkCong d1 d2 _ _) = case defEqParGrade d1 of
    (pl1, pl2) -> case defEqParGrade d2 of
        (pr1, pr2) -> (P_Fork pl1 pr1, P_Fork pl2 pr2)
defEqParGrade (E_TreeIndCong _ _ _ t1 t2 _) = (P_ConvCong (typingParGrade t1), typingParGrade t2)
