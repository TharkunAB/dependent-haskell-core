{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Two-kind size algebra (@Size@ and @ExtSize@), entailment rules
(@<#@ and @<=#@), ordinal soundness, and a proof-producing difference solver
for Slice 10a-2.

See Note [Two-kind size algebra and Wall 1] and
Note [Ordinal semantics for Slice 10a-2].
-}
module DHCore.Dep.Sized.Algebra (
    -- * Ordinal model
    ExtOrd (..),
    ExtLE (..),
    ExtLT (..),
    extLeRefl,
    extLeTrans,
    extLtToLe,
    extLtLeTrans,
    extLeLtTrans,
    extLtTrans,
    maxNatLeL,
    maxNatLeR,
    maxNatLub,
    maxNatLtLub,

    -- * Two-kind size syntax and substitution
    SizeExpr (..),
    ExtSizeExpr (..),
    SizeConstraint (..),
    SizeCtx,
    shiftSize (..),
    shiftExtSize (..),
    shiftConstraint (..),
    shiftSizeCtx (..),
    substSizeVar (..),
    substSize (..),
    substExtSize (..),
    substConstraint (..),
    substSizeCtx (..),
    decSizeEq,
    decExtSizeEq,

    -- * Size entailment judgments
    SizeLe (..),
    SizeLt (..),
    sFinMono,
    sizeLePushCst,
    sizeLtPushCst,
    sizeLeShift,
    sizeLtShift,
    sizeLeSubst,
    sizeLtSubst,

    -- * Ordinal evaluation and soundness
    SizeEnv,
    natToSize (..),
    nthNat (..),
    insertNat (..),
    evalSize (..),
    evalExtSize (..),
    evalSizeNat,
    shiftSizeNat,
    evalSizeShift,
    evalExtSizeShift,
    evalSizeSubstAt,
    evalExtSizeSubstAt,
    evalSizeSubst,
    evalExtSizeSubst,
    SizeEnvOk (..),
    sizeEnvOkShift,
    sizeEnvOkSubst,
    sizeLeSound,
    sizeLtSound,
    noLtZero,
    noLtSelf,

    -- * Proof-producing entailment solver
    lenSizeCtx (..),
    checkSizeLe,
    checkSizeLt,
) where

import DHCore.Arith (Tri (..), thickEq, thickGt, thickLt, tri)
import DHCore.Dep.Sig (Is (..), Lookup (..))
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), maxNat (..))
import Data.Nat.Order.Dependent (
    LE (..),
    LTNat,
    leLtTrans,
    leRefl,
    leTrans,
    ltIrrefl,
    ltLeTrans,
    ltSuccToLe,
    ltToLe,
    ltTrans,
    notLtZero,
 )
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Two-kind size algebra and Wall 1]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module formalizes the two-kind size algebra of Abel, Vezzosi, and
Winterhalter (ICFP 2017) and the local @-XSizedTypes@ design
(@docs/dependent-haskell/specs/sized-types.rst@):

  * 'SizeExpr' represents bounded sizes of kind @Size@: size variables
    ('SVar'), zero ('Size0'), successor ('SizeUp'), and join ('SizeMax').
  * 'ExtSizeExpr' represents extended sizes of kind @ExtSize@: embedded
    bounded sizes ('EFin') and the limit ordinal ('EInfty').

Because the left-hand side of 'SizeLt' (@<#@) and the argument of 'SizeUp'
both require 'SizeExpr' rather than 'ExtSizeExpr', both @Infty <# Infty@
(Agda #1201 and #3026) and @SizeUp Infty@ are unrepresentable by construction.
This is Wall 1 of the six soundness walls in @sized-types.rst@.
-}

{- Note [Ordinal semantics for Slice 10a-2]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In Slice 10a-2, bounded sizes ('SizeExpr') denote finite ordinals in 'Nat'
(@< omega@), and extended sizes ('ExtSizeExpr') denote elements of
'ExtOrd' (@<= omega@), with 'OInfty' interpreting 'EInfty'.

Every entailment rule of @sized-types.rst@ (@S-Refl@ through @S-MaxLubLt@,
plus Phase 3 @S-FinInf@, @S-LeInf@, @S-FinMono@, and @S-FinLt@) is sound for
'ExtOrd' ('sizeLeSound', 'sizeLtSound'). This model validates all finitary
inductive and coinductive sized datatypes (including @SNat@, @SList@, @Rose@,
@Stream@, and @Bisim@) and all uniformly bounded branching functions
(@Nat -> Tree j@ with @j <# i@). Infinitely branching datatypes whose
constructors quantify an existential size per branch
(@forall (n :: Nat). exists (j <# i). T j@) require a transfinite limit
ordinal beyond @omega@ and are outside the Slice 10a-2 @Nat@-indexed model.
-}

--------------------------------------------------------------------------------
-- Ordinal model (<= omega)
--------------------------------------------------------------------------------

-- | Ordinals up to @omega@: finite ordinals 'OFin' and limit top 'OInfty'.
data ExtOrd
    = OFin Nat
    | OInfty
    deriving (Eq, Show)

-- | Non-strict order @o1 <= o2@ on 'ExtOrd'.
type ExtLE :: ExtOrd -> ExtOrd -> Type
data ExtLE o1 o2 where
    ExtLEFin :: LE m n -> ExtLE (OFin m) (OFin n)
    ExtLEInfty :: ExtLE o OInfty

-- | Strict order @m < o@ between a bounded ordinal @m :: Nat@ and @o :: ExtOrd@.
type ExtLT :: Nat -> ExtOrd -> Type
data ExtLT m o where
    ExtLTFin :: LTNat m n -> ExtLT m (OFin n)
    ExtLTInfty :: ExtLT m OInfty

-- | Reflexivity of 'ExtLE'.
extLeRefl :: foreach (o :: ExtOrd) -> ExtLE o o
extLeRefl (OFin n) = ExtLEFin (leRefl n)
extLeRefl OInfty = ExtLEInfty

-- | Transitivity of 'ExtLE'.
extLeTrans :: ExtLE o1 o2 -> ExtLE o2 o3 -> ExtLE o1 o3
extLeTrans _ ExtLEInfty = ExtLEInfty
extLeTrans (ExtLEFin p) (ExtLEFin q) = ExtLEFin (leTrans p q)

-- | Strict ordinal order implies non-strict ordinal order.
extLtToLe :: ExtLT m o -> ExtLE (OFin m) o
extLtToLe (ExtLTFin lt) = ExtLEFin (ltToLe lt)
extLtToLe ExtLTInfty = ExtLEInfty

-- | Combine @m < o1@ with @o1 <= o2@ to get @m < o2@.
extLtLeTrans :: ExtLT m o1 -> ExtLE o1 o2 -> ExtLT m o2
extLtLeTrans _ ExtLEInfty = ExtLTInfty
extLtLeTrans (ExtLTFin lt) (ExtLEFin le) = ExtLTFin (ltLeTrans lt le)

-- | Combine @m <= n@ with @n < o@ to get @m < o@.
extLeLtTrans :: LE m n -> ExtLT n o -> ExtLT m o
extLeLtTrans _ ExtLTInfty = ExtLTInfty
extLeLtTrans le (ExtLTFin lt) = ExtLTFin (leLtTrans le lt)

-- | Combine @m < n@ with @n < o@ to get @m < o@.
extLtTrans :: LTNat m n -> ExtLT n o -> ExtLT m o
extLtTrans _ ExtLTInfty = ExtLTInfty
extLtTrans lt1 (ExtLTFin lt2) = ExtLTFin (ltTrans lt1 lt2)

-- | Left bound @m <= maxNat m n@.
maxNatLeL :: foreach (m :: Nat) (n :: Nat) -> LE m (maxNat m n)
maxNatLeL Zero _ = LEZero
maxNatLeL (Succ m) Zero = LESucc (leRefl m)
maxNatLeL (Succ m) (Succ n) = LESucc (maxNatLeL m n)

-- | Right bound @n <= maxNat m n@.
maxNatLeR :: foreach (m :: Nat) (n :: Nat) -> LE n (maxNat m n)
maxNatLeR Zero n = leRefl n
maxNatLeR (Succ _) Zero = LEZero
maxNatLeR (Succ m) (Succ n) = LESucc (maxNatLeR m n)

-- | Least upper bound for 'maxNat' under 'ExtLE'.
maxNatLub :: foreach (m :: Nat) (n :: Nat) -> ExtLE (OFin m) o -> ExtLE (OFin n) o -> ExtLE (OFin (maxNat m n)) o
maxNatLub _ _ ExtLEInfty _ = ExtLEInfty
maxNatLub Zero _ _ q = q
maxNatLub (Succ _) Zero p _ = p
maxNatLub (Succ m) (Succ n) (ExtLEFin (LESucc p)) (ExtLEFin (LESucc q)) =
    case maxNatLub m n (ExtLEFin p) (ExtLEFin q) of
        ExtLEFin r -> ExtLEFin (LESucc r)

-- | Least upper bound for 'maxNat' under 'ExtLT'.
maxNatLtLub :: foreach (m :: Nat) (n :: Nat) -> ExtLT m o -> ExtLT n o -> ExtLT (maxNat m n) o
maxNatLtLub _ _ ExtLTInfty _ = ExtLTInfty
maxNatLtLub Zero _ _ q = q
maxNatLtLub (Succ _) Zero p _ = p
maxNatLtLub (Succ m) (Succ n) (ExtLTFin (LESucc p)) (ExtLTFin (LESucc q)) =
    case maxNatLtLub m n (ExtLTFin p) (ExtLTFin q) of
        ExtLTFin r -> ExtLTFin (LESucc r)

--------------------------------------------------------------------------------
-- Two-kind size syntax and substitution
--------------------------------------------------------------------------------

-- | Bounded size expression of kind @Size@ (always strictly below @Infty@).
data SizeExpr
    = SVar Nat
    | Size0
    | SizeUp SizeExpr
    | SizeMax SizeExpr SizeExpr
    deriving (Eq, Show)

-- | Extended size expression of kind @ExtSize@ (bounded sizes plus @Infty@).
data ExtSizeExpr
    = EFin SizeExpr
    | EInfty
    deriving (Eq, Show)

-- | A local size assumption in the constraint context.
data SizeConstraint
    = CstLt SizeExpr ExtSizeExpr
    | CstLe ExtSizeExpr ExtSizeExpr
    deriving (Eq, Show)

-- | List of active size constraints in scope.
type SizeCtx = List SizeConstraint

-- | Shift free size variables at or above cutoff @c@ by one.
shiftSize :: Nat -> SizeExpr -> SizeExpr
shiftSize c (SVar x) = SVar (shiftVar c x)
shiftSize _ Size0 = Size0
shiftSize c (SizeUp i) = SizeUp (shiftSize c i)
shiftSize c (SizeMax i j) = SizeMax (shiftSize c i) (shiftSize c j)

-- | Shift free size variables inside an 'ExtSizeExpr'.
shiftExtSize :: Nat -> ExtSizeExpr -> ExtSizeExpr
shiftExtSize c (EFin i) = EFin (shiftSize c i)
shiftExtSize _ EInfty = EInfty

-- | Shift free size variables inside a 'SizeConstraint'.
shiftConstraint :: Nat -> SizeConstraint -> SizeConstraint
shiftConstraint c (CstLt i s) = CstLt (shiftSize c i) (shiftExtSize c s)
shiftConstraint c (CstLe s1 s2) = CstLe (shiftExtSize c s1) (shiftExtSize c s2)

-- | Shift free size variables across a 'SizeCtx'.
shiftSizeCtx :: Nat -> SizeCtx -> SizeCtx
shiftSizeCtx _ [] = []
shiftSizeCtx c (cst : rest) = shiftConstraint c cst : shiftSizeCtx c rest

-- | Helper for variable substitution in 'substSize' (direct equations for source-table reduction).
substSizeVar :: SizeExpr -> Maybe Nat -> SizeExpr
substSizeVar r Nothing = r
substSizeVar _ (Just y) = SVar y

-- | Substitute bounded size @r@ for size variable @c@ in a 'SizeExpr'.
substSize :: Nat -> SizeExpr -> SizeExpr -> SizeExpr
substSize c r (SVar x) = substSizeVar r (thick c x)
substSize _ _ Size0 = Size0
substSize c r (SizeUp i) = SizeUp (substSize c r i)
substSize c r (SizeMax i j) = SizeMax (substSize c r i) (substSize c r j)

-- | Substitute bounded size @r@ for size variable @c@ in an 'ExtSizeExpr'.
substExtSize :: Nat -> SizeExpr -> ExtSizeExpr -> ExtSizeExpr
substExtSize c r (EFin i) = EFin (substSize c r i)
substExtSize _ _ EInfty = EInfty

-- | Substitute bounded size @r@ for size variable @c@ in a 'SizeConstraint'.
substConstraint :: Nat -> SizeExpr -> SizeConstraint -> SizeConstraint
substConstraint c r (CstLt i s) = CstLt (substSize c r i) (substExtSize c r s)
substConstraint c r (CstLe s1 s2) = CstLe (substExtSize c r s1) (substExtSize c r s2)

-- | Substitute bounded size @r@ for size variable @c@ across a 'SizeCtx'.
substSizeCtx :: Nat -> SizeExpr -> SizeCtx -> SizeCtx
substSizeCtx _ _ [] = []
substSizeCtx c r (cst : rest) = substConstraint c r cst : substSizeCtx c r rest

-- | Decidable propositional equality on 'Nat'.
decNatEq :: foreach (m :: Nat) (n :: Nat) -> Maybe (m :~: n)
decNatEq Zero Zero = Just Refl
decNatEq Zero (Succ _) = Nothing
decNatEq (Succ _) Zero = Nothing
decNatEq (Succ m) (Succ n) = case decNatEq m n of
    Nothing -> Nothing
    Just Refl -> Just Refl

-- | Decidable propositional equality on 'SizeExpr'.
decSizeEq :: foreach (a :: SizeExpr) (b :: SizeExpr) -> Maybe (a :~: b)
decSizeEq (SVar x) (SVar y) = case decNatEq x y of
    Nothing -> Nothing
    Just Refl -> Just Refl
decSizeEq Size0 Size0 = Just Refl
decSizeEq (SizeUp a) (SizeUp b) = case decSizeEq a b of
    Nothing -> Nothing
    Just Refl -> Just Refl
decSizeEq (SizeMax a1 a2) (SizeMax b1 b2) = case decSizeEq a1 b1 of
    Nothing -> Nothing
    Just Refl -> case decSizeEq a2 b2 of
        Nothing -> Nothing
        Just Refl -> Just Refl
decSizeEq (SVar _) Size0 = Nothing
decSizeEq (SVar _) (SizeUp _) = Nothing
decSizeEq (SVar _) (SizeMax _ _) = Nothing
decSizeEq Size0 (SVar _) = Nothing
decSizeEq Size0 (SizeUp _) = Nothing
decSizeEq Size0 (SizeMax _ _) = Nothing
decSizeEq (SizeUp _) (SVar _) = Nothing
decSizeEq (SizeUp _) Size0 = Nothing
decSizeEq (SizeUp _) (SizeMax _ _) = Nothing
decSizeEq (SizeMax _ _) (SVar _) = Nothing
decSizeEq (SizeMax _ _) Size0 = Nothing
decSizeEq (SizeMax _ _) (SizeUp _) = Nothing

-- | Decidable propositional equality on 'ExtSizeExpr'.
decExtSizeEq :: foreach (a :: ExtSizeExpr) (b :: ExtSizeExpr) -> Maybe (a :~: b)
decExtSizeEq EInfty EInfty = Just Refl
decExtSizeEq (EFin a) (EFin b) = case decSizeEq a b of
    Nothing -> Nothing
    Just Refl -> Just Refl
decExtSizeEq (EFin _) EInfty = Nothing
decExtSizeEq EInfty (EFin _) = Nothing

--------------------------------------------------------------------------------
-- Size entailment judgments (sized-types.rst: S-Refl..S-MaxLubLt + Phase 3)
--------------------------------------------------------------------------------

{- | Entailment @ctx |- s1 <=# s2@ on extended sizes.
Matches every non-strict rule in @sized-types.rst@.
-}
type SizeLe :: SizeCtx -> ExtSizeExpr -> ExtSizeExpr -> Type
data SizeLe ctx s1 s2 where
    SLeHyp :: Lookup ctx k (CstLe s1 s2) -> SizeLe ctx s1 s2
    SRefl :: SizeLe ctx s s
    SZero :: SizeLe ctx (EFin Size0) s
    SLtToLe :: SizeLt ctx i s -> SizeLe ctx (EFin i) s
    STransLe :: Is s2 -> SizeLe ctx s1 s2 -> SizeLe ctx s2 s3 -> SizeLe ctx s1 s3
    SUpMono :: SizeLe ctx (EFin i) (EFin j) -> SizeLe ctx (EFin (SizeUp i)) (EFin (SizeUp j))
    SLtUp :: SizeLt ctx i (EFin (SizeUp j)) -> SizeLe ctx (EFin i) (EFin j)
    SMaxL :: SizeLe ctx (EFin i) (EFin (SizeMax i j))
    SMaxR :: SizeLe ctx (EFin j) (EFin (SizeMax i j))
    SMaxLubLe :: SizeLe ctx (EFin i) s -> SizeLe ctx (EFin j) s -> SizeLe ctx (EFin (SizeMax i j)) s
    SLeInf :: SizeLe ctx s EInfty

{- | Entailment @ctx |- i <# s@ from a bounded size to an extended size.
Matches every strict rule in @sized-types.rst@; @Infty <# Infty@ is
unrepresentable because the left index has kind 'SizeExpr'.
-}
type SizeLt :: SizeCtx -> SizeExpr -> ExtSizeExpr -> Type
data SizeLt ctx i s where
    SLtHyp :: Lookup ctx k (CstLt i s) -> SizeLt ctx i s
    SUpLt :: SizeLt ctx i (EFin (SizeUp i))
    STransLt :: Is j -> SizeLt ctx i (EFin j) -> SizeLt ctx j s -> SizeLt ctx i s
    SLtLe :: Is s1 -> SizeLt ctx i s1 -> SizeLe ctx s1 s2 -> SizeLt ctx i s2
    SLeLt :: Is j -> SizeLe ctx (EFin i) (EFin j) -> SizeLt ctx j s -> SizeLt ctx i s
    SUpStrict :: SizeLt ctx i (EFin j) -> SizeLt ctx (SizeUp i) (EFin (SizeUp j))
    SUpLe :: SizeLe ctx (EFin (SizeUp i)) s -> SizeLt ctx i s
    SMaxLubLt :: SizeLt ctx i s -> SizeLt ctx j s -> SizeLt ctx (SizeMax i j) s
    SFinInf :: SizeLt ctx i EInfty

-- | Phase 3 @S-FinMono@ rule: embedding bounded order into 'ExtSizeExpr'.
sFinMono :: SizeLe ctx (EFin i) (EFin j) -> SizeLe ctx (EFin i) (EFin j)
sFinMono p = p

-- | Weaken 'SizeLe' by prepending an extra size constraint assumption.
sizeLePushCst :: SizeLe ctx s1 s2 -> SizeLe (cst : ctx) s1 s2
sizeLePushCst (SLeHyp l) = SLeHyp (LThere l)
sizeLePushCst SRefl = SRefl
sizeLePushCst SZero = SZero
sizeLePushCst (SLtToLe p) = SLtToLe (sizeLtPushCst p)
sizeLePushCst (STransLe mid p q) = STransLe mid (sizeLePushCst p) (sizeLePushCst q)
sizeLePushCst (SUpMono p) = SUpMono (sizeLePushCst p)
sizeLePushCst (SLtUp p) = SLtUp (sizeLtPushCst p)
sizeLePushCst SMaxL = SMaxL
sizeLePushCst SMaxR = SMaxR
sizeLePushCst (SMaxLubLe p q) = SMaxLubLe (sizeLePushCst p) (sizeLePushCst q)
sizeLePushCst SLeInf = SLeInf

-- | Weaken 'SizeLt' by prepending an extra size constraint assumption.
sizeLtPushCst :: SizeLt ctx i s -> SizeLt (cst : ctx) i s
sizeLtPushCst (SLtHyp l) = SLtHyp (LThere l)
sizeLtPushCst SUpLt = SUpLt
sizeLtPushCst (STransLt mid p q) = STransLt mid (sizeLtPushCst p) (sizeLtPushCst q)
sizeLtPushCst (SLtLe mid p q) = SLtLe mid (sizeLtPushCst p) (sizeLePushCst q)
sizeLtPushCst (SLeLt mid p q) = SLeLt mid (sizeLePushCst p) (sizeLtPushCst q)
sizeLtPushCst (SUpStrict p) = SUpStrict (sizeLtPushCst p)
sizeLtPushCst (SUpLe p) = SUpLe (sizeLePushCst p)
sizeLtPushCst (SMaxLubLt p q) = SMaxLubLt (sizeLtPushCst p) (sizeLtPushCst q)
sizeLtPushCst SFinInf = SFinInf

-- | Shifting preserves 'Lookup' in a 'SizeCtx'.
lookupShiftCtx ::
    foreach (c :: Nat) ->
    Lookup ctx k cst ->
    Lookup (shiftSizeCtx c ctx) k (shiftConstraint c cst)
lookupShiftCtx _ LHere = LHere
lookupShiftCtx c (LThere l) = LThere (lookupShiftCtx c l)

-- | Shift size variables at or above @c@ across a 'SizeLe' derivation.
sizeLeShift ::
    foreach (c :: Nat) ->
    SizeLe ctx s1 s2 ->
    SizeLe (shiftSizeCtx c ctx) (shiftExtSize c s1) (shiftExtSize c s2)
sizeLeShift c (SLeHyp l) = SLeHyp (lookupShiftCtx c l)
sizeLeShift _ SRefl = SRefl
sizeLeShift _ SZero = SZero
sizeLeShift c (SLtToLe p) = SLtToLe (sizeLtShift c p)
sizeLeShift c (STransLe (Is mid) p q) = STransLe (Is (shiftExtSize c mid)) (sizeLeShift c p) (sizeLeShift c q)
sizeLeShift c (SUpMono p) = SUpMono (sizeLeShift c p)
sizeLeShift c (SLtUp p) = SLtUp (sizeLtShift c p)
sizeLeShift _ SMaxL = SMaxL
sizeLeShift _ SMaxR = SMaxR
sizeLeShift c (SMaxLubLe p q) = SMaxLubLe (sizeLeShift c p) (sizeLeShift c q)
sizeLeShift _ SLeInf = SLeInf

-- | Shift size variables at or above @c@ across a 'SizeLt' derivation.
sizeLtShift ::
    foreach (c :: Nat) ->
    SizeLt ctx i s ->
    SizeLt (shiftSizeCtx c ctx) (shiftSize c i) (shiftExtSize c s)
sizeLtShift c (SLtHyp l) = SLtHyp (lookupShiftCtx c l)
sizeLtShift _ SUpLt = SUpLt
sizeLtShift c (STransLt (Is mid) p q) = STransLt (Is (shiftSize c mid)) (sizeLtShift c p) (sizeLtShift c q)
sizeLtShift c (SLtLe (Is mid) p q) = SLtLe (Is (shiftExtSize c mid)) (sizeLtShift c p) (sizeLeShift c q)
sizeLtShift c (SLeLt (Is mid) p q) = SLeLt (Is (shiftSize c mid)) (sizeLeShift c p) (sizeLtShift c q)
sizeLtShift c (SUpStrict p) = SUpStrict (sizeLtShift c p)
sizeLtShift c (SUpLe p) = SUpLe (sizeLeShift c p)
sizeLtShift c (SMaxLubLt p q) = SMaxLubLt (sizeLtShift c p) (sizeLtShift c q)
sizeLtShift _ SFinInf = SFinInf

-- | Substitution preserves 'Lookup' in a 'SizeCtx'.
lookupSubstCtx ::
    foreach (c :: Nat) (r :: SizeExpr) ->
    Lookup ctx k cst ->
    Lookup (substSizeCtx c r ctx) k (substConstraint c r cst)
lookupSubstCtx _ _ LHere = LHere
lookupSubstCtx c r (LThere l) = LThere (lookupSubstCtx c r l)

-- | Substitute bounded size @r@ for variable @c@ across a 'SizeLe' derivation.
sizeLeSubst ::
    foreach (c :: Nat) (r :: SizeExpr) ->
    SizeLe ctx s1 s2 ->
    SizeLe (substSizeCtx c r ctx) (substExtSize c r s1) (substExtSize c r s2)
sizeLeSubst c r (SLeHyp l) = SLeHyp (lookupSubstCtx c r l)
sizeLeSubst _ _ SRefl = SRefl
sizeLeSubst _ _ SZero = SZero
sizeLeSubst c r (SLtToLe p) = SLtToLe (sizeLtSubst c r p)
sizeLeSubst c r (STransLe (Is mid) p q) = STransLe (Is (substExtSize c r mid)) (sizeLeSubst c r p) (sizeLeSubst c r q)
sizeLeSubst c r (SUpMono p) = SUpMono (sizeLeSubst c r p)
sizeLeSubst c r (SLtUp p) = SLtUp (sizeLtSubst c r p)
sizeLeSubst _ _ SMaxL = SMaxL
sizeLeSubst _ _ SMaxR = SMaxR
sizeLeSubst c r (SMaxLubLe p q) = SMaxLubLe (sizeLeSubst c r p) (sizeLeSubst c r q)
sizeLeSubst _ _ SLeInf = SLeInf

-- | Substitute bounded size @r@ for variable @c@ across a 'SizeLt' derivation.
sizeLtSubst ::
    foreach (c :: Nat) (r :: SizeExpr) ->
    SizeLt ctx i s ->
    SizeLt (substSizeCtx c r ctx) (substSize c r i) (substExtSize c r s)
sizeLtSubst c r (SLtHyp l) = SLtHyp (lookupSubstCtx c r l)
sizeLtSubst _ _ SUpLt = SUpLt
sizeLtSubst c r (STransLt (Is mid) p q) = STransLt (Is (substSize c r mid)) (sizeLtSubst c r p) (sizeLtSubst c r q)
sizeLtSubst c r (SLtLe (Is mid) p q) = SLtLe (Is (substExtSize c r mid)) (sizeLtSubst c r p) (sizeLeSubst c r q)
sizeLtSubst c r (SLeLt (Is mid) p q) = SLeLt (Is (substSize c r mid)) (sizeLeSubst c r p) (sizeLtSubst c r q)
sizeLtSubst c r (SUpStrict p) = SUpStrict (sizeLtSubst c r p)
sizeLtSubst c r (SUpLe p) = SUpLe (sizeLeSubst c r p)
sizeLtSubst c r (SMaxLubLt p q) = SMaxLubLt (sizeLtSubst c r p) (sizeLtSubst c r q)
sizeLtSubst _ _ SFinInf = SFinInf

--------------------------------------------------------------------------------
-- Ordinal evaluation and soundness
--------------------------------------------------------------------------------

-- | Environment mapping bounded size variables to ordinals in 'Nat'.
type SizeEnv = List Nat

-- | Look up variable @x@ in a 'SizeEnv', defaulting to 'Zero' out of range.
nthNat :: SizeEnv -> Nat -> Nat
nthNat [] _ = Zero
nthNat (n : _) Zero = n
nthNat (_ : rest) (Succ x) = nthNat rest x

-- | Evaluate a bounded 'SizeExpr' in a 'SizeEnv'.
evalSize :: SizeEnv -> SizeExpr -> Nat
evalSize rho (SVar x) = nthNat rho x
evalSize _ Size0 = Zero
evalSize rho (SizeUp i) = Succ (evalSize rho i)
evalSize rho (SizeMax i j) = maxNat (evalSize rho i) (evalSize rho j)

-- | Evaluate an 'ExtSizeExpr' in a 'SizeEnv'.
evalExtSize :: SizeEnv -> ExtSizeExpr -> ExtOrd
evalExtSize rho (EFin i) = OFin (evalSize rho i)
evalExtSize _ EInfty = OInfty

-- | Inserting a value @v@ at index @c@ in a 'SizeEnv'.
insertNat :: Nat -> Nat -> SizeEnv -> SizeEnv
insertNat Zero v rho = v : rho
insertNat (Succ c) v [] = Zero : insertNat c v []
insertNat (Succ c) v (n : rho) = n : insertNat c v rho

-- | Looking up a shifted variable in an inserted 'SizeEnv' reads the original entry.
nthNatInsertShift ::
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) (x :: Nat) ->
    nthNat (insertNat c v rho) (shiftVar c x) :~: nthNat rho x
nthNatInsertShift Zero _ _ _ = Refl
nthNatInsertShift (Succ _) _ [] Zero = Refl
nthNatInsertShift (Succ c) v [] (Succ x) = nthNatInsertShift c v [] x
nthNatInsertShift (Succ _) _ (_ : _) Zero = Refl
nthNatInsertShift (Succ c) v (_ : rho) (Succ x) = nthNatInsertShift c v rho x

-- | Evaluating a shifted 'SizeExpr' in an inserted environment equals the unshifted evaluation.
evalSizeShift ::
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) (i :: SizeExpr) ->
    evalSize (insertNat c v rho) (shiftSize c i) :~: evalSize rho i
evalSizeShift c v rho (SVar x) = nthNatInsertShift c v rho x
evalSizeShift _ _ _ Size0 = Refl
evalSizeShift c v rho (SizeUp i) = case evalSizeShift c v rho i of Refl -> Refl
evalSizeShift c v rho (SizeMax i j) = case evalSizeShift c v rho i of
    Refl -> case evalSizeShift c v rho j of Refl -> Refl

-- | Evaluating a shifted 'ExtSizeExpr' in an inserted environment equals the unshifted evaluation.
evalExtSizeShift ::
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) (s :: ExtSizeExpr) ->
    evalExtSize (insertNat c v rho) (shiftExtSize c s) :~: evalExtSize rho s
evalExtSizeShift c v rho (EFin i) = case evalSizeShift c v rho i of Refl -> Refl
evalExtSizeShift _ _ _ EInfty = Refl

-- | Lookup below insertion point @x < c@ reads the original entry.
nthNatInsertLt ::
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) (x :: Nat) ->
    LTNat x c ->
    nthNat (insertNat c v rho) x :~: nthNat rho x
nthNatInsertLt (Succ _) _ [] Zero _ = Refl
nthNatInsertLt (Succ _) _ (_ : _) Zero _ = Refl
nthNatInsertLt (Succ c) v [] (Succ x) (LESucc lt) = nthNatInsertLt c v [] x lt
nthNatInsertLt (Succ c) v (_ : rho) (Succ x) (LESucc lt) = nthNatInsertLt c v rho x lt

-- | Lookup at insertion point @c@ reads @v@.
nthNatInsertEq ::
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) ->
    nthNat (insertNat c v rho) c :~: v
nthNatInsertEq Zero _ _ = Refl
nthNatInsertEq (Succ c) v [] = nthNatInsertEq c v []
nthNatInsertEq (Succ c) v (_ : rho) = nthNatInsertEq c v rho

-- | Lookup above insertion point @c <= k@ reads @k@ in the original environment.
nthNatInsertGe ::
    foreach (c :: Nat) (v :: Nat) (rho :: SizeEnv) (k :: Nat) ->
    LE c k ->
    nthNat (insertNat c v rho) (Succ k) :~: nthNat rho k
nthNatInsertGe Zero _ _ _ LEZero = Refl
nthNatInsertGe (Succ c) v [] (Succ k) (LESucc le) = nthNatInsertGe c v [] k le
nthNatInsertGe (Succ c) v (_ : rho) (Succ k) (LESucc le) = nthNatInsertGe c v rho k le

-- | Helper evaluating 'substSizeVar' at arbitrary cutoff @c@ inside 'insertNat'.
evalSubstSizeVarAt ::
    foreach (c :: Nat) (r :: SizeExpr) (rho :: SizeEnv) (x :: Nat) ->
    evalSize rho (substSizeVar r (thick c x)) :~: nthNat (insertNat c (evalSize rho r) rho) x
evalSubstSizeVarAt c r rho x = case tri x c of
    TriLt lt -> case thickLt c x lt of
        Refl -> case nthNatInsertLt c (evalSize rho r) rho x lt of Refl -> Refl
    TriEq Refl -> case thickEq c of
        Refl -> case nthNatInsertEq c (evalSize rho r) rho of Refl -> Refl
    TriGt k Refl le -> case thickGt c k le of
        Refl -> case nthNatInsertGe c (evalSize rho r) rho k le of Refl -> Refl

-- | Evaluating 'substSize c r i' equals evaluating @i@ in @insertNat c (evalSize rho r) rho@.
evalSizeSubstAt ::
    foreach (c :: Nat) (r :: SizeExpr) (rho :: SizeEnv) (i :: SizeExpr) ->
    evalSize rho (substSize c r i) :~: evalSize (insertNat c (evalSize rho r) rho) i
evalSizeSubstAt c r rho (SVar x) = evalSubstSizeVarAt c r rho x
evalSizeSubstAt _ _ _ Size0 = Refl
evalSizeSubstAt c r rho (SizeUp i) = case evalSizeSubstAt c r rho i of Refl -> Refl
evalSizeSubstAt c r rho (SizeMax i j) = case evalSizeSubstAt c r rho i of
    Refl -> case evalSizeSubstAt c r rho j of Refl -> Refl

-- | Evaluating 'substExtSize c r s' equals evaluating @s@ in @insertNat c (evalSize rho r) rho@.
evalExtSizeSubstAt ::
    foreach (c :: Nat) (r :: SizeExpr) (rho :: SizeEnv) (s :: ExtSizeExpr) ->
    evalExtSize rho (substExtSize c r s) :~: evalExtSize (insertNat c (evalSize rho r) rho) s
evalExtSizeSubstAt c r rho (EFin i) = case evalSizeSubstAt c r rho i of Refl -> Refl
evalExtSizeSubstAt _ _ _ EInfty = Refl

-- | Evaluating 'substSize Zero r i' equals evaluating @i@ in @evalSize rho r : rho@.
evalSizeSubst ::
    foreach (r :: SizeExpr) (rho :: SizeEnv) (i :: SizeExpr) ->
    evalSize rho (substSize Zero r i) :~: evalSize (evalSize rho r : rho) i
evalSizeSubst r rho i = evalSizeSubstAt Zero r rho i

-- | Evaluating 'substExtSize Zero r s' equals evaluating @s@ in @evalSize rho r : rho@.
evalExtSizeSubst ::
    foreach (r :: SizeExpr) (rho :: SizeEnv) (s :: ExtSizeExpr) ->
    evalExtSize rho (substExtSize Zero r s) :~: evalExtSize (evalSize rho r : rho) s
evalExtSizeSubst r rho s = evalExtSizeSubstAt Zero r rho s

-- | Embed a finite natural number as a closed 'SizeExpr'.
natToSize :: Nat -> SizeExpr
natToSize Zero = Size0
natToSize (Succ n) = SizeUp (natToSize n)

-- | Evaluating 'natToSize v' yields @v@ in every 'SizeEnv'.
evalSizeNat :: foreach (rho :: SizeEnv) (v :: Nat) -> evalSize rho (natToSize v) :~: v
evalSizeNat _ Zero = Refl
evalSizeNat rho (Succ v) = case evalSizeNat rho v of Refl -> Refl

-- | Shifting 'natToSize v' is the identity.
shiftSizeNat :: foreach (c :: Nat) (v :: Nat) -> shiftSize c (natToSize v) :~: natToSize v
shiftSizeNat _ Zero = Refl
shiftSizeNat c (Succ v) = case shiftSizeNat c v of Refl -> Refl

-- | Semantic validity of every size constraint in @ctx@ under environment @rho@.
type SizeEnvOk :: SizeCtx -> SizeEnv -> Type
data SizeEnvOk ctx rho where
    SEONil :: SizeEnvOk [] rho
    SEOConsLt ::
        ExtLT (evalSize rho i) (evalExtSize rho s) ->
        SizeEnvOk ctx rho ->
        SizeEnvOk (CstLt i s : ctx) rho
    SEOConsLe ::
        ExtLE (evalExtSize rho s1) (evalExtSize rho s2) ->
        SizeEnvOk ctx rho ->
        SizeEnvOk (CstLe s1 s2 : ctx) rho

-- | Look up a strict constraint witness from 'SizeEnvOk'.
lookupEnvOkLt ::
    Lookup ctx k (CstLt i s) ->
    SizeEnvOk ctx rho ->
    ExtLT (evalSize rho i) (evalExtSize rho s)
lookupEnvOkLt LHere (SEOConsLt p _) = p
lookupEnvOkLt (LThere l) (SEOConsLt _ rest) = lookupEnvOkLt l rest
lookupEnvOkLt (LThere l) (SEOConsLe _ rest) = lookupEnvOkLt l rest

-- | Look up a non-strict constraint witness from 'SizeEnvOk'.
lookupEnvOkLe ::
    Lookup ctx k (CstLe s1 s2) ->
    SizeEnvOk ctx rho ->
    ExtLE (evalExtSize rho s1) (evalExtSize rho s2)
lookupEnvOkLe LHere (SEOConsLe p _) = p
lookupEnvOkLe (LThere l) (SEOConsLt _ rest) = lookupEnvOkLe l rest
lookupEnvOkLe (LThere l) (SEOConsLe _ rest) = lookupEnvOkLe l rest

-- | Extending 'SizeEnv' with a fresh bounded size @v@ preserves validity of a shifted 'SizeCtx'.
sizeEnvOkShift ::
    foreach (v :: Nat) (rho :: SizeEnv) (ctx :: SizeCtx) ->
    SizeEnvOk ctx rho ->
    SizeEnvOk (shiftSizeCtx Zero ctx) (v : rho)
sizeEnvOkShift _ _ [] SEONil = SEONil
sizeEnvOkShift v rho (CstLt i s : rest) (SEOConsLt p ok) =
    case evalSizeShift Zero v rho i of
        Refl -> case evalExtSizeShift Zero v rho s of
            Refl -> SEOConsLt p (sizeEnvOkShift v rho rest ok)
sizeEnvOkShift v rho (CstLe s1 s2 : rest) (SEOConsLe p ok) =
    case evalExtSizeShift Zero v rho s1 of
        Refl -> case evalExtSizeShift Zero v rho s2 of
            Refl -> SEOConsLe p (sizeEnvOkShift v rho rest ok)

-- | Validity of a substituted 'SizeCtx' transfers to the extended 'SizeEnv'.
sizeEnvOkSubst ::
    foreach (r :: SizeExpr) (rho :: SizeEnv) (ctx :: SizeCtx) ->
    SizeEnvOk (substSizeCtx Zero r ctx) rho ->
    SizeEnvOk ctx (evalSize rho r : rho)
sizeEnvOkSubst _ _ [] SEONil = SEONil
sizeEnvOkSubst r rho (CstLt i s : rest) (SEOConsLt p ok) =
    case evalSizeSubst r rho i of
        Refl -> case evalExtSizeSubst r rho s of
            Refl -> SEOConsLt p (sizeEnvOkSubst r rho rest ok)
sizeEnvOkSubst r rho (CstLe s1 s2 : rest) (SEOConsLe p ok) =
    case evalExtSizeSubst r rho s1 of
        Refl -> case evalExtSizeSubst r rho s2 of
            Refl -> SEOConsLe p (sizeEnvOkSubst r rho rest ok)

-- | Soundness of 'SizeLe' with respect to ordinal evaluation in 'ExtOrd'.
sizeLeSound ::
    foreach (rho :: SizeEnv) (s1 :: ExtSizeExpr) (s2 :: ExtSizeExpr) ->
    SizeEnvOk ctx rho ->
    SizeLe ctx s1 s2 ->
    ExtLE (evalExtSize rho s1) (evalExtSize rho s2)
sizeLeSound rho s1 s2 ok p = case p of
    SLeHyp l -> lookupEnvOkLe l ok
    SRefl -> extLeRefl (evalExtSize rho s1)
    SZero -> case s2 of
        EFin _ -> ExtLEFin LEZero
        EInfty -> ExtLEInfty
    SLtToLe q -> case s1 of
        EFin i -> extLtToLe (sizeLtSound rho i s2 ok q)
    STransLe (Is mid) q1 q2 ->
        extLeTrans (sizeLeSound rho s1 mid ok q1) (sizeLeSound rho mid s2 ok q2)
    SUpMono q -> case s1 of
        EFin (SizeUp i) -> case s2 of
            EFin (SizeUp j) -> case sizeLeSound rho (EFin i) (EFin j) ok q of
                ExtLEFin le -> ExtLEFin (LESucc le)
    SLtUp q -> case s1 of
        EFin i -> case s2 of
            EFin j -> case sizeLtSound rho i (EFin (SizeUp j)) ok q of
                ExtLTFin lt -> ExtLEFin (ltSuccToLe lt)
    SMaxL -> case s1 of
        EFin i -> case s2 of
            EFin (SizeMax _ j) -> ExtLEFin (maxNatLeL (evalSize rho i) (evalSize rho j))
    SMaxR -> case s1 of
        EFin j -> case s2 of
            EFin (SizeMax i _) -> ExtLEFin (maxNatLeR (evalSize rho i) (evalSize rho j))
    SMaxLubLe q1 q2 -> case s1 of
        EFin (SizeMax i j) ->
            maxNatLub
                (evalSize rho i)
                (evalSize rho j)
                (sizeLeSound rho (EFin i) s2 ok q1)
                (sizeLeSound rho (EFin j) s2 ok q2)
    SLeInf -> ExtLEInfty

-- | Soundness of 'SizeLt' with respect to ordinal evaluation in 'ExtOrd'.
sizeLtSound ::
    foreach (rho :: SizeEnv) (i :: SizeExpr) (s :: ExtSizeExpr) ->
    SizeEnvOk ctx rho ->
    SizeLt ctx i s ->
    ExtLT (evalSize rho i) (evalExtSize rho s)
sizeLtSound rho i s ok p = case p of
    SLtHyp l -> lookupEnvOkLt l ok
    SUpLt -> ExtLTFin (leRefl (Succ (evalSize rho i)))
    STransLt (Is j) q1 q2 -> case sizeLtSound rho i (EFin j) ok q1 of
        ExtLTFin lt -> extLtTrans lt (sizeLtSound rho j s ok q2)
    SLtLe (Is s1) q1 q2 ->
        extLtLeTrans (sizeLtSound rho i s1 ok q1) (sizeLeSound rho s1 s ok q2)
    SLeLt (Is j) q1 q2 -> case sizeLeSound rho (EFin i) (EFin j) ok q1 of
        ExtLEFin le -> extLeLtTrans le (sizeLtSound rho j s ok q2)
    SUpStrict q -> case i of
        SizeUp i' -> case s of
            EFin (SizeUp j') -> case sizeLtSound rho i' (EFin j') ok q of
                ExtLTFin lt -> ExtLTFin (LESucc lt)
    SUpLe q -> case sizeLeSound rho (EFin (SizeUp i)) s ok q of
        ExtLEFin le -> ExtLTFin le
        ExtLEInfty -> ExtLTInfty
    SMaxLubLt q1 q2 -> case i of
        SizeMax i1 i2 ->
            maxNatLtLub
                (evalSize rho i1)
                (evalSize rho i2)
                (sizeLtSound rho i1 s ok q1)
                (sizeLtSound rho i2 s ok q2)
    SFinInf -> ExtLTInfty

-- | No bounded size is strictly below 'Size0' in a valid environment (PMC dead branch).
noLtZero ::
    foreach (rho :: SizeEnv) (i :: SizeExpr) ->
    SizeEnvOk ctx rho ->
    SizeLt ctx i (EFin Size0) ->
    a
noLtZero rho i ok p = case sizeLtSound rho i (EFin Size0) ok p of
    ExtLTFin lt -> case notLtZero lt of {}

-- | No bounded size is strictly below itself in a valid environment (irreflexivity).
noLtSelf ::
    foreach (rho :: SizeEnv) (i :: SizeExpr) ->
    SizeEnvOk ctx rho ->
    SizeLt ctx i (EFin i) ->
    a
noLtSelf rho i ok p = case sizeLtSound rho i (EFin i) ok p of
    ExtLTFin lt -> case ltIrrefl lt of {}

--------------------------------------------------------------------------------
-- Proof-producing entailment solver
--------------------------------------------------------------------------------

-- | Count the assumptions in a 'SizeCtx'.
lenSizeCtx :: SizeCtx -> Nat
lenSizeCtx [] = Zero
lenSizeCtx (_ : rest) = Succ (lenSizeCtx rest)

-- | Suffix witness lifting a derivation from a tail @subCtx@ into @fullCtx@.
data CtxLift (subCtx :: SizeCtx) (fullCtx :: SizeCtx) where
    CtxLiftId :: CtxLift ctx ctx
    CtxLiftDrop :: CtxLift (c : subCtx) fullCtx -> CtxLift subCtx fullCtx

-- | Lift a 'SizeLe' derivation from @subCtx@ into @fullCtx@.
liftSizeLe :: CtxLift subCtx fullCtx -> SizeLe subCtx a b -> SizeLe fullCtx a b
liftSizeLe CtxLiftId p = p
liftSizeLe (CtxLiftDrop l) p = liftSizeLe l (sizeLePushCst p)

-- | Lift a 'SizeLt' derivation from @subCtx@ into @fullCtx@.
liftSizeLt :: CtxLift subCtx fullCtx -> SizeLt subCtx a b -> SizeLt fullCtx a b
liftSizeLt CtxLiftId p = p
liftSizeLt (CtxLiftDrop l) p = liftSizeLt l (sizeLtPushCst p)

-- | Extract a non-strict hypothesis at the head of @subCtx@ into @fullCtx@.
liftHypLe :: CtxLift (CstLe a b : subCtx) fullCtx -> SizeLe fullCtx a b
liftHypLe l = liftSizeLe l (SLeHyp LHere)

-- | Extract a strict hypothesis at the head of @subCtx@ into @fullCtx@.
liftHypLt :: CtxLift (CstLt a b : subCtx) fullCtx -> SizeLt fullCtx a b
liftHypLt l = liftSizeLt l (SLtHyp LHere)

-- | Decide @ctx |- s1 <=# s2@ and return an explicit 'SizeLe' derivation when provable.
checkSizeLe ::
    foreach (ctx :: SizeCtx) (s1 :: ExtSizeExpr) (s2 :: ExtSizeExpr) ->
    Maybe (SizeLe ctx s1 s2)
checkSizeLe ctx s1 s2 = solveLe (Succ (lenSizeCtx ctx)) ctx s1 s2

-- | Decide @ctx |- i <# s@ and return an explicit 'SizeLt' derivation when provable.
checkSizeLt ::
    foreach (ctx :: SizeCtx) (i :: SizeExpr) (s :: ExtSizeExpr) ->
    Maybe (SizeLt ctx i s)
checkSizeLt ctx i s = solveLt (Succ (lenSizeCtx ctx)) ctx i s

-- | Fuel-bounded proof search for 'SizeLe' on extended sizes.
solveLe ::
    foreach (fuel :: Nat) (ctx :: SizeCtx) (s1 :: ExtSizeExpr) (s2 :: ExtSizeExpr) ->
    Maybe (SizeLe ctx s1 s2)
solveLe _ _ _ EInfty = Just SLeInf
solveLe _ _ EInfty (EFin _) = Nothing
solveLe fuel ctx (EFin i) (EFin j) = solveFinLeFin fuel ctx i j

-- | Fuel-bounded proof search for @EFin i <=# EFin j@ (lexicographic on @(fuel, i, j)@).
solveFinLeFin ::
    foreach (fuel :: Nat) (ctx :: SizeCtx) (i :: SizeExpr) (j :: SizeExpr) ->
    Maybe (SizeLe ctx (EFin i) (EFin j))
solveFinLeFin _ _ Size0 _ = Just SZero
solveFinLeFin fuel ctx i j = case decSizeEq i j of
    Just Refl -> Just SRefl
    Nothing -> case i of
        SizeMax i1 i2 -> case solveFinLeFin fuel ctx i1 j of
            Nothing -> Nothing
            Just p -> case solveFinLeFin fuel ctx i2 j of
                Nothing -> Nothing
                Just q -> Just (SMaxLubLe p q)
        _ -> case j of
            SizeMax j1 j2 -> case solveFinLeFin fuel ctx i j1 of
                Just p -> Just (STransLe (Is (EFin j1)) p SMaxL)
                Nothing -> case solveFinLeFin fuel ctx i j2 of
                    Just q -> Just (STransLe (Is (EFin j2)) q SMaxR)
                    Nothing -> solveLeHyp fuel ctx i j
            SizeUp j' -> case i of
                SizeUp i' -> case solveFinLeFin fuel ctx i' j' of
                    Just p -> Just (SUpMono p)
                    Nothing -> solveLeHyp fuel ctx i j
                _ -> case solveFinLeFin fuel ctx i j' of
                    Just p -> Just (STransLe (Is (EFin j')) p (SLtToLe SUpLt))
                    Nothing -> solveLeHyp fuel ctx i j
            _ -> solveLeHyp fuel ctx i j

-- | Search active hypotheses in @ctx@ to prove @EFin i <=# EFin j@.
solveLeHyp ::
    foreach (fuel :: Nat) (ctx :: SizeCtx) (i :: SizeExpr) (j :: SizeExpr) ->
    Maybe (SizeLe ctx (EFin i) (EFin j))
solveLeHyp Zero _ _ _ = Nothing
solveLeHyp (Succ fuel') ctx i j = scanLeHyp fuel' ctx ctx CtxLiftId i j

-- | Scan remaining hypotheses @remCtx@ for @EFin i <=# EFin j@.
scanLeHyp ::
    foreach (fuel :: Nat) (fullCtx :: SizeCtx) (remCtx :: SizeCtx) ->
    CtxLift remCtx fullCtx ->
    foreach (i :: SizeExpr) (j :: SizeExpr) ->
    Maybe (SizeLe fullCtx (EFin i) (EFin j))
scanLeHyp _ _ [] _ _ _ = Nothing
scanLeHyp fuel fullCtx (CstLe a b : rest) lift i j = case decExtSizeEq (EFin i) a of
    Just Refl -> case b of
        EFin b' -> case solveFinLeFin fuel fullCtx b' j of
            Just q -> Just (STransLe (Is (EFin b')) (liftHypLe lift) q)
            Nothing -> scanLeHyp fuel fullCtx rest (CtxLiftDrop lift) i j
        EInfty -> scanLeHyp fuel fullCtx rest (CtxLiftDrop lift) i j
    Nothing -> scanLeHyp fuel fullCtx rest (CtxLiftDrop lift) i j
scanLeHyp fuel fullCtx (CstLt a b : rest) lift i j = case decSizeEq i a of
    Just Refl -> case b of
        EFin b' -> case solveFinLeFin fuel fullCtx b' j of
            Just q -> Just (STransLe (Is (EFin b')) (SLtToLe (liftHypLt lift)) q)
            Nothing -> case b' of
                SizeUp b'' -> case solveFinLeFin fuel fullCtx b'' j of
                    Just q -> Just (STransLe (Is (EFin b'')) (SLtUp (liftHypLt lift)) q)
                    Nothing -> scanLeHyp fuel fullCtx rest (CtxLiftDrop lift) i j
                _ -> scanLeHyp fuel fullCtx rest (CtxLiftDrop lift) i j
        EInfty -> scanLeHyp fuel fullCtx rest (CtxLiftDrop lift) i j
    Nothing -> scanLeHyp fuel fullCtx rest (CtxLiftDrop lift) i j

-- | Fuel-bounded proof search for 'SizeLt' on extended sizes.
solveLt ::
    foreach (fuel :: Nat) (ctx :: SizeCtx) (i :: SizeExpr) (s :: ExtSizeExpr) ->
    Maybe (SizeLt ctx i s)
solveLt _ _ _ EInfty = Just SFinInf
solveLt fuel ctx i (EFin j) = solveFinLtFin fuel ctx i j

-- | Fuel-bounded proof search for @i <# EFin j@ (lexicographic on @(fuel, i, j)@).
solveFinLtFin ::
    foreach (fuel :: Nat) (ctx :: SizeCtx) (i :: SizeExpr) (j :: SizeExpr) ->
    Maybe (SizeLt ctx i (EFin j))
solveFinLtFin fuel ctx (SizeMax i1 i2) j = case solveFinLtFin fuel ctx i1 j of
    Nothing -> Nothing
    Just p -> case solveFinLtFin fuel ctx i2 j of
        Nothing -> Nothing
        Just q -> Just (SMaxLubLt p q)
solveFinLtFin fuel ctx i (SizeMax j1 j2) = case solveFinLtFin fuel ctx i j1 of
    Just p -> Just (SLtLe (Is (EFin j1)) p SMaxL)
    Nothing -> case solveFinLtFin fuel ctx i j2 of
        Just q -> Just (SLtLe (Is (EFin j2)) q SMaxR)
        Nothing -> solveLtHyp fuel ctx i (SizeMax j1 j2)
solveFinLtFin fuel ctx i (SizeUp j) = case decSizeEq i j of
    Just Refl -> Just SUpLt
    Nothing -> case solveFinLeFin fuel ctx i j of
        Just p -> Just (SLeLt (Is j) p SUpLt)
        Nothing -> case i of
            SizeUp i' -> case solveFinLtFin fuel ctx i' j of
                Just q -> Just (SUpStrict q)
                Nothing -> solveLtHyp fuel ctx i (SizeUp j)
            _ -> solveLtHyp fuel ctx i (SizeUp j)
solveFinLtFin fuel ctx i j = solveLtHyp fuel ctx i j

-- | Search active hypotheses in @ctx@ to prove @i <# EFin j@.
solveLtHyp ::
    foreach (fuel :: Nat) (ctx :: SizeCtx) (i :: SizeExpr) (j :: SizeExpr) ->
    Maybe (SizeLt ctx i (EFin j))
solveLtHyp Zero _ _ _ = Nothing
solveLtHyp (Succ fuel') ctx i j = scanLtHyp fuel' ctx ctx CtxLiftId i j

-- | Scan remaining hypotheses @remCtx@ for @i <# EFin j@.
scanLtHyp ::
    foreach (fuel :: Nat) (fullCtx :: SizeCtx) (remCtx :: SizeCtx) ->
    CtxLift remCtx fullCtx ->
    foreach (i :: SizeExpr) (j :: SizeExpr) ->
    Maybe (SizeLt fullCtx i (EFin j))
scanLtHyp _ _ [] _ _ _ = Nothing
scanLtHyp fuel fullCtx (CstLt a b : rest) lift i j = case decSizeEq i a of
    Just Refl -> case b of
        EFin b' -> case solveFinLeFin fuel fullCtx b' j of
            Just q -> Just (SLtLe (Is (EFin b')) (liftHypLt lift) q)
            Nothing -> scanLtHyp fuel fullCtx rest (CtxLiftDrop lift) i j
        EInfty -> scanLtHyp fuel fullCtx rest (CtxLiftDrop lift) i j
    Nothing -> scanLtHyp fuel fullCtx rest (CtxLiftDrop lift) i j
scanLtHyp fuel fullCtx (CstLe a b : rest) lift i j = case decExtSizeEq (EFin (SizeUp i)) a of
    Just Refl -> case b of
        EFin b' -> case solveFinLeFin fuel fullCtx b' j of
            Just q -> Just (SUpLe (STransLe (Is (EFin b')) (liftHypLe lift) q))
            Nothing -> scanLtHyp fuel fullCtx rest (CtxLiftDrop lift) i j
        EInfty -> scanLtHyp fuel fullCtx rest (CtxLiftDrop lift) i j
    Nothing -> case decExtSizeEq (EFin i) a of
        Just Refl -> case b of
            EFin b' -> case solveFinLtFin fuel fullCtx b' j of
                Just q -> Just (SLeLt (Is b') (liftHypLe lift) q)
                Nothing -> scanLtHyp fuel fullCtx rest (CtxLiftDrop lift) i j
            EInfty -> scanLtHyp fuel fullCtx rest (CtxLiftDrop lift) i j
        Nothing -> scanLtHyp fuel fullCtx rest (CtxLiftDrop lift) i j
