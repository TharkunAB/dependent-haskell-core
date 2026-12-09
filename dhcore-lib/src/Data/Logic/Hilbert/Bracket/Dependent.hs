{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Implicational Hilbert calculi (@BCI@, @BCK@, @SK@), resource-aware natural
deduction, the constructive Deduction Theorem (= typed bracket abstraction),
converse Hilbert-to-ND soundness, tier inclusions (@BCI -> BCK -> SK@),
substitution admissibility, and sound erasure into "Data.Combinator.Elimination.Dependent".

See Note [Resource-indexed contexts and the constructive Deduction Theorem].
-}
module Data.Logic.Hilbert.Bracket.Dependent (
    -- * Resource-indexed contexts and basis aliases
    LinCtx,
    IntCtx,
    BasisBCI,
    BasisBCK,
    BasisBCIW,
    AllEmpty (..),
    LinShape (..),
    SplitLin (..),
    SplitRel (..),
    EmptySplit (..),
    EmptySplitRel (..),
    mkEmptySplitL,
    mkEmptySplitShape,
    splitShape,
    splitCtxs (..),
    SingleVar (..),
    AffineVar (..),
    LookupInt (..),

    -- * Hilbert derivations across the 4-corner lattice (BCI, BCK, BCIW, SK)
    HilbertBCI (..),
    HilbertBCK (..),
    HilbertBCIW (..),
    HilbertSK (..),
    Hilbert (..),
    SomeHilbertBCI (..),
    SomeHilbertBCK (..),
    SomeHilbertBCIW (..),
    SomeHilbertSK (..),
    HI_BCK,
    HI_SK,
    HB_SK,
    HC_SK,
    HW_SK,
    hIBCK,
    hISK,
    hBSK,
    hCSK,
    hWSK,

    -- * Natural deduction across BCI, BCK, BCIW, and SK
    HasNDBCI (..),
    HasNDBCK (..),
    HasNDBCIW (..),
    HasNDSK (..),

    -- * Unshifting unused slots and constructive Deduction Theorems (typed bracket abstraction)
    unshiftHilbertBCI,
    unshiftHilbertBCK,
    unshiftHilbertBCIW,
    deductionBCI,
    deductionBCK,
    deductionBCIW,
    deductionSK,
    ndToHilbertBCI,
    ndToHilbertBCK,
    ndToHilbertBCIW,
    ndToHilbertSK,

    -- * Converse Hilbert-to-ND soundness and diamond tier embeddings
    hilbertToNDBCI,
    hilbertToNDBCK,
    hilbertToNDBCIW,
    hilbertToNDSK,
    bciToBCK,
    bciToBCIW,
    bckToSK,
    bciwToSK,

    -- * Sound erasure into Data.Combinator.Elimination.Dependent.InBasis
    eraseHilbertBCI,
    eraseHilbertBCK,
    eraseHilbertBCIW,
    eraseHilbertSK,

    -- * Substitution and shifting admissibility
    substHilbertBCI,
    substHilbertBCK,
    substHilbertBCIW,
    substHilbertSK,
    substHilbert,
    shiftHilbertBCI,
    shiftHilbertBCK,
    shiftHilbertBCIW,
    shiftHilbertSK,
    shiftHilbert,
) where

import Data.Combinator.Dependent (CombOp (..))
import Data.Combinator.Elimination.Dependent (BasisSK, InBasis (..), MemOp (..))
import Data.Kind (Type)
import Data.Logic.Hilbert.Dependent (
    FSubst,
    Form (..),
    HTerm (..),
    PTerm (..),
    Tier (..),
    applyFSubst (..),
    eraseHTerm (..),
    htermToPTerm (..),
    shiftForm (..),
    unshiftH (..),
 )
import Data.Nat.Dependent (Nat (..))
import Data.Retained.Dependent (Is (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Resource-indexed contexts and the constructive Deduction Theorem]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Linear ('TierBCI') and affine ('TierBCK') de Bruijn contexts are represented as
@List (Maybe Form)@ where @Just a@ denotes an available hypothesis and @Nothing@
denotes a consumed slot. Because consumed slots remain in place as @Nothing@,
every hypothesis retains the same de Bruijn index across context splits
('SplitLin'), eliminating index renumbering.

In 'deductionBCI' (the linear Deduction Theorem), abstracting @Just a : g@ over
a derivation never introduces @K@ or @S@:

  * 'HVarBCI' at @Zero@ becomes 'HIBCI' (@I@).
  * 'HAppBCI' with @SLLeft@ routes @Just a@ strictly left and abstracts with
    @C@ ('HCBCI').
  * 'HAppBCI' with @SLRight@ routes @Just a@ strictly right and abstracts with
    @B@ ('HBBCI').
  * All other cases are ruled out statically by 'AllEmpty' and 'SingleVar'.

In 'deductionBCK' (the affine Deduction Theorem), unused @Just a@ slots at
leaves wrap in @K@ ('HKBCK') and @Zero@ becomes @C K K@ ('hIBCK'), staying
strictly within @{B, C, K}@. In 'deductionSK', unrestricted contraction uses @S@
('HSSK') and @K@ ('HKSK'), matching classical Turner/Curry bracket abstraction.
-}

-- | Linear or affine de Bruijn context with explicit consumed ('Nothing') slots.
type LinCtx = List (Maybe Form)

-- | Intuitionistic de Bruijn context.
type IntCtx = List Form

-- | Linear combinator basis @{B, C, I}@ inside "Data.Combinator.Elimination.Dependent".
type BasisBCI = [CB, CC, CI]

-- | Affine combinator basis @{B, C, K}@ inside "Data.Combinator.Elimination.Dependent".
type BasisBCK = [CB, CC, CK]

-- | Relevant combinator erasure basis @{B, C, I, S}@ (where @W@ erases to @C S I@).
type BasisBCIW = [CB, CC, CI, CS]

-- | Type-level abbreviation for affine identity @I = C K K@.
type HI_BCK = HApp (HApp HC HK) HK

-- | Type-level abbreviation for intuitionistic identity @I = S K K@.
type HI_SK = HApp (HApp HS HK) HK

-- | Type-level abbreviation for composition @B = S (K S) K@.
type HB_SK = HApp (HApp HS (HApp HK HS)) HK

-- | Type-level abbreviation for flip @C = S (B B S) (K K)@.
type HC_SK = HApp (HApp HS (HApp (HApp HB_SK HB_SK) HS)) (HApp HK HK)

-- | Type-level abbreviation for relevant duplication @W = S S (K (S K K))@.
type HW_SK = HApp (HApp HS HS) (HApp HK HI_SK)

-- | Every slot in a linear context is consumed ('Nothing').
type AllEmpty :: LinCtx -> Type
data AllEmpty g where
    AENil :: AllEmpty []
    AECons :: AllEmpty g -> AllEmpty (Nothing : g)

-- | Exact resource partition of a linear or affine context into two halves.
type SplitLin :: LinCtx -> LinCtx -> LinCtx -> Type
data SplitLin g g1 g2 where
    SLNil :: SplitLin [] [] []
    SLNone :: SplitLin g g1 g2 -> SplitLin (Nothing : g) (Nothing : g1) (Nothing : g2)
    SLLeft :: SplitLin g g1 g2 -> SplitLin (Just a : g) (Just a : g1) (Nothing : g2)
    SLRight :: SplitLin g g1 g2 -> SplitLin (Just a : g) (Nothing : g1) (Just a : g2)

-- | Relevant (@>= 1@) context split: every live slot goes left, right, or both (never discarded).
type SplitRel :: LinCtx -> LinCtx -> LinCtx -> Type
data SplitRel g g1 g2 where
    SRNil :: SplitRel [] [] []
    SRNone :: SplitRel g g1 g2 -> SplitRel (Nothing : g) (Nothing : g1) (Nothing : g2)
    SRLeft :: SplitRel g g1 g2 -> SplitRel (Just a : g) (Just a : g1) (Nothing : g2)
    SRRight :: SplitRel g g1 g2 -> SplitRel (Just a : g) (Nothing : g1) (Just a : g2)
    SRBoth :: SplitRel g g1 g2 -> SplitRel (Just a : g) (Just a : g1) (Just a : g2)

-- | Existential empty-left relevant split routing every live slot of @g@ to the right branch.
type EmptySplitRel :: LinCtx -> Type
data EmptySplitRel g where
    MkEmptySplitRel :: forall (g :: LinCtx) (g0 :: LinCtx). AllEmpty g0 -> SplitRel g g0 g -> EmptySplitRel g

-- | Existential empty-left split routing every live slot of @g@ to the right branch.
type EmptySplit :: LinCtx -> Type
data EmptySplit g where
    MkEmptySplit :: forall (g :: LinCtx) (g0 :: LinCtx). AllEmpty g0 -> SplitLin g g0 g -> EmptySplit g

-- | Structural shape of a linear or affine context (tracks live vs consumed slots without retaining formulas).
type LinShape :: LinCtx -> Type
data LinShape g where
    LSNil :: LinShape []
    LSNone :: LinShape g -> LinShape (Nothing : g)
    LSJust :: LinShape g -> LinShape (Just a : g)

-- | Construct an all-empty left split from the shape of a linear or affine context.
mkEmptySplitShape :: forall (g :: LinCtx). LinShape g -> EmptySplit g
mkEmptySplitShape LSNil = MkEmptySplit AENil SLNil
mkEmptySplitShape (LSNone sh) = case mkEmptySplitShape sh of
    MkEmptySplit ae sp -> MkEmptySplit (AECons ae) (SLNone sp)
mkEmptySplitShape (LSJust sh) = case mkEmptySplitShape sh of
    MkEmptySplit ae sp -> MkEmptySplit (AECons ae) (SLRight sp)

-- | Split a context shape along a 'SplitLin' partition.
splitShape ::
    forall (g :: LinCtx) (g1 :: LinCtx) (g2 :: LinCtx).
    LinShape g ->
    SplitLin g g1 g2 ->
    Tuple2 (LinShape g1) (LinShape g2)
splitShape LSNil SLNil = (LSNil, LSNil)
splitShape (LSNone sh) (SLNone sp) = case splitShape sh sp of
    (sh1, sh2) -> (LSNone sh1, LSNone sh2)
splitShape (LSJust sh) (SLLeft sp) = case splitShape sh sp of
    (sh1, sh2) -> (LSJust sh1, LSNone sh2)
splitShape (LSJust sh) (SLRight sp) = case splitShape sh sp of
    (sh1, sh2) -> (LSNone sh1, LSJust sh2)

-- | Construct an all-empty left split of any linear or affine context.
mkEmptySplitL :: foreach (g :: LinCtx) -> EmptySplit g
mkEmptySplitL [] = MkEmptySplit AENil SLNil
mkEmptySplitL (Nothing : g) = case mkEmptySplitL g of
    MkEmptySplit ae sp -> MkEmptySplit (AECons ae) (SLNone sp)
mkEmptySplitL (Just _ : g) = case mkEmptySplitL g of
    MkEmptySplit ae sp -> MkEmptySplit (AECons ae) (SLRight sp)

-- | Linear variable lookup: @x@ holds @Just a@ and every other slot is 'Nothing'.
type SingleVar :: LinCtx -> Nat -> Form -> Type
data SingleVar g x a where
    SVHere :: AllEmpty g -> SingleVar (Just a : g) Zero a
    SVThere :: SingleVar g x a -> SingleVar (Nothing : g) (Succ x) a

-- | Affine variable lookup: @x@ holds @Just a@ and all other slots may be discarded.
type AffineVar :: LinCtx -> Nat -> Form -> Type
data AffineVar g x a where
    AVHere :: AffineVar (Just a : g) Zero a
    AVThere :: AffineVar g x a -> AffineVar (m : g) (Succ x) a

-- | Intuitionistic de Bruijn variable lookup.
type LookupInt :: IntCtx -> Nat -> Form -> Type
data LookupInt g x a where
    LIHere :: LookupInt (a : g) Zero a
    LIThere :: LookupInt g x a -> LookupInt (b : g) (Succ x) a

--------------------------------------------------------------------------------
-- Part 1: Hilbert calculi across BCI, BCK, and SK
--------------------------------------------------------------------------------

-- | Linear implicational Hilbert calculus @BCI@ (@{B, C, I}@).
type HilbertBCI :: LinCtx -> HTerm -> Form -> Type
data HilbertBCI g e a where
    HVarBCI :: SingleVar g x a -> HilbertBCI g (HVar x) a
    HBBCI :: AllEmpty g -> HilbertBCI g HB (FArr (FArr b c) (FArr (FArr a b) (FArr a c)))
    HCBCI :: AllEmpty g -> HilbertBCI g HC (FArr (FArr a (FArr b c)) (FArr b (FArr a c)))
    HIBCI :: AllEmpty g -> HilbertBCI g HI (FArr a a)
    HAppBCI ::
        SplitLin g g1 g2 ->
        HilbertBCI g1 f (FArr a b) ->
        HilbertBCI g2 e a ->
        HilbertBCI g (HApp f e) b

-- | Affine implicational Hilbert calculus @BCK@ (@{B, C, K}@).
type HilbertBCK :: LinCtx -> HTerm -> Form -> Type
data HilbertBCK g e a where
    HVarBCK :: AffineVar g x a -> HilbertBCK g (HVar x) a
    HBBCK :: HilbertBCK g HB (FArr (FArr b c) (FArr (FArr a b) (FArr a c)))
    HCBCK :: HilbertBCK g HC (FArr (FArr a (FArr b c)) (FArr b (FArr a c)))
    HKBCK :: HilbertBCK g HK (FArr a (FArr b a))
    HAppBCK ::
        SplitLin g g1 g2 ->
        HilbertBCK g1 f (FArr a b) ->
        HilbertBCK g2 e a ->
        HilbertBCK g (HApp f e) b

-- | Relevant implicational Hilbert calculus @BCIW@ (@R_->@, @{B, C, I, W}@, no @K@ weakening).
type HilbertBCIW :: LinCtx -> HTerm -> Form -> Type
data HilbertBCIW g e a where
    HVarBCIW :: SingleVar g x a -> HilbertBCIW g (HVar x) a
    HBBCIW :: AllEmpty g -> HilbertBCIW g HB (FArr (FArr b c) (FArr (FArr a b) (FArr a c)))
    HCBCIW :: AllEmpty g -> HilbertBCIW g HC (FArr (FArr a (FArr b c)) (FArr b (FArr a c)))
    HIBCIW :: AllEmpty g -> HilbertBCIW g HI (FArr a a)
    HWBCIW :: AllEmpty g -> HilbertBCIW g HW (FArr (FArr a (FArr a b)) (FArr a b))
    HAppBCIW ::
        SplitRel g g1 g2 ->
        HilbertBCIW g1 f (FArr a b) ->
        HilbertBCIW g2 e a ->
        HilbertBCIW g (HApp f e) b

-- | Intuitionistic implicational Hilbert calculus @SK@ (@{S, K}@).
type HilbertSK :: IntCtx -> HTerm -> Form -> Type
data HilbertSK g e a where
    HVarSK :: LookupInt g x a -> HilbertSK g (HVar x) a
    HSSK :: HilbertSK g HS (FArr (FArr a (FArr b c)) (FArr (FArr a b) (FArr a c)))
    HKSK :: HilbertSK g HK (FArr a (FArr b a))
    HAppSK ::
        HilbertSK g f (FArr a b) ->
        HilbertSK g e a ->
        HilbertSK g (HApp f e) b

-- | Closed Hilbert derivation parameterized by resource tier across the 4-corner lattice.
type Hilbert :: Tier -> HTerm -> Form -> Type
data Hilbert t e a where
    MkHilbertBCI :: HilbertBCI [] e a -> Hilbert TierBCI e a
    MkHilbertBCK :: HilbertBCK [] e a -> Hilbert TierBCK e a
    MkHilbertBCIW :: HilbertBCIW [] e a -> Hilbert TierBCIW e a
    MkHilbertSK :: HilbertSK [] e a -> Hilbert TierSK e a

-- | Existential linear Hilbert derivation for a target formula.
type SomeHilbertBCI :: LinCtx -> Form -> Type
data SomeHilbertBCI g a where
    SomeHilbertBCI :: Is (e :: HTerm) -> HilbertBCI g e a -> SomeHilbertBCI g a

-- | Existential affine Hilbert derivation for a target formula.
type SomeHilbertBCK :: LinCtx -> Form -> Type
data SomeHilbertBCK g a where
    SomeHilbertBCK :: Is (e :: HTerm) -> HilbertBCK g e a -> SomeHilbertBCK g a

-- | Existential relevant Hilbert derivation for a target formula.
type SomeHilbertBCIW :: LinCtx -> Form -> Type
data SomeHilbertBCIW g a where
    SomeHilbertBCIW :: Is (e :: HTerm) -> HilbertBCIW g e a -> SomeHilbertBCIW g a

-- | Existential intuitionistic Hilbert derivation for a target formula.
type SomeHilbertSK :: IntCtx -> Form -> Type
data SomeHilbertSK g a where
    SomeHilbertSK :: Is (e :: HTerm) -> HilbertSK g e a -> SomeHilbertSK g a

-- | Derived affine identity @I = C K K : a -> a@ in @BCK@.
hIBCK :: forall (g :: LinCtx) (a :: Form). LinShape g -> HilbertBCK g HI_BCK (FArr a a)
hIBCK sh = case mkEmptySplitShape sh of
    MkEmptySplit ae sp1 ->
        HAppBCK sp1 (HAppBCK (emptySelfSplit ae) HCBCK HKBCK) HKBCK

-- | Derived intuitionistic identity @I = S K K : a -> a@ in @SK@.
hISK :: HilbertSK g HI_SK (FArr a a)
hISK = HAppSK (HAppSK HSSK HKSK) HKSK

-- | Derived composition @B = S (K S) K@ in @SK@.
hBSK :: HilbertSK g HB_SK (FArr (FArr b c) (FArr (FArr a b) (FArr a c)))
hBSK = HAppSK (HAppSK HSSK (HAppSK HKSK HSSK)) HKSK

-- | Derived flip @C = S (B B S) (K K)@ in @SK@.
hCSK :: HilbertSK g HC_SK (FArr (FArr a (FArr b c)) (FArr b (FArr a c)))
hCSK = HAppSK (HAppSK HSSK (HAppSK (HAppSK hBSK hBSK) HSSK)) (HAppSK HKSK HKSK)

-- | Derived relevant duplication @W = S S (K (S K K))@ in @SK@.
hWSK :: HilbertSK g HW_SK (FArr (FArr a (FArr a b)) (FArr a b))
hWSK = HAppSK (HAppSK HSSK HSSK) (HAppSK HKSK hISK)

--------------------------------------------------------------------------------
-- Part 2: Natural deduction across BCI, BCK, BCIW, and SK
--------------------------------------------------------------------------------

-- | Linear simply-typed natural deduction (@BCI@).
type HasNDBCI :: LinCtx -> PTerm -> Form -> Type
data HasNDBCI g t a where
    NDVarBCI :: SingleVar g x a -> HasNDBCI g (PVar x) a
    NDLamBCI :: HasNDBCI (Just a : g) b r -> HasNDBCI g (PLam b) (FArr a r)
    NDAppBCI ::
        SplitLin g g1 g2 ->
        HasNDBCI g1 f (FArr a r) ->
        HasNDBCI g2 e a ->
        HasNDBCI g (PApp f e) r

-- | Affine simply-typed natural deduction (@BCK@).
type HasNDBCK :: LinCtx -> PTerm -> Form -> Type
data HasNDBCK g t a where
    NDVarBCK :: AffineVar g x a -> HasNDBCK g (PVar x) a
    NDLamBCK :: HasNDBCK (Just a : g) b r -> HasNDBCK g (PLam b) (FArr a r)
    NDAppBCK ::
        SplitLin g g1 g2 ->
        HasNDBCK g1 f (FArr a r) ->
        HasNDBCK g2 e a ->
        HasNDBCK g (PApp f e) r

-- | Relevant simply-typed natural deduction (@BCIW@ / Church @\lambda I@: every bound variable used @>= 1@ times).
type HasNDBCIW :: LinCtx -> PTerm -> Form -> Type
data HasNDBCIW g t a where
    NDVarBCIW :: SingleVar g x a -> HasNDBCIW g (PVar x) a
    NDLamBCIW :: HasNDBCIW (Just a : g) b r -> HasNDBCIW g (PLam b) (FArr a r)
    NDAppBCIW ::
        SplitRel g g1 g2 ->
        HasNDBCIW g1 f (FArr a r) ->
        HasNDBCIW g2 e a ->
        HasNDBCIW g (PApp f e) r

-- | Intuitionistic simply-typed natural deduction (@SK@).
type HasNDSK :: IntCtx -> PTerm -> Form -> Type
data HasNDSK g t a where
    NDVarSK :: LookupInt g x a -> HasNDSK g (PVar x) a
    NDLamSK :: HasNDSK (a : g) b r -> HasNDSK g (PLam b) (FArr a r)
    NDAppSK ::
        HasNDSK g f (FArr a r) ->
        HasNDSK g e a ->
        HasNDSK g (PApp f e) r

--------------------------------------------------------------------------------
-- Part 3: Constructive Deduction Theorems (= typed bracket abstraction)
--------------------------------------------------------------------------------

-- | Drop a consumed head slot @Nothing@ from a linear Hilbert derivation.
unshiftHilbertBCI ::
    forall (g :: LinCtx) (e :: HTerm) (a :: Form).
    HilbertBCI (Nothing : g) e a ->
    HilbertBCI g (unshiftH Zero e) a
unshiftHilbertBCI (HVarBCI (SVThere sv)) = HVarBCI sv
unshiftHilbertBCI (HBBCI (AECons ae)) = HBBCI ae
unshiftHilbertBCI (HCBCI (AECons ae)) = HCBCI ae
unshiftHilbertBCI (HIBCI (AECons ae)) = HIBCI ae
unshiftHilbertBCI (HAppBCI (SLNone sp) hf ha) =
    HAppBCI sp (unshiftHilbertBCI hf) (unshiftHilbertBCI ha)

-- | Drop a consumed head slot @Nothing@ from an affine Hilbert derivation.
unshiftHilbertBCK ::
    forall (g :: LinCtx) (e :: HTerm) (a :: Form).
    HilbertBCK (Nothing : g) e a ->
    HilbertBCK g (unshiftH Zero e) a
unshiftHilbertBCK (HVarBCK (AVThere av)) = HVarBCK av
unshiftHilbertBCK HBBCK = HBBCK
unshiftHilbertBCK HCBCK = HCBCK
unshiftHilbertBCK HKBCK = HKBCK
unshiftHilbertBCK (HAppBCK (SLNone sp) hf ha) =
    HAppBCK sp (unshiftHilbertBCK hf) (unshiftHilbertBCK ha)

-- | Extract the 'AllEmpty' proof of a linear context split's left operand.
splitEmptyLeftBCI ::
    forall (g :: LinCtx) (g1 :: LinCtx) (g2 :: LinCtx).
    SplitLin g g1 g2 ->
    EmptySplit g1
splitEmptyLeftBCI SLNil = MkEmptySplit AENil SLNil
splitEmptyLeftBCI (SLNone sp) = case splitEmptyLeftBCI sp of
    MkEmptySplit ae sp' -> MkEmptySplit (AECons ae) (SLNone sp')
splitEmptyLeftBCI (SLLeft sp) = case splitEmptyLeftBCI sp of
    MkEmptySplit ae sp' -> MkEmptySplit (AECons ae) (SLRight sp')
splitEmptyLeftBCI (SLRight sp) = case splitEmptyLeftBCI sp of
    MkEmptySplit ae sp' -> MkEmptySplit (AECons ae) (SLNone sp')

-- | Recover the runtime 'Nat' index of a 'SingleVar' witness.
singleVarIs :: forall (g :: LinCtx) (x :: Nat) (a :: Form). SingleVar g x a -> Is x
singleVarIs (SVHere _) = Is Zero
singleVarIs (SVThere sv) = case singleVarIs sv of Is x -> Is (Succ x)

-- | Recover the runtime 'Nat' index of an 'AffineVar' witness.
affineVarIs :: forall (g :: LinCtx) (x :: Nat) (a :: Form). AffineVar g x a -> Is x
affineVarIs AVHere = Is Zero
affineVarIs (AVThere av) = case affineVarIs av of Is x -> Is (Succ x)

-- | Recover the runtime 'Nat' index of a 'LookupInt' witness.
lookupIntIs :: forall (g :: IntCtx) (x :: Nat) (a :: Form). LookupInt g x a -> Is x
lookupIntIs LIHere = Is Zero
lookupIntIs (LIThere li) = case lookupIntIs li of Is x -> Is (Succ x)

-- | Recover the runtime 'HTerm' index of a linear Hilbert derivation.
hilbertBCITerm :: forall (g :: LinCtx) (e :: HTerm) (a :: Form). HilbertBCI g e a -> Is e
hilbertBCITerm (HVarBCI sv) = case singleVarIs sv of Is x -> Is (HVar x)
hilbertBCITerm (HBBCI _) = Is HB
hilbertBCITerm (HCBCI _) = Is HC
hilbertBCITerm (HIBCI _) = Is HI
hilbertBCITerm (HAppBCI _ d1 d2) = case hilbertBCITerm d1 of
    Is e1 -> case hilbertBCITerm d2 of
        Is e2 -> Is (HApp e1 e2)

-- | Recover the runtime 'HTerm' index of an affine Hilbert derivation.
hilbertBCKTerm :: forall (g :: LinCtx) (e :: HTerm) (a :: Form). HilbertBCK g e a -> Is e
hilbertBCKTerm (HVarBCK av) = case affineVarIs av of Is x -> Is (HVar x)
hilbertBCKTerm HBBCK = Is HB
hilbertBCKTerm HCBCK = Is HC
hilbertBCKTerm HKBCK = Is HK
hilbertBCKTerm (HAppBCK _ d1 d2) = case hilbertBCKTerm d1 of
    Is e1 -> case hilbertBCKTerm d2 of
        Is e2 -> Is (HApp e1 e2)

-- | Split a runtime linear context into its two halves along a 'SplitLin' witness.
splitCtxs ::
    forall (g1 :: LinCtx) (g2 :: LinCtx).
    foreach (g :: LinCtx) ->
    SplitLin g g1 g2 ->
    Tuple2 (Is g1) (Is g2)
splitCtxs [] SLNil = (Is [], Is [])
splitCtxs (Nothing : g) (SLNone sp) = case splitCtxs g sp of
    (Is g1, Is g2) -> (Is (Nothing : g1), Is (Nothing : g2))
splitCtxs (Just a : g) (SLLeft sp) = case splitCtxs g sp of
    (Is g1, Is g2) -> (Is (Just a : g1), Is (Nothing : g2))
splitCtxs (Just a : g) (SLRight sp) = case splitCtxs g sp of
    (Is g1, Is g2) -> (Is (Nothing : g1), Is (Just a : g2))

-- | Constructive linear Deduction Theorem (= typed @BCI@ bracket abstraction).
deductionBCI ::
    forall (g :: LinCtx) (a :: Form) (e :: HTerm) (b :: Form).
    HilbertBCI (Just a : g) e b ->
    SomeHilbertBCI g (FArr a b)
deductionBCI (HVarBCI (SVHere ae)) = SomeHilbertBCI (Is HI) (HIBCI ae)
deductionBCI (HBBCI ae) = case ae of {}
deductionBCI (HCBCI ae) = case ae of {}
deductionBCI (HIBCI ae) = case ae of {}
deductionBCI (HAppBCI (SLLeft sp) hf ha) =
    case deductionBCI hf of
        SomeHilbertBCI (Is ef) hf' ->
            case hilbertBCITerm ha of
                Is ea -> case splitEmptyLeftBCI sp of
                    MkEmptySplit ae spC ->
                        SomeHilbertBCI
                            (Is (HApp (HApp HC ef) (unshiftH Zero ea)))
                            (HAppBCI sp (HAppBCI spC (HCBCI ae) hf') (unshiftHilbertBCI ha))
deductionBCI (HAppBCI (SLRight sp) hf ha) =
    case deductionBCI ha of
        SomeHilbertBCI (Is ea) ha' ->
            case hilbertBCITerm hf of
                Is ef -> case splitEmptyLeftBCI sp of
                    MkEmptySplit ae spB ->
                        SomeHilbertBCI
                            (Is (HApp (HApp HB (unshiftH Zero ef)) ea))
                            (HAppBCI sp (HAppBCI spB (HBBCI ae) (unshiftHilbertBCI hf)) ha')

-- | Constructive affine Deduction Theorem (= typed @BCK@ bracket abstraction).
deductionBCK ::
    forall (g :: LinCtx) (a :: Form) (e :: HTerm) (b :: Form).
    LinShape g ->
    HilbertBCK (Just a : g) e b ->
    SomeHilbertBCK g (FArr a b)
deductionBCK sh (HVarBCK AVHere) = SomeHilbertBCK (Is (HApp (HApp HC HK) HK)) (hIBCK sh)
deductionBCK sh (HVarBCK (AVThere av)) = case affineVarIs av of
    Is x -> case mkEmptySplitShape sh of
        MkEmptySplit _ sp -> SomeHilbertBCK (Is (HApp HK (HVar x))) (HAppBCK sp HKBCK (HVarBCK av))
deductionBCK sh HBBCK = case mkEmptySplitShape sh of
    MkEmptySplit _ sp -> SomeHilbertBCK (Is (HApp HK HB)) (HAppBCK sp HKBCK HBBCK)
deductionBCK sh HCBCK = case mkEmptySplitShape sh of
    MkEmptySplit _ sp -> SomeHilbertBCK (Is (HApp HK HC)) (HAppBCK sp HKBCK HCBCK)
deductionBCK sh HKBCK = case mkEmptySplitShape sh of
    MkEmptySplit _ sp -> SomeHilbertBCK (Is (HApp HK HK)) (HAppBCK sp HKBCK HKBCK)
deductionBCK sh (HAppBCK (SLLeft sp) hf ha) =
    case splitShape sh sp of
        (sh1, _) -> case deductionBCK sh1 hf of
            SomeHilbertBCK (Is ef) hf' ->
                case hilbertBCKTerm ha of
                    Is ea -> case splitEmptyLeftBCI sp of
                        MkEmptySplit _ spC ->
                            SomeHilbertBCK
                                (Is (HApp (HApp HC ef) (unshiftH Zero ea)))
                                (HAppBCK sp (HAppBCK spC HCBCK hf') (unshiftHilbertBCK ha))
deductionBCK sh (HAppBCK (SLRight sp) hf ha) =
    case splitShape sh sp of
        (_, sh2) -> case deductionBCK sh2 ha of
            SomeHilbertBCK (Is ea) ha' ->
                case hilbertBCKTerm hf of
                    Is ef -> case splitEmptyLeftBCI sp of
                        MkEmptySplit _ spB ->
                            SomeHilbertBCK
                                (Is (HApp (HApp HB (unshiftH Zero ef)) ea))
                                (HAppBCK sp (HAppBCK spB HBBCK (unshiftHilbertBCK hf)) ha')

-- | Drop a consumed head slot @Nothing@ from a relevant Hilbert derivation.
unshiftHilbertBCIW ::
    forall (g :: LinCtx) (e :: HTerm) (a :: Form).
    HilbertBCIW (Nothing : g) e a ->
    HilbertBCIW g (unshiftH Zero e) a
unshiftHilbertBCIW (HVarBCIW (SVThere sv)) = HVarBCIW sv
unshiftHilbertBCIW (HBBCIW (AECons ae)) = HBBCIW ae
unshiftHilbertBCIW (HCBCIW (AECons ae)) = HCBCIW ae
unshiftHilbertBCIW (HIBCIW (AECons ae)) = HIBCIW ae
unshiftHilbertBCIW (HWBCIW (AECons ae)) = HWBCIW ae
unshiftHilbertBCIW (HAppBCIW (SRNone sp) hf ha) =
    HAppBCIW sp (unshiftHilbertBCIW hf) (unshiftHilbertBCIW ha)

-- | Self-split of an all-empty context under 'SplitRel'.
emptySelfSplitRel :: forall (g :: LinCtx). AllEmpty g -> SplitRel g g g
emptySelfSplitRel AENil = SRNil
emptySelfSplitRel (AECons ae) = SRNone (emptySelfSplitRel ae)

-- | Build an empty-left relevant split for the left branch of @SplitRel g g1 g2@.
splitEmptyLeftRel ::
    forall (g :: LinCtx) (g1 :: LinCtx) (g2 :: LinCtx).
    SplitRel g g1 g2 ->
    EmptySplitRel g1
splitEmptyLeftRel SRNil = MkEmptySplitRel AENil SRNil
splitEmptyLeftRel (SRNone sp) = case splitEmptyLeftRel sp of
    MkEmptySplitRel ae sp' -> MkEmptySplitRel (AECons ae) (SRNone sp')
splitEmptyLeftRel (SRLeft sp) = case splitEmptyLeftRel sp of
    MkEmptySplitRel ae sp' -> MkEmptySplitRel (AECons ae) (SRRight sp')
splitEmptyLeftRel (SRRight sp) = case splitEmptyLeftRel sp of
    MkEmptySplitRel ae sp' -> MkEmptySplitRel (AECons ae) (SRNone sp')
splitEmptyLeftRel (SRBoth sp) = case splitEmptyLeftRel sp of
    MkEmptySplitRel ae sp' -> MkEmptySplitRel (AECons ae) (SRRight sp')

-- | Build an empty-left relevant split for the full context @g@ of @SplitRel g g1 g2@.
splitEmptyFullRel ::
    forall (g :: LinCtx) (g1 :: LinCtx) (g2 :: LinCtx).
    SplitRel g g1 g2 ->
    EmptySplitRel g
splitEmptyFullRel SRNil = MkEmptySplitRel AENil SRNil
splitEmptyFullRel (SRNone sp) = case splitEmptyFullRel sp of
    MkEmptySplitRel ae sp' -> MkEmptySplitRel (AECons ae) (SRNone sp')
splitEmptyFullRel (SRLeft sp) = case splitEmptyFullRel sp of
    MkEmptySplitRel ae sp' -> MkEmptySplitRel (AECons ae) (SRRight sp')
splitEmptyFullRel (SRRight sp) = case splitEmptyFullRel sp of
    MkEmptySplitRel ae sp' -> MkEmptySplitRel (AECons ae) (SRRight sp')
splitEmptyFullRel (SRBoth sp) = case splitEmptyFullRel sp of
    MkEmptySplitRel ae sp' -> MkEmptySplitRel (AECons ae) (SRRight sp')

-- | Recover the runtime 'HTerm' index of a relevant Hilbert derivation.
hilbertBCIWTerm :: forall (g :: LinCtx) (e :: HTerm) (a :: Form). HilbertBCIW g e a -> Is e
hilbertBCIWTerm (HVarBCIW sv) = case singleVarIs sv of Is x -> Is (HVar x)
hilbertBCIWTerm (HBBCIW _) = Is HB
hilbertBCIWTerm (HCBCIW _) = Is HC
hilbertBCIWTerm (HIBCIW _) = Is HI
hilbertBCIWTerm (HWBCIW _) = Is HW
hilbertBCIWTerm (HAppBCIW _ d1 d2) = case hilbertBCIWTerm d1 of
    Is e1 -> case hilbertBCIWTerm d2 of
        Is e2 -> Is (HApp e1 e2)

-- | Constructive relevant Deduction Theorem (= typed @BCIW@ bracket abstraction, zero @K@ weakening).
deductionBCIW ::
    forall (g :: LinCtx) (a :: Form) (e :: HTerm) (b :: Form).
    HilbertBCIW (Just a : g) e b ->
    SomeHilbertBCIW g (FArr a b)
deductionBCIW (HVarBCIW (SVHere ae)) = SomeHilbertBCIW (Is HI) (HIBCIW ae)
deductionBCIW (HBBCIW ae) = case ae of {}
deductionBCIW (HCBCIW ae) = case ae of {}
deductionBCIW (HIBCIW ae) = case ae of {}
deductionBCIW (HWBCIW ae) = case ae of {}
deductionBCIW (HAppBCIW (SRLeft sp) hf ha) =
    case deductionBCIW hf of
        SomeHilbertBCIW (Is ef) hf' ->
            case hilbertBCIWTerm ha of
                Is ea -> case splitEmptyLeftRel sp of
                    MkEmptySplitRel ae spC ->
                        SomeHilbertBCIW
                            (Is (HApp (HApp HC ef) (unshiftH Zero ea)))
                            (HAppBCIW sp (HAppBCIW spC (HCBCIW ae) hf') (unshiftHilbertBCIW ha))
deductionBCIW (HAppBCIW (SRRight sp) hf ha) =
    case deductionBCIW ha of
        SomeHilbertBCIW (Is ea) ha' ->
            case hilbertBCIWTerm hf of
                Is ef -> case splitEmptyLeftRel sp of
                    MkEmptySplitRel ae spB ->
                        SomeHilbertBCIW
                            (Is (HApp (HApp HB (unshiftH Zero ef)) ea))
                            (HAppBCIW sp (HAppBCIW spB (HBBCIW ae) (unshiftHilbertBCIW hf)) ha')
deductionBCIW (HAppBCIW (SRBoth sp) hf ha) =
    case deductionBCIW hf of
        SomeHilbertBCIW (Is ef) hf' ->
            case deductionBCIW ha of
                SomeHilbertBCIW (Is ea) ha' ->
                    case splitEmptyLeftRel sp of
                        MkEmptySplitRel ae1 sp1 ->
                            case splitEmptyFullRel sp of
                                MkEmptySplitRel aeG spG ->
                                    let sp0 = emptySelfSplitRel ae1
                                        bbHf = HAppBCIW sp1 (HAppBCIW sp0 (HBBCIW ae1) (HBBCIW ae1)) hf'
                                        cBbHf = HAppBCIW sp1 (HCBCIW ae1) bbHf
                                        applied = HAppBCIW sp cBbHf ha'
                                     in SomeHilbertBCIW
                                            (Is (HApp HW (HApp (HApp HC (HApp (HApp HB HB) ef)) ea)))
                                            (HAppBCIW spG (HWBCIW aeG) applied)

-- | Compile relevant natural deduction (@\lambda I@) to a typed @BCIW@ Hilbert proof.
ndToHilbertBCIW ::
    forall (g :: LinCtx) (t :: PTerm) (a :: Form).
    HasNDBCIW g t a ->
    SomeHilbertBCIW g a
ndToHilbertBCIW (NDVarBCIW sv) = case singleVarIs sv of
    Is x -> SomeHilbertBCIW (Is (HVar x)) (HVarBCIW sv)
ndToHilbertBCIW (NDLamBCIW db) = case ndToHilbertBCIW db of
    SomeHilbertBCIW _ hb -> deductionBCIW hb
ndToHilbertBCIW (NDAppBCIW sp df da) = case ndToHilbertBCIW df of
    SomeHilbertBCIW (Is ef) hf -> case ndToHilbertBCIW da of
        SomeHilbertBCIW (Is ea) ha -> SomeHilbertBCIW (Is (HApp ef ea)) (HAppBCIW sp hf ha)

-- | Constructive intuitionistic Deduction Theorem (= typed @SK@ bracket abstraction).
deductionSK ::
    forall (g :: IntCtx) (a :: Form) (e :: HTerm) (b :: Form).
    HilbertSK (a : g) e b ->
    SomeHilbertSK g (FArr a b)
deductionSK (HVarSK LIHere) = SomeHilbertSK (Is (HApp (HApp HS HK) HK)) hISK
deductionSK (HVarSK (LIThere li)) = case lookupIntIs li of
    Is x -> SomeHilbertSK (Is (HApp HK (HVar x))) (HAppSK HKSK (HVarSK li))
deductionSK HSSK = SomeHilbertSK (Is (HApp HK HS)) (HAppSK HKSK HSSK)
deductionSK HKSK = SomeHilbertSK (Is (HApp HK HK)) (HAppSK HKSK HKSK)
deductionSK (HAppSK hf ha) =
    case deductionSK hf of
        SomeHilbertSK (Is ef) hf' ->
            case deductionSK ha of
                SomeHilbertSK (Is ea) ha' ->
                    SomeHilbertSK (Is (HApp (HApp HS ef) ea)) (HAppSK (HAppSK HSSK hf') ha')

-- | Compile linear natural deduction to a typed @BCI@ Hilbert proof.
ndToHilbertBCI ::
    forall (g :: LinCtx) (t :: PTerm) (a :: Form).
    HasNDBCI g t a ->
    SomeHilbertBCI g a
ndToHilbertBCI (NDVarBCI sv) = case singleVarIs sv of
    Is x -> SomeHilbertBCI (Is (HVar x)) (HVarBCI sv)
ndToHilbertBCI (NDLamBCI db) = case ndToHilbertBCI db of
    SomeHilbertBCI _ hb -> deductionBCI hb
ndToHilbertBCI (NDAppBCI sp df da) = case ndToHilbertBCI df of
    SomeHilbertBCI (Is ef) hf -> case ndToHilbertBCI da of
        SomeHilbertBCI (Is ea) ha -> SomeHilbertBCI (Is (HApp ef ea)) (HAppBCI sp hf ha)

-- | Compile affine natural deduction to a typed @BCK@ Hilbert proof.
ndToHilbertBCK ::
    forall (g :: LinCtx) (t :: PTerm) (a :: Form).
    LinShape g ->
    HasNDBCK g t a ->
    SomeHilbertBCK g a
ndToHilbertBCK _ (NDVarBCK av) = case affineVarIs av of
    Is x -> SomeHilbertBCK (Is (HVar x)) (HVarBCK av)
ndToHilbertBCK sh (NDLamBCK db) = case ndToHilbertBCK (LSJust sh) db of
    SomeHilbertBCK _ hb -> deductionBCK sh hb
ndToHilbertBCK sh (NDAppBCK sp df da) =
    case splitShape sh sp of
        (sh1, sh2) -> case ndToHilbertBCK sh1 df of
            SomeHilbertBCK (Is ef) hf -> case ndToHilbertBCK sh2 da of
                SomeHilbertBCK (Is ea) ha -> SomeHilbertBCK (Is (HApp ef ea)) (HAppBCK sp hf ha)

-- | Compile intuitionistic natural deduction to a typed @SK@ Hilbert proof.
ndToHilbertSK ::
    forall (g :: IntCtx) (t :: PTerm) (a :: Form).
    HasNDSK g t a ->
    SomeHilbertSK g a
ndToHilbertSK (NDVarSK li) = case lookupIntIs li of
    Is x -> SomeHilbertSK (Is (HVar x)) (HVarSK li)
ndToHilbertSK (NDLamSK db) = case ndToHilbertSK db of
    SomeHilbertSK _ hb -> deductionSK hb
ndToHilbertSK (NDAppSK df da) = case ndToHilbertSK df of
    SomeHilbertSK (Is ef) hf -> case ndToHilbertSK da of
        SomeHilbertSK (Is ea) ha -> SomeHilbertSK (Is (HApp ef ea)) (HAppSK hf ha)

--------------------------------------------------------------------------------
-- Part 4: Converse Hilbert-to-ND soundness and tier embeddings
--------------------------------------------------------------------------------

-- | Construct a self-split of an all-empty linear context.
emptySelfSplit :: forall (g :: LinCtx). AllEmpty g -> SplitLin g g g
emptySelfSplit AENil = SLNil
emptySelfSplit (AECons ae) = SLNone (emptySelfSplit ae)

-- | Converse translation: every linear @BCI@ Hilbert proof gives a linear ND term.
hilbertToNDBCI ::
    forall (g :: LinCtx) (e :: HTerm) (a :: Form).
    HilbertBCI g e a ->
    HasNDBCI g (htermToPTerm e) a
hilbertToNDBCI (HVarBCI sv) = NDVarBCI sv
hilbertToNDBCI (HIBCI ae) = NDLamBCI (NDVarBCI (SVHere ae))
hilbertToNDBCI (HBBCI ae) =
    let sp0 = emptySelfSplit ae
     in NDLamBCI
            ( NDLamBCI
                ( NDLamBCI
                    ( NDAppBCI
                        (SLRight (SLRight (SLLeft sp0)))
                        (NDVarBCI (SVThere (SVThere (SVHere ae))))
                        ( NDAppBCI
                            (SLRight (SLLeft (SLNone sp0)))
                            (NDVarBCI (SVThere (SVHere (AECons ae))))
                            (NDVarBCI (SVHere (AECons (AECons ae))))
                        )
                    )
                )
            )
hilbertToNDBCI (HCBCI ae) =
    let sp0 = emptySelfSplit ae
     in NDLamBCI
            ( NDLamBCI
                ( NDLamBCI
                    ( NDAppBCI
                        (SLLeft (SLRight (SLLeft sp0)))
                        ( NDAppBCI
                            (SLRight (SLNone (SLLeft sp0)))
                            (NDVarBCI (SVThere (SVThere (SVHere ae))))
                            (NDVarBCI (SVHere (AECons (AECons ae))))
                        )
                        (NDVarBCI (SVThere (SVHere (AECons ae))))
                    )
                )
            )
hilbertToNDBCI (HAppBCI sp hf ha) = NDAppBCI sp (hilbertToNDBCI hf) (hilbertToNDBCI ha)

-- | Converse translation: every affine @BCK@ Hilbert proof gives an affine ND term.
hilbertToNDBCK ::
    forall (g :: LinCtx) (e :: HTerm) (a :: Form).
    LinShape g ->
    HilbertBCK g e a ->
    HasNDBCK g (htermToPTerm e) a
hilbertToNDBCK _ (HVarBCK av) = NDVarBCK av
hilbertToNDBCK _ HKBCK = NDLamBCK (NDLamBCK (NDVarBCK (AVThere AVHere)))
hilbertToNDBCK sh HBBCK = case mkEmptySplitShape sh of
    MkEmptySplit _ sp ->
        NDLamBCK
            ( NDLamBCK
                ( NDLamBCK
                    ( NDAppBCK
                        (SLRight (SLRight (SLLeft sp)))
                        (NDVarBCK (AVThere (AVThere AVHere)))
                        ( NDAppBCK
                            (SLRight (SLLeft (SLNone sp)))
                            (NDVarBCK (AVThere AVHere))
                            (NDVarBCK AVHere)
                        )
                    )
                )
            )
hilbertToNDBCK sh HCBCK = case mkEmptySplitShape sh of
    MkEmptySplit ae sp ->
        let sp0 = emptySelfSplit ae
         in NDLamBCK
                ( NDLamBCK
                    ( NDLamBCK
                        ( NDAppBCK
                            (SLLeft (SLRight (SLLeft sp)))
                            ( NDAppBCK
                                (SLRight (SLNone (SLLeft sp0)))
                                (NDVarBCK (AVThere (AVThere AVHere)))
                                (NDVarBCK AVHere)
                            )
                            (NDVarBCK (AVThere AVHere))
                        )
                    )
                )
hilbertToNDBCK sh (HAppBCK sp hf ha) = case splitShape sh sp of
    (sh1, sh2) -> NDAppBCK sp (hilbertToNDBCK sh1 hf) (hilbertToNDBCK sh2 ha)

-- | Converse translation: every relevant @BCIW@ Hilbert proof gives a relevant ND (@\lambda I@) term.
hilbertToNDBCIW ::
    forall (g :: LinCtx) (e :: HTerm) (a :: Form).
    HilbertBCIW g e a ->
    HasNDBCIW g (htermToPTerm e) a
hilbertToNDBCIW (HVarBCIW sv) = NDVarBCIW sv
hilbertToNDBCIW (HIBCIW ae) = NDLamBCIW (NDVarBCIW (SVHere ae))
hilbertToNDBCIW (HBBCIW ae) =
    let sp0 = emptySelfSplitRel ae
     in NDLamBCIW
            ( NDLamBCIW
                ( NDLamBCIW
                    ( NDAppBCIW
                        (SRRight (SRRight (SRLeft sp0)))
                        (NDVarBCIW (SVThere (SVThere (SVHere ae))))
                        ( NDAppBCIW
                            (SRRight (SRLeft (SRNone sp0)))
                            (NDVarBCIW (SVThere (SVHere (AECons ae))))
                            (NDVarBCIW (SVHere (AECons (AECons ae))))
                        )
                    )
                )
            )
hilbertToNDBCIW (HCBCIW ae) =
    let sp0 = emptySelfSplitRel ae
     in NDLamBCIW
            ( NDLamBCIW
                ( NDLamBCIW
                    ( NDAppBCIW
                        (SRLeft (SRRight (SRLeft sp0)))
                        ( NDAppBCIW
                            (SRRight (SRNone (SRLeft sp0)))
                            (NDVarBCIW (SVThere (SVThere (SVHere ae))))
                            (NDVarBCIW (SVHere (AECons (AECons ae))))
                        )
                        (NDVarBCIW (SVThere (SVHere (AECons ae))))
                    )
                )
            )
hilbertToNDBCIW (HWBCIW ae) =
    let sp0 = emptySelfSplitRel ae
     in NDLamBCIW
            ( NDLamBCIW
                ( NDAppBCIW
                    (SRBoth (SRLeft sp0))
                    ( NDAppBCIW
                        (SRRight (SRLeft sp0))
                        (NDVarBCIW (SVThere (SVHere ae)))
                        (NDVarBCIW (SVHere (AECons ae)))
                    )
                    (NDVarBCIW (SVHere (AECons ae)))
                )
            )
hilbertToNDBCIW (HAppBCIW sp hf ha) = NDAppBCIW sp (hilbertToNDBCIW hf) (hilbertToNDBCIW ha)

-- | Converse translation: every intuitionistic @SK@ Hilbert proof gives an intuitionistic ND term.
hilbertToNDSK ::
    forall (g :: IntCtx) (e :: HTerm) (a :: Form).
    HilbertSK g e a ->
    HasNDSK g (htermToPTerm e) a
hilbertToNDSK (HVarSK li) = NDVarSK li
hilbertToNDSK HKSK = NDLamSK (NDLamSK (NDVarSK (LIThere LIHere)))
hilbertToNDSK HSSK =
    NDLamSK
        ( NDLamSK
            ( NDLamSK
                ( NDAppSK
                    (NDAppSK (NDVarSK (LIThere (LIThere LIHere))) (NDVarSK LIHere))
                    (NDAppSK (NDVarSK (LIThere LIHere)) (NDVarSK LIHere))
                )
            )
        )
hilbertToNDSK (HAppSK hf ha) = NDAppSK (hilbertToNDSK hf) (hilbertToNDSK ha)

-- | Every closed linear @BCI@ theorem is a closed affine @BCK@ theorem.
bciToBCK :: forall (e :: HTerm) (a :: Form). HilbertBCI [] e a -> SomeHilbertBCK [] a
bciToBCK (HVarBCI sv) = case sv of {}
bciToBCK (HBBCI AENil) = SomeHilbertBCK (Is HB) HBBCK
bciToBCK (HCBCI AENil) = SomeHilbertBCK (Is HC) HCBCK
bciToBCK (HIBCI AENil) = SomeHilbertBCK (Is (HApp (HApp HC HK) HK)) (hIBCK LSNil)
bciToBCK (HAppBCI SLNil hf ha) = case bciToBCK hf of
    SomeHilbertBCK (Is ef) hf' -> case bciToBCK ha of
        SomeHilbertBCK (Is ea) ha' -> SomeHilbertBCK (Is (HApp ef ea)) (HAppBCK SLNil hf' ha')

-- | Every closed linear @BCI@ theorem is a closed relevant @BCIW@ theorem.
bciToBCIW :: forall (e :: HTerm) (a :: Form). HilbertBCI [] e a -> HilbertBCIW [] e a
bciToBCIW (HVarBCI sv) = case sv of {}
bciToBCIW (HBBCI AENil) = HBBCIW AENil
bciToBCIW (HCBCI AENil) = HCBCIW AENil
bciToBCIW (HIBCI AENil) = HIBCIW AENil
bciToBCIW (HAppBCI SLNil hf ha) = HAppBCIW SRNil (bciToBCIW hf) (bciToBCIW ha)

-- | Every closed affine @BCK@ theorem is a closed intuitionistic @SK@ theorem.
bckToSK :: forall (e :: HTerm) (a :: Form). HilbertBCK [] e a -> SomeHilbertSK [] a
bckToSK (HVarBCK av) = case av of {}
bckToSK HBBCK = SomeHilbertSK (Is (HApp (HApp HS (HApp HK HS)) HK)) hBSK
bckToSK HCBCK = SomeHilbertSK (Is (HApp (HApp HS (HApp (HApp (HApp (HApp HS (HApp HK HS)) HK) (HApp (HApp HS (HApp HK HS)) HK)) HS)) (HApp HK HK))) hCSK
bckToSK HKBCK = SomeHilbertSK (Is HK) HKSK
bckToSK (HAppBCK SLNil hf ha) = case bckToSK hf of
    SomeHilbertSK (Is ef) hf' -> case bckToSK ha of
        SomeHilbertSK (Is ea) ha' -> SomeHilbertSK (Is (HApp ef ea)) (HAppSK hf' ha')

-- | Every closed relevant @BCIW@ theorem is a closed intuitionistic @SK@ theorem.
bciwToSK :: forall (e :: HTerm) (a :: Form). HilbertBCIW [] e a -> SomeHilbertSK [] a
bciwToSK (HVarBCIW sv) = case sv of {}
bciwToSK (HBBCIW AENil) = SomeHilbertSK (Is (HApp (HApp HS (HApp HK HS)) HK)) hBSK
bciwToSK (HCBCIW AENil) = SomeHilbertSK (Is (HApp (HApp HS (HApp (HApp (HApp (HApp HS (HApp HK HS)) HK) (HApp (HApp HS (HApp HK HS)) HK)) HS)) (HApp HK HK))) hCSK
bciwToSK (HIBCIW AENil) = SomeHilbertSK (Is (HApp (HApp HS HK) HK)) hISK
bciwToSK (HWBCIW AENil) = SomeHilbertSK (Is (HApp (HApp HS HS) (HApp HK (HApp (HApp HS HK) HK)))) hWSK
bciwToSK (HAppBCIW SRNil hf ha) = case bciwToSK hf of
    SomeHilbertSK (Is ef) hf' -> case bciwToSK ha of
        SomeHilbertSK (Is ea) ha' -> SomeHilbertSK (Is (HApp ef ea)) (HAppSK hf' ha')

--------------------------------------------------------------------------------
-- Part 5: Sound erasure into Data.Combinator.Elimination.Dependent.InBasis
--------------------------------------------------------------------------------

-- | Every @BCI@ Hilbert proof term erases into @BasisBCI = {B, C, I}@.
eraseHilbertBCI ::
    forall (g :: LinCtx) (e :: HTerm) (a :: Form).
    HilbertBCI g e a ->
    InBasis BasisBCI (eraseHTerm e)
eraseHilbertBCI (HVarBCI _) = IBVar
eraseHilbertBCI (HBBCI _) = IBComb MemHere
eraseHilbertBCI (HCBCI _) = IBComb (MemThere MemHere)
eraseHilbertBCI (HIBCI _) = IBComb (MemThere (MemThere MemHere))
eraseHilbertBCI (HAppBCI _ hf ha) = IBApp (eraseHilbertBCI hf) (eraseHilbertBCI ha)

-- | Every @BCK@ Hilbert proof term erases into @BasisBCK = {B, C, K}@.
eraseHilbertBCK ::
    forall (g :: LinCtx) (e :: HTerm) (a :: Form).
    HilbertBCK g e a ->
    InBasis BasisBCK (eraseHTerm e)
eraseHilbertBCK (HVarBCK _) = IBVar
eraseHilbertBCK HBBCK = IBComb MemHere
eraseHilbertBCK HCBCK = IBComb (MemThere MemHere)
eraseHilbertBCK HKBCK = IBComb (MemThere (MemThere MemHere))
eraseHilbertBCK (HAppBCK _ hf ha) = IBApp (eraseHilbertBCK hf) (eraseHilbertBCK ha)

-- | Every @BCIW@ Hilbert proof term erases into @BasisBCIW = {B, C, I, S}@ (with @W -> C S I@).
eraseHilbertBCIW ::
    forall (g :: LinCtx) (e :: HTerm) (a :: Form).
    HilbertBCIW g e a ->
    InBasis BasisBCIW (eraseHTerm e)
eraseHilbertBCIW (HVarBCIW _) = IBVar
eraseHilbertBCIW (HBBCIW _) = IBComb MemHere
eraseHilbertBCIW (HCBCIW _) = IBComb (MemThere MemHere)
eraseHilbertBCIW (HIBCIW _) = IBComb (MemThere (MemThere MemHere))
eraseHilbertBCIW (HWBCIW _) =
    IBApp
        (IBApp (IBComb (MemThere MemHere)) (IBComb (MemThere (MemThere (MemThere MemHere)))))
        (IBComb (MemThere (MemThere MemHere)))
eraseHilbertBCIW (HAppBCIW _ hf ha) = IBApp (eraseHilbertBCIW hf) (eraseHilbertBCIW ha)

-- | Every @SK@ Hilbert proof term erases directly into @BasisSK = {S, K}@.
eraseHilbertSK ::
    forall (g :: IntCtx) (e :: HTerm) (a :: Form).
    HilbertSK g e a ->
    InBasis BasisSK (eraseHTerm e)
eraseHilbertSK (HVarSK _) = IBVar
eraseHilbertSK HSSK = IBComb MemHere
eraseHilbertSK HKSK = IBComb (MemThere MemHere)
eraseHilbertSK (HAppSK hf ha) = IBApp (eraseHilbertSK hf) (eraseHilbertSK ha)

--------------------------------------------------------------------------------
-- Part 6: Substitution and atom-shifting admissibility
--------------------------------------------------------------------------------

-- | Substitution admissibility in closed linear @BCI@ Hilbert calculus.
substHilbertBCI ::
    forall (e :: HTerm) (a :: Form).
    foreach (s :: FSubst) ->
    HilbertBCI [] e a ->
    HilbertBCI [] e (applyFSubst s a)
substHilbertBCI _ (HVarBCI sv) = case sv of {}
substHilbertBCI _ (HBBCI AENil) = HBBCI AENil
substHilbertBCI _ (HCBCI AENil) = HCBCI AENil
substHilbertBCI _ (HIBCI AENil) = HIBCI AENil
substHilbertBCI s (HAppBCI SLNil hf ha) =
    HAppBCI SLNil (substHilbertBCI s hf) (substHilbertBCI s ha)

-- | Substitution admissibility in closed affine @BCK@ Hilbert calculus.
substHilbertBCK ::
    forall (e :: HTerm) (a :: Form).
    foreach (s :: FSubst) ->
    HilbertBCK [] e a ->
    HilbertBCK [] e (applyFSubst s a)
substHilbertBCK _ (HVarBCK av) = case av of {}
substHilbertBCK _ HBBCK = HBBCK
substHilbertBCK _ HCBCK = HCBCK
substHilbertBCK _ HKBCK = HKBCK
substHilbertBCK s (HAppBCK SLNil hf ha) =
    HAppBCK SLNil (substHilbertBCK s hf) (substHilbertBCK s ha)

-- | Substitution admissibility in closed relevant @BCIW@ Hilbert calculus.
substHilbertBCIW ::
    forall (e :: HTerm) (a :: Form).
    foreach (s :: FSubst) ->
    HilbertBCIW [] e a ->
    HilbertBCIW [] e (applyFSubst s a)
substHilbertBCIW _ (HVarBCIW sv) = case sv of {}
substHilbertBCIW _ (HBBCIW AENil) = HBBCIW AENil
substHilbertBCIW _ (HCBCIW AENil) = HCBCIW AENil
substHilbertBCIW _ (HIBCIW AENil) = HIBCIW AENil
substHilbertBCIW _ (HWBCIW AENil) = HWBCIW AENil
substHilbertBCIW s (HAppBCIW SRNil hf ha) =
    HAppBCIW SRNil (substHilbertBCIW s hf) (substHilbertBCIW s ha)

-- | Substitution admissibility in closed intuitionistic @SK@ Hilbert calculus.
substHilbertSK ::
    forall (e :: HTerm) (a :: Form).
    foreach (s :: FSubst) ->
    HilbertSK [] e a ->
    HilbertSK [] e (applyFSubst s a)
substHilbertSK _ (HVarSK li) = case li of {}
substHilbertSK _ HSSK = HSSK
substHilbertSK _ HKSK = HKSK
substHilbertSK s (HAppSK hf ha) = HAppSK (substHilbertSK s hf) (substHilbertSK s ha)

-- | Uniform substitution admissibility across all four Hilbert tiers.
substHilbert ::
    forall (t :: Tier) (e :: HTerm) (a :: Form).
    foreach (s :: FSubst) ->
    Hilbert t e a ->
    Hilbert t e (applyFSubst s a)
substHilbert s (MkHilbertBCI h) = MkHilbertBCI (substHilbertBCI s h)
substHilbert s (MkHilbertBCK h) = MkHilbertBCK (substHilbertBCK s h)
substHilbert s (MkHilbertBCIW h) = MkHilbertBCIW (substHilbertBCIW s h)
substHilbert s (MkHilbertSK h) = MkHilbertSK (substHilbertSK s h)

-- | Atom-shifting admissibility in closed @BCI@.
shiftHilbertBCI ::
    forall (e :: HTerm) (a :: Form).
    foreach (k :: Nat) ->
    HilbertBCI [] e a ->
    HilbertBCI [] e (shiftForm k a)
shiftHilbertBCI _ (HVarBCI sv) = case sv of {}
shiftHilbertBCI _ (HBBCI AENil) = HBBCI AENil
shiftHilbertBCI _ (HCBCI AENil) = HCBCI AENil
shiftHilbertBCI _ (HIBCI AENil) = HIBCI AENil
shiftHilbertBCI k (HAppBCI SLNil hf ha) =
    HAppBCI SLNil (shiftHilbertBCI k hf) (shiftHilbertBCI k ha)

-- | Atom-shifting admissibility in closed @BCK@.
shiftHilbertBCK ::
    forall (e :: HTerm) (a :: Form).
    foreach (k :: Nat) ->
    HilbertBCK [] e a ->
    HilbertBCK [] e (shiftForm k a)
shiftHilbertBCK _ (HVarBCK av) = case av of {}
shiftHilbertBCK _ HBBCK = HBBCK
shiftHilbertBCK _ HCBCK = HCBCK
shiftHilbertBCK _ HKBCK = HKBCK
shiftHilbertBCK k (HAppBCK SLNil hf ha) =
    HAppBCK SLNil (shiftHilbertBCK k hf) (shiftHilbertBCK k ha)

-- | Atom-shifting admissibility in closed @BCIW@.
shiftHilbertBCIW ::
    forall (e :: HTerm) (a :: Form).
    foreach (k :: Nat) ->
    HilbertBCIW [] e a ->
    HilbertBCIW [] e (shiftForm k a)
shiftHilbertBCIW _ (HVarBCIW sv) = case sv of {}
shiftHilbertBCIW _ (HBBCIW AENil) = HBBCIW AENil
shiftHilbertBCIW _ (HCBCIW AENil) = HCBCIW AENil
shiftHilbertBCIW _ (HIBCIW AENil) = HIBCIW AENil
shiftHilbertBCIW _ (HWBCIW AENil) = HWBCIW AENil
shiftHilbertBCIW k (HAppBCIW SRNil hf ha) =
    HAppBCIW SRNil (shiftHilbertBCIW k hf) (shiftHilbertBCIW k ha)

-- | Atom-shifting admissibility in closed @SK@.
shiftHilbertSK ::
    forall (e :: HTerm) (a :: Form).
    foreach (k :: Nat) ->
    HilbertSK [] e a ->
    HilbertSK [] e (shiftForm k a)
shiftHilbertSK _ (HVarSK li) = case li of {}
shiftHilbertSK _ HSSK = HSSK
shiftHilbertSK _ HKSK = HKSK
shiftHilbertSK k (HAppSK hf ha) = HAppSK (shiftHilbertSK k hf) (shiftHilbertSK k ha)

-- | Uniform atom-shifting admissibility across all four Hilbert tiers.
shiftHilbert ::
    forall (t :: Tier) (e :: HTerm) (a :: Form).
    foreach (k :: Nat) ->
    Hilbert t e a ->
    Hilbert t e (shiftForm k a)
shiftHilbert k (MkHilbertBCI h) = MkHilbertBCI (shiftHilbertBCI k h)
shiftHilbert k (MkHilbertBCK h) = MkHilbertBCK (shiftHilbertBCK k h)
shiftHilbert k (MkHilbertBCIW h) = MkHilbertBCIW (shiftHilbertBCIW k h)
shiftHilbert k (MkHilbertSK h) = MkHilbertSK (shiftHilbertSK k h)
