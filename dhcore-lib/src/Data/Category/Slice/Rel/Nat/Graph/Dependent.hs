{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The relations of the slices over 'NatLECat': the triangle relation
('NatTri'), the graph of composition ('NatComp'), and the graphs of the
object maps of @f*@ ('PullRel'), @Σ_f@ ('SigmaRel') and @Π_f@ ('PiRel').

See Note [Slices as a positivity workaround] in
"Data.Category.Slice.Rel.Dependent".

See Note [Relations of the slices of naturals].
-}
module Data.Category.Slice.Rel.Nat.Graph.Dependent (
    NatTri (..),
    NatComp (..),
    NatIdRel (..),
    PullRel (..),
    SigmaRel (..),
    PiRel (..),
) where

import Data.Category.Adjunction.Dependent (NatLECat (..))
import Data.Category.Dependent (PreorderMor (..))
import Data.Category.Limits.Dependent (MinLeftLE)
import Data.Category.Slice.Rel.Dependent (SObj (..))
import Data.Category.Slice.Rel.Nat.Pullback.Dependent (NatCompTy)
import Data.Kind (Type)
import Data.Nat.Dependent (LTNat, Nat (..), minNat (..))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))

{- Note [Relations of the slices of naturals]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'NatLECat' is thin: two parallel morphisms are equal ('ThinEq' of
dependent-math relates them). Thus each triangle commutes, and
'NatTri' has no field.

The graph relations other than 'PiRel' have no fields. Each index of a
constructor gives the image at the type level:

  * 'NatComp': the composite of @g@ and @f@ is @'NatCompTy' g f@, the
    type-level composite of "Data.Category.Slice.Rel.Nat.Pullback.Dependent"
    (see Note [NatCompTy stands in for compNatLE] there).
  * 'NatIdRel': the identity at @a@ is @'MkNatLECat' a a 'PreId'@.
  * 'PullRel': @f*@ maps the object @q : b -> x@ to the first projection
    of the pullback of @f : y -> x@ and @q@, that is
    @'MinLeftLE' y b : 'minNat' y b -> y@ (see Note [Pullbacks of
    naturals by specifications] in
    "Data.Category.Slice.Rel.Nat.Pullback.Dependent").
  * 'SigmaRel': @Σ_f@ maps the object @p : a -> y@ to @f . p@.
  * 'PiRel': @Π_f@ maps the object @p : a -> y@ to the identity of @x@
    if @a = y@, and to @f . p@ if @a < y@. The field of each constructor
    holds the proof of its case (see Note [Dependent products of the
    slices of naturals] in "Data.Category.Slice.Rel.Nat.Pi.Dependent").

An index matches the object as @'MkSObj' ea ep@ and takes the domain and
the arrow from the kinds of @ea@ and @ep@. It does not match the
'Reveal' inside, so it applies to each object.
-}

-- | The triangle relation of the slice over @x@. See Note [Relations of the slices of naturals].
type NatTri :: forall (x :: Nat) -> forall (a :: Nat) (b :: Nat). NatLECat a x -> NatLECat b x -> NatLECat a b -> Type
data NatTri x p q m where
    MkNatTri ::
        forall (x :: Nat) (a :: Nat) (b :: Nat) (p :: NatLECat a x) (q :: NatLECat b x) (m :: NatLECat a b).
        NatTri x p q m

-- | The graph of 'NatCompTy'. See Note [Relations of the slices of naturals].
type NatComp :: forall (a :: Nat) (b :: Nat) (c :: Nat). NatLECat b c -> NatLECat a b -> NatLECat a c -> Type
data NatComp g f h where
    MkNatComp ::
        forall (a :: Nat) (b :: Nat) (c :: Nat) (g :: NatLECat b c) (f :: NatLECat a b).
        NatComp g f (NatCompTy g f)

-- | The identities of 'NatLECat'. See Note [Relations of the slices of naturals].
type NatIdRel :: forall (a :: Nat). NatLECat a a -> Type
data NatIdRel i where
    MkNatIdRel :: forall (a :: Nat). NatIdRel (MkNatLECat a a PreId)

-- | The graph of the object map of @f*@. See Note [Relations of the slices of naturals].
type PullRel :: forall {y :: Nat} {x :: Nat}. NatLECat y x -> SObj NatLECat x -> SObj NatLECat y -> Type
data PullRel f t u where
    MkPullRel ::
        forall
            (y :: Nat)
            (x :: Nat)
            (f :: NatLECat y x)
            (b :: Nat)
            (q :: NatLECat b x)
            (eb :: Inspect b)
            (eq :: Inspect q).
        PullRel
            f
            (MkSObj eb eq)
            (MkSObj (Reveal (minNat y b) Refl) (Reveal (MkNatLECat (minNat y b) y (PreStep (MinLeftLE y b))) Refl))

-- | The graph of the object map of @Σ_f@. See Note [Relations of the slices of naturals].
type SigmaRel :: forall {y :: Nat} {x :: Nat}. NatLECat y x -> SObj NatLECat y -> SObj NatLECat x -> Type
data SigmaRel f s t where
    MkSigmaRel ::
        forall
            (y :: Nat)
            (x :: Nat)
            (f :: NatLECat y x)
            (a :: Nat)
            (p :: NatLECat a y)
            (ea :: Inspect a)
            (ep :: Inspect p).
        SigmaRel f (MkSObj ea ep) (MkSObj ea (Reveal (NatCompTy f p) Refl))

-- | The graph of the object map of @Π_f@. See Note [Relations of the slices of naturals].
type PiRel :: forall {y :: Nat} {x :: Nat}. NatLECat y x -> SObj NatLECat y -> SObj NatLECat x -> Type
data PiRel f s t where
    MkPiTop ::
        forall
            (y :: Nat)
            (x :: Nat)
            (f :: NatLECat y x)
            (a :: Nat)
            (p :: NatLECat a y)
            (ea :: Inspect a)
            (ep :: Inspect p).
        a :~: y ->
        PiRel f (MkSObj ea ep) (MkSObj (Reveal x Refl) (Reveal (MkNatLECat x x PreId) Refl))
    MkPiBelow ::
        forall
            (y :: Nat)
            (x :: Nat)
            (f :: NatLECat y x)
            (a :: Nat)
            (p :: NatLECat a y)
            (ea :: Inspect a)
            (ep :: Inspect p).
        LTNat a y ->
        PiRel f (MkSObj ea ep) (MkSObj ea (Reveal (NatCompTy f p) Refl))
