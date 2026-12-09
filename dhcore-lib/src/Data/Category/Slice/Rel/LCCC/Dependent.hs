{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | A record of the locally cartesian closed structure of a category
('SliceLCCC'): the slice categories, and for each arrow @f@ the
adjunctions @Σ_f ⊣ f*@ and @f* ⊣ Π_f@.

See Note [Slices as a positivity workaround] in
"Data.Category.Slice.Rel.Dependent".

See Note [The record of slices] and Note [Setoids wait for the record].
-}
module Data.Category.Slice.Rel.LCCC.Dependent (
    SliceLCCC (..),
) where

import Data.Category.Slice.Rel.Adjunction.Dependent (SliceAdj)
import Data.Category.Slice.Rel.Composite.Dependent (CatComp, TriComp)
import Data.Category.Slice.Rel.Dependent (SObj)
import Data.Category.Slice.Rel.Identity.Dependent (CatId, TriId)
import Data.Kind (Type)

{- Note [The record of slices]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A category with pullbacks is locally cartesian closed when each slice
is cartesian closed. Equivalently, for each arrow @f : y -> x@ the
pullback functor @f*@ has a right adjoint @Π_f@ (1lab,
@Cat.CartesianClosed.Locally@: @lcc→pullback⊣dependent-product@ and
@dependent-product→lcc@). @f*@ always has the left adjoint @Σ_f@.
'SliceLCCC' holds this form:

  * the composition and the identities of the base category
    ('CatComp', 'CatId'), and for each base object @x@ the laws of the
    triangle relation @tri x@ ('TriComp', 'TriId'): these give each
    slice category;
  * for each arrow @f@, the adjunction @Σ_f ⊣ f*@ and the adjunction
    @f* ⊣ Π_f@, as 'SliceAdj' values.

All parameters are relations, so the record is positive.

The triangle relation is a family over the base object, with a visible
quantifier (@forall (x :: obj) ->@), as 'NatTri' of
"Data.Category.Slice.Rel.Nat.Graph.Dependent". The graph relations of
@Σ_f@, @f*@ and @Π_f@ take the arrow @f@ as their first argument, as
'SigmaRel', 'PullRel' and 'PiRel'. One record thus holds all slices. We
use this form and not one record for each base object, because the
adjunctions along @f : y -> x@ relate the slices over @x@ and over @y@,
and need the triangle relation at both objects.

The record has no triangle identities and no laws of the functors, as
'SliceAdj' (see Note [Slice adjunctions by unit and counit] in
"Data.Category.Slice.Rel.Adjunction.Dependent"). In a thin category,
such as 'NatLECat', they hold for each choice of morphisms.
-}

{- Note [Setoids wait for the record]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
PLAN asks for an instance of the record for the setoids of
dependent-math (@SetoidHom@), or a recorded reason why the instance
waits. It waits for a construction:

  * dependent-math gives the setoids finite limits
    (@setoidHasFiniteLimits@: terminal object, products and equalizers,
    thus pullbacks) and exponentials (@setoidCCC@). It has no dependent
    product along a setoid morphism: no setoid of the sections of the
    fibres of @f@. Thus @Π_f@ is a new construction.
  * Unconfirmed: the fibres of @f@ form a family of setoids over the
    carrier @SCarrier x@, and their equivalence is the open family @SEq@
    at a variable index. A datatype field with an open family at a
    variable index is not positive (see Note [Slices as a positivity
    workaround] in "Data.Category.Slice.Rel.Dependent"). Thus @Π_f@ can
    also wait for positivity modulo instances.
  * @Σ_f ⊣ f*@ for setoids needs the pullbacks of
    @setoidHasFiniteLimits@ as specifications over retained arrows, as
    "Data.Category.Slice.Rel.Nat.Pullback.Dependent" gives them for
    'NatLECat'. This is work, not a limit of the compiler.

The retained objects and arrows are not the obstacle: the compiler
retains values of kind @Type@, and dependent-math retains arrows of
@SetoidHom@ (@foreach (m :: SetoidHom s t)@ in
"Data.Category.Topos.Dependent").

'natLCCC' in "Data.Category.Slice.Rel.Nat.LCCC.Dependent" is an
instance at 'NatLECat'. Each slice of 'NatLECat' is a finite chain, and a
finite chain is a Heyting algebra, so 'NatLECat' is locally cartesian
closed.
-}

{- | The locally cartesian closed structure of the category @hom@, as
slices with @Σ_f ⊣ f* ⊣ Π_f@ for each arrow @f@.
See Note [The record of slices].
-}
type SliceLCCC ::
    forall {obj :: Type}.
    forall (hom :: obj -> obj -> Type) ->
    (forall (x :: obj) -> forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type) ->
    (forall (a :: obj) (b :: obj) (c :: obj). hom b c -> hom a b -> hom a c -> Type) ->
    (forall (a :: obj). hom a a -> Type) ->
    (forall (y :: obj) (x :: obj). hom y x -> SObj hom y -> SObj hom x -> Type) ->
    (forall (y :: obj) (x :: obj). hom y x -> SObj hom x -> SObj hom y -> Type) ->
    (forall (y :: obj) (x :: obj). hom y x -> SObj hom y -> SObj hom x -> Type) ->
    Type
data SliceLCCC hom tri cr ir sigR pullR piR where
    MkSliceLCCC ::
        forall
            {obj :: Type}
            (hom :: obj -> obj -> Type)
            (tri :: forall (x :: obj) -> forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type)
            (cr :: forall (a :: obj) (b :: obj) (c :: obj). hom b c -> hom a b -> hom a c -> Type)
            (ir :: forall (a :: obj). hom a a -> Type)
            (sigR :: forall (y :: obj) (x :: obj). hom y x -> SObj hom y -> SObj hom x -> Type)
            (pullR :: forall (y :: obj) (x :: obj). hom y x -> SObj hom x -> SObj hom y -> Type)
            (piR :: forall (y :: obj) (x :: obj). hom y x -> SObj hom y -> SObj hom x -> Type).
        CatComp hom cr ->
        CatId hom ir ->
        (forall (x :: obj). TriComp hom x (tri x) cr) ->
        (forall (x :: obj). TriId hom x (tri x) ir) ->
        ( forall {y :: obj} {x :: obj}.
          foreach (f :: hom y x) ->
          SliceAdj hom x y (tri x) (tri y) (sigR f) (pullR f)
        ) ->
        ( forall {y :: obj} {x :: obj}.
          foreach (f :: hom y x) ->
          SliceAdj hom y x (tri y) (tri x) (pullR f) (piR f)
        ) ->
        SliceLCCC hom tri cr ir sigR pullR piR
