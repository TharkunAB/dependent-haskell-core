{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The adjunction @Σ_f ⊣ f*@ between the slices over @y@ and over @x@
('SliceAdj'), for an arrow @f : y -> x@.

See Note [Slices as a positivity workaround] in
"Data.Category.Slice.Rel.Dependent".

See Note [Slice adjunctions by unit and counit].
-}
module Data.Category.Slice.Rel.Adjunction.Dependent (
    SliceAdj (..),
) where

import Data.Category.Slice.Rel.Dependent (SHom (..), SObj (..))
import Data.Category.Slice.Rel.Functor.Dependent (SliceFunctor (..))
import Data.Kind (Type)

{- Note [Slice adjunctions by unit and counit]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'SliceAdj' has the form of @CombAdjunction@ in
"Data.Algebra.Combinatory.Morphism.Dependent": two functors, a unit and
a counit. For an arrow @f : y -> x@, the left adjoint @Σ_f@ maps the
slice over @y@ to the slice over @x@ (by composition with @f@), and the
right adjoint @f*@ maps back (by pullback along @f@). The graph
relations @sigR@ and @pullR@ are their object maps (see Note [Slice
functors by graph relations] in "Data.Category.Slice.Rel.Functor.Dependent").

  * The unit gives a slice morphism from @s@ to @f* (Σ_f s)@.
  * The counit gives a slice morphism from @Σ_f (f* t)@ to @t@.

Each takes its object as a retained argument, because a morphism of the
unit or the counit is built from the arrow of the object.

'SliceAdj' also holds @f* ⊣ Π_f@. There the left adjoint is @f*@ from
the slice over @x@ to the slice over @y@: the parameter @sigR@ is the
graph of @f*@ and @pullR@ is the graph of @Π_f@ (see
"Data.Category.Slice.Rel.Nat.Pi.Dependent").

The probe at 'NatLECat' is thin, so the triangle identities hold for
each choice of morphisms. A category that is not thin also needs the
triangle identities as fields. They wait for the equality of slice
morphisms.
-}

{- | The adjunction @Σ_f ⊣ f*@: the functors @Σ_f@ (relation @sigR@) and
@f*@ (relation @pullR@), the unit and the counit.
See Note [Slice adjunctions by unit and counit].
-}
type SliceAdj ::
    forall {obj :: Type}.
    forall (hom :: obj -> obj -> Type) (x :: obj) (y :: obj) ->
    (forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type) ->
    (forall (a :: obj) (b :: obj). hom a y -> hom b y -> hom a b -> Type) ->
    (SObj hom y -> SObj hom x -> Type) ->
    (SObj hom x -> SObj hom y -> Type) ->
    Type
data SliceAdj hom x y triX triY sigR pullR where
    MkSliceAdj ::
        forall
            {obj :: Type}
            (hom :: obj -> obj -> Type)
            (x :: obj)
            (y :: obj)
            (triX :: forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type)
            (triY :: forall (a :: obj) (b :: obj). hom a y -> hom b y -> hom a b -> Type)
            (sigR :: SObj hom y -> SObj hom x -> Type)
            (pullR :: SObj hom x -> SObj hom y -> Type).
        SliceFunctor hom y x triY triX sigR ->
        SliceFunctor hom x y triX triY pullR ->
        ( forall {s' :: SObj hom x} {s'' :: SObj hom y}.
          foreach (s :: SObj hom y) ->
          sigR s s' ->
          pullR s' s'' ->
          SHom hom y triY s s''
        ) ->
        ( forall {t' :: SObj hom y} {t'' :: SObj hom x}.
          foreach (t :: SObj hom x) ->
          pullR t t' ->
          sigR t' t'' ->
          SHom hom x triX t'' t
        ) ->
        SliceAdj hom x y triX triY sigR pullR
