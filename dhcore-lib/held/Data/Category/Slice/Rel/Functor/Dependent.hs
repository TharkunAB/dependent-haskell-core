{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | A functor from the slice over @x@ to the slice over @y@
('SliceFunctor'), with its object map as a graph relation, and the
erased image of an object under a graph relation ('SImage').

HELD: this module is a probe of Slice 14c. Matti decides if the slice
library takes this design. It is not in @exposed-modules@.

See Note [Slice functors by graph relations].
-}
module Data.Category.Slice.Rel.Functor.Dependent (
    SImage (..),
    SliceFunctor (..),
) where

import Data.Category.Slice.Rel.Dependent (SHom (..), SObj (..))
import Data.Kind (Type)

{- Note [Slice functors by graph relations]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A functor between slices has an object map and a morphism map. A type
family cannot be a parameter, and a term function cannot be an unapplied
type argument (GHC-45510). Thus the object map is a graph relation
@rel s s'@, as the relation of an applicative morphism in 14b
("Data.Algebra.Combinatory.Morphism.Dependent"). 'SliceFunctor' holds:

  * the totality of @rel@: each retained object @s@ has an image @s'@
    with a proof of @rel s s'@, in 'SImage';
  * the morphism map: for related objects, a slice morphism from @s@ to
    @t@ gives a slice morphism from @s'@ to @t'@.

The morphism map takes the objects @s@ and @t@ as retained arguments.
An object is an erased index of 'SHom', and in a category that is not
thin the map can need the arrows of the objects (for example, the
pairing of a pullback).

The image in 'SImage' is erased, not retained in 'Exists' as in 14b.
The compiler does not accept an 'SObj' value that a function builds
(for example @'MkSObj' ea ('Reveal' fp 'Refl')@) as a retained index
(GHC-83605). An erased image is sufficient: the morphism maps, the unit
and the counit take only their source objects as retained arguments.
-}

{- | The image @s'@ of the object @s@ under the graph relation @rel@. The
image is erased. See Note [Slice functors by graph relations].
-}
type SImage ::
    forall {obj :: Type} {hom :: obj -> obj -> Type} {x :: obj} {y :: obj}.
    (SObj hom x -> SObj hom y -> Type) ->
    SObj hom x ->
    Type
data SImage rel s where
    MkSImage ::
        forall
            {obj :: Type}
            (hom :: obj -> obj -> Type)
            (x :: obj)
            (y :: obj)
            (rel :: SObj hom x -> SObj hom y -> Type)
            (s :: SObj hom x)
            (s' :: SObj hom y).
        rel s s' ->
        SImage rel s

{- | A functor from the slice over @x@ to the slice over @y@, with the
graph relation @rel@ as its object map.
See Note [Slice functors by graph relations].
-}
type SliceFunctor ::
    forall {obj :: Type}.
    forall (hom :: obj -> obj -> Type) (x :: obj) (y :: obj) ->
    (forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type) ->
    (forall (a :: obj) (b :: obj). hom a y -> hom b y -> hom a b -> Type) ->
    (SObj hom x -> SObj hom y -> Type) ->
    Type
data SliceFunctor hom x y triX triY rel where
    MkSliceFunctor ::
        forall
            {obj :: Type}
            (hom :: obj -> obj -> Type)
            (x :: obj)
            (y :: obj)
            (triX :: forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type)
            (triY :: forall (a :: obj) (b :: obj). hom a y -> hom b y -> hom a b -> Type)
            (rel :: SObj hom x -> SObj hom y -> Type).
        (foreach (s :: SObj hom x) -> SImage rel s) ->
        ( forall {s' :: SObj hom y} {t' :: SObj hom y}.
          foreach (s :: SObj hom x) ->
          foreach (t :: SObj hom x) ->
          rel s s' ->
          rel t t' ->
          SHom hom x triX s t ->
          SHom hom y triY s' t'
        ) ->
        SliceFunctor hom x y triX triY rel
