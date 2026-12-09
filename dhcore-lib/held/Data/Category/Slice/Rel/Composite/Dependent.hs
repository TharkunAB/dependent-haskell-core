{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The composite of two slice morphisms ('sliceComp'). The base category
gives its composition as a graph relation and an evaluator ('CatComp').
The triangle relation gives its law for the composite ('TriComp').

HELD: this module is a probe of Slice 14c. Matti decides if the slice
library takes this design. It is not in @exposed-modules@.

See Note [Composition by a graph relation].
-}
module Data.Category.Slice.Rel.Composite.Dependent (
    CatComp (..),
    TriComp (..),
    sliceComp,
) where

import Data.Algebra.Combinatory.Morphism.Dependent (Exists (..))
import Data.Category.Slice.Rel.Dependent (SHom (..), SObj (..))
import Data.Kind (Type)
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))

{- Note [Composition by a graph relation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A term function cannot be an unapplied type argument (GHC-45510), so the
composition of the base category cannot be a parameter of kind
@hom b c -> hom a b -> hom a c@. Instead, the relation @cr g f h@ says
that @h@ is a composite of @g@ and @f@. The evaluator in 'CatComp' takes
the retained arrows @g@ and @f@ and returns a retained @h@ with a proof
of @cr g f h@, in 'Exists'. This is the pattern of @caApply@ and
@CompRel@ in "Data.Algebra.Combinatory.Morphism.Dependent".

The slice composite needs one law: if @tri p q m1@ and @tri q r m2@, and
@h@ is a composite of @m2@ and @m1@, then @tri p r h@. 'TriComp' holds it.
See also Note [Slices by relations] in "Data.Category.Slice.Rel.Dependent".
-}

{- | The composition of the base category: an evaluator that returns the
composite through the graph relation @cr@.
See Note [Composition by a graph relation].
-}
type CatComp ::
    forall {obj :: Type}.
    forall (hom :: obj -> obj -> Type) ->
    (forall (a :: obj) (b :: obj) (c :: obj). hom b c -> hom a b -> hom a c -> Type) ->
    Type
data CatComp hom cr where
    MkCatComp ::
        forall
            {obj :: Type}
            (hom :: obj -> obj -> Type)
            (cr :: forall (a :: obj) (b :: obj) (c :: obj). hom b c -> hom a b -> hom a c -> Type).
        ( forall {a :: obj} {b :: obj} {c :: obj}.
          foreach (g :: hom b c) ->
          foreach (f :: hom a b) ->
          Exists (cr g f)
        ) ->
        CatComp hom cr

{- | The law of the triangle relation @tri@ for a composite: two
triangles and a composite give the outer triangle.
See Note [Composition by a graph relation].
-}
type TriComp ::
    forall {obj :: Type}.
    forall (hom :: obj -> obj -> Type) (x :: obj) ->
    (forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type) ->
    (forall (a :: obj) (b :: obj) (c :: obj). hom b c -> hom a b -> hom a c -> Type) ->
    Type
data TriComp hom x tri cr where
    MkTriComp ::
        forall
            {obj :: Type}
            (hom :: obj -> obj -> Type)
            (x :: obj)
            (tri :: forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type)
            (cr :: forall (a :: obj) (b :: obj) (c :: obj). hom b c -> hom a b -> hom a c -> Type).
        ( forall
            {a :: obj}
            {b :: obj}
            {c :: obj}
            {p :: hom a x}
            {q :: hom b x}
            {r :: hom c x}
            {m1 :: hom a b}
            {m2 :: hom b c}
            {h :: hom a c}.
          tri p q m1 ->
          tri q r m2 ->
          cr m2 m1 h ->
          tri p r h
        ) ->
        TriComp hom x tri cr

{- | The composite of two slice morphisms. The arrow of the result is the
composite that the evaluator returns.
See Note [Composition by a graph relation].
-}
sliceComp ::
    forall
        {obj :: Type}
        {hom :: obj -> obj -> Type}
        {x :: obj}
        {tri :: forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type}
        {cr :: forall (a :: obj) (b :: obj) (c :: obj). hom b c -> hom a b -> hom a c -> Type}
        {s :: SObj hom x}
        {t :: SObj hom x}
        {u :: SObj hom x}.
    CatComp hom cr ->
    TriComp hom x tri cr ->
    SHom hom x tri t u ->
    SHom hom x tri s t ->
    SHom hom x tri s u
sliceComp (MkCatComp comp) (MkTriComp law) (MkSHom (Reveal m2 Refl) t2) (MkSHom (Reveal m1 Refl) t1) =
    case comp m2 m1 of
        MkExists h ch -> MkSHom (Reveal h Refl) (law t1 t2 ch)
