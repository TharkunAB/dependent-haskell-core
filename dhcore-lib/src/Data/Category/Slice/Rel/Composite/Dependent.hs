{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The composite of two slice morphisms ('sliceComp'). The base category
gives its composition as a graph relation and an evaluator ('CatComp').
The triangle relation gives its law for the composite ('TriComp').

See Note [Slices as a positivity workaround] in
"Data.Category.Slice.Rel.Dependent".

See Note [Composition by a graph relation].
-}
module Data.Category.Slice.Rel.Composite.Dependent (
    CatComp (..),
    TriComp (..),
    SCompArrow (..),
    sliceCompArrow,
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

'sliceCompArrow' works on the arrows and the triangles. It returns the
composite @h@ of @m2@ and @m1@ with the proof of @cr m2 m1 h@ and the
outer triangle ('SCompArrow'). 'sliceComp' matches its two slice
morphisms, calls 'sliceCompArrow' on their arrows and triangles, and
packs @h@ and the outer triangle. So the laws of Note [Laws of the slice
category] in "Data.Category.Slice.Rel.Laws.Dependent" apply to the arrow
of 'sliceComp' through the proof that 'sliceCompArrow' returns.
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

{- | The result of 'sliceCompArrow': the composite @h@ of @m2@ and @m1@,
the proof of @cr m2 m1 h@, and the outer triangle @tri p r h@.
See Note [Composition by a graph relation].
-}
type SCompArrow ::
    forall {obj :: Type} {a :: obj} {b :: obj} {c :: obj}.
    forall (hom :: obj -> obj -> Type) (x :: obj) ->
    (forall (a1 :: obj) (b1 :: obj). hom a1 x -> hom b1 x -> hom a1 b1 -> Type) ->
    (forall (a1 :: obj) (b1 :: obj) (c1 :: obj). hom b1 c1 -> hom a1 b1 -> hom a1 c1 -> Type) ->
    hom a x ->
    hom c x ->
    hom b c ->
    hom a b ->
    Type
data SCompArrow hom x tri cr p r m2 m1 where
    MkSCompArrow ::
        forall
            {obj :: Type}
            (hom :: obj -> obj -> Type)
            (x :: obj)
            (tri :: forall (a1 :: obj) (b1 :: obj). hom a1 x -> hom b1 x -> hom a1 b1 -> Type)
            (cr :: forall (a1 :: obj) (b1 :: obj) (c1 :: obj). hom b1 c1 -> hom a1 b1 -> hom a1 c1 -> Type)
            (a :: obj)
            (b :: obj)
            (c :: obj)
            (p :: hom a x)
            (r :: hom c x)
            (m2 :: hom b c)
            (m1 :: hom a b)
            (h :: hom a c).
        Inspect h ->
        cr m2 m1 h ->
        tri p r h ->
        SCompArrow hom x tri cr p r m2 m1

{- | The composite of two slice morphisms, on their arrows and triangles:
the composite arrow, its proof of @cr m2 m1 h@, and the outer triangle.
See Note [Composition by a graph relation].
-}
sliceCompArrow ::
    forall
        {obj :: Type}
        {hom :: obj -> obj -> Type}
        {x :: obj}
        {tri :: forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type}
        {cr :: forall (a :: obj) (b :: obj) (c :: obj). hom b c -> hom a b -> hom a c -> Type}
        {a :: obj}
        {b :: obj}
        {c :: obj}
        {p :: hom a x}
        {q :: hom b x}
        {r :: hom c x}.
    CatComp hom cr ->
    TriComp hom x tri cr ->
    foreach (m2 :: hom b c) ->
    foreach (m1 :: hom a b) ->
    tri q r m2 ->
    tri p q m1 ->
    SCompArrow hom x tri cr p r m2 m1
sliceCompArrow (MkCatComp comp) (MkTriComp law) m2 m1 t2 t1 = case comp m2 m1 of
    MkExists h ch -> MkSCompArrow (Reveal h Refl) ch (law t1 t2 ch)

{- | The composite of two slice morphisms. The arrow of the result is the
composite that 'sliceCompArrow' returns.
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
sliceComp cc tc (MkSHom (Reveal m2 Refl) t2) (MkSHom (Reveal m1 Refl) t1) =
    case sliceCompArrow cc tc m2 m1 t2 t1 of
        MkSCompArrow eh _ t -> MkSHom eh t
