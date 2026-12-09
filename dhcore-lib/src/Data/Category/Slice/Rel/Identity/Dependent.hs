{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The identities of the slice category: an evaluator for the identities
of the base category ('CatId'), the triangle law for an identity
('TriId'), and the slice identity ('sliceId').

See Note [Slices as a positivity workaround] in
"Data.Category.Slice.Rel.Dependent".

See Note [Identities by a relation].
-}
module Data.Category.Slice.Rel.Identity.Dependent (
    CatId (..),
    TriId (..),
    SIdArrow (..),
    sliceIdArrow,
    sliceId,
) where

import Data.Algebra.Combinatory.Morphism.Dependent (Exists (..))
import Data.Category.Slice.Rel.Dependent (SHom (..), SObj (..))
import Data.Kind (Type)
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))

{- Note [Identities by a relation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The identity of the base category is an open family (@IdMor@ of
dependent-math). A field that mentions it at a generic @hom@ makes its
datatype non-positive. Thus we use the pattern of the composite (Note
[Composition by a graph relation] in
"Data.Category.Slice.Rel.Composite.Dependent"): the relation @ir i@ says
that @i@ is an identity. The evaluator in 'CatId' takes a retained object
@a@ and returns a retained @i@ with a proof of @ir i@. The law 'TriId'
says that the triangle @p . i = p@ commutes when @i@ is an identity.

'sliceIdArrow' returns the identity @i@ at @a@ with the proof of @ir i@
and the triangle @tri p p i@ ('SIdArrow'). 'sliceId' packs @i@ and the
triangle. So the laws of Note [Laws of the slice category] in
"Data.Category.Slice.Rel.Laws.Dependent" apply to the arrow of 'sliceId'
through the proof that 'sliceIdArrow' returns.

'sliceId' takes the domain @a@ and the arrow @p@ of the object as
retained arguments, not the object. A caller cannot pass an object that
it builds as a retained argument (GHC-83605), but it can pass the two
parts.
-}

{- | The identities of the base category: an evaluator that returns the
identity at an object through the relation @ir@.
See Note [Identities by a relation].
-}
type CatId ::
    forall {obj :: Type}.
    forall (hom :: obj -> obj -> Type) ->
    (forall (a :: obj). hom a a -> Type) ->
    Type
data CatId hom ir where
    MkCatId ::
        forall
            {obj :: Type}
            (hom :: obj -> obj -> Type)
            (ir :: forall (a :: obj). hom a a -> Type).
        (foreach (a :: obj) -> Exists (ir :: hom a a -> Type)) ->
        CatId hom ir

{- | The law of the triangle relation @tri@ for an identity: the triangle
@p . i = p@ commutes. See Note [Identities by a relation].
-}
type TriId ::
    forall {obj :: Type}.
    forall (hom :: obj -> obj -> Type) (x :: obj) ->
    (forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type) ->
    (forall (a :: obj). hom a a -> Type) ->
    Type
data TriId hom x tri ir where
    MkTriId ::
        forall
            {obj :: Type}
            (hom :: obj -> obj -> Type)
            (x :: obj)
            (tri :: forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type)
            (ir :: forall (a :: obj). hom a a -> Type).
        (forall {a :: obj} {p :: hom a x} {i :: hom a a}. ir i -> tri p p i) ->
        TriId hom x tri ir

{- | The result of 'sliceIdArrow': the identity @i@, the proof of @ir i@,
and the triangle @tri p p i@. See Note [Identities by a relation].
-}
type SIdArrow ::
    forall {obj :: Type} {a :: obj}.
    forall (hom :: obj -> obj -> Type) (x :: obj) ->
    (forall (a1 :: obj) (b1 :: obj). hom a1 x -> hom b1 x -> hom a1 b1 -> Type) ->
    (forall (a1 :: obj). hom a1 a1 -> Type) ->
    hom a x ->
    Type
data SIdArrow hom x tri ir p where
    MkSIdArrow ::
        forall
            {obj :: Type}
            (hom :: obj -> obj -> Type)
            (x :: obj)
            (tri :: forall (a1 :: obj) (b1 :: obj). hom a1 x -> hom b1 x -> hom a1 b1 -> Type)
            (ir :: forall (a1 :: obj). hom a1 a1 -> Type)
            (a :: obj)
            (p :: hom a x)
            (i :: hom a a).
        Inspect i ->
        ir i ->
        tri p p i ->
        SIdArrow hom x tri ir p

{- | The identity of the slice object with domain @a@ and arrow @p@, on the
arrows: the identity arrow, its proof of @ir i@, and the triangle.
See Note [Identities by a relation].
-}
sliceIdArrow ::
    forall
        {obj :: Type}
        {hom :: obj -> obj -> Type}
        {x :: obj}
        {tri :: forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type}
        {ir :: forall (a :: obj). hom a a -> Type}.
    CatId hom ir ->
    TriId hom x tri ir ->
    foreach (a :: obj) ->
    foreach (p :: hom a x) ->
    SIdArrow hom x tri ir p
sliceIdArrow (MkCatId idE) (MkTriId law) a _ = case idE a of
    MkExists i ii -> MkSIdArrow (Reveal i Refl) ii (law ii)

{- | The identity of the slice object with domain @a@ and arrow @p@. Its
arrow is the identity that 'sliceIdArrow' returns.
See Note [Identities by a relation].
-}
sliceId ::
    forall
        {obj :: Type}
        {hom :: obj -> obj -> Type}
        {x :: obj}
        {tri :: forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type}
        {ir :: forall (a :: obj). hom a a -> Type}.
    CatId hom ir ->
    TriId hom x tri ir ->
    foreach (a :: obj) ->
    foreach (p :: hom a x) ->
    SHom hom x tri (MkSObj (Reveal a Refl) (Reveal p Refl)) (MkSObj (Reveal a Refl) (Reveal p Refl))
sliceId ci ti a p = case sliceIdArrow ci ti a p of
    MkSIdArrow ei _ t -> MkSHom ei t
