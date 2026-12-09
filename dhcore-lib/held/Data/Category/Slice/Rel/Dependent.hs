{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Objects ('SObj') and morphisms ('SHom') of the slice category over an
object @x@, with the laws as relation parameters.

HELD: this module is a probe of Slice 14c. Matti decides if the slice
library takes this design. It is not in @exposed-modules@.

See Note [Slices by relations].
-}
module Data.Category.Slice.Rel.Dependent (
    SObj (..),
    SHom (..),
) where

import Data.Kind (Type)
import Data.Type.Equality.Dependent (Inspect (..))

{- Note [Slices by relations]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This design follows the pattern of 14b (Note [Existentials in applicative
morphisms] in "Data.Algebra.Combinatory.Morphism.Dependent"): the laws
are relation parameters, and retained values are existentials. Each
datatype is strictly positive, so each function can be total. Three
limits of the compiler shape it:

  * The laws of dependent-math's @GenCat@ use the newtype @EqMor@ over
    the open family @MorEq@. A constructor field that mentions an open
    family at a generic @hom@, where the family does not reduce, counts
    as an occurrence of each type constructor. Thus @EqMor@ is not
    positive, and a function that builds or matches @MkEqMor@ is not
    total. No generic datatype here mentions @MorEq@ or @EqMor@. A class
    method can state a law with the bare family @MorEq@ (see
    "Data.Category.Slice.Rel.Bare.Dependent"). At a concrete category
    where @MorEq@ reduces (for example to @ThinEq@ at @NatLECat@), a
    field with @MorEq@ is positive.

  * A constructor cannot retain a field @foreach (p :: hom a x)@ when
    @hom@ is a parameter (GHC-83605). Thus an object holds its domain and
    its arrow through 'Inspect', and a morphism holds its arrow in the
    same way.

  * A term function cannot be an unapplied type argument (GHC-45510).
    Thus the composition of the base category is not a type parameter.
    It is a graph relation and an evaluator that returns 'Exists' (see
    "Data.Category.Slice.Rel.Composite.Dependent").

An object of the slice over @x@ is an arrow @p : a -> x@. A morphism from
@p : a -> x@ to @q : b -> x@ is an arrow @m : a -> b@ with a proof of
@tri p q m@: the triangle @q . m = p@ commutes. The relation @tri@ is a
parameter. A thin category can use a relation without fields.
-}

{- | An object of the slice over @x@: a domain @a@ and an arrow
@p : a -> x@, both retained through 'Inspect'.
See Note [Slices by relations].
-}
type SObj :: forall {obj :: Type}. (obj -> obj -> Type) -> obj -> Type
data SObj hom x where
    MkSObj ::
        forall {obj :: Type} (hom :: obj -> obj -> Type) (x :: obj) (a :: obj) (p :: hom a x).
        Inspect a ->
        Inspect p ->
        SObj hom x

{- | A morphism of the slice over @x@: an arrow @m@ between the domains,
retained through 'Inspect', with a proof of the triangle relation @tri@.
See Note [Slices by relations].
-}
type SHom ::
    forall {obj :: Type}.
    forall (hom :: obj -> obj -> Type) (x :: obj) ->
    (forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type) ->
    SObj hom x ->
    SObj hom x ->
    Type
data SHom hom x tri s t where
    MkSHom ::
        forall
            {obj :: Type}
            (hom :: obj -> obj -> Type)
            (x :: obj)
            (tri :: forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type)
            (a :: obj)
            (b :: obj)
            (p :: hom a x)
            (q :: hom b x)
            (ea :: Inspect a)
            (ep :: Inspect p)
            (eb :: Inspect b)
            (eq :: Inspect q)
            (m :: hom a b).
        Inspect m ->
        tri p q m ->
        SHom hom x tri (MkSObj ea ep) (MkSObj eb eq)
