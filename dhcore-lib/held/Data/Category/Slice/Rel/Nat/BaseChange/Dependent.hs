{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Base change along an arrow @f : y -> x@ of 'NatLECat': the functor
@f*@ from the slice over @x@ to the slice over @y@ ('natPullFunctor'),
built from the chosen pullbacks.

HELD: this module is a probe of Slice 14c. Matti decides if the slice
library takes this design. It is not in @exposed-modules@.

See Note [Slice functors by graph relations] in
"Data.Category.Slice.Rel.Functor.Dependent".
-}
module Data.Category.Slice.Rel.Nat.BaseChange.Dependent (
    natPullObj,
    natPullHom,
    natPullFunctor,
) where

import Data.Category.Adjunction.Dependent (NatLECat (..))
import Data.Category.Slice.Rel.Dependent (SHom (..), SObj (..))
import Data.Category.Slice.Rel.Functor.Dependent (SImage (..), SliceFunctor (..))
import Data.Category.Slice.Rel.Nat.Graph.Dependent (NatTri (..), PullRel (..))
import Data.Category.Slice.Rel.Nat.Pullback.Dependent (natCompSpec, natPbFstSpec, natPbPairSpec, natPbSndSpec)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))

{- | The object map of @f*@: the object @q : b -> x@ goes to the first
projection of the pullback of @f@ and @q@. The index of 'MkPullRel'
gives the image.
-}
natPullObj ::
    forall {y :: Nat} {x :: Nat}.
    foreach (f :: NatLECat y x) ->
    foreach (t :: SObj NatLECat x) ->
    SImage (PullRel f) t
natPullObj _ (MkSObj _ _) = MkSImage MkPullRel

{- | The morphism map of @f*@: the morphism @m@ from @p@ to @q@ goes to the
pairing of the first projection and @m@ after the second projection.
-}
natPullHom ::
    forall {y :: Nat} {x :: Nat} {s' :: SObj NatLECat y} {t' :: SObj NatLECat y}.
    foreach (f :: NatLECat y x) ->
    foreach (s :: SObj NatLECat x) ->
    foreach (t :: SObj NatLECat x) ->
    PullRel f s s' ->
    PullRel f t t' ->
    SHom NatLECat x (NatTri x) s t ->
    SHom NatLECat y (NatTri y) s' t'
natPullHom f (MkSObj _ (Reveal p Refl)) (MkSObj _ (Reveal q Refl)) MkPullRel MkPullRel (MkSHom (Reveal m Refl) _) =
    case natPbFstSpec f p of
        Reveal pf Refl -> case natPbSndSpec f p of
            Reveal ps Refl -> case natCompSpec m ps of
                Reveal mps Refl -> case natPbPairSpec f q pf mps of
                    Reveal h Refl -> MkSHom (Reveal h Refl) MkNatTri

-- | The functor @f*@ from the slice over @x@ to the slice over @y@.
natPullFunctor ::
    forall {y :: Nat} {x :: Nat}.
    foreach (f :: NatLECat y x) ->
    SliceFunctor NatLECat x y (NatTri x) (NatTri y) (PullRel f)
natPullFunctor f = MkSliceFunctor (\t -> natPullObj f t) (\s t rs rt h -> natPullHom f s t rs rt h)
