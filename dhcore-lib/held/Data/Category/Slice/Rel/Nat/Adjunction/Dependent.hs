{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The functor @Σ_f@ along an arrow @f : y -> x@ of 'NatLECat'
('natSigmaFunctor'), and the unit ('natUnit') and the counit
('natCounit') of @Σ_f ⊣ f*@.

HELD: this module is a probe of Slice 14c. Matti decides if the slice
library takes this design. It is not in @exposed-modules@.

See Note [Slice adjunctions by unit and counit] in
"Data.Category.Slice.Rel.Adjunction.Dependent".
-}
module Data.Category.Slice.Rel.Nat.Adjunction.Dependent (
    natSigmaObj,
    natSigmaHom,
    natSigmaFunctor,
    natUnit,
    natCounit,
) where

import Data.Category.Adjunction.Dependent (NatLECat (..))
import Data.Category.Slice.Rel.Dependent (SHom (..), SObj (..))
import Data.Category.Slice.Rel.Functor.Dependent (SImage (..), SliceFunctor (..))
import Data.Category.Slice.Rel.Nat.Graph.Dependent (NatTri (..), PullRel (..), SigmaRel (..))
import Data.Category.Slice.Rel.Nat.Pullback.Dependent (natCompSpec, natIdSpec, natPbPairSpec, natPbSndSpec)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))

{- | The object map of @Σ_f@: the object @p : a -> y@ goes to @f . p@. The
index of 'MkSigmaRel' gives the image.
-}
natSigmaObj ::
    forall {y :: Nat} {x :: Nat}.
    foreach (f :: NatLECat y x) ->
    foreach (s :: SObj NatLECat y) ->
    SImage (SigmaRel f) s
natSigmaObj _ (MkSObj _ _) = MkSImage MkSigmaRel

-- | The morphism map of @Σ_f@: a morphism keeps its arrow.
natSigmaHom ::
    forall {y :: Nat} {x :: Nat} {s :: SObj NatLECat y} {t :: SObj NatLECat y} {s' :: SObj NatLECat x} {t' :: SObj NatLECat x}.
    foreach (f :: NatLECat y x) ->
    SigmaRel f s s' ->
    SigmaRel f t t' ->
    SHom NatLECat y (NatTri y) s t ->
    SHom NatLECat x (NatTri x) s' t'
natSigmaHom _ MkSigmaRel MkSigmaRel (MkSHom em _) = MkSHom em MkNatTri

-- | The functor @Σ_f@ from the slice over @y@ to the slice over @x@.
natSigmaFunctor ::
    forall {y :: Nat} {x :: Nat}.
    foreach (f :: NatLECat y x) ->
    SliceFunctor NatLECat y x (NatTri y) (NatTri x) (SigmaRel f)
natSigmaFunctor f = MkSliceFunctor (\s -> natSigmaObj f s) (\_ _ rs rt h -> natSigmaHom f rs rt h)

{- | The unit at @p : a -> y@: the pairing of @p@ and the identity of @a@
into the pullback of @f@ and @f . p@.
-}
natUnit ::
    forall {y :: Nat} {x :: Nat} {s' :: SObj NatLECat x} {s'' :: SObj NatLECat y}.
    foreach (f :: NatLECat y x) ->
    foreach (s :: SObj NatLECat y) ->
    SigmaRel f s s' ->
    PullRel f s' s'' ->
    SHom NatLECat y (NatTri y) s s''
natUnit f (MkSObj (Reveal a Refl) (Reveal p Refl)) MkSigmaRel MkPullRel = case natCompSpec f p of
    Reveal fp Refl -> case natIdSpec a of
        Reveal ida Refl -> case natPbPairSpec f fp p ida of
            Reveal h Refl -> MkSHom (Reveal h Refl) MkNatTri

{- | The counit at @q : b -> x@: the second projection of the pullback of
@f@ and @q@.
-}
natCounit ::
    forall {y :: Nat} {x :: Nat} {t' :: SObj NatLECat y} {t'' :: SObj NatLECat x}.
    foreach (f :: NatLECat y x) ->
    foreach (t :: SObj NatLECat x) ->
    PullRel f t t' ->
    SigmaRel f t' t'' ->
    SHom NatLECat x (NatTri x) t'' t
natCounit f (MkSObj _ (Reveal q Refl)) MkPullRel MkSigmaRel = case natPbSndSpec f q of
    Reveal pr Refl -> MkSHom (Reveal pr Refl) MkNatTri
