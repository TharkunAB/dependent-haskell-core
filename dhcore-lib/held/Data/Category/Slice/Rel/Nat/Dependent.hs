{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The adjunction @Σ_f ⊣ f*@ between the slices of 'NatLECat'
('natSliceAdj').

HELD: this module is a probe of Slice 14c. Matti decides if the slice
library takes this design. It is not in @exposed-modules@.

See Note [Slice adjunctions by unit and counit] in
"Data.Category.Slice.Rel.Adjunction.Dependent".
-}
module Data.Category.Slice.Rel.Nat.Dependent (
    natSliceAdj,
) where

import Data.Category.Adjunction.Dependent (NatLECat (..))
import Data.Category.Slice.Rel.Adjunction.Dependent (SliceAdj (..))
import Data.Category.Slice.Rel.Nat.Adjunction.Dependent (natCounit, natSigmaFunctor, natUnit)
import Data.Category.Slice.Rel.Nat.BaseChange.Dependent (natPullFunctor)
import Data.Category.Slice.Rel.Nat.Graph.Dependent (NatTri (..), PullRel, SigmaRel)
import Data.Nat.Dependent (Nat (..))

-- | The adjunction @Σ_f ⊣ f*@ along @f : y -> x@.
natSliceAdj ::
    forall {y :: Nat} {x :: Nat}.
    foreach (f :: NatLECat y x) ->
    SliceAdj NatLECat x y (NatTri x) (NatTri y) (SigmaRel f) (PullRel f)
natSliceAdj f =
    MkSliceAdj
        (natSigmaFunctor f)
        (natPullFunctor f)
        (\s rs rp -> natUnit f s rs rp)
        (\t rp rs -> natCounit f t rp rs)
