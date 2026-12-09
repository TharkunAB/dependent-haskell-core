{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The locally cartesian closed structure of 'NatLECat' ('natLCCC').

See Note [Slices as a positivity workaround] in
"Data.Category.Slice.Rel.Dependent".

See Note [Setoids wait for the record] in
"Data.Category.Slice.Rel.LCCC.Dependent".
-}
module Data.Category.Slice.Rel.Nat.LCCC.Dependent (
    natLCCC,
) where

import Data.Category.Adjunction.Dependent (NatLECat)
import Data.Category.Slice.Rel.LCCC.Dependent (SliceLCCC (..))
import Data.Category.Slice.Rel.Nat.Composite.Dependent (natCatComp, natCatId, natTriComp, natTriId)
import Data.Category.Slice.Rel.Nat.Dependent (natSliceAdj)
import Data.Category.Slice.Rel.Nat.Graph.Dependent (NatComp, NatIdRel, NatTri, PiRel, PullRel, SigmaRel)
import Data.Category.Slice.Rel.Nat.Pi.Dependent (natPiAdj)

-- | 'NatLECat' is locally cartesian closed: @Σ_f ⊣ f* ⊣ Π_f@ for each arrow @f@.
natLCCC :: SliceLCCC NatLECat NatTri NatComp NatIdRel SigmaRel PullRel PiRel
natLCCC = MkSliceLCCC natCatComp natCatId natTriComp natTriId (\f -> natSliceAdj f) (\f -> natPiAdj f)
