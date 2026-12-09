{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Tests for Slice 14c: the slices of 'NatLECat' in
"Data.Category.Slice.Rel.Nat.Example.Dependent" (dhcore-lib). No kernel
module imports the library modules, so the gate compiles them through
this module.
-}
module DepSliceRel (sliceRelTests) where

import Data.Category.Adjunction.Dependent (NatLECat, natLECod, natLEDom)
import Data.Category.Slice.Rel.Adjunction.Dependent (SliceAdj (..))
import Data.Category.Slice.Rel.Dependent (SHom (..))
import Data.Category.Slice.Rel.Nat.Example.Dependent (adjOneThree, oneThree, oneTwo)
import Data.Category.Slice.Rel.Nat.Graph.Dependent (NatTri)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | The domain and the codomain of the arrow of a slice morphism over @3@.
arrowEnds ::
    forall {s} {t}.
    SHom NatLECat (Succ (Succ (Succ Zero))) (NatTri (Succ (Succ (Succ Zero)))) s t ->
    Tuple2 Nat Nat
arrowEnds (MkSHom (Reveal m _) _) = (natLEDom m, natLECod m)

one, two, three :: Nat
one = Succ Zero
two = Succ one
three = Succ two

-- | The tests of Slice 14c.
sliceRelTests :: List (Tuple2 String Bool)
sliceRelTests =
    [ ("14c slice morphism 1 <= 2 over 3: the arrow goes from 1 to 2", arrowEnds oneTwo == (one, two))
    , ("14c slice composite of 2 <= 3 and 1 <= 2 over 3: the arrow goes from 1 to 3", arrowEnds oneThree == (one, three))
    , ("14c Sigma_f -| f* along f = (1 <= 3) at NatLECat: the adjunction evaluates", case adjOneThree of MkSliceAdj _ _ _ _ -> True)
    ]
