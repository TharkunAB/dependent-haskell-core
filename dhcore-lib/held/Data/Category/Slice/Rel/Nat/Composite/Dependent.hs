{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The composition of 'NatLECat' as a graph relation and an evaluator
('natCatComp'), and the law of 'NatTri' for a composite ('natTriComp').

HELD: this module is a probe of Slice 14c. Matti decides if the slice
library takes this design. It is not in @exposed-modules@.

See Note [Composition by a graph relation] in
"Data.Category.Slice.Rel.Composite.Dependent".
-}
module Data.Category.Slice.Rel.Nat.Composite.Dependent (
    natCatComp,
    natTriComp,
) where

import Data.Algebra.Combinatory.Morphism.Dependent (Exists (..))
import Data.Category.Adjunction.Dependent (NatLECat (..))
import Data.Category.Slice.Rel.Composite.Dependent (CatComp (..), TriComp (..))
import Data.Category.Slice.Rel.Nat.Graph.Dependent (NatComp (..), NatTri (..))
import Data.Category.Slice.Rel.Nat.Pullback.Dependent (natCompSpec)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))

-- | The composition of 'NatLECat': the evaluator returns @NatCompTy g f@.
natCatComp :: CatComp NatLECat NatComp
natCatComp = MkCatComp (\g f -> case natCompSpec g f of Reveal h Refl -> MkExists h MkNatComp)

-- | The law of 'NatTri' for a composite. 'NatLECat' is thin, so each triangle commutes.
natTriComp :: forall (x :: Nat). TriComp NatLECat x (NatTri x) NatComp
natTriComp = MkTriComp (\_ _ _ -> MkNatTri)
