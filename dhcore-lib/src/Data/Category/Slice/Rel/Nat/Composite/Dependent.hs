{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The composition of 'NatLECat' as a graph relation and an evaluator
('natCatComp'), and the law of 'NatTri' for a composite ('natTriComp').
The identities in the same way ('natCatId', 'natTriId'), and the
soundness of the two relations for the slice laws ('natCompSound',
'natIdSound').

See Note [Slices as a positivity workaround] in
"Data.Category.Slice.Rel.Dependent".

See Note [Composition by a graph relation] in
"Data.Category.Slice.Rel.Composite.Dependent", and Note [Identities by a
relation] in "Data.Category.Slice.Rel.Identity.Dependent".
-}
module Data.Category.Slice.Rel.Nat.Composite.Dependent (
    natCatComp,
    natTriComp,
    natCatId,
    natTriId,
    natCompSound,
    natIdSound,
) where

import Data.Algebra.Combinatory.Morphism.Dependent (Exists (..))
import Data.Category.Adjunction.Dependent (NatLECat (..))
import Data.Category.Dependent (CompMor, IdMor, MorEq, ThinEq (..))
import Data.Category.Slice.Rel.Composite.Dependent (CatComp (..), TriComp (..))
import Data.Category.Slice.Rel.Identity.Dependent (CatId (..), TriId (..))
import Data.Category.Slice.Rel.Nat.Graph.Dependent (NatComp (..), NatIdRel (..), NatTri (..))
import Data.Category.Slice.Rel.Nat.Pullback.Dependent (natCompSpec, natIdSpec)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))

-- | The composition of 'NatLECat': the evaluator returns @NatCompTy g f@.
natCatComp :: CatComp NatLECat NatComp
natCatComp = MkCatComp (\g f -> case natCompSpec g f of Reveal h Refl -> MkExists h MkNatComp)

-- | The law of 'NatTri' for a composite. 'NatLECat' is thin, so each triangle commutes.
natTriComp :: forall (x :: Nat). TriComp NatLECat x (NatTri x) NatComp
natTriComp = MkTriComp (\_ _ _ -> MkNatTri)

-- | The identities of 'NatLECat': the evaluator returns @'MkNatLECat' a a 'PreId'@.
natCatId :: CatId NatLECat NatIdRel
natCatId = MkCatId (\a -> case natIdSpec a of Reveal i Refl -> MkExists i MkNatIdRel)

-- | The law of 'NatTri' for an identity. 'NatLECat' is thin, so each triangle commutes.
natTriId :: forall (x :: Nat). TriId NatLECat x (NatTri x) NatIdRel
natTriId = MkTriId (\_ -> MkNatTri)

{- | 'NatComp' is sound for @CompMor@: 'NatLECat' is thin. See Note [Laws of
the slice category] in "Data.Category.Slice.Rel.Laws.Dependent".
-}
natCompSound ::
    forall {a :: Nat} {b :: Nat} {c :: Nat} {g :: NatLECat b c} {f :: NatLECat a b} {h :: NatLECat a c}.
    NatComp g f h ->
    MorEq NatLECat a c h (CompMor NatLECat a b c g f)
natCompSound _ = MkThinEq

{- | 'NatIdRel' is sound for @IdMor@: 'NatLECat' is thin. See Note [Laws of
the slice category] in "Data.Category.Slice.Rel.Laws.Dependent".
-}
natIdSound :: forall {a :: Nat} {i :: NatLECat a a}. NatIdRel i -> MorEq NatLECat a a i (IdMor NatLECat a)
natIdSound _ = MkThinEq
