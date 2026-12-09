{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Examples of the slices of 'NatLECat': a composite ('oneThree') and two
adjunctions ('adjOneThree', 'piAdjTwoThree').

See Note [Slices as a positivity workaround] in
"Data.Category.Slice.Rel.Dependent".
-}
module Data.Category.Slice.Rel.Nat.Example.Dependent (
    oneTwo,
    twoThree,
    oneThree,
    adjOneThree,
    piAdjTwoThree,
) where

import Data.Category.Adjunction.Dependent (NatLECat (..))
import Data.Category.Dependent (PreorderMor (..))
import Data.Category.Slice.Rel.Adjunction.Dependent (SliceAdj)
import Data.Category.Slice.Rel.Composite.Dependent (sliceComp)
import Data.Category.Slice.Rel.Dependent (SHom (..), SObj (..))
import Data.Category.Slice.Rel.Nat.Composite.Dependent (natCatComp, natTriComp)
import Data.Category.Slice.Rel.Nat.Dependent (natSliceAdj)
import Data.Category.Slice.Rel.Nat.Graph.Dependent (NatTri (..), PiRel, PullRel, SigmaRel)
import Data.Category.Slice.Rel.Nat.Pi.Dependent (natPiAdj)
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))

type One = Succ Zero

type Two = Succ One

type Three = Succ Two

-- | The object @1 <= 3@ of the slice over @3@.
type ObjOne = MkSObj (Reveal One Refl) (Reveal (MkNatLECat One Three (PreStep (LESucc LEZero))) Refl)

-- | The object @2 <= 3@ of the slice over @3@.
type ObjTwo = MkSObj (Reveal Two Refl) (Reveal (MkNatLECat Two Three (PreStep (LESucc (LESucc LEZero)))) Refl)

-- | The object @3 <= 3@ of the slice over @3@.
type ObjThree = MkSObj (Reveal Three Refl) (Reveal (MkNatLECat Three Three PreId) Refl)

-- | The slice morphism @1 <= 2@ over @3@.
oneTwo :: SHom NatLECat Three (NatTri Three) ObjOne ObjTwo
oneTwo = MkSHom (Reveal (MkNatLECat (Succ Zero) (Succ (Succ Zero)) (PreStep (LESucc LEZero))) Refl) MkNatTri

-- | The slice morphism @2 <= 3@ over @3@.
twoThree :: SHom NatLECat Three (NatTri Three) ObjTwo ObjThree
twoThree = MkSHom (Reveal (MkNatLECat (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) (PreStep (LESucc (LESucc LEZero)))) Refl) MkNatTri

-- | The composite of 'twoThree' and 'oneTwo'.
oneThree :: SHom NatLECat Three (NatTri Three) ObjOne ObjThree
oneThree = sliceComp natCatComp natTriComp twoThree oneTwo

-- | The adjunction @Σ_f ⊣ f*@ along @f = (1 <= 3)@.
adjOneThree ::
    SliceAdj
        NatLECat
        Three
        One
        (NatTri Three)
        (NatTri One)
        (SigmaRel (MkNatLECat One Three (PreStep (LESucc LEZero))))
        (PullRel (MkNatLECat One Three (PreStep (LESucc LEZero))))
adjOneThree = natSliceAdj (MkNatLECat (Succ Zero) (Succ (Succ (Succ Zero))) (PreStep (LESucc LEZero)))

-- | The adjunction @f* ⊣ Π_f@ along @f = (2 <= 3)@.
piAdjTwoThree ::
    SliceAdj
        NatLECat
        Two
        Three
        (NatTri Two)
        (NatTri Three)
        (PullRel (MkNatLECat Two Three (PreStep (LESucc (LESucc LEZero)))))
        (PiRel (MkNatLECat Two Three (PreStep (LESucc (LESucc LEZero)))))
piAdjTwoThree = natPiAdj (MkNatLECat (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) (PreStep (LESucc (LESucc LEZero))))
