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

import Data.Category.Adjunction.Dependent (NatLECat (..), natLECod, natLEDom)
import Data.Category.Dependent (PreorderMor (..), ThinEq (..))
import Data.Category.Slice.Rel.Adjunction.Dependent (SliceAdj (..))
import Data.Category.Slice.Rel.Composite.Dependent (SCompArrow (..), sliceComp, sliceCompArrow)
import Data.Category.Slice.Rel.Dependent (SHom (..))
import Data.Category.Slice.Rel.Identity.Dependent (SIdArrow (..), sliceId, sliceIdArrow)
import Data.Category.Slice.Rel.LCCC.Dependent (SliceLCCC (..))
import Data.Category.Slice.Rel.Laws.Dependent (sliceIdLeftArrow)
import Data.Category.Slice.Rel.Nat.Composite.Dependent (natCatComp, natCatId, natCompSound, natIdSound, natTriComp, natTriId)
import Data.Category.Slice.Rel.Nat.Example.Dependent (adjOneThree, oneThree, oneTwo, piAdjTwoThree, twoThree)
import Data.Category.Slice.Rel.Nat.Graph.Dependent (NatComp (..), NatIdRel (..), NatTri (..))
import Data.Category.Slice.Rel.Nat.LCCC.Dependent (natLCCC)
import Data.Category.Slice.Rel.Nat.Pi.Dependent (DichR (..), dichR)
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | The domain and the codomain of the arrow of a slice morphism over @3@.
arrowEnds ::
    forall {s} {t}.
    SHom NatLECat (Succ (Succ (Succ Zero))) (NatTri (Succ (Succ (Succ Zero)))) s t ->
    Tuple2 Nat Nat
arrowEnds (MkSHom (Reveal m _) _) = (natLEDom m, natLECod m)

{- | The left identity law on the proofs that 'sliceIdArrow' and
'sliceCompArrow' return, for the identity of the object @q : b -> 3@
and the arrow @m1 : a -> b@. A literal arrow inside the alternative of a
match on a retained field is not accepted as a retained argument
(GHC-83605; the cause is not isolated), so only the top-level caller
passes literals.
-}
idLeftLaw ::
    forall {a :: Nat}.
    foreach (b :: Nat) ->
    foreach (q :: NatLECat b (Succ (Succ (Succ Zero)))) ->
    foreach (m1 :: NatLECat a b) ->
    Bool
idLeftLaw b q m1 = case sliceIdArrow natCatId natTriId b q of
    MkSIdArrow ei ii ti -> idLeftWith m1 ei ii ti

-- | The body of 'idLeftLaw', after the match of the identity arrow.
idLeftWith ::
    forall
        {a :: Nat}
        {b :: Nat}
        {q :: NatLECat b (Succ (Succ (Succ Zero)))}
        {i :: NatLECat b b}.
    foreach (m1 :: NatLECat a b) ->
    Inspect i ->
    NatIdRel i ->
    NatTri (Succ (Succ (Succ Zero))) q q i ->
    Bool
idLeftWith m1 (Reveal j Refl) ii ti = case sliceCompArrow natCatComp natTriComp j m1 ti MkNatTri of
    MkSCompArrow _ ch _ -> case sliceIdLeftArrow @NatLECat @NatComp @NatIdRel natCompSound natIdSound m1 ii ch of
        MkThinEq -> True

-- | The adjunction @f* ⊣ Π_f@ that 'natLCCC' holds along @f@ evaluates.
piThroughRecord :: forall {y :: Nat} {x :: Nat}. foreach (f :: NatLECat y x) -> Bool
piThroughRecord f = case natLCCC of
    MkSliceLCCC _ _ _ _ _ pa -> case pa f of
        MkSliceAdj _ _ _ _ -> True

-- | Whether a retained comparison says @m <= n@.
isLeR :: forall {m :: Nat} {n :: Nat}. DichR m n -> Bool
isLeR (DichLeR _) = True
isLeR (DichGtR _) = False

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
    , ("14c slice identity of the object 1 <= 3: the arrow goes from 1 to 1", arrowEnds (sliceId natCatId natTriId (Succ Zero) (MkNatLECat (Succ Zero) (Succ (Succ (Succ Zero))) (PreStep (LESucc LEZero)))) == (one, one))
    , ("14c slice composite of the identity of 2 <= 3 and 1 <= 2 over 3: the arrow goes from 1 to 2", arrowEnds (sliceComp natCatComp natTriComp (sliceId natCatId natTriId (Succ (Succ Zero)) (MkNatLECat (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) (PreStep (LESucc (LESucc LEZero))))) oneTwo) == (one, two))
    , ("14c left identity law at NatLECat on the arrow 1 <= 2: the proof evaluates", case sliceIdLeftArrow @NatLECat @NatComp @NatIdRel natCompSound natIdSound (MkNatLECat (Succ Zero) (Succ (Succ Zero)) (PreStep (LESucc LEZero))) MkNatIdRel MkNatComp of MkThinEq -> True)
    , ("14c left identity law on the proofs from sliceIdArrow and sliceCompArrow, at 2 <= 3 and 1 <= 2: the proof evaluates", idLeftLaw (Succ (Succ Zero)) (MkNatLECat (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) (PreStep (LESucc (LESucc LEZero)))) (MkNatLECat (Succ Zero) (Succ (Succ Zero)) (PreStep (LESucc LEZero))))
    , ("14c f* -| Pi_f along f = (2 <= 3) at NatLECat: the adjunction evaluates", case piAdjTwoThree of MkSliceAdj _ _ _ _ -> True)
    , ("14c retained comparison: 2 <= 3 holds and 3 <= 2 does not", isLeR (dichR (Succ (Succ Zero)) (Succ (Succ (Succ Zero)))) && not (isLeR (dichR (Succ (Succ (Succ Zero))) (Succ (Succ Zero)))))
    , ("14c slice composite of 2 <= 3 and 1 <= 2 over 3 through natLCCC: the arrow goes from 1 to 3", case natLCCC of MkSliceLCCC cc _ tc _ _ _ -> arrowEnds (sliceComp cc tc twoThree oneTwo) == (one, three))
    , ("14c f* -| Pi_f along f = (2 <= 3) through natLCCC: the adjunction evaluates", piThroughRecord (MkNatLECat (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) (PreStep (LESucc (LESucc LEZero)))))
    ]
