{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Order in the constructor model of the sequence builder.
module DHCore.Dep.Logical.SequenceOrder (
    Node (..),
    Digit (..),
    FingerTree (..),
    View (..),
    ItemOrder (..),
    DigitOrder (..),
    TreeOrder (..),
    Snoc (..),
    Inserted (..),
    insert,
    snocOrder,
    Build (..),
    Rebuilt (..),
    buildRows,
    rebuildOrder,
) where

import Data.Kind (Type)
import Data.List.Dependent ((++) (..))
import Data.List.Dependent.Properties (appendNilR)
import Data.Type.Equality ((:~:) (Refl))

-- | Nodes at the next level of nesting, with the size cache omitted.
data Node a = Node2 a a | Node3 a a a

-- | The ordered elements at one end of a deep tree.
data Digit a = One a | Two a a | Three a a a | Four a a a a

-- | The middle tree contains nodes at the next level of nesting.
data FingerTree a = Empty | Single a | Deep (Digit a) (FingerTree (Node a)) (Digit a)

-- | A view expands each middle-tree level before it emits a leaf.
data View a b where
    Leaves :: View a a
    Nodes :: View a b -> View (Node a) b

-- | Emit one element before a suffix, expanding its nested nodes in order.
type ItemOrder :: forall a b. View a b -> a -> [b] -> [b] -> Type
data ItemOrder view item rest out where
    LeafOrder :: ItemOrder Leaves x rest (x : rest)
    Node2Order :: ItemOrder view a ys out -> ItemOrder view b rest ys -> ItemOrder (Nodes view) (Node2 a b) rest out
    Node3Order ::
        ItemOrder view a ys out ->
        ItemOrder view b zs ys ->
        ItemOrder view c rest zs ->
        ItemOrder (Nodes view) (Node3 a b c) rest out

-- | Emit the elements of a digit before a given suffix.
type DigitOrder :: forall a b. View a b -> Digit a -> [b] -> [b] -> Type
data DigitOrder view digit rest out where
    OneOrder :: ItemOrder view a rest out -> DigitOrder view (One a) rest out
    TwoOrder :: ItemOrder view a ys out -> ItemOrder view b rest ys -> DigitOrder view (Two a b) rest out
    ThreeOrder ::
        ItemOrder view a ys out ->
        ItemOrder view b zs ys ->
        ItemOrder view c rest zs ->
        DigitOrder view (Three a b c) rest out
    FourOrder ::
        ItemOrder view a ys out ->
        ItemOrder view b zs ys ->
        ItemOrder view c ws zs ->
        ItemOrder view d rest ws ->
        DigitOrder view (Four a b c d) rest out

-- | Emit the left digit, recursively expanded middle, and right digit, in order.
type TreeOrder :: forall a b. View a b -> FingerTree a -> [b] -> [b] -> Type
data TreeOrder view tree rest out where
    EmptyOrder :: TreeOrder view Empty rest rest
    SingleOrder :: ItemOrder view a rest out -> TreeOrder view (Single a) rest out
    DeepOrder ::
        DigitOrder view left ys out ->
        TreeOrder (Nodes view) middle zs ys ->
        DigitOrder view right rest zs ->
        TreeOrder view (Deep left middle right) rest out

-- | The source insertion branches, after omitting the cache fields.
type Snoc :: forall a. FingerTree a -> a -> FingerTree a -> Type
data Snoc tree value out where
    SnocEmpty :: Snoc Empty value (Single value)
    SnocSingle :: Snoc (Single x) value (Deep (One x) Empty (One value))
    SnocOne :: Snoc (Deep left middle (One a)) value (Deep left middle (Two a value))
    SnocTwo :: Snoc (Deep left middle (Two a b)) value (Deep left middle (Three a b value))
    SnocThree :: Snoc (Deep left middle (Three a b c)) value (Deep left middle (Four a b c value))
    SnocFour ::
        Snoc middle (Node3 a b c) next ->
        Snoc (Deep left middle (Four a b c d)) value (Deep left next (Two d value))

-- | A concrete insertion result and its constructor derivation.
type Inserted :: forall a. FingerTree a -> a -> Type
data Inserted tree value where
    Inserted :: foreach (out :: FingerTree a) -> Snoc tree value out -> Inserted tree value

-- | Insert at the end. An overflowing digit recurses into the stored middle.
insert :: forall a. foreach (tree :: FingerTree a) (value :: a) -> Inserted tree value
insert Empty value = Inserted (Single value) SnocEmpty
insert (Single x) value = Inserted (Deep (One x) Empty (One value)) SnocSingle
insert (Deep left middle (One a)) value = Inserted (Deep left middle (Two a value)) SnocOne
insert (Deep left middle (Two a b)) value = Inserted (Deep left middle (Three a b value)) SnocTwo
insert (Deep left middle (Three a b c)) value = Inserted (Deep left middle (Four a b c value)) SnocThree
insert (Deep left middle (Four a b c d)) value = case insert middle (Node3 a b c) of
    Inserted next step -> Inserted (Deep left next (Two d value)) (SnocFour step)

-- | The updated tree emits its original elements followed by the new element.
snocOrder :: Snoc tree value out -> ItemOrder view value rest appended -> TreeOrder view tree appended elements -> TreeOrder view out rest elements
snocOrder SnocEmpty item EmptyOrder = SingleOrder item
snocOrder SnocSingle item (SingleOrder x) = DeepOrder (OneOrder x) EmptyOrder (OneOrder item)
snocOrder SnocOne item (DeepOrder left middle (OneOrder a)) = DeepOrder left middle (TwoOrder a item)
snocOrder SnocTwo item (DeepOrder left middle (TwoOrder a b)) = DeepOrder left middle (ThreeOrder a b item)
snocOrder SnocThree item (DeepOrder left middle (ThreeOrder a b c)) = DeepOrder left middle (FourOrder a b c item)
snocOrder (SnocFour step) item (DeepOrder left middle (FourOrder a b c d)) =
    DeepOrder left (snocOrder step (Node3Order a b c) middle) (TwoOrder d item)

-- | The source builder inserts each input row, from left to right.
type Build :: forall a. FingerTree a -> [a] -> FingerTree a -> Type
data Build tree rows out where
    BuildEmpty :: Build tree '[] tree
    BuildCons :: Snoc tree row next -> Build next rest out -> Build tree (row : rest) out

-- | A concrete rebuilt tree and its constructor derivation.
type Rebuilt :: forall a. FingerTree a -> [a] -> Type
data Rebuilt tree rows where
    Rebuilt :: foreach (out :: FingerTree a) -> Build tree rows out -> Rebuilt tree rows

-- | Produce evidence for the entire left-to-right rebuild.
buildRows :: forall a. foreach (tree :: FingerTree a) (rows :: [a]) -> Rebuilt tree rows
buildRows tree [] = Rebuilt tree BuildEmpty
buildRows tree (row : rest) = case insert tree row of
    Inserted next headStep -> case buildRows next rest of
        Rebuilt out tailSteps -> Rebuilt out (BuildCons headStep tailSteps)

-- | Emit the row list after the elements already in the tree.
buildOrder :: Build tree rows out -> TreeOrder Leaves tree (rows ++ suffix) elements -> TreeOrder Leaves out suffix elements
buildOrder BuildEmpty before = before
buildOrder (BuildCons step rest) before = buildOrder rest (snocOrder step LeafOrder before)

-- | Starting from an empty tree, the emitted leaf list is the supplied row list.
rebuildOrder :: forall a (out :: FingerTree a). foreach (rows :: [a]) -> Build Empty rows out -> TreeOrder Leaves out '[] rows
rebuildOrder rows deriv = case appendNilR rows of
    Refl -> buildOrder deriv EmptyOrder
