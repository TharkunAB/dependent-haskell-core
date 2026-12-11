{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -fno-spec-constr #-}

-- | First-order structural recursion from ordinary compiler output.
module DepStructuralFix where

data Nat = Z | S Nat

data NatList a = Nil | Cons a (NatList a)

-- | Count the constructors on the tail spine.
listLength :: NatList Nat -> Nat
listLength Nil = Z
listLength (Cons _ xs) = S (listLength xs)

-- | Recurse on the first list and return a function of the second list.
listAppend :: NatList Nat -> NatList Nat -> NatList Nat
listAppend Nil ys = ys
listAppend (Cons x xs) ys = Cons x (listAppend xs ys)

-- | A recursive call that rebuilds its argument.
listRebuild :: NatList Nat -> Nat
listRebuild Nil = Z
listRebuild (Cons _ xs) = S (listRebuild (Cons Z xs))

data NatTree = Leaf | Branch NatTree Nat NatTree

-- | Mirror both recursive fields. Keep the payload between them.
treeMirror :: NatTree -> NatTree
treeMirror Leaf = Leaf
treeMirror (Branch l x r) = Branch (treeMirror r) x (treeMirror l)
