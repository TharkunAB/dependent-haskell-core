{-# LANGUAGE NoImplicitPrelude #-}

{- | A module in the subset of the importer. Its simplified Core is the input
of the kernel. It uses only its own datatypes and the 'Bool' and list
types of GHC.
-}
module Demo where

import GHC.Types (Bool (..))

data Nat = Z | S Nat

data Pair a b = Pair a b

-- | The identity function.
identity :: a -> a
identity x = x

-- | Function composition.
compose :: (b -> c) -> (a -> b) -> a -> c
compose f g x = f (g x)

-- | Boolean negation.
not :: Bool -> Bool
not True = False
not False = True

-- | Addition.
plus :: Nat -> Nat -> Nat
plus Z m = m
plus (S n) m = S (plus n m)

-- | Multiplication.
times :: Nat -> Nat -> Nat
times Z _ = Z
times (S n) m = plus m (times n m)

-- | Map over a list.
mapList :: (a -> b) -> [a] -> [b]
mapList _ [] = []
mapList f (x : xs) = f x : mapList f xs

-- | Swap the components of a pair.
swap :: Pair a b -> Pair b a
swap (Pair x y) = Pair y x

-- | Whether a number is even.
even :: Nat -> Bool
even Z = True
even (S n) = not (even n)

two :: Nat
two = S (S Z)

three :: Nat
three = S two

six :: Nat
six = times two three

sixIsEven :: Bool
sixIsEven = even six

negated :: [Bool]
negated = mapList not [True, False, False]

swapped :: Pair Bool Nat
swapped = swap (Pair two True)
