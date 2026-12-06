{-# LANGUAGE DependentTypes #-}

-- | Defines a non-structural function that gets no source table in its interface.
module Defs (Nat (..), f (..)) where

-- | Peano natural numbers.
data Nat = Z | S Nat

-- | Predecessor on natural numbers.
predN :: Nat -> Nat
predN Z = Z
predN (S n) = n

-- | Non-structural recursion: emits no T:f and no U:f in Defs.hi, so f is a VanillaId.
f :: Nat -> Bool
f Z = True
f n = f (predN (predN n))
