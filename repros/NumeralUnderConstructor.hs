{-# LANGUAGE DependentTypes #-}

{- | A numeral literal as the argument of a constructor in a type. The
numeral gets kind Natural instead of the expected kind Nat (GHC-83865).
A numeral as a direct argument of a function (@pick 1@) works.
-}
module NumeralUnderConstructor where

import Data.Type.Equality ((:~:) (Refl))

data Nat = Z | S Nat

instance Num Nat where
  fromInteger n
    | n < 0 = error "negative"
    | n == 0 = Z
    | otherwise = S (fromInteger (n - 1))
  m + Z = m
  m + S n = S (m + n)
  _ * _ = Z
  abs n = n
  signum n = n
  negate n = n

pick :: Nat -> Maybe Nat
pick n = Just n

direct :: pick 1 :~: Just (S Z)
direct = Refl

underJust :: pick 1 :~: Just 1
underJust = Refl
