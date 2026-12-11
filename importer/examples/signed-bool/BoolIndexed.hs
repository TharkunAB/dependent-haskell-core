{-# LANGUAGE DependentTypes, LogicalTypes #-}
module BoolIndexed
  ( NotNot, IdB, doubleNegation, flipB (..), Pair(..), example, observeTF ) where

import Data.Type.Equality ((:~:)(Refl))

flipB :: Bool -> Bool
flipB False = True
flipB True = False

type NotNot :: Bool %L -> Bool
type NotNot = \b -> flipB (flipB b)

type IdB :: Bool %L -> Bool
type IdB = \b -> b

doubleNegation :: foreach (b %L :: Bool) -> flipB (flipB b) :~: b
doubleNegation False = Refl
doubleNegation True = Refl

data Pair (b :: Bool) (c :: Bool) where
  Pair :: foreach (b :: Bool) -> foreach (c :: Bool) -> Pair b c

example :: Pair (NotNot True) (NotNot False)
example = Pair True False

observeTF :: Pair True False -> (Bool, Bool)
observeTF (Pair b c) = (b, c)
