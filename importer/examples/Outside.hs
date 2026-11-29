{-# LANGUAGE NoImplicitPrelude #-}

{- | A module with bindings outside the subset of the importer. The importer
reports each of them, and checks the bindings that are in the subset.
-}
module Outside where

import GHC.Types (Bool (..), Int)
import OutsideHelper (Nat (..), fromLit)

newtype Wrap = Wrap Nat

class Pointed a where
    point :: a

instance Pointed Nat where
    point = Z

-- | A literal of a primitive type: outside the subset.
answer :: Int
answer = 42

-- | A newtype: outside the subset (its Core has casts).
unwrap :: Wrap -> Nat
unwrap (Wrap n) = n

-- | A class method call: outside the subset (dictionaries).
pointTwice :: (Pointed a) => (a -> a -> b) -> b
pointTwice f = f point point

{- | Mutual recursion: in the subset, as the fixed point of a tuple (Note
[Mutually recursive groups] in "DHCore.Import").
-}
isEven, isOdd :: Nat -> Bool
isEven Z = True
isEven (S n) = isOdd n
isOdd Z = False
isOdd (S n) = isEven n

{- | A mutually recursive group with a literal and a call of an imported
function: the group and its members are outside the subset.
-}
ping, pong :: Nat -> Nat
ping Z = fromLit 3
ping (S n) = pong n
pong Z = Z
pong (S n) = ping n

-- | In the subset.
pred :: Nat -> Nat
pred Z = Z
pred (S n) = n
