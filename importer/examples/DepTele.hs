{-# LANGUAGE DependentTypes #-}

{- | Retained constructor telescopes for the second kernel (slice 4): an
equation after a retained field mentions the field, in the order of Pico
(thesis, chapter 5). The worker binds the coercion between the fields
(@dcTeleBndrs@), and a match binds it in the same place.
-}
module DepTele where

data Nat = Z | S Nat

data Cmp (n :: Nat) where
    MkLt :: foreach (z :: Nat) -> (n ~ S z) => Bool -> Cmp n

mkOne :: Cmp (S Z)
mkOne = MkLt Z True

unLt :: Cmp n -> Bool
unLt (MkLt _ b) = b

oneB :: Bool
oneB = unLt mkOne
