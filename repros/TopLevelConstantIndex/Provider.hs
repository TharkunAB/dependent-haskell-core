{-# LANGUAGE DependentTypes #-}
-- An imported top-level constant cannot be a retained argument of a
-- function whose result type mentions that argument. See ClientPlain.hs and
-- ClientDep.hs. In this module itself, such a call compiles.
module Provider where

data Nat = Z | S Nat

data Res (n :: Nat) where
  Res :: Res n

two :: Nat
two = S (S Z)

count :: foreach (n :: Nat) -> Int
count Z = 0
count (S n) = 1 + count n

index :: foreach (n :: Nat) -> Res n
index _ = Res

