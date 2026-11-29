{-# LANGUAGE DependentTypes #-}
-- The definitions of Local.hs, without the type-level call.
module Provider where

data Nat = Z | S Nat

twice :: (a -> a) -> a -> a
twice f x = f (f x)

-- A higher-order call: no source table.
addTwo :: Nat -> Nat
addTwo n = twice S n
