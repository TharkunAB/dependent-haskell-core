{-# LANGUAGE DependentTypes #-}
-- A function with three or more arguments that matches on an argument
-- other than the first gets a source table only when another function of
-- the same module calls it. See Client.hs.
module Provider where

data Nat = Z | S Nat

-- Matches on the third argument. No other function calls it.
pick :: Nat -> Nat -> Nat -> Nat
pick a _ Z = a
pick a b (S n) = pick a b n

-- Matches on the second of three arguments. No other function calls it.
pickSecond :: Nat -> Nat -> Nat -> Nat
pickSecond a Z _ = a
pickSecond a (S n) b = pickSecond a n b

-- The same as 'pick', with a caller in this module.
pick' :: Nat -> Nat -> Nat -> Nat
pick' a _ Z = a
pick' a b (S n) = pick' a b n

-- This caller is the only difference between 'pick' and 'pick''.
callPick' :: Nat -> Nat
callPick' n = pick' n n n

-- Matches on the first argument. No other function calls it.
pickFirst :: Nat -> Nat -> Nat -> Nat
pickFirst Z a _ = a
pickFirst (S n) a b = pickFirst n a b

-- Two arguments, matches on the second. No other function calls it.
pickTwo :: Nat -> Nat -> Nat
pickTwo a Z = a
pickTwo a (S n) = pickTwo a n
