{-# LANGUAGE DependentTypes #-}
-- A function without a source table (a higher-order call). A type-level
-- call of it runs the closed evaluator. See Client.hs.
module Provider where

data Nat = Z | S Nat

-- Type-level numerals at kind Nat: the certified three-guard
-- 'fromInteger' of the user's guide.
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

twice :: (a -> a) -> a -> a
twice f x = f (f x)

addTwo :: Nat -> Nat
addTwo n = twice S n
