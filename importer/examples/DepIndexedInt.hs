{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}

module DepIndexedInt where

data Nat = Z | S Nat

data SNat (n :: Nat) where
    SZ :: SNat Z
    SS :: SNat n -> SNat (S n)

observe :: SNat (S (S Z)) -> Int
observe = value
  where
    value :: SNat k -> Int
    value SZ = 0
    value (SS x) = 1 + value x

observed :: Int
observed = observe (SS (SS SZ))
