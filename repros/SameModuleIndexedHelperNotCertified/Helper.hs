{-# LANGUAGE DependentTypes #-}

module Helper (
    Nat (..),
    addSImp (..),
) where

data Nat = Z | S Nat

addSImp :: Nat -> Nat
addSImp x = S x
