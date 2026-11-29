{-# LANGUAGE DependentTypes #-}

{- | A module with a retained argument. Its Core has a dependent function
type, which is outside the subset of the importer.
-}
module Dependent where

data Nat = Z | S Nat

data Vec a (n :: Nat) where
    VNil :: Vec a Z
    VCons :: a -> Vec a n -> Vec a (S n)

-- | Outside the subset: a retained argument and an indexed result type.
replicateVec :: forall a. foreach (n :: Nat) -> a -> Vec a n
replicateVec Z _ = VNil
replicateVec (S n) x = VCons x (replicateVec n x)

-- | In the subset.
double :: Nat -> Nat
double Z = Z
double (S n) = S (S (double n))
