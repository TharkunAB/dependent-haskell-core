{-# LANGUAGE DependentTypes, NoListTuplePuns #-}

-- A function on an indexed GADT gets no source table when a constructor of
-- the GADT has a retained (foreach) field. The function is total, but other
-- modules cannot reduce it in types. The same function on a GADT with an
-- ordinary field gets a source table.
--
-- Expected: Client.hs compiles (stepR and stepO both succeed).
-- Actual:   stepO compiles; stepR fails with GHC-83865.
module Defs (
    Nat (..),
    R (..),
    O (..),
    sizeR (..),
    sizeO (..),
) where

data Nat = Z | S Nat

-- | A retained field.
data R (n :: Nat) where
    RLeaf :: R n
    RNode :: foreach (k :: Nat) -> R n -> R n

-- | The control: an ordinary field.
data O (n :: Nat) where
    OLeaf :: O n
    ONode :: Nat -> O n -> O n

sizeR :: forall {n :: Nat}. R n -> Nat
sizeR RLeaf = Z
sizeR (RNode _ t) = S (sizeR t)

sizeO :: forall {n :: Nat}. O n -> Nat
sizeO OLeaf = Z
sizeO (ONode _ t) = S (sizeO t)
