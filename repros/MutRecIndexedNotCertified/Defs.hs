{-# LANGUAGE DependentTypes, NoListTuplePuns #-}

-- Mutually recursive functions on a Nat-indexed GADT get no source table,
-- even without polymorphic recursion and even though -ddump-totality reports
-- both functions as total. The identical mutual recursion on a parametric
-- datatype (Poly a) gets source tables.
--
-- Expected: Client.hs compiles (both okPoly and badIdx succeed).
-- Actual:   okPoly compiles; badIdx fails with GHC-83865 because shiftIdx
--           has no source table in Defs.hi (both at -O0 and at -O2).
module Defs (
    Nat (..),
    Fin (..),
    Poly (..),
    shiftPoly (..),
    shiftPolys (..),
    Idxs (..),
    shiftIdx (..),
    shiftIdxs (..),
) where

import GHC.List (List)

data Nat = Z | S Nat

data Fin (n :: Nat) where
    FZ :: Fin (S n)
    FS :: Fin n -> Fin (S n)

-- Control: mutual recursion over a Type parameter (certified).
data Poly a = PVar a | PCon (List (Poly a))

shiftPoly :: a -> Poly a -> Poly a
shiftPoly _ (PVar x) = PVar x
shiftPoly c (PCon xs) = PCon (shiftPolys c xs)

shiftPolys :: a -> List (Poly a) -> List (Poly a)
shiftPolys _ [] = []
shiftPolys c (x : xs) = shiftPoly c x : shiftPolys c xs

-- Bug: identical mutual recursion over a Nat-indexed GADT (not certified).
data Idxs (n :: Nat) where
    IVar :: Fin n -> Idxs n
    ICon :: List (Idxs n) -> Idxs n

shiftIdx :: Idxs n -> Idxs n
shiftIdx (IVar x) = IVar x
shiftIdx (ICon xs) = ICon (shiftIdxs xs)

shiftIdxs :: List (Idxs n) -> List (Idxs n)
shiftIdxs [] = []
shiftIdxs (x : xs) = shiftIdx x : shiftIdxs xs
