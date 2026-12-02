{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- Compile with: ghc -O0 -fno-code -ddump-totality -Wnon-total-bindings TotalityForeachSubtermNotTracked.hs
--
-- Expected: both 'f1' and 'f2' are reported 'total' (with no warnings):
--   both retained arguments strictly decrease on every recursive call
--   (S p' -> p' and _ : xs' -> xs').
-- Actual (rev b894f8af5a, Wave 9a): fails with GHC-92842
--   ("recursion does not decrease") on both 'f1' and 'f2'. Affects
--   Data.Lattice.FixedPoint.Dependent.{listDecEqLe,listSlackLe} and
--   DHCore.Dep.Roles.bumpAtMono.
module TotalityForeachSubtermNotTracked where

import Data.Kind (Type)
import GHC.List (List)

data N = Z | S N

data P :: N -> List N -> Type where
    PN :: P n []
    PZ :: P Z (x : xs)
    PS :: P n xs -> P (S n) (x : xs)

f1 :: foreach (p :: N) (xs :: List N) -> P p xs
f1 _ [] = PN
f1 Z (_ : _) = PZ
f1 (S p) (_ : xs) = PS (f1 p xs)

f2 :: foreach (p :: N) (xs :: List N) -> P p xs
f2 p xs = case xs of
    [] -> PN
    _ : xs' -> case p of
        Z -> PZ
        S p' -> PS (f2 p' xs')
