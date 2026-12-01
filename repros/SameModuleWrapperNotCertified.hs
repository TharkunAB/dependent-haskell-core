{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- A non-recursive wrapper `f x y = g x y` around a certified recursive
-- function `g` gets no checked source equations during type checking of
-- its own module, even when exported with `f (..)`. Using `g x y` in a
-- retained argument (`useG`) compiles, while `f x y` (`useF`) fails with
-- GHC-83605 ("No checked source equations are available for 'f' in this
-- retained argument"). Importing `f (..)` from another module works.
--
-- Compile with: ghc -fno-code SameModuleWrapperNotCertified.hs
--
-- Expected: both `useG` and `useF` compile.
-- Actual:   `useG` compiles; `useF` fails with GHC-83605.
module SameModuleWrapperNotCertified (N (..), g (..), f (..), useG, useF) where

data N = Z | S N

data P (n :: N) where
    MkP :: P n

g :: N -> N -> N
g Z _ = Z
g (S x) y = g x y

f :: N -> N -> N
f x y = g x y

idP :: foreach (n :: N) -> P n -> P n
idP _ p = p

useG :: foreach (x :: N) (y :: N) -> P (g x y) -> P (g x y)
useG x y p = idP (g x y) p

useF :: foreach (x :: N) (y :: N) -> P (f x y) -> P (f x y)
useF x y p = idP (f x y) p
