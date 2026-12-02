{-# LANGUAGE DependentTypes #-}

-- Compile with: ghc -O0 -fno-code -ddump-totality -Wnon-positive-datatypes TotalityExistentialNonPositive.hs
--
-- Expected: compiles with no -Wnon-positive-datatypes warnings. Neither
--   'Join' nor 'LookupAt' is recursive, and both only wrap strictly positive
--   GADTs ('Star', 'Lookup') with an existential index of polymorphic kind 'a'.
-- Actual (rev b894f8af5a, Wave 9a): fails with GHC-92841 on both 'Join' and
--   'LookupAt' ("Datatype 'Join' is not strictly positive"), cascading into
--   [-Wnon-total-bindings] on every function that constructs or matches them
--   (including Data.Relation.Rewriting.Dependent.Join and
--   Data.List.Thinning.Dependent.LookupAt in dependent-math).
module TotalityExistentialNonPositive where

import Data.Kind (Type)
import GHC.List (List)

data N = Z | S N

data Star (r :: a -> a -> Type) (x :: a) (y :: a) where
    StarRefl :: Star r x x
    StarStep :: r x y -> Star r y z -> Star r x z

data Join (r :: a -> a -> Type) (x :: a) (y :: a) where
    MkJoin :: Star r x z -> Star r y z -> Join r x y

data Lookup (xs :: List a) (i :: N) (x :: a) where
    Here :: Lookup (x : xs) Z x
    There :: Lookup xs i x -> Lookup (y : xs) (S i) x

data LookupAt (xs :: List a) (i :: N) where
    MkLookupAt :: Lookup xs i x -> LookupAt xs i
