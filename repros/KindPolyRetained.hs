{-# LANGUAGE DependentTypes #-}
-- A retained constructor field whose type is a kind variable is rejected
-- when the field appears in the result type. The same field that does not
-- appear in the result type is accepted.
--
-- Expected: 'Is' and 'Found' compile (or a clear statement that a retained
--           field in a result index needs a closed type).
-- Actual:   'Found' compiles. 'Is' fails with GHC-83605: "Each retained field
--           must appear directly or under one promoted constructor in a
--           result argument. ... The fields and result must have closed
--           structural index types." The field 'y' does appear directly in
--           the result 'Is y'; the problem is the kind variable 'a'.
--           'IsBool', the same with a closed kind, compiles.
module KindPolyRetained where

import Data.Kind (Type)
import GHC.List (List)

data Nat = Z | S Nat

type Lookup :: forall a. List a -> Nat -> a -> Type
data Lookup xs i x where
  Here :: Lookup (x : xs) Z x

type LookupDec :: forall a. List a -> Nat -> Type
data LookupDec xs i where
  Found :: foreach (x :: a) -> Lookup xs i x -> LookupDec xs i

type IsBool :: Bool -> Type
data IsBool b where
  IsBool :: foreach (c :: Bool) -> IsBool c

type Is :: forall a. a -> Type
data Is x where
  Is :: foreach (y :: a) -> Is y
