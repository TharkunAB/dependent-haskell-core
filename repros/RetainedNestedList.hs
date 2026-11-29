{-# LANGUAGE DependentTypes #-}
-- A retained constructor field of type 'List E' is rejected when 'E'
-- contains a list of another type. 'List T', 'E' and 'List Bit' are
-- accepted, and a retained function argument of type 'List E' is accepted.
--
-- Expected: the module compiles.
-- Actual:   GHC-83605 at 'IsEs' and 'IsTss': "Each retained field must
--           appear directly or under one promoted constructor in a result
--           argument. ... The fields and result must have closed
--           structural index types." The result type is 'IsEs h'.
module RetainedNestedList where

import Data.Kind (Type)
import GHC.List (List)

data Bit = O | I

data T = Leaf | Node (List T)

data E = E T

type IsT :: List T -> Type
data IsT ts where
  IsT :: foreach (h :: List T) -> IsT h

type IsE :: E -> Type
data IsE e where
  IsE :: foreach (h :: E) -> IsE h

type IsBits :: List Bit -> Type
data IsBits bs where
  IsBits :: foreach (h :: List Bit) -> IsBits h

type IsEs :: List E -> Type
data IsEs es where
  IsEs :: foreach (h :: List E) -> IsEs h

type IsTss :: List (List T) -> Type
data IsTss tss where
  IsTss :: foreach (h :: List (List T)) -> IsTss h

lengthE :: foreach (h :: List E) -> Int
lengthE [] = 0
lengthE (_ : h) = 1 + lengthE h
