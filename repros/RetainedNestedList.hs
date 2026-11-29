{-# LANGUAGE DependentTypes #-}
-- A retained constructor field of type 'List E' cannot be the result index
-- of its constructor when 'E' contains a list of another type ('IsEs',
-- 'IsTss'). As a result index, 'List T', 'E' and 'List Bit' are accepted.
-- A field of type 'List E' is also accepted when it does not occur in the
-- result type ('SomeEs'), or when an equality field relates it to the index
-- ('SomeEqEs'), and as a retained function argument ('lengthE').
--
-- Expected: the module compiles.
-- Actual:   GHC-83605 at 'IsEs' and 'IsTss': "Each retained field must
--           appear directly or under one promoted constructor in a result
--           argument. ... The fields and result must have closed
--           structural index types." The result type is 'IsEs h'.
module RetainedNestedList where

import Data.Kind (Type)
import Data.Type.Equality ((:~:))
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

data SomeEs where
  SomeEs :: foreach (h :: List E) -> SomeEs

type SomeEqEs :: List E -> Type
data SomeEqEs es where
  SomeEqEs :: foreach (h :: List E) -> es :~: h -> SomeEqEs es

lengthE :: foreach (h :: List E) -> Int
lengthE [] = 0
lengthE (_ : h) = 1 + lengthE h
