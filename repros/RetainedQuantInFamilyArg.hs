{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeFamilies #-}
-- A 'foreach' inside the argument type of a type family (a higher-order
-- parameter that takes a retained binder) is rejected.
--
-- Expected: 'Apply' compiles. The same 'foreach' type is fine in the
-- signature of an ordinary function.
-- Actual:   GHC-43582 "Retained quantification is not supported in this type
--           position yet."
module RetainedQuantInFamilyArg where

import Data.Kind (Type)

type Apply :: (foreach (y :: Type) -> y -> y) -> Type
type family Apply g where
  Apply g = Bool
