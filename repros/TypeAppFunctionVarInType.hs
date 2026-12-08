{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
-- A visible type application of a function variable inside a type is
-- rejected. The variable 'g' has a type that starts with a 'forall' after
-- its first argument.
--
-- Expected: 'Use' compiles, with 'g n @Bool' a type of kind 'Type'.
-- Actual:   GHC-20967 "Cannot apply function of kind 'k0' to visible kind
--           argument 'Bool'."
module TypeAppFunctionVarInType where

import Data.Kind (Type)

type Use :: (Bool -> forall (y :: Type). Maybe y) -> Bool -> Type
type family Use g n where
  Use g n = Maybe (g n @Bool)
