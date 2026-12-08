{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
-- A visible type application of a type family pattern variable with a
-- higher-rank kind is rejected. The variable 'g' has a kind that starts
-- with a 'forall' after its first argument.
--
-- Expected: 'Use' compiles, with 'g n @Bool' a type of kind 'Type'.
-- Actual:   GHC-20967 "Cannot apply function of kind 'k0' to visible kind
--           argument 'Bool'."
-- Stock GHC 9.14.1 gives the same error for this program (with PolyKinds,
-- RankNTypes and DataKinds instead of DependentTypes). The limit is
-- inherited from GHC and is not specific to Dependent Haskell.
module TypeAppFunctionVarInType where

import Data.Kind (Type)

type Use :: (Bool -> forall (y :: Type). Type) -> Bool -> Type
type family Use g n where
  Use g n = g n @Bool
