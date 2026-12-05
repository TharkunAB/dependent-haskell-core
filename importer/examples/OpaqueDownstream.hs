-- | Downstream callers of an upstream opaque assumption.
module OpaqueDownstream (downDirect, downTransitive, downClean) where

import OpaqueDependency (caller, independent, opaque)

-- | Directly call an assumed upstream binding.
{-# NOINLINE downDirect #-}
downDirect :: Int -> Bool
downDirect x = opaque x

-- | Transitively call an assumed upstream binding through a checked upstream caller.
{-# NOINLINE downTransitive #-}
downTransitive :: Int -> Bool
downTransitive x = caller x

-- | Depend only on a checked upstream binding with no assumptions.
downClean :: Bool
downClean = independent
