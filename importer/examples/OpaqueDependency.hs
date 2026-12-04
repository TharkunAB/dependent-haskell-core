-- | A binding may check relative to an opaque local dependency.
module OpaqueDependency (opaque, caller, throughCaller, independent) where

import Unsafe.Coerce (unsafeCoerce)

{-# NOINLINE opaque #-}
opaque :: Int -> Bool
opaque = unsafeCoerce

-- | Only the signature of opaque is available to this caller.
{-# NOINLINE caller #-}
caller :: Int -> Bool
caller x = opaque x

-- | A second call preserves the original assumption.
throughCaller :: Int -> Bool
throughCaller x = caller x

-- | This binding has no dependency on the opaque definition.
independent :: Bool
independent = True
