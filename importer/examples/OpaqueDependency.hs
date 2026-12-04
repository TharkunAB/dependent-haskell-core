{-# LANGUAGE MagicHash #-}

-- | A binding may check relative to an opaque local dependency.
module OpaqueDependency (opaque, caller) where

import Unsafe.Coerce (unsafeCoerce)

{-# NOINLINE opaque #-}
opaque :: Int -> Bool
opaque = unsafeCoerce

-- | Only the signature of opaque is available to this caller.
caller :: Int -> Bool
caller x = opaque x
