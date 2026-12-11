{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE UnboxedTuples #-}

module NativeSoloLinear (linearSelect) where

{-# NOINLINE linearSelect #-}
linearSelect :: (Bool %1 -> (# Bool #)) %1 -> Bool %1 -> Bool
linearSelect f b = case f b of
    (# field #) -> field
