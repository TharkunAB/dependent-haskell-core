{-# LANGUAGE MagicHash #-}

-- | Lifted arguments with concrete IEEE results.
module DepFloating where

import GHC.Exts (Double#, Float#)

-- | Return the binary32 encoding of three halves.
fraction :: Bool -> Float#
fraction _ = 1.5#

-- | Keep the IEEE sign bit of double zero.
negativeZero :: Bool -> Double#
negativeZero _ = -0.0##
