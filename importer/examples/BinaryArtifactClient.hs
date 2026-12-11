{-# LANGUAGE Logical #-}

module BinaryArtifactClient (useFirst, useSecond) where

import MixedProvider (first, second)

useFirst :: Bool
useFirst = first False True

useSecond :: Bool
useSecond = second False True
