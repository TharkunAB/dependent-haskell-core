{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}
{-# OPTIONS_GHC -fno-strictness -fno-worker-wrapper #-}

module WrongSolo (usePair, usePrimitive, boxedControl) where

import Data.Tuple (Solo (MkSolo))
import GHC.Exts (Int (I#), Int#)

{-# NOINLINE pairWorker #-}
pairWorker :: Bool -> (# Bool, Bool #)
pairWorker b = (# b, True #)

usePair :: Bool -> Bool
usePair b = case pairWorker b of (# x, _ #) -> x

{-# NOINLINE primitiveWorker #-}
primitiveWorker :: Int -> (# Int# #)
primitiveWorker (I# x) = (# x #)

usePrimitive :: Int -> Int
usePrimitive n = case primitiveWorker n of (# x #) -> I# x

{-# NOINLINE boxedWorker #-}
boxedWorker :: Bool -> Solo Bool
boxedWorker b = MkSolo b

boxedControl :: Bool -> Bool
boxedControl b = case boxedWorker b of MkSolo x -> x
