{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

module ExportedSolo (produce, observe, ignored, machineInt, machineWord, pairResult, unliftedField) where

import GHC.Exts (Int#, Word#)

{-# NOINLINE produce #-}
produce :: Bool -> Bool -> (# Bool #)
produce choose payload = case choose of
    False -> (# payload #)
    True -> (# payload #)

{-# NOINLINE observe #-}
observe :: Bool -> Bool -> Bool
observe choose payload = case produce choose payload of
    (# picked #) -> picked

{-# NOINLINE ignored #-}
ignored :: Bool -> Bool -> Bool
ignored choose payload = case produce choose payload of
    (# _ #) -> True

machineInt :: Bool -> Int#
machineInt b = case b of False -> 0#; True -> 1#

machineWord :: Bool -> Word#
machineWord b = case b of False -> 0##; True -> 1##

pairResult :: Bool -> Bool -> (# Bool, Bool #)
pairResult left right = (# left, right #)

unliftedField :: Bool -> (# Int# #)
unliftedField b = case b of False -> (# 0# #); True -> (# 1# #)
