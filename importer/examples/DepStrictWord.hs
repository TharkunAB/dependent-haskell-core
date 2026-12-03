{-# LANGUAGE MagicHash #-}

module DepStrictWord where

import GHC.Exts (Word (W#), Word#)

boxWord :: Bool -> Word
boxWord pick = case pick of True -> W# 42##; False -> W# 0##

unboxWord :: Word -> Word#
unboxWord (W# w) = w

chosen :: Word
chosen = boxWord True
