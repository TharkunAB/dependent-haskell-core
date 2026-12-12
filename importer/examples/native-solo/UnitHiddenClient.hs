module UnitHiddenClient (use) where

import SoloConsumer (ignoreField)

{-# NOINLINE use #-}
use :: Bool -> Bool -> Bool -> Bool
use choose payload flag = case ignoreField choose payload of
    False -> False
    True -> flag
