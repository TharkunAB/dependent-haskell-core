{-# LANGUAGE UnboxedTuples #-}

module SoloConsumer (readField, ignoreField, discardCall, keepFlag) where

import ExportedSolo (produce)

{-# NOINLINE readField #-}
readField :: Bool -> Bool -> Bool
readField choose payload = case produce choose payload of
    (# picked #) -> picked

{-# NOINLINE ignoreField #-}
ignoreField :: Bool -> Bool -> Bool
ignoreField choose payload = case produce choose payload of
    (# _ #) -> True

{-# NOINLINE discardCall #-}
discardCall :: Bool -> Bool -> Bool
discardCall choose payload = ignore (ignoreField choose payload)
  where
    ignore _ = True

-- Return an independent flag so the optimized consumer keeps a lifted result.
{-# NOINLINE keepFlag #-}
keepFlag :: Bool -> Bool -> Bool -> Bool
keepFlag choose payload flag = case produce choose payload of
    (# _ #) -> flag
