{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE NoImplicitPrelude #-}
{-# OPTIONS_GHC -fno-worker-wrapper -fno-full-laziness -fno-cse -fno-do-eta-reduction #-}

module DepLinearTierBatch (worker, caller, relay, entry) where

import Data.Bool (Bool)

{-# NOINLINE worker #-}
worker :: (Bool %1 -> Bool) -> (Bool %1 -> Bool) -> Bool %1 -> Bool
worker _ _ p = p

{-# NOINLINE caller #-}
caller :: Bool %1 -> Bool
caller p = worker (\x -> x) (\x -> x) p

{-# NOINLINE relay #-}
relay :: Bool %1 -> Bool
relay p = caller p

{-# NOINLINE entry #-}
entry :: Bool %1 -> Bool
entry p = relay p
