{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE NoImplicitPrelude #-}
{-# OPTIONS_GHC -fno-worker-wrapper -fno-full-laziness -fno-cse -fno-do-eta-reduction #-}

module DepLinearTierBatch (worker, caller, relay, entry, fork, allTiers) where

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

type Combine = Bool %1 -> Bool %1 -> Bool

{-# NOINLINE fork #-}
fork :: Bool %1 -> Bool %1 -> Combine %1 -> Bool
fork p q k = k (caller p) (caller q)

{-# NOINLINE allTiers #-}
allTiers ::
    Bool ->
    Bool %1 ->
    Bool %1 ->
    Combine %1 ->
    Bool %1 ->
    Bool %1 ->
    Combine %1 ->
    Combine %1 ->
    Bool
allTiers _ p q k r s l combine = combine (fork p q k) (fork r s l)
