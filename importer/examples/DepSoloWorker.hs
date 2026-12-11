{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE UnboxedTuples #-}
{-# OPTIONS_GHC -fno-strictness -fno-worker-wrapper #-}

module DepSoloWorker (observe, demandField, ready, blocked, fieldBlocked, discarded) where

{-# NOINLINE worker #-}
worker :: Bool -> Bool -> (# Bool #)
worker input field =
    case input of
        False -> worker True field
        True -> (# field #)

{-# NOINLINE observe #-}
observe :: Bool -> Bool -> Bool
observe input field =
    case worker input field of
        (# _ #) -> True

{-# NOINLINE demandField #-}
demandField :: Bool -> Bool -> Bool
demandField input field =
    case worker input field of
        (# value #) -> value

{-# NOINLINE bottom #-}
bottom :: Bool
bottom = bottom

ready :: Bool
ready = observe False bottom

blocked :: Bool
blocked = observe bottom True

fieldBlocked :: Bool
fieldBlocked = demandField True bottom

discarded :: Bool
discarded = const True (observe bottom bottom)
