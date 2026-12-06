{-# LANGUAGE DependentTypes #-}

{- | Client of "DepWithheldUn": uses opaque 'uninterpTy' in a type and calls
'halfW' and 'halfU' at value level.
-}
module DepWithheldUnClient (
    stuckUninterp,
    callHalfW,
    callHalfU,
    callHalfV,
) where

import DepWithheldUn

-- | @U:uninterpTy (S Z)@ is an opaque family with no equations; identity checks.
stuckUninterp :: uninterpTy (S Z) -> uninterpTy (S Z)
stuckUninterp x = x

-- | Value-level call to the withheld function 'halfW'.
callHalfW :: Nat -> Nat
callHalfW n = halfW n

-- | Value-level call to the withheld uninterpreted function 'halfU'.
callHalfU :: Nat -> Nat
callHalfU n = halfU n

-- | Value-level call to the uncertified function 'halfV'.
callHalfV :: Nat -> Nat
callHalfV n = halfV n
