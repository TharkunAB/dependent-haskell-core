{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

{- | Downstream Dependent Haskell module for multi-module @.ohs@ linking
tests. The member types of the mutually recursive group 'pingV' and 'pongV'
mention 'plus', a transparent row of @DepLinkUp.ohs@. The member types of
'pingH' and 'pongH' mention 'plus' through the local function 'halfPlus'.
-}
module DepLinkGroup (
    pingV,
    pongV,
    halfPlus,
    pingH,
    pongH,
) where

import DepLinkUp (Nat (..), Vec (..), plus (..))

-- | 'True' after an even number of steps.
pingV :: forall a. foreach (n :: Nat) -> Vec a (plus n Z) -> Nat -> Bool
pingV _ _ Z = True
pingV n v (S k) = pongV n v k

-- | 'True' after an odd number of steps.
pongV :: forall a. foreach (n :: Nat) -> Vec a (plus n Z) -> Nat -> Bool
pongV _ _ Z = False
pongV n v (S k) = pingV n v k

-- | A local function whose body uses 'plus'.
halfPlus :: Nat -> Nat
halfPlus Z = Z
halfPlus (S k) = S (plus k Z)

-- | 'True' after an even number of steps.
pingH :: forall a. foreach (n :: Nat) -> Vec a (halfPlus n) -> Nat -> Bool
pingH _ _ Z = True
pingH n v (S k) = pongH n v k

-- | 'True' after an odd number of steps.
pongH :: forall a. foreach (n :: Nat) -> Vec a (halfPlus n) -> Nat -> Bool
pongH _ _ Z = False
pongH n v (S k) = pingH n v k
