{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

{- | Downstream Dependent Haskell module for multi-module @.ohs@ linking
tests. The member types of the mutually recursive group 'pingV' and 'pongV'
mention 'plus', a transparent row of @DepLinkUp.ohs@. The member types of
'pingH' and 'pongH' mention 'plus' through the local function 'halfPlus'.
The group 'pingE' and 'pongE' is outside the subset, because it uses
'isPrefixOf'. Its members are assumed rows with open types, and 'afterE'
must still check.
-}
module DepLinkGroup (
    pingV,
    pongV,
    halfPlus,
    pingH,
    pongH,
    pingE,
    pongE,
    afterE,
) where

import Data.List (isPrefixOf)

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

-- | 'pingV' with a use of 'isPrefixOf', which is outside the subset.
pingE :: forall a. foreach (n :: Nat) -> Vec a (plus n Z) -> Nat -> Bool
pingE _ _ Z = isPrefixOf [True] [True]
pingE n v (S k) = pongE n v k

-- | 'pongV' in the group of 'pingE'.
pongE :: forall a. foreach (n :: Nat) -> Vec a (plus n Z) -> Nat -> Bool
pongE _ _ Z = False
pongE n v (S k) = pingE n v k

-- | A row after the assumed rows 'pingE' and 'pongE'.
afterE :: Nat
afterE = S Z
