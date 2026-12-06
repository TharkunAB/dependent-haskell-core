{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeOperators #-}

{- | Real GHC Core example for Slice 9b-1 step 3: non-reflexive 'InstCo'
across differing index kinds (@a@ vs @Nat@) using 'GRefl' and @SelCo:All(kind)@.
-}
module DepInstCo where

import Data.Kind (Type)

data Nat = Z | S Nat

data P (k :: Type) (x :: k) = MkP

data EqT (a :: Type) (b :: Type) where
    ReflT :: EqT a a

castEq :: forall (a :: Type) (b :: Type). EqT a b -> a -> b
castEq ReflT x = x

castForallIdx ::
    forall (a :: Type).
    EqT (forall (n :: a). P a n) (forall (m :: Nat). P Nat m) ->
    (forall (n :: a). P a n) ->
    P Nat Z
castForallIdx eq f = (castEq eq f) @Z

castForallIdxVar ::
    forall (a :: Type) (x :: Nat).
    EqT (forall (n :: a). P a n) (forall (m :: Nat). P Nat m) ->
    (forall (n :: a). P a n) ->
    P Nat x
castForallIdxVar eq f = (castEq eq f) @x

useCastForallIdx :: P Nat Z
useCastForallIdx = castForallIdx ReflT (\ @n -> MkP)
