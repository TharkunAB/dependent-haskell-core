{-# LANGUAGE AllowAmbiguousTypes, DependentTypes, NoListTuplePuns #-}

module Client where

import Data.Type.Equality ((:~:) (Refl))
import Defs

okRen :: forall (x :: Nat) (y :: Nat). ren (TVar x) y :~: TVar y
okRen = Refl

okT :: forall (y :: Nat). mkT y :~: MkT y
okT = Refl

badMk :: forall (y :: Nat). mkTVar y :~: TVar y
badMk = Refl
