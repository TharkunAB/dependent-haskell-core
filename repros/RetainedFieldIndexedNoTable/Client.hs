{-# LANGUAGE AllowAmbiguousTypes, DependentTypes, NoListTuplePuns #-}

module Client where

import Data.Type.Equality ((:~:) (Refl))
import Defs

stepO :: forall (n :: Nat) (k :: Nat) (t :: O n). sizeO (ONode k t) :~: S (sizeO t)
stepO = Refl

stepR :: forall (n :: Nat) (k :: Nat) (t :: R n). sizeR (RNode k t) :~: S (sizeR t)
stepR = Refl
