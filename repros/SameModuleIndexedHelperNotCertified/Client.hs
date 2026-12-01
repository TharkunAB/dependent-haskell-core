{-# LANGUAGE AllowAmbiguousTypes, DependentTypes #-}

module Client where

import Data.Type.Equality ((:~:) (Refl))
import Defs

okImp :: forall (n :: Nat) (s :: SNat n). gImp (SS s) :~: S (gImp s)
okImp = Refl

badSame :: forall (n :: Nat) (s :: SNat n). gSame (SS s) :~: S (gSame s)
badSame = Refl
