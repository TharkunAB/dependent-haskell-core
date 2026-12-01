{-# LANGUAGE AllowAmbiguousTypes, DependentTypes, NoListTuplePuns #-}

module Client where

import Data.Type.Equality ((:~:) (Refl))
import Defs

okSNat :: forall (n :: Nat) (s :: SNat n) (x :: Fin (S n)). useFinSNat (SS s) (FS x) :~: S (useFinSNat s x)
okSNat = Refl

badRet :: forall (n :: Nat) (x :: Fin (S n)). useFinRet (S n) (FS x) :~: S (useFinRet n x)
badRet = Refl
