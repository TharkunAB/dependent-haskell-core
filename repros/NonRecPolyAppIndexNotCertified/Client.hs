{-# LANGUAGE DependentTypes, NoListTuplePuns #-}

module Client where

import Data.Type.Equality ((:~:) (Refl))
import Defs

okPoly :: forall a (x :: a). maybeId (Just x) :~: Just x
okPoly = Refl

okMF :: forall (n :: Nat) (x :: Fin n). maybeFinSuccMF (MFJust x) :~: MFJust (FS x)
okMF = Refl

badId :: forall (n :: Nat) (x :: Fin n). maybeFinId (Just x) :~: Just x
badId = Refl

badSucc :: forall (n :: Nat) (x :: Fin n). maybeFinSucc (Just x) :~: Just (FS x)
badSucc = Refl
