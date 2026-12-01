{-# LANGUAGE DependentTypes, NoListTuplePuns #-}

module Client where

import Data.Type.Equality ((:~:) (Refl))
import Defs

okPoly :: forall a (x :: a). shiftPoly x (PVar x) :~: PVar x
okPoly = Refl

badIdx :: forall (n :: Nat) (x :: Fin n). shiftIdx (IVar x) :~: IVar x
badIdx = Refl
