{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ExplicitForAll #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | One ordinary open family across distinct object kinds.
module ClassifierProvider (Nat (..), LiftH, NatH, BoolH, FlipH, Obj) where

import Data.Kind (Type)

data Nat = Zero | Succ Nat

data LiftH (a :: Type) (b :: Type) = LiftH

data NatH (a :: Nat) (b :: Nat) = NatH

data BoolH (a :: Bool) (b :: Bool) = BoolH

type FlipH :: forall obj. (obj -> obj -> Type) -> obj -> obj -> Type
data FlipH h a b = FlipH

type Obj :: forall obj. (obj -> obj -> Type) -> obj -> Type
type family Obj h a :: Type

type instance Obj LiftH a = Bool

type instance Obj NatH a = Int

type instance Obj BoolH a = Bool

type instance Obj (FlipH h) a = Obj h a
