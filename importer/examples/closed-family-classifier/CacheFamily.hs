{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ExplicitForAll #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- Keep the family application in an exported type without reducing it.
module CacheFamily (Nat (..), NatH, FlipH, Obj, providerKeep, providerFlip, providerVersion) where

import Data.Kind (Type)

data Nat = Zero | Succ Nat
data NatH (a :: Nat) (b :: Nat) = NatH
data BoolH (a :: Bool) (b :: Bool) = BoolH

type FlipH :: forall obj. (obj -> obj -> Type) -> obj -> obj -> Type
data FlipH h a b = FlipH

type Obj :: forall obj. (obj -> obj -> Type) -> obj -> Type
type family Obj h a :: Type
type instance Obj NatH a = Int
type instance Obj BoolH a = Bool
type instance Obj (FlipH h) a = Obj h a

{-# NOINLINE providerKeep #-}
providerKeep :: [Obj NatH 'Zero] -> [Obj NatH 'Zero]
providerKeep xs = xs

{-# NOINLINE providerFlip #-}
providerFlip :: [Obj (FlipH NatH) 'Zero] -> [Obj (FlipH NatH) 'Zero]
providerFlip xs = xs

providerVersion :: Bool
providerVersion = True
