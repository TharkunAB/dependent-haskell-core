{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeOperators #-}

-- | Lift equality through existential types with a shared witness.
module DepExists where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (..))

data Pair a b = Pair a b

type Explicit a = exists (w :: Type) | Pair w a

type Implicit a = exists (w :: Type). Pair w a

-- | Change the visible parameter under an explicit existential binder.
transportExplicit :: a :~: b -> Explicit a -> Explicit b
transportExplicit Refl p = p

-- | Lift nominal equality through an implicit existential binder.
congImplicit :: a :~: b -> Implicit a :~: Implicit b
congImplicit Refl = Refl
