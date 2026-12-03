{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitForAll #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE Modifiers #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeAbstractions #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeOperators #-}

-- | The field changes its function-binder kind and its argument type.
module SourceForAllCompose where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Matchability (Matchability)

data Hold (a :: Type) = Hold a

type Poly :: Matchability -> Type -> Type
data Poly m a where
    MkPoly :: forall (m :: Matchability) (a :: Type). Hold (forall (f :: Type %m -> Type). f a -> f a) -> Poly m a

change :: forall (m :: Matchability) (n :: Matchability) a b. (m :~: n) -> (a :~: b) -> Poly m a -> Poly n b
change Refl Refl (MkPoly value) = MkPoly @n @b value
