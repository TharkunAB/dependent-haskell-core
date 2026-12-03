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

-- | The field mentions its quantified function after the binder kind changes.
module SourceForAllBody where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Matchability (Matchability)

data Hold (a :: Type) = Hold a

type Poly :: Matchability -> Type
data Poly m where
    MkPoly :: forall (m :: Matchability). Hold (forall (f :: Type %m -> Type). f Bool -> f Bool) -> Poly m

change :: forall (m :: Matchability) (n :: Matchability). (m :~: n) -> Poly m -> Poly n
change Refl (MkPoly value) = MkPoly @n value
