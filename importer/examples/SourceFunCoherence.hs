{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitForAll #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE Modifiers #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeAbstractions #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeOperators #-}

module SourceFunCoherence where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Matchability (Matchability)

type Packed :: Matchability -> Type
data Packed m where
    MkPacked :: forall (m :: Matchability) (f :: Type %m -> Type). f Bool -> Packed m

-- Reconstruct the package with the same witness at the other function kind.
change :: forall (m :: Matchability) (n :: Matchability). (m :~: n) -> Packed m -> Packed n
change Refl (MkPacked @_ @f value) = MkPacked @n @f value
