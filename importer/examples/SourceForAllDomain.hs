{-# LANGUAGE AllowAmbiguousTypes #-}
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

-- | The erased type parameter of the witness domain changes.
module SourceForAllDomain where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Matchability (Matchability (..))

data Token (m :: Matchability) = Tok

type Pack :: Matchability -> Type
data Pack m where
    MkPack :: forall (m :: Matchability) (f :: Token m %Matchable -> Type). Bool -> Pack m

change :: forall (m :: Matchability) (n :: Matchability). (m :~: n) -> Pack m -> Pack n
change Refl (MkPack @_ @f value) = MkPack @n @f value
