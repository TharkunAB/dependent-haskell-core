{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitForAll #-}
{-# LANGUAGE Modifiers #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Use an imported matchability operand and a promoted constructor.
module DepMatchFlagClient where

import Data.Kind (Type)
import DepMatchFlag (At, Seen, Token (MkToken), choose (..), computed, promoted)
import GHC.Matchability (Matchability)

-- | Keep the constructor's parameter kind dependent on the imported flag.
reuse :: forall (m :: Matchability) (f :: Type %m -> Type). Seen m f ('MkToken @m @f)
reuse = promoted @m @f

-- | The kind of f contains the imported producer's checked equation.
reuseComputed :: forall (b :: Bool) (f :: Type %(choose b) -> Type). At b -> Token (choose b) f
reuseComputed = computed @b @f
