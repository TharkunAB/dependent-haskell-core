{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE Modifiers #-}

module DepMatchFlagApart where

import Data.Kind (Type)
import GHC.Matchability (M, Matchability, U)

data X = X
data Flags (m :: Matchability) where
    IsM :: Flags M
    IsU :: Flags U
data Arrows (f :: Type) where
    ArrowM :: Arrows (X %M -> X)
    ArrowU :: Arrows (X %U -> X)

onlyM :: Flags M -> X
onlyM IsM = X
onlyU :: Flags U -> X
onlyU IsU = X

arrowM :: Arrows (X %M -> X) -> X
arrowM ArrowM = X
arrowU :: Arrows (X %U -> X) -> X
arrowU ArrowU = X
