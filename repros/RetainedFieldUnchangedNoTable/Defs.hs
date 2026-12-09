{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

-- | Definitions for Client.hs. See the comment there.
module Defs (N (..), B (..), same (..), changed (..)) where

data N = Z | S N

data B where
    MkB :: foreach (m :: N) -> B

same :: B -> B
same (MkB m) = MkB m

changed :: B -> B
changed (MkB m) = MkB (S m)
