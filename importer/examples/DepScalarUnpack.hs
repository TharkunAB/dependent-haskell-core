{-# LANGUAGE MagicHash #-}
-- Keep the divergent field as an argument to the constructor wrapper.
{-# OPTIONS_GHC -fno-strictness -funbox-strict-fields #-}

module DepScalarUnpack where

import GHC.Exts (Int (I#), Word (W#))

newtype Prefix = Prefix Int

data PrefixBox = PrefixBox {-# UNPACK #-} !Prefix !Bool Bool

{-# NOINLINE packPrefix #-}
packPrefix :: Prefix -> Bool -> Bool -> PrefixBox
packPrefix = PrefixBox

{-# NOINLINE storedPrefix #-}
storedPrefix :: PrefixBox -> Int
storedPrefix (PrefixBox (Prefix n) _ _) = n

{-# NOINLINE intLoop #-}
intLoop :: Int
intLoop = intLoop

{-# NOINLINE boolLoop #-}
boolLoop :: Bool
boolLoop = boolLoop

prefixFinite :: Int
prefixFinite = storedPrefix (packPrefix (Prefix (I# 7#)) True boolLoop)

prefixDemand :: Int
prefixDemand = storedPrefix (packPrefix (Prefix intLoop) True False)

data PairBox = PairBox {-# UNPACK #-} !Int {-# UNPACK #-} !Word

{-# NOINLINE packPair #-}
packPair :: Int -> Word -> PairBox
packPair = PairBox

{-# NOINLINE storedWord #-}
storedWord :: PairBox -> Word
storedWord (PairBox _ n) = n

{-# NOINLINE wordLoop #-}
wordLoop :: Word
wordLoop = wordLoop

pairFinite :: Word
pairFinite = storedWord (packPair (I# 7#) (W# 0##))

pairDemandInt :: Word
pairDemandInt = storedWord (packPair intLoop (W# 0##))

pairDemandWord :: Word
pairDemandWord = storedWord (packPair (I# 7#) wordLoop)
