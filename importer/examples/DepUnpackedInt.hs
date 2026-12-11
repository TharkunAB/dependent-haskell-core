{-# LANGUAGE MagicHash #-}
-- Keep the divergent field as an argument to the constructor wrapper.
{-# OPTIONS_GHC -fno-strictness -funbox-strict-fields #-}

module DepUnpackedInt where

import GHC.Exts (Int (I#))

data Packed = Packed {-# UNPACK #-} !Int !Bool Bool

{-# NOINLINE pack #-}
pack :: Int -> Bool -> Bool -> Packed
pack = Packed

{-# NOINLINE stored #-}
stored :: Packed -> Int
stored (Packed n _ _) = n

{-# NOINLINE loop #-}
loop :: Bool
loop = loop

lazyPayload :: Int
lazyPayload = stored (pack (I# 7#) True loop)

strictKey :: Int
strictKey = stored (pack (I# 7#) loop True)

data Unsupported = Unsupported {-# UNPACK #-} !Word

unsupported :: Unsupported -> Bool
unsupported (Unsupported _) = True
