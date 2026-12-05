{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnliftedDatatypes #-}
{-# LANGUAGE UnliftedNewtypes #-}

-- | Unlifted datatypes and newtypes must be skipped until levity is tracked.
module DepUnliftedData (U (..), UN (..), mkU, mkUN, okBool) where

import GHC.Exts (Int#, RuntimeRep (IntRep), TYPE, UnliftedType)

data U :: UnliftedType where
    MkU :: U

newtype UN :: TYPE IntRep where
    MkUN :: Int# -> UN

mkU :: Bool -> U
mkU _ = MkU

mkUN :: Bool -> UN
mkUN _ = MkUN 1#

okBool :: Bool -> Bool
okBool x = x
