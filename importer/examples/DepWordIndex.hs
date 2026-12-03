{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE MagicHash #-}

-- | Machine Word# values in erased GADT indices and strict literal cases.
module DepWordIndex where

import Data.Kind (Type)
import GHC.Exts (Word#)

data WordTag :: Word# -> Type where
    ZeroWord :: WordTag 0##
    AnyWord :: forall (n :: Word#). WordTag n

nonzero :: WordTag 17## -> Bool
nonzero AnyWord = True

atZero :: WordTag 0## -> Bool
atZero ZeroWord = True
atZero AnyWord = False

unsigned :: Bool -> Word#
unsigned True = 17##
unsigned False = 0##

selected :: Bool -> Bool
selected b = case unsigned b of
    17## -> True
    _ -> False

observed :: [Bool]
observed = [nonzero AnyWord, atZero ZeroWord, atZero AnyWord, selected True, selected False]
