{-# LANGUAGE MagicHash #-}

module DepStrictPrimitive where

import GHC.Exts (Char (C#), Char#, Int (I#), Int#)

data Fields = Fields Bool Int# Char#

{-# NOINLINE probe #-}
probe :: Fields -> Bool
probe (Fields _ n c) = case n of
    7# -> case c of
        'a'# -> True
        _ -> False
    _ -> False

{-# NOINLINE lazyLoop #-}
lazyLoop :: Bool
lazyLoop = lazyLoop

{-# NOINLINE sample #-}
sample :: Fields
sample = Fields lazyLoop 7# 'a'#

unboxInt :: Int -> Int#
unboxInt (I# n) = n

boxInt :: Bool -> Int
boxInt pick = case pick of True -> I# 7#; False -> I# 8#

boxChar :: Bool -> Char
boxChar pick = case pick of True -> C# 'a'#; False -> C# 'z'#

observe :: Bool
observe = probe sample

observedInteger :: Int
observedInteger = boxInt True

observedCharacter :: Char
observedCharacter = boxChar False
