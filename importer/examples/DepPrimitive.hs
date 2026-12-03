{-# LANGUAGE MagicHash #-}

-- | Lifted arguments with concrete unboxed results.
module DepPrimitive (signed, character, selectSigned, selectCharacter) where

import GHC.Exts (Char#, Int#)

signed :: Bool -> Int#
signed _ = -7#

character :: Bool -> Char#
character _ = 'λ'#

-- | The default returns the exact signed value supplied by the caller.
selectSigned :: (Bool -> Int#) -> Bool -> Int#
selectSigned f b = case f b of
    -7# -> 3#
    2# -> -2#
    n -> n

-- | Observe a non-ASCII character supplied by the caller.
selectCharacter :: (Bool -> Char#) -> Bool -> Bool
selectCharacter f b = case f b of
    'λ'# -> True
    _ -> False
