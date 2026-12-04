{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Native Core for the sequential I/O acceptance cases.
module SequentialIO (returnWorker, echoWorker, echo) where

import GHC.Exts (RealWorld, State#)

-- | Return a value and the incoming state token.
returnWorker :: a -> State# RealWorld -> (# State# RealWorld, a #)
returnWorker a s = (# s, a #)

-- | Pass the token and character from the read to the write.
echoWorker ::
    (State# RealWorld -> (# State# RealWorld, Char #)) ->
    (Char -> State# RealWorld -> (# State# RealWorld, () #)) ->
    State# RealWorld ->
    (# State# RealWorld, () #)
echoWorker readOne writeOne s = case readOne s of
    (# next, c #) -> writeOne c next

-- | The source-level action whose completed traces the specification describes.
echo :: IO ()
echo = getChar >>= putChar
