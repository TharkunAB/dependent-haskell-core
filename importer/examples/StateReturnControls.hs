{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Native controls for the state and lifted fields of a return worker.
module StateReturnControls where

import Control.Exception (ErrorCall, displayException, evaluate, try)
import Data.List (isPrefixOf)
import GHC.Exts (RealWorld, State#, realWorld#)
import GHC.IO (IO (..))
import SequentialIO (returnWorker)

-- | Return a different state token at the same native type.
{-# OPAQUE replaceState #-}
replaceState :: a -> State# RealWorld -> (# State# RealWorld, a #)
replaceState a _ = (# realWorld#, a #)

-- | Swap the two runtime lanes.
{-# OPAQUE swappedResult #-}
swappedResult :: a -> State# RealWorld -> (# a, State# RealWorld #)
swappedResult a s = (# a, s #)

-- | Use an unboxed unit instead of the state token.
{-# OPAQUE unitState #-}
unitState :: a -> (# #) -> (# (# #), a #)
unitState a u = (# u, a #)

-- | Force the lifted field before issuing the native result.
{-# OPAQUE forcePayload #-}
forcePayload :: a -> State# RealWorld -> (# State# RealWorld, a #)
forcePayload a s = seq a (# s, a #)

-- | Demand the tuple while ignoring its lifted field, then demand the same field.
main :: IO ()
main = do
    let bad = error "state-return payload demanded" :: Bool
    ignored <- IO $ \s -> case returnWorker bad s of (# next, _ #) -> (# next, True #)
    forced <- try (IO (returnWorker bad) >>= evaluate) :: IO (Either ErrorCall Bool)
    case (ignored, forced) of
        (True, Left err)
            | isPrefixOf "state-return payload demanded" (displayException err) ->
                putStrLn "PASS native state return keeps the lifted field lazy"
        _ -> fail "unexpected native state-return demand"
