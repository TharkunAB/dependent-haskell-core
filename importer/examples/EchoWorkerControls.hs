{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Controls for the generic native read-and-write worker.
module EchoWorkerControls where

import Control.Exception (ErrorCall, displayException, try)
import Control.Monad (unless)
import Data.IORef (IORef, modifyIORef', newIORef, readIORef, writeIORef)
import Data.List (isPrefixOf)
import GHC.Exts (RealWorld, State#)
import GHC.IO (IO (..))
import SequentialIO (echoWorker)

type ReadWorker = State# RealWorld -> (# State# RealWorld, Char #)

type WriteWorker = Char -> State# RealWorld -> (# State# RealWorld, () #)

-- | Use the original token instead of the read result token.
{-# OPAQUE echoWithOldState #-}
echoWithOldState :: ReadWorker -> WriteWorker -> State# RealWorld -> (# State# RealWorld, () #)
echoWithOldState readOne writeOne input =
    case readOne input of (# _, char #) -> writeOne char input

-- | Supply a different character to the write.
{-# OPAQUE echoWithOtherChar #-}
echoWithOtherChar :: ReadWorker -> WriteWorker -> State# RealWorld -> (# State# RealWorld, () #)
echoWithOtherChar readOne writeOne input =
    case readOne input of (# next, _ #) -> writeOne '!' next

-- | Enter the write without demanding a read result.
{-# OPAQUE echoWithoutRead #-}
echoWithoutRead :: ReadWorker -> WriteWorker -> State# RealWorld -> (# State# RealWorld, () #)
echoWithoutRead _ writeOne input = writeOne '!' input

-- | Use an ordinary IO action as an explicit native state worker.
stateWorker :: IO a -> State# RealWorld -> (# State# RealWorld, a #)
stateWorker (IO worker) = worker

-- | Log every successful callback in order and check the failure cases.
main :: IO ()
main = do
    logRef <- newIORef []
    let readOne c = stateWorker (record logRef "read" c >> pure c)
        writeOne c = stateWorker (record logRef "write" c)
    mapM_ (\c -> IO (echoWorker (readOne c) writeOne)) ['\n', '\0', 'λ']
    events <- readIORef logRef
    unless (events == concatMap (\c -> [("read", c), ("write", c)]) ['\n', '\0', 'λ']) $
        fail "unexpected successful echo callbacks"
    writeIORef logRef []
    readFailure <- try (IO (echoWorker (stateWorker (error "read failed")) writeOne))
    expectFailure "read failed" readFailure
    readIORef logRef >>= \events' -> unless (null events') (fail "write entered after read failed")
    writeFailure <- try (IO (echoWorker (readOne 'x') (\_ -> stateWorker (error "write failed"))))
    expectFailure "write failed" writeFailure
    readIORef logRef >>= \events' -> unless (events' == [("read", 'x')]) (fail "unexpected failure trace")
    putStrLn "PASS native echo completes callbacks in order and propagates both failures"

-- | Add one successful callback to the test trace.
record :: IORef [(String, Char)] -> String -> Char -> IO ()
record ref request char = modifyIORef' ref (++ [(request, char)])

-- | Ensure the named failure reached the caller.
expectFailure :: String -> Either ErrorCall () -> IO ()
expectFailure label outcome = case outcome of
    Left err | isPrefixOf label (displayException err) -> pure ()
    _ -> fail ("expected " ++ label)
