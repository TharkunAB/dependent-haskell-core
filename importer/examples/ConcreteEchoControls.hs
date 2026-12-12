-- | Companion native actions that use different requests from the positive echo.
module ConcreteEchoControls (sameEcho, echoToStderr, echoReadsTwice) where

import System.IO (getChar, hPutChar, putChar, stderr)

-- | Exercise the standard callbacks in the control compilation session.
sameEcho :: IO ()
sameEcho = getChar >>= putChar

-- | Use a different handle for the output request.
echoToStderr :: IO ()
echoToStderr = getChar >>= hPutChar stderr

-- | Perform a second input request before entering the write.
echoReadsTwice :: IO ()
echoReadsTwice = (getChar >> getChar) >>= putChar
