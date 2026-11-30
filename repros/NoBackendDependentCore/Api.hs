-- Compile with: ghc -package ghc Api.hs   (Mod.hs: a retained argument with an
--               indexed result; a retained argument with an Int result works)
-- Run with:     ./Api "$(ghc --print-libdir)" Mod.hs
--
-- 'compileToCoreSimplified' with 'noBackend' on a module with dependent
-- types.
--
-- Expected: the simplified Core of Mod.hs, as with the native backend
--           (comment out "backend = noBackend").
-- Actual:   "sorry! (unimplemented feature or known bug) ... Native
--           dependent Core cannot enter module compilation without an
--           object or bytecode backend." The same module compiles with
--           "ghc -fno-code". With the bytecode backend, the call works
--           but ignores -O.
--
-- Status:   fixed in 06c5df8c9a (26e31082ed). Verified 2026-11-30 on the
--           promoted flip-6 compiler: the call now fails with the proper
--           diagnostic GHC-47213 ("A module with retained dependent
--           types does not support compilation without an object or
--           bytecode backend") instead of the "sorry!" message, and
--           "ghc -fno-code" on Mod.hs works.
module Main (main) where

import GHC (CoreModule (..), compileToCoreSimplified, getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Driver.Backend (noBackend)
import GHC.Driver.DynFlags (DynFlags (..), GhcLink (..))
import System.Environment (getArgs)

main :: IO ()
main = do
  [libdir, file] <- getArgs
  cm <- runGhc (Just libdir) $ do
    dflags <- getSessionDynFlags
    _ <- setSessionDynFlags dflags {packageEnv = Just "-", backend = noBackend, ghcLink = NoLink}
    compileToCoreSimplified file
  print (length (cm_binds cm))
