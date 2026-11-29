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
