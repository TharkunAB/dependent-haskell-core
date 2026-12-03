-- | Run the raw Core importer controls in one executable.
module RawChecks (main) where

import qualified RawDiscard
import qualified RawMatch
import qualified RawPrimitiveCast
import qualified RawPrimitiveIndex
import qualified RawVisibility
import System.Environment (getArgs, withArgs)

-- | Pass each probe the same arguments as its standalone entry point.
main :: IO ()
main = do
    args <- getArgs
    case args of
        [libdir, out, file] -> do
            withArgs [libdir] $ do
                RawDiscard.main
                RawMatch.main
                RawPrimitiveCast.main
                RawVisibility.main
            withArgs [libdir, out, file] RawPrimitiveIndex.main
        _ -> fail "expected LIBDIR OUTPUT-DIRECTORY PRIMITIVE-INDEX-FILE"
