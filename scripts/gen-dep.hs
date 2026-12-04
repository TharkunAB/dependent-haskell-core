#!/usr/bin/env -S runhaskell -package-env=- -iscripts -i.
{- | Generate the structural syntax and proof modules of "DHCore.Dep".

Uses only GHC boot packages so it runs directly with @runhaskell@ or @runghc@.

Usage:
  scripts/gen-dep.hs <target>              -- write one module to stdout
  scripts/gen-dep.hs --write <target|all>  -- write module(s) to src/DHCore/Dep/...
-}
module Main (main) where

import Control.Monad (forM_)
import GenDep.Fresh (renderEq, renderFresh, renderScoped)
import GenDep.Indexed (renderIndexed, renderIndexedFixed, renderIndexedOperations, renderIndexedParams)
import GenDep.Lemmas (renderLemmas)
import GenDep.Params (renderParams)
import GenDep.Untyped (renderRuntime, renderUntyped)
import System.Directory (createDirectoryIfMissing)
import System.Environment (getArgs)
import System.Exit (die)
import System.FilePath (takeDirectory)

-- | Ordered table of generator targets: name, output path, and renderer.
targets :: [(String, FilePath, String)]
targets =
    [ ("lemmas", "src/DHCore/Dep/Lemmas.hs", renderLemmas)
    , ("fresh", "src/DHCore/Dep/Fresh.hs", renderFresh)
    , ("eq", "src/DHCore/Dep/Eq.hs", renderEq)
    , ("scoped", "src/DHCore/Dep/Scoped.hs", renderScoped)
    , ("params", "src/DHCore/Dep/Params.hs", renderParams)
    , ("untyped", "src/DHCore/Dep/Untyped.hs", renderUntyped)
    , ("runtime", "src/DHCore/Dep/EraseThm/RuntimeLemmas.hs", renderRuntime)
    , ("indexed", "src/DHCore/Dep/Indexed.hs", renderIndexed)
    , ("indexed-fixed", "src/DHCore/Dep/Indexed/Fixed.hs", renderIndexedFixed)
    , ("indexed-operations", "src/DHCore/Dep/Indexed/Operations.hs", renderIndexedOperations)
    , ("indexed-params", "src/DHCore/Dep/Indexed/Params.hs", renderIndexedParams)
    ]

lookupTarget :: String -> Maybe (FilePath, String)
lookupTarget name =
    case [(path, body) | (t, path, body) <- targets, t == name] of
        [hit] -> Just hit
        _ -> Nothing

usage :: String
usage =
    unlines $
        [ "usage: scripts/gen-dep.hs <target>"
        , "       scripts/gen-dep.hs --write <target|all>"
        , "targets: " ++ unwords [t | (t, _, _) <- targets]
        ]

writeTarget :: FilePath -> String -> IO ()
writeTarget path content = do
    createDirectoryIfMissing True (takeDirectory path)
    writeFile path content

main :: IO ()
main = do
    args <- getArgs
    case args of
        [name] -> case lookupTarget name of
            Just (_, body) -> putStr body
            Nothing -> die usage
        ["--write", "all"] ->
            forM_ targets $ \(_, path, body) -> writeTarget path body
        ["--write", name] -> case lookupTarget name of
            Just (path, body) -> writeTarget path body
            Nothing -> die usage
        _ -> die usage
