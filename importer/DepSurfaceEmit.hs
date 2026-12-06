{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Standalone GHC-free Surface Dependent Haskell @.ohs@ v4 emitter.

Usage:
  @dhcore-surface [--demo NAME] [--module NAME] [--entry NAME] [--list] [-o OUT.ohs]@

Elaborates a surface Dependent Haskell program ("DHCore.Dep.Surface.Demo")
directly into kernel derivations ('WfSig', 'CheckedDefs', 'HasType') and writes
a stamped @.ohs@ v4 artifact ready for @dhcore-check@, @dhcore-comb@, and
@scripts/emit-iota.sh@. Never links @-package ghc@.
-}
module Main (main) where

import DHCore.Dep.Surface (
    SProgram,
    progBoolNot,
    progNewtypeAge,
    progPlusTag,
    progRetainedCmp,
    progSysFId,
    progVecHead,
    progVecTail,
 )
import DHCoreHost.OHS (writeOhsFile)
import DHCoreHost.Surface (surfaceProgramToOhs)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)

data Opts = Opts
    { optDemo :: !String
    , optModule :: !(Maybe String)
    , optEntry :: !String
    , optOutput :: !(Maybe FilePath)
    , optList :: !Bool
    }

defaultOpts :: Opts
defaultOpts =
    Opts
        { optDemo = "vec-head"
        , optModule = Nothing
        , optEntry = "main"
        , optOutput = Nothing
        , optList = False
        }

usage :: String
usage = "usage: dhcore-surface [--demo NAME] [--module NAME] [--entry NAME] [--list] -o OUT.ohs"

demos :: [(String, String, SProgram)]
demos =
    [ ("bool-not", "SurfaceBoolNot", progBoolNot)
    , ("plus-tag", "SurfacePlusTag", progPlusTag)
    , ("vec-head", "SurfaceVecHead", progVecHead)
    , ("vec-tail", "SurfaceVecTail", progVecTail)
    , ("newtype-age", "SurfaceNewtypeAge", progNewtypeAge)
    , ("retained-cmp", "SurfaceRetainedCmp", progRetainedCmp)
    , ("sysf-id", "SurfaceSysFId", progSysFId)
    ]

lookupDemo :: String -> Maybe (String, SProgram)
lookupDemo target = go demos
  where
    go [] = Nothing
    go ((k, modNm, p) : rest)
        | k == target = Just (modNm, p)
        | otherwise = go rest

parseArgs :: [String] -> Either String Opts
parseArgs = go defaultOpts
  where
    go o [] = Right o
    go o ("--demo" : nm : rest) = go o{optDemo = nm} rest
    go _ ["--demo"] = Left "missing argument for --demo"
    go o ("--module" : nm : rest) = go o{optModule = Just nm} rest
    go _ ["--module"] = Left "missing argument for --module"
    go o ("--entry" : nm : rest) = go o{optEntry = nm} rest
    go _ ["--entry"] = Left "missing argument for --entry"
    go o ("-o" : path : rest) = go o{optOutput = Just path} rest
    go o ("--output" : path : rest) = go o{optOutput = Just path} rest
    go _ ["-o"] = Left "missing argument for -o"
    go _ ["--output"] = Left "missing argument for --output"
    go o ("--list" : rest) = go o{optList = True} rest
    go _ (flag : _) = Left ("unknown argument: " ++ flag)

die :: String -> IO a
die msg = hPutStrLn stderr ("dhcore-surface: " ++ msg) >> exitFailure

main :: IO ()
main = do
    args <- getArgs
    opts <- case parseArgs args of
        Left err -> die (err ++ "\n" ++ usage)
        Right o -> pure o
    if optList opts
        then mapM_ (\(k, m, _) -> putStrLn (k ++ " (" ++ m ++ ")")) demos
        else do
            outPath <- case optOutput opts of
                Nothing -> die ("missing -o OUT.ohs\n" ++ usage)
                Just p -> pure p
            (defaultMod, prog) <- case lookupDemo (optDemo opts) of
                Nothing -> die ("unknown demo: " ++ optDemo opts ++ " (use --list)")
                Just x -> pure x
            let modName = maybe defaultMod id (optModule opts)
            ohs <- case surfaceProgramToOhs modName (optEntry opts) prog of
                Left err -> die err
                Right m -> pure m
            writeOhsFile outPath ohs
            putStrLn ("wrote verified " ++ outPath ++ " (" ++ modName ++ "." ++ optEntry opts ++ ")")
