{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Standalone GHC-free Surface Dependent Haskell frontend CLI.

Usage:
  @dhcore-surface FILE.dhs -o OUT.ohs [--module NAME] [--entry NAME]@
  @dhcore-surface --emit-hs FILE.dhs -o OUT.hs [--module NAME] [--entry NAME]@
  @dhcore-surface --demo NAME -o OUT.ohs [--module NAME] [--entry NAME] [--emit-hs]@
  @dhcore-surface --list@

Parses @.dhs@ bytes inside the 100%-total kernel parser ("DHCore.Dep.Surface.Parse"),
elaborates directly into kernel derivations ('WfSig', 'CheckedDefs', 'HasType'),
and writes a stamped @.ohs@ artifact ready for @dhcore-check@, @dhcore-comb@,
MicroHs @eval.c@, and @scripts/emit-iota.sh@. With @--emit-hs@, prints the
parsed surface AST as standalone @-XDependentTypes@ Haskell for differential
testing against @dependent-ghc@. Never links @-package ghc@.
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
import DHCoreHost.Surface (parseSurfaceBytes, surfaceProgramToOhs)
import DHCoreHost.SurfaceHs (emitHaskellModule)
import qualified Data.ByteString as BS
import Data.Char (isAlphaNum, toUpper)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)

data Opts = Opts
    { optInput :: !(Maybe FilePath)
    , optDemo :: !(Maybe String)
    , optModule :: !(Maybe String)
    , optEntry :: !String
    , optOutput :: !(Maybe FilePath)
    , optEmitHs :: !Bool
    , optList :: !Bool
    }

defaultOpts :: Opts
defaultOpts =
    Opts
        { optInput = Nothing
        , optDemo = Nothing
        , optModule = Nothing
        , optEntry = "main"
        , optOutput = Nothing
        , optEmitHs = False
        , optList = False
        }

usage :: String
usage =
    unlines
        [ "usage:"
        , "  dhcore-surface FILE.dhs -o OUT.ohs [--module NAME] [--entry NAME]"
        , "  dhcore-surface --emit-hs FILE.dhs -o OUT.hs [--module NAME] [--entry NAME]"
        , "  dhcore-surface --demo NAME -o OUT.ohs [--module NAME] [--entry NAME] [--emit-hs]"
        , "  dhcore-surface --list"
        ]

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

-- | Derive a valid capitalized Haskell module name from a @.dhs@ file path.
defaultModuleFromPath :: FilePath -> String
defaultModuleFromPath path =
    let base = reverse (takeWhile (/= '/') (reverse path))
        stem = takeWhile (/= '.') base
        cleaned = filter isAlphaNum stem
     in case cleaned of
            [] -> "SurfaceMain"
            (c : cs) -> toUpper c : cs

parseArgs :: [String] -> Either String Opts
parseArgs = go defaultOpts
  where
    go o [] = Right o
    go o ("--demo" : nm : rest) = go o{optDemo = Just nm} rest
    go _ ["--demo"] = Left "missing argument for --demo"
    go o ("--module" : nm : rest) = go o{optModule = Just nm} rest
    go _ ["--module"] = Left "missing argument for --module"
    go o ("--entry" : nm : rest) = go o{optEntry = nm} rest
    go _ ["--entry"] = Left "missing argument for --entry"
    go o ("-o" : path : rest) = go o{optOutput = Just path} rest
    go o ("--output" : path : rest) = go o{optOutput = Just path} rest
    go _ ["-o"] = Left "missing argument for -o"
    go _ ["--output"] = Left "missing argument for --output"
    go o ("--emit-hs" : rest) = go o{optEmitHs = True} rest
    go o ("--list" : rest) = go o{optList = True} rest
    go _ (flag@('-' : _) : _) = Left ("unknown option: " ++ flag)
    go o (path : rest) = case optInput o of
        Nothing -> go o{optInput = Just path} rest
        Just _ -> Left ("unexpected extra input file: " ++ path)

die :: String -> IO a
die msg = hPutStrLn stderr ("dhcore-surface: " ++ msg) >> exitFailure

loadProgram :: Opts -> IO (String, SProgram)
loadProgram opts = case (optInput opts, optDemo opts) of
    (Just path, Nothing) -> do
        raw <- BS.readFile path
        prog <- case parseSurfaceBytes raw of
            Left err -> die (path ++ ": " ++ err)
            Right p -> pure p
        pure (defaultModuleFromPath path, prog)
    (Nothing, Just demoName) -> case lookupDemo demoName of
        Nothing -> die ("unknown demo: " ++ demoName ++ " (use --list)")
        Just x -> pure x
    (Just _, Just _) -> die "cannot combine an input .dhs file with --demo"
    (Nothing, Nothing) -> case lookupDemo "vec-head" of
        Nothing -> die "missing input .dhs file or --demo"
        Just x -> pure x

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
                Nothing -> die ("missing -o OUT\n" ++ usage)
                Just p -> pure p
            (defaultMod, prog) <- loadProgram opts
            let modName = maybe defaultMod id (optModule opts)
            if optEmitHs opts
                then do
                    let hsSrc = emitHaskellModule modName (optEntry opts) prog
                    writeFile outPath hsSrc
                    putStrLn ("wrote Haskell " ++ outPath ++ " (" ++ modName ++ "." ++ optEntry opts ++ ")")
                else do
                    ohs <- case surfaceProgramToOhs modName (optEntry opts) prog of
                        Left err -> die err
                        Right m -> pure m
                    writeOhsFile outPath ohs
                    putStrLn ("wrote verified " ++ outPath ++ " (" ++ modName ++ "." ++ optEntry opts ++ ")")
