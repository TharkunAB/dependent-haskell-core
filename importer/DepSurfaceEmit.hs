{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Standalone GHC-free Surface Dependent Haskell frontend CLI.

Usage:
  @dhcore-surface FILE.dhs -o OUT.ohs [--module NAME] [--entry NAME]@
  @dhcore-surface --emit-hs FILE.dhs -o OUT.hs [--module NAME] [--entry NAME]@
  @dhcore-surface --from-ohs FILE.ohs -o OUT.dhs [--entry NAME]@
  @dhcore-surface --demo NAME -o OUT.ohs [--module NAME] [--entry NAME] [--emit-hs]@
  @dhcore-surface --list@

Parses @.dhs@ bytes inside the 100%-total kernel parser ("DHCore.Dep.Surface.Parse"),
elaborates directly into kernel derivations ('WfSig', 'CheckedDefs', 'HasType'),
and writes a stamped @.ohs@ artifact ready for @dhcore-check@, @dhcore-comb@,
MicroHs @eval.c@, and @scripts/emit-iota.sh@. With @--from-ohs@, renders a
standalone or bundled @.ohs@ artifact back to lossless @.dhs@ source text. With
@--emit-hs@, prints a parsed @.dhs@ module or program as standalone
@-XDependentTypes@ Haskell for differential testing or native compilation with
@dependent-ghc@. Never links @-package ghc@.
-}
module Main (main) where

import DHCore.Dep.Surface (
    ParsedFile (..),
    SProgram,
    progBoolNot,
    progNewtypeAge,
    progPlusTag,
    progRetainedCmp,
    progSysFId,
    progVecHead,
    progVecTail,
 )
import DHCoreHost.OHS (ohsModuleName, readOhsFile, writeOhsFile)
import DHCoreHost.Surface (parseSurfaceFileBytes, surfaceFileToOhs)
import DHCoreHost.SurfaceDhs (renderOhsToDhs)
import DHCoreHost.SurfaceHs (emitHaskellFile)
import qualified Data.ByteString as BS
import Data.Char (isAlphaNum, toUpper)
import Data.Maybe (fromMaybe)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)

data Opts = Opts
    { optInput :: !(Maybe FilePath)
    , optDemo :: !(Maybe String)
    , optFromOhs :: !(Maybe FilePath)
    , optModule :: !(Maybe String)
    , optEntry :: !(Maybe String)
    , optOutput :: !(Maybe FilePath)
    , optEmitHs :: !Bool
    , optList :: !Bool
    }

defaultOpts :: Opts
defaultOpts =
    Opts
        { optInput = Nothing
        , optDemo = Nothing
        , optFromOhs = Nothing
        , optModule = Nothing
        , optEntry = Nothing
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
        , "  dhcore-surface --from-ohs FILE.ohs -o OUT.dhs [--entry NAME]"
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
    go o ("--from-ohs" : path : rest) = go o{optFromOhs = Just path} rest
    go _ ["--from-ohs"] = Left "missing argument for --from-ohs"
    go o ("--module" : nm : rest) = go o{optModule = Just nm} rest
    go _ ["--module"] = Left "missing argument for --module"
    go o ("--entry" : nm : rest) = go o{optEntry = Just nm} rest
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

loadSurfaceFile :: Opts -> IO (String, ParsedFile)
loadSurfaceFile opts = case (optInput opts, optDemo opts) of
    (Just path, Nothing) -> do
        raw <- BS.readFile path
        pf <- case parseSurfaceFileBytes raw of
            Left err -> die (path ++ ": " ++ err)
            Right p -> pure p
        pure (defaultModuleFromPath path, pf)
    (Nothing, Just demoName) -> case lookupDemo demoName of
        Nothing -> die ("unknown demo: " ++ demoName ++ " (use --list)")
        Just (modNm, p) -> pure (modNm, ParsedProgram p)
    (Just _, Just _) -> die "cannot combine an input .dhs file with --demo"
    (Nothing, Nothing) -> case lookupDemo "vec-head" of
        Nothing -> die "missing input .dhs file or --demo"
        Just (modNm, p) -> pure (modNm, ParsedProgram p)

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
            case optFromOhs opts of
                Just ohsPath -> do
                    if optEmitHs opts
                        then die "cannot combine --from-ohs with --emit-hs (render to .dhs first, then run --emit-hs)"
                        else pure ()
                    case (optInput opts, optDemo opts) of
                        (Nothing, Nothing) -> pure ()
                        _ -> die "cannot combine --from-ohs with an input .dhs file or --demo"
                    ohs <-
                        readOhsFile ohsPath >>= \case
                            Left err -> die (ohsPath ++ ": " ++ err)
                            Right m -> pure m
                    dhsSrc <- case renderOhsToDhs (optEntry opts) ohs of
                        Left err -> die (ohsPath ++ ": " ++ err)
                        Right s -> pure s
                    writeFile outPath dhsSrc
                    putStrLn ("wrote .dhs " ++ outPath ++ " (from " ++ ohsModuleName ohs ++ ")")
                Nothing -> do
                    (defaultMod, pf) <- loadSurfaceFile opts
                    let modName = fromMaybe defaultMod (optModule opts)
                        entryName = fromMaybe "main" (optEntry opts)
                    if optEmitHs opts
                        then do
                            let hsSrc = emitHaskellFile modName entryName pf
                            writeFile outPath hsSrc
                            case pf of
                                ParsedModule _ ->
                                    putStrLn ("wrote Haskell " ++ outPath ++ " (module " ++ modName ++ ")")
                                ParsedProgram _ ->
                                    putStrLn ("wrote Haskell " ++ outPath ++ " (" ++ modName ++ "." ++ entryName ++ ")")
                        else do
                            ohs <- case surfaceFileToOhs modName entryName pf of
                                Left err -> die err
                                Right m -> pure m
                            writeOhsFile outPath ohs
                            case pf of
                                ParsedModule _ ->
                                    putStrLn ("wrote verified " ++ outPath ++ " (module " ++ modName ++ ")")
                                ParsedProgram _ ->
                                    putStrLn ("wrote verified " ++ outPath ++ " (" ++ modName ++ "." ++ entryName ++ ")")
