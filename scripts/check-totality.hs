#!/usr/bin/env -S runhaskell -package-env=-
{- | Build the kernels with totality metadata and report every standalone verdict.

Uses only GHC boot packages so it runs directly with @runhaskell@ or @runghc@.

With @--strict@ the script exits with a non-zero code when the report shows any
unknown, partial or assumed verdict. The verdict counts are the ones in the report.
-}
module Main (main) where

import Control.Monad (filterM, forM)
import Data.Char (isSpace)
import Data.List (find, intercalate, isPrefixOf, isSuffixOf, sort, stripPrefix)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe, mapMaybe)
import Numeric (showFFloat)
import System.Directory (
    canonicalizePath,
    createDirectoryIfMissing,
    doesDirectoryExist,
    doesFileExist,
    getCurrentDirectory,
    listDirectory,
 )
import System.Environment (getArgs, getEnvironment, lookupEnv)
import System.Exit (ExitCode (..), die, exitWith)
import System.FilePath (makeRelative, replaceExtension, takeDirectory, (</>))
import System.Process (CreateProcess (..), createProcess, proc, readProcess, waitForProcess)

-- | Verdict prefixes ordered from most specific to least specific.
verdicts :: [String]
verdicts =
    [ "total assuming TERMINATING"
    , "total via TERMINATING"
    , "not total"
    , "unknown"
    , "total"
    , "dfun"
    , "default"
    ]

-- | Locate the repository root containing @scripts/ghc.sh@.
findRoot :: IO FilePath
findRoot = do
    cwd <- getCurrentDirectory
    found <- filterM (\d -> doesFileExist (d </> "scripts" </> "ghc.sh")) [cwd, takeDirectory cwd]
    case found of
        (r : _) -> canonicalizePath r
        [] -> die "run from the repository root (scripts/ghc.sh not found)"

-- | Recursively collect all @.hs@ files below a directory in sorted order.
findHaskellFiles :: FilePath -> IO [FilePath]
findHaskellFiles dir = do
    entries <- sort <$> listDirectory dir
    nested <- forM entries $ \entry -> do
        let path = dir </> entry
        isDir <- doesDirectoryExist path
        if isDir
            then findHaskellFiles path
            else pure [path | ".hs" `isSuffixOf` entry]
    pure (concat nested)

-- | Recognize a 32-character lowercase hexadecimal ABI fingerprint header line.
isFingerprintLine :: String -> Bool
isFingerprintLine s = length s == 32 && all isLowerHex s
  where
    isLowerHex c = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')

-- | Split @ghc --show-iface@ output into declaration blocks after each fingerprint line.
splitDeclarations :: String -> [[String]]
splitDeclarations = go . dropWhile (not . isFingerprintLine) . lines
  where
    go [] = []
    go (_ : rest) =
        let (block, more) = break isFingerprintLine rest
         in block : go more

-- | Parse every declaration's totality verdict from @ghc --show-iface@ output.
readVerdicts :: FilePath -> String -> Either String [(String, String, String)]
readVerdicts iface text = concat <$> traverse parseBlock (splitDeclarations text)
  where
    parseBlock :: [String] -> Either String [(String, String, String)]
    parseBlock block =
        let sig = case block of
                (firstLine : _) -> parseSignature firstLine
                [] -> Nothing
            status = case mapMaybe (stripPrefix "  Totality: ") block of
                (s : _) -> Just s
                [] -> Nothing
         in case (sig, status) of
                (Nothing, Just _) ->
                    Left (iface ++ ": totality verdict without a value declaration")
                (Nothing, Nothing) ->
                    Right []
                (Just binding, Nothing) ->
                    Left (iface ++ ": missing totality verdict for " ++ binding)
                (Just binding, Just desc) ->
                    case find (\v -> desc == v || (v ++ " ") `isPrefixOf` desc) verdicts of
                        Just v -> Right [(binding, v, desc)]
                        Nothing ->
                            Left (iface ++ ": unrecognized totality verdict " ++ show desc)

    parseSignature :: String -> Maybe String
    parseSignature line = do
        rest <- stripPrefix "  " line
        let (name, after) = break isSpace rest
        if not (null name) && " ::" `isPrefixOf` after
            then Just name
            else Nothing

-- | Read verdicts for a single compiled interface file.
moduleVerdicts :: FilePath -> FilePath -> IO [(String, String, String)]
moduleVerdicts ghc iface = do
    text <- readProcess ghc ["--show-iface", iface] ""
    case readVerdicts iface text of
        Left err -> die err
        Right rs -> pure rs

-- | Write a tab-separated table with Unix line endings.
writeTsv :: FilePath -> [String] -> [[String]] -> IO ()
writeTsv path header rows =
    writeFile path (unlines (map (intercalate "\t") (header : rows)))

-- | Increment a key in a frequency map.
bump :: String -> Map.Map String Int -> Map.Map String Int
bump k = Map.insertWith (+) k 1

-- | Look up a count defaulting to zero.
countOf :: String -> Map.Map String Int -> Int
countOf = Map.findWithDefault 0

-- | Format a percentage to two decimal places.
formatPct :: Int -> Int -> String
formatPct num denom =
    showFFloat (Just 2) (100.0 * fromIntegral num / fromIntegral denom :: Double) ""

main :: IO ()
main = do
    args <- getArgs
    let strict = "--strict" `elem` args
    root <- findRoot
    -- The kernel and the local library dhcore-lib (PLAN.md, Slice 14a).
    kernelSources <- findHaskellFiles (root </> "src" </> "DHCore")
    libSources <- findHaskellFiles (root </> "dhcore-lib" </> "src")
    let rooted =
            [(root </> "src", s) | s <- kernelSources]
                ++ [(root </> "dhcore-lib" </> "src", s) | s <- libSources]
        sources = map snd rooted
    baseEnv <- getEnvironment
    rawBuildDir <- lookupEnv "DHCORE_BUILD_DIR"
    buildRoot <- canonicalizePath (fromMaybe (root </> "_build") rawBuildDir)
    let outDir = buildRoot </> "totality"
    createDirectoryIfMissing True outDir

    -- Drop DHCORE_PACKAGE_DB so sibling source interfaces carry totality metadata.
    let childEnv =
            ("DHCORE_BUILD_DIR", buildRoot)
                : filter (\(k, _) -> k /= "DHCORE_PACKAGE_DB" && k /= "DHCORE_BUILD_DIR") baseEnv
        ghcArgs =
            ["totality", "--make", "-O0", "-fno-code", "-fwrite-interface", "-fwrite-totality"]
                ++ sources
        cp = (proc (root </> "scripts" </> "ghc.sh") ghcArgs){cwd = Just root, env = Just childEnv}

    (_, _, _, ph) <- createProcess cp
    ec <- waitForProcess ph
    case ec of
        ExitSuccess -> pure ()
        ExitFailure code -> die ("ghc.sh totality build failed with exit code " ++ show code)

    ghc <- fromMaybe "ghc" <$> lookupEnv "DHCORE_GHC"
    perModule <- forM rooted $ \(srcRoot, source) -> do
        let rel = makeRelative srcRoot source
            iface = replaceExtension (outDir </> rel) ".hi"
        verdictRows <- moduleVerdicts ghc iface
        pure (rel, verdictRows)

    let summarize (rel, rs) =
            let counts = foldr (\(_, v, _) -> bump v) Map.empty rs
                srcCounts =
                    foldr
                        (\(b, v, _) -> if not ("$" `isPrefixOf` b) && v /= "dfun" && v /= "default" then bump v else id)
                        Map.empty
                        rs
                openRows =
                    [ [rel, b, v, d]
                    | (b, v, d) <- rs
                    , v /= "total" && v /= "dfun" && v /= "default"
                    ]
                assumedMod =
                    countOf "total assuming TERMINATING" counts
                        + countOf "total via TERMINATING" counts
                modRow =
                    [ rel
                    , show (countOf "total" counts)
                    , show (countOf "unknown" counts)
                    , show (countOf "not total" counts)
                    , show assumedMod
                    , show (countOf "dfun" counts + countOf "default" counts)
                    ]
             in (counts, srcCounts, modRow, openRows)

        summaries = map summarize perModule
        totals = foldr (\(c, _, _, _) -> Map.unionWith (+) c) Map.empty summaries
        sourceNames = foldr (\(_, s, _, _) -> Map.unionWith (+) s) Map.empty summaries
        moduleRows = map (\(_, _, r, _) -> r) summaries
        exceptionRows = concatMap (\(_, _, _, o) -> o) summaries

    writeTsv (outDir </> "modules.tsv") ["module", "total", "unknown", "partial", "assumed", "dictionary"] moduleRows
    writeTsv (outDir </> "open.tsv") ["module", "binding", "verdict", "reason"] exceptionRows

    let dictionaries = countOf "dfun" totals + countOf "default" totals
        allCount = sum (Map.elems totals)
        standalone = allCount - dictionaries
        totalCount = countOf "total" totals
        unknownCount = countOf "unknown" totals
        partialCount = countOf "not total" totals
        assumedCount =
            countOf "total assuming TERMINATING" totals
                + countOf "total via TERMINATING" totals
        srcTotal = countOf "total" sourceNames
        srcAll = sum (Map.elems sourceNames)

    if standalone == 0
        then die "the compiler emitted no standalone totality verdicts"
        else do
            putStrLn
                ( show (length sources)
                    ++ " kernel modules: "
                    ++ show totalCount
                    ++ "/"
                    ++ show standalone
                    ++ " total ("
                    ++ formatPct totalCount standalone
                    ++ "%), "
                    ++ show unknownCount
                    ++ " unknown, "
                    ++ show partialCount
                    ++ " partial, "
                    ++ show assumedCount
                    ++ " assumed. "
                    ++ show dictionaries
                    ++ " dictionary entries."
                )
            putStrLn ("Bindings with source names: " ++ show srcTotal ++ "/" ++ show srcAll ++ " total.")
            putStrLn ("Per-module counts and open verdicts: " ++ outDir)
            let open = unknownCount + partialCount + assumedCount
            if strict && open > 0
                then do
                    putStrLn ("strict: " ++ show open ++ " open verdicts (see open.tsv)")
                    exitWith (ExitFailure 1)
                else pure ()
