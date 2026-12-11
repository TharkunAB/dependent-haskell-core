{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Export one Dependent Haskell module from GHC Core to a binary @.ohs@
artifact without running the kernel checker.

Usage: @dhcore-export [--dep UPSTREAM.ohs ...] [--omit] [-I DIR ...] [-i DIR ...] [-package-db PATH ...] [-package PKG ...] LIBDIR OUTDIR OPTLEVEL FILE OUT.ohs@

This executable isolates the GHC API and the untrusted "DHCore.DepImport"
translator from the standalone @dhcore-check@ kernel verifier.
-}
module Main (main) where

import DHCore.DepImport (
    Binding (..),
    CheckImportResult (..),
    importBindsForCheckNamed,
    targetIntWidth,
    importBindsForCheckWithUpstreamNamed,
 )
import DHCoreHost.GhcExport (CompiledCore (..), GhcCompileOpts (..), compileWithDepsWithOpts, omitBind, toUpstreamEnv)
import DHCoreHost.Link (discoverOhsUpstreamRoots, linkUpstreamOhs, checkUpstreamTarget, packOhsModuleAtWidth)
import DHCoreHost.OHS (
    GlobalKey,
    OhsBinding (..),
    OhsModule (..),
    OhsStatus (..),
    writeOhsFile,
    zeroFingerprint,
 )
import System.Environment (getArgs)
import System.Exit (exitFailure)

data ExportOpts = ExportOpts
    { eoIncDirs :: ![FilePath]
    , eoPkgDbs :: ![FilePath]
    , eoPkgs :: ![String]
    , eoDepPaths :: ![FilePath]
    , eoOmit :: !Bool
    }

parseFlags :: [String] -> (ExportOpts, [String])
parseFlags = go (ExportOpts [] [] [] [] False)
  where
    go o ("-I" : dir : rest) = go o{eoIncDirs = dir : eoIncDirs o} rest
    go o ("-i" : dir : rest) = go o{eoIncDirs = dir : eoIncDirs o} rest
    go o (('-' : 'I' : dir@(_ : _)) : rest) = go o{eoIncDirs = dir : eoIncDirs o} rest
    go o (('-' : 'i' : dir@(_ : _)) : rest) = go o{eoIncDirs = dir : eoIncDirs o} rest
    go o ("-package-db" : db : rest) = go o{eoPkgDbs = db : eoPkgDbs o} rest
    go o ("--package-db" : db : rest) = go o{eoPkgDbs = db : eoPkgDbs o} rest
    go o ("-package" : pkg : rest) = go o{eoPkgs = pkg : eoPkgs o} rest
    go o ("--package" : pkg : rest) = go o{eoPkgs = pkg : eoPkgs o} rest
    go o ("--dep" : path : rest) = go o{eoDepPaths = path : eoDepPaths o} rest
    go o ("--omit" : rest) = go o{eoOmit = True} rest
    go o pos =
        ( o
            { eoIncDirs = reverse (eoIncDirs o)
            , eoPkgDbs = reverse (eoPkgDbs o)
            , eoPkgs = reverse (eoPkgs o)
            , eoDepPaths = reverse (eoDepPaths o)
            }
        , pos
        )

bindingToOhs :: (GlobalKey, Binding) -> OhsBinding
bindingToOhs (gKey, Binding name tyRes exprRes transparent) = case (tyRes, exprRes) of
    (Left err, _) ->
        OhsBinding
            { ohbName = name
            , ohbKey = gKey
            , ohbStatus = OhsSkipped
            , ohbType = Nothing
            , ohbBody = Nothing
            , ohbReason = err
            , ohbValAbiHash = zeroFingerprint
            , ohbEqAbiHash = Nothing
            }
    (Right ty, Left err) ->
        OhsBinding
            { ohbName = name
            , ohbKey = gKey
            , ohbStatus = OhsAssumed
            , ohbType = Just ty
            , ohbBody = Nothing
            , ohbReason = err
            , ohbValAbiHash = zeroFingerprint
            , ohbEqAbiHash = Nothing
            }
    (Right ty, Right expr) ->
        OhsBinding
            { ohbName = name
            , ohbKey = gKey
            , -- See Note [Transparent source-table rows] in "DHCore.DepImport".
              ohbStatus = if transparent then OhsTransparent else OhsVerified
            , ohbType = Just ty
            , ohbBody = Just expr
            , ohbReason = ""
            , ohbValAbiHash = zeroFingerprint
            , ohbEqAbiHash = Nothing
            }

main :: IO ()
main = do
    (opts, posArgs) <- parseFlags <$> getArgs
    (libdir, outDir, opt, file, outOhs) <- case posArgs of
        [l, d, o, f, oh] -> pure (l, d, read o, f, oh)
        _ ->
            putStrLn "usage: dhcore-export [--dep UPSTREAM.ohs ...] [--omit] [-I DIR ...] [-i DIR ...] [-package-db PATH ...] [-package PKG ...] LIBDIR OUTDIR OPTLEVEL FILE OUT.ohs"
                >> exitFailure
    depMods <-
        discoverOhsUpstreamRoots (eoIncDirs opts) (eoDepPaths opts)
            >>= either (\err -> putStrLn ("failed to resolve upstream .ohs dependencies: " ++ err) >> exitFailure) pure
    linkedUp <-
        if null depMods
            then pure Nothing
            else case linkUpstreamOhs depMods of
                Left err -> putStrLn ("failed to link upstream .ohs dependencies: " ++ err) >> exitFailure
                Right lu -> pure (Just lu)
    let ghcOpts = GhcCompileOpts (eoPkgDbs opts) (eoPkgs opts)
    cc <- compileWithDepsWithOpts ghcOpts depMods (eoIncDirs opts) libdir outDir opt file >>= either (\errs -> mapM_ putStrLn errs >> exitFailure) pure
    let width = targetIntWidth (ccPlatform cc)
    either (\err -> putStrLn ("failed to match .ohs target: " ++ err) >> exitFailure) pure $
        checkUpstreamTarget (ccModuleName cc) width linkedUp
    let binds = if eoOmit opts then map (omitBind []) (ccBinds cc) else ccBinds cc
        imported = case linkedUp of
            Nothing -> importBindsForCheckNamed (Just (ccModuleName cc)) (ccPlatform cc) (ccFamilies cc) (ccExtEnv cc) binds
            Just lu -> importBindsForCheckWithUpstreamNamed (Just (ccModuleName cc)) (ccPlatform cc) (ccFamilies cc) (ccExtEnv cc) (toUpstreamEnv lu) binds
    res <- case imported of
        Left err -> putStrLn ("exporter failed: " ++ err) >> exitFailure
        Right r -> pure r
    ohsBinds <- case sequence (cirBindings res) of
        Left err -> putStrLn ("exporter failed during replay: " ++ err) >> exitFailure
        Right bs -> pure (map bindingToOhs bs)
    ohs <-
        case packOhsModuleAtWidth (Just width) (ccModuleName cc) (fromIntegral opt) (ccSafeMode cc) False linkedUp (cirSig res) (cirDeclKeys res) ohsBinds of
            Left err -> putStrLn ("exporter failed during packing: " ++ err) >> exitFailure
            Right m -> pure m
    writeOhsFile outOhs ohs
    let nVer = length [() | b <- ohsBinds, ohbStatus b == OhsVerified || ohbStatus b == OhsTransparent]
        nAssumed = length [() | b <- ohsBinds, ohbStatus b == OhsAssumed]
        nSkip = length [() | b <- ohsBinds, ohbStatus b == OhsSkipped]
        depSuffix =
            if null depMods
                then ""
                else ", " ++ show (length depMods) ++ " deps"
    putStrLn
        ( "EXPORTED "
            ++ ccModuleName cc
            ++ " -> "
            ++ outOhs
            ++ " ("
            ++ show (length (ohsDecls ohs))
            ++ " decls, "
            ++ show nVer
            ++ " bodies, "
            ++ show nAssumed
            ++ " assumed, "
            ++ show nSkip
            ++ " skipped"
            ++ depSuffix
            ++ ")"
        )
