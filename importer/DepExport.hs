{-# LANGUAGE GADTs #-}

{- | Export one Dependent Haskell module from GHC Core to a binary @.ohs@
artifact without running the kernel checker.

Usage: @dhcore-export [--dep UPSTREAM.ohs ...] [--omit] [-I DIR ...] LIBDIR OUTDIR OPTLEVEL FILE OUT.ohs@

This executable isolates the GHC API and the untrusted "DHCore.DepImport"
translator from the standalone @dhcore-check@ kernel verifier.
-}
module Main (main) where

import DHCore.DepImport (
    Binding (..),
    UpstreamBinding (..),
    UpstreamEnv (..),
    importBindsForCheck,
    importBindsForCheckWithUpstream,
 )
import DHCoreHost.GhcExport (CompiledCore (..), compileToDependentCore, omitBind, staleUpstreamIds, stripUpstreamUnfoldings)
import DHCoreHost.Link (LinkedModule (..), LinkedUpstream (..), linkUpstreamOhs)
import DHCoreHost.OHS (
    OhsBinding (..),
    OhsImport (..),
    OhsModule (..),
    OhsStatus (..),
    ohsFingerprint,
    ohsFormatVersion,
    readOhsFile,
    writeOhsFile,
 )
import System.Environment (getArgs)
import System.Exit (exitFailure)

data ExportOpts = ExportOpts
    { eoIncDirs :: ![FilePath]
    , eoDepPaths :: ![FilePath]
    , eoOmit :: !Bool
    }

parseFlags :: [String] -> (ExportOpts, [String])
parseFlags = go (ExportOpts [] [] False)
  where
    go o ("-I" : dir : rest) = go o{eoIncDirs = dir : eoIncDirs o} rest
    go o ("--dep" : path : rest) = go o{eoDepPaths = path : eoDepPaths o} rest
    go o ("--omit" : rest) = go o{eoOmit = True} rest
    go o pos =
        ( o
            { eoIncDirs = reverse (eoIncDirs o)
            , eoDepPaths = reverse (eoDepPaths o)
            }
        , pos
        )

toUpstreamEnv :: LinkedUpstream -> UpstreamEnv
toUpstreamEnv lu =
    UpstreamEnv
        { ueSig = luSig lu
        , ueBindings =
            [ UpstreamBinding
                { ubModule = lmName lm
                , ubName = ohbName b
                , ubTransparent = ohbStatus b == OhsTransparent
                , ubAssumed = ohbStatus b == OhsAssumed
                , ubType = ty
                , ubBody = ohbBody b
                }
            | lm <- luModules lu
            , b <- lmBindings lm
            , ohbStatus b /= OhsSkipped
            , Just ty <- [ohbType b]
            ]
        }

bindingToOhs :: Binding -> OhsBinding
bindingToOhs (Binding name tyRes exprRes transparent) = case (tyRes, exprRes) of
    (Left err, _) ->
        OhsBinding
            { ohbName = name
            , ohbStatus = OhsSkipped
            , ohbType = Nothing
            , ohbBody = Nothing
            , ohbReason = err
            }
    (Right ty, Left err) ->
        OhsBinding
            { ohbName = name
            , ohbStatus = OhsAssumed
            , ohbType = Just ty
            , ohbBody = Nothing
            , ohbReason = err
            }
    (Right ty, Right expr) ->
        OhsBinding
            { ohbName = name
            , -- See Note [Transparent source-table rows] in "DHCore.DepImport".
              ohbStatus = if transparent then OhsTransparent else OhsVerified
            , ohbType = Just ty
            , ohbBody = Just expr
            , ohbReason = ""
            }

main :: IO ()
main = do
    (opts, posArgs) <- parseFlags <$> getArgs
    (libdir, outDir, opt, file, outOhs) <- case posArgs of
        [l, d, o, f, oh] -> pure (l, d, read o, f, oh)
        _ ->
            putStrLn "usage: dhcore-export [--dep UPSTREAM.ohs ...] [--omit] [-I DIR ...] LIBDIR OUTDIR OPTLEVEL FILE OUT.ohs"
                >> exitFailure
    depMods <-
        mapM
            (\p -> readOhsFile p >>= either (\err -> putStrLn ("invalid --dep .ohs (" ++ p ++ "): " ++ err) >> exitFailure) pure)
            (eoDepPaths opts)
    linkedUp <-
        if null depMods
            then pure Nothing
            else case linkUpstreamOhs depMods of
                Left err -> putStrLn ("failed to link upstream .ohs dependencies: " ++ err) >> exitFailure
                Right lu -> pure (Just lu)
    -- See Note [Upstream unfoldings in --dep exports] in "DHCoreHost.GhcExport".
    cc <- stripUpstreamUnfoldings (map ohsModuleName depMods) <$> compileToDependentCore (eoIncDirs opts) libdir outDir opt file
    -- See Note [Stale --dep artifacts] in "DHCoreHost.GhcExport".
    case staleUpstreamIds depMods cc of
        [] -> pure ()
        stale -> do
            mapM_ (\(m, ids) -> putStrLn ("stale --dep artifact for " ++ m ++ ": no row for the exported Ids " ++ unwords ids)) stale
            putStrLn "export each stale --dep module again"
            exitFailure
    let binds = if eoOmit opts then map (omitBind []) (ccBinds cc) else ccBinds cc
        imported = case linkedUp of
            Nothing -> importBindsForCheck (ccPlatform cc) (ccFamilies cc) (ccExtEnv cc) binds
            Just lu -> importBindsForCheckWithUpstream (ccPlatform cc) (ccFamilies cc) (ccExtEnv cc) (toUpstreamEnv lu) binds
    (sig, rows) <- case imported of
        Left err -> putStrLn ("exporter failed: " ++ err) >> exitFailure
        Right res -> pure res
    ohsBinds <- case sequence rows of
        Left err -> putStrLn ("exporter failed during replay: " ++ err) >> exitFailure
        Right bs -> pure (map bindingToOhs bs)
    let ohs =
            OhsModule
                { ohsVersion = ohsFormatVersion
                , ohsModuleName = ccModuleName cc
                , ohsOptLevel = fromIntegral opt
                , ohsSafeMode = ccSafeMode cc
                , ohsImports = [OhsImport (ohsModuleName m) (ohsFingerprint m) | m <- depMods]
                , ohsSig = sig
                , ohsBindings = ohsBinds
                , ohsKernelChecked = False
                }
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
            ++ show (length sig)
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
