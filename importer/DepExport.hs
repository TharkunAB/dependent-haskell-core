{-# LANGUAGE GADTs #-}

{- | Export one Dependent Haskell module from GHC Core to a binary @.ohs@
artifact without running the kernel checker.

Usage: @dhcore-export [--omit] [-I DIR ...] LIBDIR OUTDIR OPTLEVEL FILE OUT.ohs@

This executable isolates the GHC API and the untrusted "DHCore.DepImport"
translator from the standalone @dhcore-check@ kernel verifier.
-}
module Main (main) where

import DHCore.DepImport (Binding (..), importBindsForCheck)
import DHCoreHost.GhcExport (CompiledCore (..), compileToDependentCore, omitBind)
import DHCoreHost.OHS (OhsBinding (..), OhsModule (..), OhsStatus (..), ohsFormatVersion, writeOhsFile)
import System.Environment (getArgs)
import System.Exit (exitFailure)

parseFlags :: [String] -> ([FilePath], Bool, [String])
parseFlags = go [] False
  where
    go dirs omit ("-I" : dir : rest) = go (dir : dirs) omit rest
    go dirs _ ("--omit" : rest) = go dirs True rest
    go dirs omit pos = (reverse dirs, omit, pos)

bindingToOhs :: Binding -> OhsBinding
bindingToOhs (Binding name tyRes exprRes) = case (tyRes, exprRes) of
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
            , ohbStatus = OhsVerified
            , ohbType = Just ty
            , ohbBody = Just expr
            , ohbReason = ""
            }

main :: IO ()
main = do
    (incDirs, omitMode, posArgs) <- parseFlags <$> getArgs
    (libdir, outDir, opt, file, outOhs) <- case posArgs of
        [l, d, o, f, oh] -> pure (l, d, read o, f, oh)
        _ -> putStrLn "usage: dhcore-export [--omit] [-I DIR ...] LIBDIR OUTDIR OPTLEVEL FILE OUT.ohs" >> exitFailure
    cc <- compileToDependentCore incDirs libdir outDir opt file
    let binds = if omitMode then map (omitBind []) (ccBinds cc) else ccBinds cc
    (sig, rows) <- case importBindsForCheck (ccPlatform cc) (ccFamilies cc) (ccExtEnv cc) binds of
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
                , ohsImports = []
                , ohsSig = sig
                , ohsBindings = ohsBinds
                , ohsKernelChecked = False
                }
    writeOhsFile outOhs ohs
    let nVer = length [() | b <- ohsBinds, ohbStatus b == OhsVerified || ohbStatus b == OhsTransparent]
        nAssumed = length [() | b <- ohsBinds, ohbStatus b == OhsAssumed]
        nSkip = length [() | b <- ohsBinds, ohbStatus b == OhsSkipped]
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
            ++ " skipped)"
        )
