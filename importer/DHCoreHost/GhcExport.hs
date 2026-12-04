{-# LANGUAGE GADTs #-}

{- | Shared GHC API compilation and Core extraction for both @dhcore-export@
and @dhcore-import-dep@. This module isolates all @-package ghc@ session setup
so that @dhcore-check@ and "DHCoreHost.CheckedEnv" stay completely independent
of the GHC API.
-}
module DHCoreHost.GhcExport (
    CompiledCore (..),
    compileToDependentCore,
    omitBind,
    omitFailing,
) where

import Control.Monad.IO.Class (liftIO)
import DHCore.DepImport (ExtEnv (..))
import DHCore.DepImport.Family (FamilyEnv, getFamilyEnv)
import qualified Data.Map.Strict as Map
import GHC (CoreModule (..), compileToCoreSimplified, getSession, getSessionDynFlags, moduleNameString, runGhc, setSessionDynFlags)
import qualified GHC.Core as Core
import GHC.Core.TyCon (tyConName)
import GHC.Driver.DynFlags (DynFlags (..), GeneralFlag (..), GhcLink (..), ModRenaming (..), PackageArg (..), PackageFlag (..), gopt_set, gopt_unset)
import GHC.Driver.Env (hscEPS, hsc_HPT)
import GHC.Driver.Session (updOptLevel)
import GHC.Platform (Platform)
import GHC.Types.Id (idName, sourceTableId_maybe)
import GHC.Types.Name (getOccString)
import GHC.Types.TypeEnv (typeEnvIds)
import GHC.Types.Var (Var)
import GHC.Unit.External (eps_PTE)
import GHC.Unit.Home.ModInfo (hm_details)
import GHC.Unit.Home.PackageTable (concatHpt)
import GHC.Unit.Module (moduleName)
import GHC.Unit.Module.ModDetails (md_types)
import System.FilePath (takeDirectory)

-- | Core module and external environment produced by one GHC API session.
data CompiledCore = CompiledCore
    { ccModuleName :: !String
    , ccSafeMode :: !String
    , ccBinds :: ![Core.CoreBind]
    , ccExtEnv :: !ExtEnv
    , ccFamilies :: !FamilyEnv
    , ccPlatform :: !Platform
    }

-- | Compile a Haskell source file to simplified Core with Core Lint enabled.
compileToDependentCore :: [FilePath] -> FilePath -> FilePath -> Int -> FilePath -> IO CompiledCore
compileToDependentCore incDirs libdir out opt file = do
    let exposePkg p = ExposePackage ("-package " ++ p) (PackageArg p) (ModRenaming True [])
        extraPkgs = map exposePkg ["base", "ghc-experimental", "ghc-internal"]
    runGhc (Just libdir) $ do
        dflags <- getSessionDynFlags
        let opt0Extra = [Opt_ExposeAllUnfoldings | opt == 0]
            dflags' =
                foldl
                    gopt_unset
                    ( foldl
                        gopt_set
                        ( updOptLevel
                            opt
                            dflags
                                { packageEnv = Just "-"
                                , packageFlags = extraPkgs ++ packageFlags dflags
                                , ghcLink = NoLink
                                , objectDir = Just out
                                , hiDir = Just out
                                , importPaths = incDirs ++ [takeDirectory file]
                                }
                        )
                        ([Opt_NoTypeableBinds, Opt_DoCoreLinting] ++ opt0Extra)
                    )
                    [Opt_ZapCoercions, Opt_IgnoreInterfacePragmas, Opt_OmitInterfacePragmas]
        _ <- setSessionDynFlags dflags'
        cm <- compileToCoreSimplified file
        hscEnv <- getSession
        hptIds <- liftIO (concatHpt (typeEnvIds . md_types . hm_details) (hsc_HPT hscEnv))
        eps <- liftIO (hscEPS hscEnv)
        let allIds = hptIds ++ typeEnvIds (eps_PTE eps)
            idMap = Map.fromList [(idName v, v) | v <- allIds]
            srcMap = Map.fromList [(tyConName tc, v) | v <- allIds, Just tc <- [sourceTableId_maybe v]]
        families <- liftIO (getFamilyEnv hscEnv (cm_types cm))
        pure
            CompiledCore
                { ccModuleName = moduleNameString (moduleName (cm_module cm))
                , ccSafeMode = show (cm_safe cm)
                , ccBinds = cm_binds cm
                , ccExtEnv = ExtEnv idMap srcMap
                , ccFamilies = families
                , ccPlatform = targetPlatform dflags'
                }

{- | Drop the alternatives whose right-hand side is a pattern-match failure
(@patError@ or a join point wrapping @patError@), as GHC drops the
alternatives that it proves impossible.
-}
omitBind :: [Var] -> Core.CoreBind -> Core.CoreBind
omitBind fvs (Core.NonRec b e) = Core.NonRec b (omitFailing fvs e)
omitBind fvs (Core.Rec prs) = Core.Rec [(b, omitFailing fvs e) | (b, e) <- prs]

-- | See 'omitBind'.
omitFailing :: [Var] -> Core.CoreExpr -> Core.CoreExpr
omitFailing fvs expr = case expr of
    Core.App f a -> Core.App (omitFailing fvs f) (omitFailing fvs a)
    Core.Lam b e -> Core.Lam b (omitFailing fvs e)
    Core.Let (Core.NonRec b rhs) e
        | isPatErrorJoin rhs -> omitFailing (b : fvs) e
    Core.Let bind e -> Core.Let (omitBind fvs bind) (omitFailing fvs e)
    Core.Case s b t alts ->
        Core.Case (omitFailing fvs s) b t [Core.Alt c bs (omitFailing fvs rhs) | Core.Alt c bs rhs <- alts, not (failing rhs)]
    Core.Cast e co -> Core.Cast (omitFailing fvs e) co
    Core.Tick t e -> Core.Tick t (omitFailing fvs e)
    _ -> expr
  where
    isPatError (Core.Case s _ _ []) = case Core.collectArgs s of
        (Core.Var v, _) -> getOccString v == "patError"
        _ -> False
    isPatError _ = False
    isPatErrorJoin (Core.Lam _ rhs) = isPatErrorJoin rhs
    isPatErrorJoin e = isPatError e
    failing rhs
        | isPatError rhs = True
        | (Core.Var v, _) <- Core.collectArgs rhs = v `elem` fvs
        | otherwise = False
