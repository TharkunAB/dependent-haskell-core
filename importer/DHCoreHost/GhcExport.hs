{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Shared GHC API compilation and Core extraction for both @dhcore-export@
and @dhcore-import-dep@. This module isolates all @-package ghc@ session setup
so that @dhcore-check@ and "DHCoreHost.CheckedEnv" stay completely independent
of the GHC API.
-}
module DHCoreHost.GhcExport (
    CompiledCore (..),
    GhcCompileOpts (..),
    defaultGhcCompileOpts,
    compileToDependentCore,
    compileToDependentCoreWithOpts,
    compileWithDeps,
    compileWithDepsWithOpts,
    toUpstreamEnv,
    omitBind,
    omitFailing,
) where

import Control.Monad.IO.Class (liftIO)
import DHCore.DepImport (ExtEnv (..), UpstreamBinding (..), UpstreamEnv (..))
import DHCore.DepImport.Family (FamilyEnv, getFamilyEnv)
import DHCoreHost.Link (LinkedModule (..), LinkedUpstream (..))
import DHCoreHost.OHS (OhsBinding (..), OhsModule (..), OhsStatus (..))
import Data.Data (Data, gmapT)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Type.Equality ((:~:) (..))
import Data.Typeable (eqT)
import GHC (CoreModule (..), compileToCoreSimplified, getSession, getSessionDynFlags, moduleNameString, runGhc, setSessionDynFlags)
import GHC.Core (noUnfolding)
import qualified GHC.Core as Core
import GHC.Core.TyCon (tyConName)
import qualified GHC.Data.OsPath as OsPath
import GHC.Driver.DynFlags (
    DynFlags (..),
    GeneralFlag (..),
    GhcLink (..),
    ModRenaming (..),
    PackageArg (..),
    PackageDBFlag (PackageDB),
    PackageFlag (..),
    PkgDbRef (PkgDbPath),
    gopt_set,
    gopt_unset,
 )
import GHC.Driver.Env (hscEPS, hsc_HPT)
import GHC.Driver.Session (updOptLevel)
import GHC.Platform (Platform)
import GHC.Types.Avail (availNames)
import GHC.Types.Id (idName, isId, isImplicitId, setIdUnfolding, sourceTableId_maybe)
import GHC.Types.Name (getOccString, nameModule_maybe)
import GHC.Types.TyThing (TyThing (..))
import GHC.Types.TypeEnv (lookupTypeEnv, typeEnvIds)
import GHC.Types.Var (Var, setVarType, varType)
import GHC.Unit.External (eps_PTE)
import GHC.Unit.Home.ModInfo (hm_details)
import GHC.Unit.Home.PackageTable (concatHpt)
import GHC.Unit.Module (moduleName)
import GHC.Unit.Module.ModDetails (md_exports, md_types)
import System.FilePath (takeDirectory)

-- | Core module and external environment produced by one GHC API session.
data CompiledCore = CompiledCore
    { ccModuleName :: !String
    , ccSafeMode :: !String
    , ccBinds :: ![Core.CoreBind]
    , ccExtEnv :: !ExtEnv
    , ccFamilies :: !FamilyEnv
    , ccPlatform :: !Platform
    , ccExportedIds :: !(Map.Map String (Set.Set String))
    {- ^ The names of the exported Ids of each home module, by the module
    that defines them. See Note [Stale --dep artifacts].
    -}
    }

-- | Optional package database and package exposure flags for GHC API compilation.
data GhcCompileOpts = GhcCompileOpts
    { gcoPackageDbs :: ![FilePath]
    , gcoPackages :: ![String]
    }
    deriving (Eq, Show)

-- | Empty optional GHC compilation options.
defaultGhcCompileOpts :: GhcCompileOpts
defaultGhcCompileOpts = GhcCompileOpts [] []

-- | Compile a Haskell source file to simplified Core with Core Lint enabled.
compileToDependentCore :: [FilePath] -> FilePath -> FilePath -> Int -> FilePath -> IO CompiledCore
compileToDependentCore = compileToDependentCoreWithOpts defaultGhcCompileOpts

-- | Compile a Haskell source file with optional extra package databases and packages.
compileToDependentCoreWithOpts :: GhcCompileOpts -> [FilePath] -> FilePath -> FilePath -> Int -> FilePath -> IO CompiledCore
compileToDependentCoreWithOpts copts incDirs libdir out opt file = do
    let exposePkg p = ExposePackage ("-package " ++ p) (PackageArg p) (ModRenaming True [])
        extraPkgs = map exposePkg (["base", "ghc-experimental", "ghc-internal"] ++ gcoPackages copts)
        extraPkgDbs = reverse (map (PackageDB . PkgDbPath . OsPath.unsafeEncodeUtf) (gcoPackageDbs copts))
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
                                , packageDBFlags = extraPkgDbs ++ packageDBFlags dflags
                                , packageFlags = extraPkgs ++ packageFlags dflags
                                , ghcLink = NoLink
                                , objectDir = Just out
                                , hiDir = Just out
                                , importPaths = incDirs ++ [takeDirectory file]
                                }
                        )
                        ([Opt_NoTypeableBinds, Opt_DoCoreLinting, Opt_WriteTotality] ++ opt0Extra)
                    )
                    -- Disable coercion zapping and proof erasure: the zero-trust kernel
                    -- rejects all UnivCo coercions, including erase-total-proof coercions.
                    [Opt_ZapCoercions, Opt_EraseTotalProofs, Opt_IgnoreInterfacePragmas, Opt_OmitInterfacePragmas]
        _ <- setSessionDynFlags dflags'
        cm <- compileToCoreSimplified file
        hscEnv <- getSession
        hptIds <- liftIO (concatHpt (typeEnvIds . md_types . hm_details) (hsc_HPT hscEnv))
        exported <- liftIO (concatHpt (exportedIds . hm_details) (hsc_HPT hscEnv))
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
                , ccExportedIds = Map.fromListWith Set.union [(m, Set.singleton n) | (m, n) <- exported]
                }
  where
    -- An implicit Id (a data constructor worker or wrapper, a class method)
    -- has no binding and thus no row.
    exportedIds md =
        [ (moduleNameString (moduleName m), getOccString v)
        | n <- concatMap availNames (md_exports md)
        , Just (AnId v) <- [lookupTypeEnv (md_types md) n]
        , not (isImplicitId v)
        , Just m <- [nameModule_maybe (idName v)]
        ]

{- | Compile a file against @--dep@ artifacts: remove the unfoldings of their
modules, and fail with one line for each stale artifact. With no artifacts,
this is 'compileToDependentCore'. See Note [Upstream unfoldings in --dep
exports] and Note [Stale --dep artifacts].
-}
compileWithDeps :: [OhsModule] -> [FilePath] -> FilePath -> FilePath -> Int -> FilePath -> IO (Either [String] CompiledCore)
compileWithDeps = compileWithDepsWithOpts defaultGhcCompileOpts

-- | Compile a file against @--dep@ artifacts with optional extra package databases and packages.
compileWithDepsWithOpts :: GhcCompileOpts -> [OhsModule] -> [FilePath] -> FilePath -> FilePath -> Int -> FilePath -> IO (Either [String] CompiledCore)
compileWithDepsWithOpts copts deps incDirs libdir out opt file = do
    cc <- stripUpstreamUnfoldings (map ohsModuleName deps) <$> compileToDependentCoreWithOpts copts incDirs libdir out opt file
    pure $ case staleUpstreamIds deps cc of
        [] -> Right cc
        stale ->
            Left
                ( ["stale --dep artifact for " ++ m ++ ": no row for the exported Ids " ++ unwords ids | (m, ids) <- stale]
                    ++ ["export each stale --dep module again"]
                )

-- | The rows of linked upstream modules that the translator can bind.
toUpstreamEnv :: LinkedUpstream -> UpstreamEnv
toUpstreamEnv lu =
    UpstreamEnv
        { ueSig = luSig lu
        , ueDeclKeys = luDeclKeys lu
        , ueBindings =
            [ UpstreamBinding
                { ubModule = lmName lm
                , ubName = ohbName b
                , ubKey = ohbKey b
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

{- Note [Upstream unfoldings in --dep exports]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
With @dhcore-export --dep U.ohs@, the downstream module refers to the bindings
of @U@ through their slots in @U.ohs@. "DHCore.DepImport" gives a slot to each
upstream binding that is verified or assumed in @U.ohs@ and whose type matches
the GHC type. For an Id of @U@ without a slot, the translator falls back to the
unfolding of the Id in the GHC interface. It then copies that body into the
downstream module. Thus the downstream module can use a definition that
@U.ohs@ does not contain, for example a function that was added to the source
of @U@ after the export of @U.ohs@.

'stripUpstreamUnfoldings' removes the unfolding of each Id of a @--dep@ module
before the translation. The translator then finds no body for an upstream Id
without a slot. Each binding whose Core uses such an Id becomes an assumed or
a skipped row ("free or imported variable"). A binding that uses only slots
does not change.

The function rewrites each Id in the Core program and in 'ExtEnv': in terms,
in types and coercions, and in the types of binders. It does not rewrite the
unfolding templates of Ids from other modules. Thus a module without an @.ohs@
artifact can still bring in an upstream body through its own unfolding.

The function does not stop GHC. GHC can inline an upstream unfolding before
the translation, because 'compileToDependentCore' keeps interface pragmas. At
-O0 it inlines small functions that are not recursive. That code is part of the
downstream module, and the kernel checks it there. But the downstream module
then uses a definition that @U.ohs@ possibly does not contain. Only a check
that compares the Ids of @U@ with the rows of @U.ohs@ can find that. See Note
[Stale --dep artifacts].
-}

{- | Remove the unfolding of each Id of the named modules from the Core program
and from the external environment. See Note [Upstream unfoldings in --dep exports].
-}
stripUpstreamUnfoldings :: [String] -> CompiledCore -> CompiledCore
stripUpstreamUnfoldings [] cc = cc
stripUpstreamUnfoldings mods cc =
    cc
        { ccBinds = strip (ccBinds cc)
        , ccExtEnv = ExtEnv (Map.map strip ids) (Map.map strip srcs)
        }
  where
    ExtEnv ids srcs = ccExtEnv cc
    upstream = Set.fromList mods
    -- Rewrite each variable, also in types, coercions and binder types.
    strip :: forall a. (Data a) => a -> a
    strip x = case eqT @a @Var of
        Just Refl -> setVarType (dropUnfolding x) (strip (varType x))
        Nothing -> gmapT strip x
    dropUnfolding v
        | isId v
        , Just m <- nameModule_maybe (idName v)
        , moduleNameString (moduleName m) `Set.member` upstream =
            setIdUnfolding v noUnfolding
        | otherwise = v

{- Note [Stale --dep artifacts]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
@dhcore-export --dep U.ohs@ compiles the downstream module against the source
of @U@. The source of @U@ can be newer than @U.ohs@. Then @U@ can export an Id
that @U.ohs@ does not contain. GHC can inline that Id before the translation,
so a check of the uses in the downstream Core cannot find each such Id (Note
[Upstream unfoldings in --dep exports]).

'staleUpstreamIds' compares the exported Ids of @U@ with the rows of @U.ohs@.
Each exported Id that @U@ defines and that is not implicit must have a row with
its name. A row of any status counts, also a skipped row. @dhcore-export@ stops
if an Id has no row, and asks for a new export of @U@. The check uses names
only. An Id whose type changed has a row, but no slot matches the GHC type, so
'stripUpstreamUnfoldings' keeps its uses outside the subset. A body that
changed with the same type is not found. The check sees only the modules that
GHC compiles from source in the session (the home modules).
-}

{- | The exported Ids of each @--dep@ module that have no row in its @.ohs@
artifact, by module. See Note [Stale --dep artifacts].
-}
staleUpstreamIds :: [OhsModule] -> CompiledCore -> [(String, [String])]
staleUpstreamIds deps cc =
    [ (ohsModuleName m, missing)
    | m <- deps
    , let rows = Set.fromList (map ohbName (ohsBindings m))
          missing = Set.toAscList (Map.findWithDefault Set.empty (ohsModuleName m) (ccExportedIds cc) `Set.difference` rows)
    , not (null missing)
    ]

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
