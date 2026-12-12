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

import Control.Exception (evaluate, mask, onException)
import Control.Monad (unless)
import Control.Monad.IO.Class (liftIO)
import DHCore.DepImport (ExtEnv (..), UpstreamBinding (..), UpstreamEnv (..))
import DHCore.DepImport.Family (FamilyEnv, getFamilyEnv)
import DHCoreHost.Link (LinkedModule (..), LinkedUpstream (..))
import DHCoreHost.OHS (OhsBinding (..), OhsModule (..), OhsStatus (..))
import Data.Data (Data, gmapT)
import Data.List (find)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Type.Equality ((:~:) (..))
import Data.Typeable (eqT)
import GHC (CoreModule (..), Ghc, LoadHowMuch (..), ModSummary (..), SuccessFlag (..), compileToCoreSimplified, depanal, getModSummary, getSession, getSessionDynFlags, guessTarget, load, mgModSummaries, moduleNameString, runGhc, setSessionDynFlags, setTargets)
import GHC.Core (noUnfolding)
import qualified GHC.Core as Core
import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.TyCon (tyConName)
import qualified GHC.Data.OsPath as OsPath
import GHC.Driver.Backend (backendGeneratesCode)
import GHC.Driver.DynFlags (
    DynFlags (..),
    GeneralFlag (..),
    GhcLink (..),
    ModRenaming (..),
    PackageArg (..),
    PackageDBFlag (PackageDB),
    PackageFlag (..),
    PkgDbRef (PkgDbPath),
    gopt,
    gopt_set,
    gopt_unset,
    xopt,
 )
import GHC.Driver.Env (hscEPS, hscSetActiveUnitId, hscSetFlags, hsc_HPT, hsc_hooks)
import GHC.Driver.Main (initModDetails)
import GHC.Driver.Pipeline (MonadUse (use), TPhase (T_Hsc, T_HscPostTc), runPipeline)
import GHC.Driver.Session (updOptLevel)
import GHC.Iface.Make (mkFullIface)
import GHC.Iface.Syntax (IfaceClosedTyFamTyCon (..), IfaceDecl (..), IfaceFamTyConFlav (..), IfaceIdDetails (..))
import qualified GHC.LanguageExtensions as LangExt
import GHC.Platform (Platform)
import GHC.Runtime.Loader (initializePlugins)
import GHC.Tc.Types (FrontendResult (..), TcGblEnv (tcg_plugins, tcg_type_env))
import GHC.Tc.Utils.Monad (shutdownTcMPluginsIO)
import GHC.Types.Avail (availNames)
import GHC.Types.Basic (SourceTableOrigin (NominalSourceTable))
import GHC.Types.Id (idDetails, idName, idType, isId, isImplicitId, setIdUnfolding, sourceTableId_maybe)
import GHC.Types.Id.Info (IdDetails (..))
import GHC.Types.Name (getOccString, nameModule_maybe)
import GHC.Types.SafeHaskell (getSafeMode)
import GHC.Types.SourceFile (HscSource (HsSrcFile))
import GHC.Types.TyThing (TyThing (..))
import GHC.Types.TypeEnv (lookupTypeEnv, plusTypeEnv, typeEnvFromEntities, typeEnvIds)
import GHC.Types.Var (Var, setIdDetails, setVarType, varType)
import GHC.Unit.External (eps_PTE)
import GHC.Unit.Home.ModInfo (hm_details)
import GHC.Unit.Home.PackageTable (concatHpt)
import GHC.Unit.Module (GenModule (Module), moduleName)
import GHC.Unit.Module.ModDetails (ModDetails, md_exports, md_types)
import GHC.Unit.Module.ModGuts (CgGuts (..))
import GHC.Unit.Module.ModIface (PartialModIface, mi_decls, mi_module, mi_trust)
import GHC.Unit.Module.ModSummary (msHsFilePath, ms_unitid)
import GHC.Unit.Module.Status (HscBackendAction (..))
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
        cm <- compileWithPublishedTables file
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

{- Note [Source tables published after Tidy]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC can publish an ordinary source table after taking the Tidy copy of
its Core program. The Core binder then lacks the table details. Use the
Core and the partial interface returned by the same post-typecheck phase.

Load only the other modules in the target's home graph. This keeps the
target out of the compile manager's upsweep. In this GHC version,
LoadDependenciesOf can include the target.

Copy only the ordinary table details to the exact Core binder. Preserve
its type, IdInfo and RHS. The importer translates and checks the actual
RHS before it can emit an equation. A withheld or empty table supplies
no details. The normal family and upstream checks still apply.
-}

-- | Compile one target and recover the ordinary source tables it publishes.
compileWithPublishedTables :: FilePath -> Ghc CoreModule
compileWithPublishedTables file = do
    target <- guessTarget file Nothing Nothing
    setTargets [target]
    graph <- depanal [] False
    let summaries = mgModSummaries graph
    case find ((== file) . msHsFilePath) summaries of
        Just summary
            | all ((== HsSrcFile) . ms_hsc_src) summaries
            , backendGeneratesCode (backend (ms_hspp_opts summary))
            , xopt LangExt.DependentTypes (ms_hspp_opts summary) || gopt Opt_WriteSourceEquations (ms_hspp_opts summary)
            , not (gopt Opt_CheckedNativeNatTransport (ms_hspp_opts summary)) -> do
                let m = ms_mod summary
                    -- See Note [Source tables published after Tidy].
                    dependencies =
                        [ Module (ms_unitid dep) (moduleName (ms_mod dep))
                        | dep <- summaries
                        , ms_mod dep /= m
                        ]
                loaded <- load (LoadUpTo dependencies)
                case loaded of
                    Failed -> fail "cannot load source dependencies"
                    Succeeded -> do
                        summary' <- getModSummary m
                        hsc <- getSession
                        liftIO $ do
                            local <- initializePlugins $ hscSetFlags (ms_hspp_opts summary') (hscSetActiveUnitId (ms_unitid summary') hsc)
                            -- Match the paired-phase plugin lifetime in GHC's hscPipeline.
                            (tcg, action) <- mask $ \restore -> do
                                (result@(FrontendTypecheck tcg), warnings) <-
                                    restore $
                                        runPipeline (hsc_hooks local) (use (T_Hsc local summary'))
                                plugins <- evaluate (tcg_plugins tcg)
                                action <-
                                    restore (runPipeline (hsc_hooks local) (use (T_HscPostTc local summary' result warnings Nothing)))
                                        `onException` shutdownTcMPluginsIO plugins
                                pure (tcg, action)
                            case action of
                                HscRecomp{hscs_guts = cg, hscs_partial_iface = partial} -> do
                                    unless (cg_module cg == m && mi_module partial == m) $
                                        fail "the Core module differs from the module in its publication"
                                    full <- mkFullIface local partial Nothing Nothing (cg_foreign cg) (cg_foreign_files cg)
                                    details <- initModDetails local full
                                    let binds = attachPublishedTables partial details (cg_binds cg)
                                        localTypes = typeEnvFromEntities (Core.bindersOfBinds binds) [] [] []
                                    pure
                                        CoreModule
                                            { cm_module = m
                                            , cm_types = tcg_type_env tcg `plusTypeEnv` md_types details `plusTypeEnv` localTypes
                                            , cm_binds = binds
                                            , cm_safe = getSafeMode (mi_trust partial)
                                            }
                                HscUpdate{} -> fail "the target did not produce native Core"
        _ -> do
            setTargets []
            compileToCoreSimplified file

-- | Use details from this Core program. See Note [Source tables published after Tidy].
attachPublishedTables :: PartialModIface -> ModDetails -> [Core.CoreBind] -> [Core.CoreBind]
attachPublishedTables partial details binds = map attach binds
  where
    this = mi_module partial
    declarations = Map.fromListWith (++) [(ifName decl, [decl]) | decl <- mi_decls partial]
    occurrences = Map.fromListWith (+) [(idName v, 1 :: Int) | v <- Core.bindersOfBinds binds]
    attach (Core.NonRec v rhs)
        | VanillaId <- idDetails v
        , let name = idName v
        , Map.lookup name occurrences == Just 1
        , nameModule_maybe name == Just this
        , Just [IfaceId{ifIdDetails = IfSourceTableId table NominalSourceTable}] <- Map.lookup name declarations
        , Just [IfaceFamily{ifFamFlav = IfaceClosedTypeFamilyTyCon (IfaceClosedTyFamTyCon (Just _))}] <- Map.lookup table declarations
        , Just (AnId published) <- lookupTypeEnv (md_types details) name
        , idName published == name
        , Just tc <- sourceTableId_maybe published
        , tyConName tc == table
        , idType published `eqType` idType v =
            Core.NonRec (setIdDetails v (idDetails published)) rhs
    attach bind = bind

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
