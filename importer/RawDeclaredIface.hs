{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check the GHC interfaces for the source-hidden declaration fixtures.
module RawDeclaredIface (check) where

import Control.Monad (unless)
import Control.Monad.IO.Class (liftIO)
import DHCore.Dep.Syntax (TermMode (..))
import Data.Maybe (fromMaybe)
import GHC (getSession, getSessionDynFlags, runGhc)
import GHC.Builtin.WiredIn.Types (boolTyConName, manyDataConName, unmatchableDataConName)
import GHC.Driver.DynFlags (targetProfile)
import GHC.Driver.Env (hsc_NC)
import GHC.Iface.Binary (CheckHiWay (CheckHiWay), TraceBinIFace (QuietBinIFace), readBinIface)
import GHC.Iface.Syntax (IfaceDecl (..), IfaceInfoItem (HsUnfold))
import GHC.Iface.Type (IfaceAppArgs (IA_Nil), IfaceTyCon (ifaceTyConName), IfaceType (IfaceFunTy, IfaceTyConApp))
import GHC.Types.Avail (availNames)
import GHC.Types.Id.Info (LogicalResultStatus (..))
import GHC.Types.Name (Name, getOccString, nameModule_maybe)
import GHC.Types.Totality (TotalityInfo (TotalityFun), TotalityVerdict (VerdictTotal))
import GHC.Types.Var (FunTyFlag (FTF_Logical, FTF_T_T))
import GHC.Unit.Module (moduleName, moduleNameString, moduleUnitId)
import GHC.Unit.Module.Deps (Usage (UsagePackageModule, usg_mod, usg_mod_hash))
import GHC.Unit.Module.ModIface (ModIface, mi_decls, mi_exports, mi_mod_hash, mi_module, mi_usages)
import GHC.Unit.Types (mainUnitId, unitIdString)

{- Note [Fixture interface provenance]
   A package usage records the whole module ABI hash. The interface
   check ties the fixture's qualified Ids to that usage. OHS uses
   module names and its own slot ABI hashes. The test driver associates
   the two artifacts by building them from the same fixture source.
   OHS replay checks ordinary typing. The proof check independently
   requires the terms used in the existing derivations.
-}

-- | Check the live package, the compiled client and a stale package interface.
check :: FilePath -> String -> FilePath -> FilePath -> FilePath -> IO ()
check libdir providerUnit providerPath consumerPath stalePath = do
    (provider, consumer, stale) <- runGhc (Just libdir) $ do
        flags <- getSessionDynFlags
        env <- getSession
        let readIface = readBinIface (targetProfile flags) (hsc_NC env) CheckHiWay QuietBinIFace
        liftIO ((,,) <$> readIface providerPath <*> readIface consumerPath <*> readIface stalePath)
    either fail pure $ do
        let providerModule = mi_module provider
        unless (moduleNameString (moduleName providerModule) == "ModeProvider" && unitIdString (moduleUnitId providerModule) == providerUnit) $
            Left "wrong qualified provider module"
        let consumerModule = mi_module consumer
        unless (moduleNameString (moduleName consumerModule) == "ModeConsumer" && moduleUnitId consumerModule == mainUnitId) $
            Left "wrong qualified consumer module"
        checkUsage provider consumer
        requireContract provider "ignoreP" ModeP DeclaredPremisesResult
        ignoreDecl <- findExport provider "ignoreP"
        unless (null [() | HsUnfold _ _ <- ifIdInfo ignoreDecl]) $
            Left "unexpected ignoreP unfolding in the hidden provider"
        requireContract provider "idP" ModeP FiniteArgumentsResult
        requireContract provider "idL" ModeL DeclaredPremisesResult
        requireContract consumer "pass" ModeP DeclaredPremisesResult
        requireContract provider "advisoryOnly" ModeP NoLogicalResult
        advisory <- findExport provider "advisoryOnly"
        case advisory of
            IfaceId{ifIdTotality = TotalityFun (VerdictTotal _)} -> pure ()
            _ -> Left "missing advisory totality control"
        unless (mi_module stale == providerModule) $
            Left "stale fixture must have the same qualified module"
        requireContract stale "ignoreP" ModeP NoLogicalResult
        expectError "stale GHC package usage" (checkUsage stale consumer)
        expectError "wrong logical result for idP" (requireContract provider "idP" ModeP DeclaredPremisesResult)
        expectError "wrong logical result for advisoryOnly" (requireContract provider "advisoryOnly" ModeP FiniteArgumentsResult)
        expectError "missing qualified export pass" (requireContract provider "pass" ModeP DeclaredPremisesResult)
        expectError "wrong unary Bool type for idL" (requireContract provider "idL" ModeP DeclaredPremisesResult)
    putStrLn "PASS qualified GHC premise contracts and stale package usage control"

-- | Compare the package ABI recorded when the client compiled.
checkUsage :: ModIface -> ModIface -> Either String ()
checkUsage provider consumer =
    case [abi | UsagePackageModule{usg_mod = m, usg_mod_hash = abi} <- fromMaybe [] (mi_usages consumer), m == mi_module provider] of
        [abi] | abi == mi_mod_hash provider -> Right ()
        [_] -> Left "stale GHC package usage"
        _ -> Left "missing qualified GHC package usage"

-- | Read an exported declaration owned by the exact interface module.
findExport :: ModIface -> String -> Either String IfaceDecl
findExport iface binding =
    case [ decl
         | (_, decl@IfaceId{ifName = name}) <- mi_decls iface
         , getOccString name == binding
         , nameModule_maybe name == Just (mi_module iface)
         , name `elem` exports
         ] of
        [decl] -> Right decl
        _ -> Left ("missing qualified export " ++ binding)
  where
    exports = concatMap availNames (mi_exports iface)

-- | Require the exact unary Bool arrow and its result premises.
requireContract :: ModIface -> String -> TermMode -> LogicalResultStatus -> Either String ()
requireContract iface binding mode status = do
    decl <- findExport iface binding
    case ifType decl of
        IfaceFunTy flag match mult domain result
            | flag == arrowFlag
            , isNullary unmatchableDataConName match
            , isNullary manyDataConName mult
            , isNullary boolTyConName domain
            , isNullary boolTyConName result ->
                pure ()
        _ -> Left ("wrong unary Bool type for " ++ binding)
    unless (ifIdLogicalResult decl == status) $
        Left ("wrong logical result for " ++ binding)
  where
    arrowFlag = case mode of
        ModeP -> FTF_T_T
        ModeL -> FTF_Logical

-- | Compare a nullary type application using the wired-in name.
isNullary :: Name -> IfaceType -> Bool
isNullary n (IfaceTyConApp tc IA_Nil) = n == ifaceTyConName tc
isNullary _ _ = False

-- | Require the selected check to reject the control for the expected reason.
expectError :: String -> Either String () -> Either String ()
expectError expected (Left actual) | actual == expected = Right ()
expectError expected actual = Left ("expected " ++ expected ++ ", got " ++ show actual)
