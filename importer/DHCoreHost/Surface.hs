{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | GHC-free host bridge for Surface Dependent Haskell ("DHCore.Dep.Surface").

Converts between host 'String' names and algebraic 'Name' values, formats
'SurfaceError' diagnostics, and exports verified surface modules and programs
directly to stamped @.ohs@ v4 artifacts ("DHCoreHost.OHS") without linking
@-package ghc@.
-}
module DHCoreHost.Surface (
    -- * Bijective name conversion
    packName,
    unpackName,
    formatSurfaceError,

    -- * Verified Surface-to-.ohs v4 export
    surfaceModuleToOhs,
    surfaceProgramToOhs,
) where

import DHCore.Dep.Env (checkedDefsSize)
import DHCore.Dep.Force (derivSize, wfSigSize)
import DHCore.Dep.Prim (Binary (..))
import DHCore.Dep.Sig (Decl, Sig)
import DHCore.Dep.Surface (
    ElabResult (..),
    ElaboratedModule (..),
    ElaboratedOpenProgram (..),
    Name (..),
    RawSigTable (..),
    ResolvedDef (..),
    SModule,
    SProgram,
    SigEnv (..),
    SurfaceError (..),
    TypeMeta (..),
    elaborateModule,
    elaborateOpenProgram,
 )
import DHCore.Dep.Syntax (Expr, Ty)
import DHCoreHost.OHS (
    DeclKey (..),
    GlobalKey (..),
    ModuleName,
    OccName,
    OhsBinding (..),
    OhsDeclEntry (..),
    OhsModule (..),
    OhsStatus (..),
    ohsFormatVersion,
    stampOhsAbiHashes,
    zeroFingerprint,
 )
import Data.Char (chr, ord)
import qualified Data.IntMap.Strict as IntMap
import Data.Nat.Dependent (natToInt)

-- | Encode a nonnegative integer in bijective base two.
intToBinary :: Int -> Binary
intToBinary n
    | n <= 0 = BZero
    | otherwise = case (n - 1) `quotRem` 2 of
        (q, 0) -> B1 (intToBinary q)
        (q, _) -> B2 (intToBinary q)

-- | Decode a bijective base-two magnitude to a host 'Int'.
binaryToInt :: Binary -> Int
binaryToInt BZero = 0
binaryToInt (B1 b) = 2 * binaryToInt b + 1
binaryToInt (B2 b) = 2 * binaryToInt b + 2

-- | Convert a host 'String' into a pure algebraic surface 'Name'.
packName :: String -> Name
packName s = MkName (map (intToBinary . ord) s)

-- | Convert a pure algebraic surface 'Name' back into a host 'String'.
unpackName :: Name -> String
unpackName (MkName bs) = map (chr . binaryToInt) bs

-- | Render a 'SurfaceError' as a readable diagnostic message.
formatSurfaceError :: SurfaceError -> String
formatSurfaceError = \case
    ErrDuplicateType nm -> "duplicate type declaration: " ++ unpackName nm
    ErrDuplicateCon nm -> "duplicate constructor declaration: " ++ unpackName nm
    ErrUnknownType nm -> "unknown type constructor: " ++ unpackName nm
    ErrUnknownCon nm -> "unknown data constructor: " ++ unpackName nm
    ErrUnknownVar nm -> "unknown variable: " ++ unpackName nm
    ErrNotDatatype nm -> "expected algebraic datatype (not newtype): " ++ unpackName nm
    ErrNotNewtype nm -> "expected newtype declaration: " ++ unpackName nm
    ErrNotTransparent nm -> "expected transparent binding for unfolding: " ++ unpackName nm
    ErrConArgMismatch nm -> "constructor argument mismatch for: " ++ unpackName nm
    ErrAltMismatch nm -> "pattern binder count mismatch for constructor: " ++ unpackName nm
    ErrDuplicateAlt nm -> "duplicate case alternative for constructor: " ++ unpackName nm
    ErrMissingAlt nm -> "missing case alternative for constructor: " ++ unpackName nm
    ErrBadCaseScrutTy -> "invalid scrutinee type annotation in case expression"
    ErrNotVanillaCon nm -> "retained case requires vanilla constructors: " ++ unpackName nm
    ErrAssumedNotAllowed nm -> "assumed binding not permitted in complete elaboration: " ++ unpackName nm
    ErrIllFormedSig -> "kernel rejected signature well-formedness (WfSig)"
    ErrDefScopeFailed nm -> "definition failed finite scope check: " ++ unpackName nm
    ErrDefTypeFailed nm -> "definition type failed kernel kind check: " ++ unpackName nm
    ErrDefBodyFailed nm -> "definition body failed kernel type check: " ++ unpackName nm
    ErrEntryScopeFailed -> "entry expression failed finite scope check"
    ErrEntryCheckFailed -> "entry expression failed kernel type check"
    ErrEntryTypeMismatch -> "entry expression type did not match expected surface type"

-- | Build canonical @.ohs@ v4 declaration entries matching signature index order.
buildOhsDecls :: ModuleName -> RawSigTable -> Sig -> Either String [OhsDeclEntry]
buildOhsDecls modName (MkRawSigTable tms _) sig =
    let byIdx = IntMap.fromList [(natToInt d, unpackName nm) | MkTypeMeta nm d _ _ <- tms]
        oneDecl (idx, decl) = case IntMap.lookup idx byIdx of
            Nothing -> Left ("missing declaration metadata at index " ++ show idx)
            Just nm -> Right (DeclDef (DKTyCon modName nm []) decl zeroFingerprint)
     in traverse oneDecl (zip [0 :: Int ..] sig)

-- | Convert resolved top-level surface definitions into @.ohs@ v4 bindings.
buildOhsBindings :: ModuleName -> [ResolvedDef] -> [OhsBinding]
buildOhsBindings modName = map oneDef
  where
    oneDef = \case
        RDefOpaque nm ty e ->
            let occ = unpackName nm
             in OhsBinding occ (GKBinding modName occ) OhsVerified (Just ty) (Just e) "" zeroFingerprint Nothing
        RDefTransparent nm _ ty e ->
            let occ = unpackName nm
             in OhsBinding occ (GKBinding modName occ) OhsTransparent (Just ty) (Just e) "" zeroFingerprint Nothing
        RDefAssumed nm ty ->
            let occ = unpackName nm
             in OhsBinding occ (GKBinding modName occ) OhsAssumed (Just ty) Nothing "surface assumed" zeroFingerprint Nothing

assembleOhs ::
    ModuleName ->
    RawSigTable ->
    Sig ->
    [ResolvedDef] ->
    Maybe (OccName, Ty, Expr) ->
    Either String OhsModule
assembleOhs modName raw sig rdefs mEntry = do
    decls <- buildOhsDecls modName raw sig
    let baseBinds = buildOhsBindings modName rdefs
        entryBinds = case mEntry of
            Nothing -> []
            Just (occ, ty, e) ->
                [OhsBinding occ (GKBinding modName occ) OhsVerified (Just ty) (Just e) "" zeroFingerprint Nothing]
        rawMod =
            OhsModule
                { ohsVersion = ohsFormatVersion
                , ohsModuleName = modName
                , ohsOptLevel = 0
                , ohsSafeMode = "SurfaceVerified"
                , ohsImportModules = []
                , ohsDecls = decls
                , ohsGlobalImports = []
                , ohsBindings = baseBinds ++ entryBinds
                , ohsKernelChecked = True
                }
    stampOhsAbiHashes rawMod

-- | Elaborate, force kernel derivations, and export a complete 'SModule' to @.ohs@ v4.
surfaceModuleToOhs :: ModuleName -> SModule -> Either String OhsModule
surfaceModuleToOhs modName smod = case elaborateModule smod of
    ElabErr err -> Left (formatSurfaceError err)
    ElabOk (ElaboratedModule sig _ (MkSigEnv raw _) rdefs ws defs) ->
        if wfSigSize ws > 0 && checkedDefsSize defs > 0
            then assembleOhs modName raw sig rdefs Nothing
            else Left "kernel derivation forcing failed"

-- | Elaborate, force open and closed derivations, and export a complete 'SProgram' to @.ohs@ v4.
surfaceProgramToOhs :: ModuleName -> OccName -> SProgram -> Either String OhsModule
surfaceProgramToOhs modName entryName prog = case elaborateOpenProgram prog of
    ElabErr err -> Left (formatSurfaceError err)
    ElabOk (ElaboratedOpenProgram sig _ openE openA _ _ (MkSigEnv raw _) rdefs ws defs openD closedD) ->
        if wfSigSize ws > 0 && checkedDefsSize defs > 0 && derivSize openD > 0 && derivSize closedD > 0
            then assembleOhs modName raw sig rdefs (Just (entryName, openA, openE))
            else Left "kernel derivation forcing failed"
