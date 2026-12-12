{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | GHC-free host bridge for Surface Dependent Haskell ("DHCore.Dep.Surface").

Converts between host bytes/strings and algebraic 'Binary'/'Name' values,
formats parser and elaboration diagnostics, and exports verified surface
modules and programs directly to stamped @.ohs@ artifacts ("DHCoreHost.OHS")
without linking @-package ghc@.

All parsing of @.dhs@ files happens inside the 100%-total kernel parser
("DHCore.Dep.Surface.Parse"); this module performs only a 1-to-1
@Word8 -> Binary@ byte conversion.
-}
module DHCoreHost.Surface (
    -- * Bijective byte and name conversion
    word8ToBinary,
    binaryToInteger,
    bytesToBinaryList,
    packName,
    unpackName,
    formatParseError,
    formatSurfaceError,
    formatBytesError,

    -- * In-kernel parsing from raw host bytes
    parseSurfaceBytes,
    parseSurfaceFileBytes,

    -- * Verified Surface-to-.ohs export
    surfaceModuleToOhs,
    surfaceAnyModuleToOhs,
    surfaceProgramToOhs,
    surfaceFileToOhs,
    surfaceBytesToOhs,
    surfaceModuleBytesToOhs,
    surfaceFileBytesToOhs,
) where

import DHCore.Dep.Env (checkedDefsSize)
import DHCore.Dep.Force (derivSize, wfSigSize)
import DHCore.Dep.Prim (Binary (..), PrimTy (..))
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Surface (
    BytesError (..),
    ElabResult (..),
    ElaboratedAnyModule (..),
    ElaboratedModule (..),
    ElaboratedOpenProgram (..),
    Name (..),
    ParseError (..),
    ParseResult (..),
    ParsedFile (..),
    RawSigTable (..),
    ResolvedDef (..),
    SModule,
    SProgram,
    SigEnv (..),
    SurfaceError (..),
    Token (..),
    TypeMeta (..),
    elaborateModule,
    elaborateModuleWithAssumptions,
    elaborateOpenProgram,
    parseFile,
    parseProgram,
 )
import DHCore.Dep.Syntax (Expr, IntWidth (..), Ty)
import DHCoreHost.OHS (
    DeclKey (..),
    GlobalKey (..),
    ModuleName,
    OccName,
    OhsBinding (..),
    OhsDeclEntry (..),
    OhsModule (..),
    OhsStatus (..),
    ohsVersion,
    stampOhsAbiHashes,
    validateOhsTarget,
    zeroFingerprint,
 )
import qualified Data.ByteString as BS
import Data.Char (chr, ord)
import qualified Data.IntMap.Strict as IntMap
import Data.Nat.Dependent (natToInt)
import Data.Word (Word8)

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

-- | Decode an arbitrary-precision bijective base-two magnitude to 'Integer'.
binaryToInteger :: Binary -> Integer
binaryToInteger BZero = 0
binaryToInteger (B1 b) = 2 * binaryToInteger b + 1
binaryToInteger (B2 b) = 2 * binaryToInteger b + 2

-- | Convert a single host byte (0..255) to its exact bijective base-two 'Binary' code.
word8ToBinary :: Word8 -> Binary
word8ToBinary = intToBinary . fromIntegral

-- | Convert a raw host 'BS.ByteString' 1-to-1 into the kernel byte list @List Binary@.
bytesToBinaryList :: BS.ByteString -> [Binary]
bytesToBinaryList = map word8ToBinary . BS.unpack

-- | Convert a host 'String' into a pure algebraic surface 'Name'.
packName :: String -> Name
packName s = MkName (map (intToBinary . ord) s)

-- | Convert a pure algebraic surface 'Name' back into a host 'String'.
unpackName :: Name -> String
unpackName (MkName bs) = map (chr . binaryToInt) bs

-- | Render a lexical token for diagnostics.
formatToken :: Token -> String
formatToken = \case
    TokLBrace -> "{"
    TokRBrace -> "}"
    TokLParen -> "("
    TokRParen -> ")"
    TokLBrack -> "["
    TokRBrack -> "]"
    TokSemi -> ";"
    TokComma -> ","
    TokDot -> "."
    TokEq -> "="
    TokColonColon -> "::"
    TokArrow -> "->"
    TokArrowM -> "->M"
    TokArrowFlag -> "->@"
    TokFatArrow -> "=>"
    TokTilde -> "~"
    TokTildeR -> "~R"
    TokLam -> "\\"
    TokTyLam -> "/\\"
    TokAt -> "@"
    TokPercent -> "%"
    TokQuote -> "'"
    TokCast -> "|>"
    TokCastR -> "|>R"
    TokCastK -> "|>K"
    TokCastSM -> "|>M"
    TokUnder -> "_"
    TokUpper nm -> unpackName nm
    TokLower nm -> unpackName nm
    TokNum b -> show (binaryToInteger b)
    TokPrimTy PInt -> "Int#"
    TokPrimTy PChar -> "Char#"
    TokPrimTy PWord -> "Word#"
    TokPrimTy PFloat -> "Float#"
    TokPrimTy PDouble -> "Double#"
    TokPrimTy PByteArray -> "ByteArray#"
    TokPrimTy PUnit -> "Unit#"
    TokKwData -> "data"
    TokKwNewtype -> "newtype"
    TokKwFamily -> "family"
    TokKwWhere -> "where"
    TokKwDef -> "def"
    TokKwFun -> "fun"
    TokKwTransparent -> "transparent"
    TokKwAssume -> "assume"
    TokKwMain -> "main"
    TokKwType -> "Type"
    TokKwUnboxed -> "Unboxed"
    TokKwKTy -> "KTy"
    TokKwKCoFun -> "KCoFun"
    TokKwMatchability -> "Matchability"
    TokKwMatchable -> "Matchable"
    TokKwUnmatchable -> "Unmatchable"
    TokKwMultiplicity -> "Multiplicity"
    TokKwOne -> "One"
    TokKwMany -> "Many"
    TokKwMultMul -> "MultMul"
    TokKwSubMult -> "submult"
    TokKwForall -> "forall"
    TokKwForeach -> "foreach"
    TokKwExists -> "exists"
    TokKwFam -> "fam"
    TokKwHidden -> "hidden"
    TokKwTCApp -> "tcapp"
    TokKwLit -> "lit"
    TokKwCase -> "case"
    TokKwCaseR -> "caseR"
    TokKwCaseRaw -> "caseRaw"
    TokKwCaseRRaw -> "caseRRaw"
    TokKwCaseMatch -> "caseMatch"
    TokKwCaseLit -> "caseLit"
    TokKwReturning -> "returning"
    TokKwOf -> "of"
    TokKwLet -> "let"
    TokKwIn -> "in"
    TokKwFix -> "fix"
    TokKwPack -> "pack"
    TokKwUnpack -> "unpack"
    TokKwUnpackPack -> "unpackPack"
    TokKwUnpackCase -> "unpackCase"
    TokKwUnpackNested -> "unpackNested"
    TokKwPrivateField -> "privateField"
    TokKwObservedCase -> "observedCase"
    TokKwObservedField -> "observedField"
    TokKwAbsurd -> "absurd"
    TokKwCast -> "cast"
    TokKwCastR -> "castR"
    TokKwWrap -> "wrap"
    TokKwUnwrap -> "unwrap"

-- | Render a 'ParseError' as a readable diagnostic message.
formatParseError :: ParseError -> String
formatParseError = \case
    ErrLexByte b -> "unexpected input byte: " ++ show (binaryToInt b)
    ErrUnexpectedEof -> "unexpected end of input"
    ErrUnexpectedTok tok -> "unexpected token: " ++ formatToken tok
    ErrExpectedTok tok -> "expected token: " ++ formatToken tok
    ErrBadIntWidth w -> "expected machine width 32 or 64, got " ++ show (binaryToInteger w)
    ErrBadConResult dnm -> "constructor result type must be headed by: " ++ unpackName dnm
    ErrTrailingTokens -> "unexpected trailing tokens after program"
    ErrParseFuel -> "parser exhausted fuel bound"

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
    ErrNotFamily nm -> "expected type family declaration: " ++ unpackName nm
    ErrNotTransparent nm -> "expected transparent binding for unfolding: " ++ unpackName nm
    ErrConArgMismatch nm -> "constructor argument mismatch for: " ++ unpackName nm
    ErrAltMismatch nm -> "pattern binder count mismatch for constructor: " ++ unpackName nm
    ErrDuplicateAlt nm -> "duplicate case alternative for constructor: " ++ unpackName nm
    ErrMissingAlt nm -> "missing case alternative for constructor: " ++ unpackName nm
    ErrBadCaseScrutTy -> "invalid scrutinee type annotation in case expression"
    ErrNotVanillaCon nm -> "constructor must have only ordinary fields: " ++ unpackName nm
    ErrAssumedNotAllowed nm -> "assumed binding not permitted in complete elaboration: " ++ unpackName nm
    ErrIllFormedSig -> "kernel rejected signature well-formedness (WfSig)"
    ErrDefScopeFailed nm -> "definition failed finite scope check: " ++ unpackName nm
    ErrDefTypeFailed nm -> "definition type failed kernel kind check: " ++ unpackName nm
    ErrDefBodyFailed nm -> "definition body failed kernel type check: " ++ unpackName nm
    ErrEntryScopeFailed -> "entry expression failed finite scope check"
    ErrEntryCheckFailed -> "entry expression failed kernel type check"
    ErrEntryTypeMismatch -> "entry expression type did not match expected surface type"

-- | Render a combined 'BytesError' as a readable diagnostic message.
formatBytesError :: BytesError -> String
formatBytesError = \case
    BytesParseErr err -> "parse error: " ++ formatParseError err
    BytesElabErr err -> "elaboration error: " ++ formatSurfaceError err

-- | Parse raw @.dhs@ bytes using the 100%-total in-kernel parser.
parseSurfaceBytes :: BS.ByteString -> Either String SProgram
parseSurfaceBytes bs = case parseProgram (bytesToBinaryList bs) of
    ParseErr err -> Left ("parse error: " ++ formatParseError err)
    ParseOk prog -> Right prog

-- | Parse raw @.dhs@ bytes into either a 'SModule' or a 'SProgram' in-kernel.
parseSurfaceFileBytes :: BS.ByteString -> Either String ParsedFile
parseSurfaceFileBytes bs = case parseFile (bytesToBinaryList bs) of
    ParseErr err -> Left ("parse error: " ++ formatParseError err)
    ParseOk pf -> Right pf

-- | Build canonical @.ohs@ declaration entries matching signature index order.
buildOhsDecls :: ModuleName -> RawSigTable -> Sig -> Either String [OhsDeclEntry]
buildOhsDecls modName (MkRawSigTable tms _) sig =
    let byIdx = IntMap.fromList [(natToInt d, unpackName nm) | MkTypeMeta nm d _ _ <- tms]
        oneDecl (idx, decl) = case IntMap.lookup idx byIdx of
            Nothing -> Left ("missing declaration metadata at index " ++ show idx)
            Just nm -> Right (DeclDef (DKTyCon modName nm []) decl zeroFingerprint)
     in traverse oneDecl (zip [0 :: Int ..] sig)

-- | Convert resolved top-level surface definitions into @.ohs@ bindings.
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
    Maybe IntWidth ->
    ModuleName ->
    RawSigTable ->
    Sig ->
    [ResolvedDef] ->
    Maybe (OccName, Ty, Expr) ->
    Either String OhsModule
assembleOhs target modName raw sig rdefs mEntry = do
    decls <- buildOhsDecls modName raw sig
    let baseBinds = buildOhsBindings modName rdefs
        entryBinds = case mEntry of
            Nothing -> []
            Just (occ, ty, e) ->
                [OhsBinding occ (GKBinding modName occ) OhsVerified (Just ty) (Just e) "" zeroFingerprint Nothing]
        rawMod =
            OhsModule
                { ohsFileVersion = ohsVersion
                , ohsTargetWidth = target
                , ohsModuleName = modName
                , ohsOptLevel = 0
                , ohsSafeMode = "SurfaceVerified"
                , ohsImportModules = []
                , ohsDecls = decls
                , ohsGlobalImports = []
                , ohsBindings = baseBinds ++ entryBinds
                , ohsKernelChecked = True
                }
        atWidth width = rawMod{ohsTargetWidth = Just width}
        inferred = case validateOhsTarget rawMod of
            Right () -> rawMod
            Left _ -> case validateOhsTarget (atWidth Int32Bits) of
                Right () -> atWidth Int32Bits
                Left _ -> atWidth Int64Bits
        artifact = maybe inferred atWidth target
    validateOhsTarget artifact
    stampOhsAbiHashes artifact

-- | Elaborate, force kernel derivations, and export a complete 'SModule' to @.ohs@.
surfaceModuleToOhs :: ModuleName -> SModule -> Either String OhsModule
surfaceModuleToOhs = surfaceModuleAtWidth Nothing

surfaceModuleAtWidth :: Maybe IntWidth -> ModuleName -> SModule -> Either String OhsModule
surfaceModuleAtWidth target modName smod = case elaborateModule smod of
    ElabErr err -> Left (formatSurfaceError err)
    ElabOk (ElaboratedModule sig _ (MkSigEnv raw _) rdefs ws defs) ->
        if wfSigSize ws > 0 && checkedDefsSize defs > 0
            then assembleOhs target modName raw sig rdefs Nothing
            else Left "kernel derivation forcing failed"

-- | Elaborate (allowing @assume@ declarations), force kernel derivations, and export a 'SModule' to @.ohs@.
surfaceAnyModuleToOhs :: ModuleName -> SModule -> Either String OhsModule
surfaceAnyModuleToOhs = surfaceAnyModuleAtWidth Nothing

surfaceAnyModuleAtWidth :: Maybe IntWidth -> ModuleName -> SModule -> Either String OhsModule
surfaceAnyModuleAtWidth target modName smod = case elaborateModuleWithAssumptions smod of
    ElabErr err -> Left (formatSurfaceError err)
    ElabOk (ElaboratedAnyModule sig _ (MkSigEnv raw _) rdefs ws defs) ->
        if wfSigSize ws > 0 && checkedDefsSize defs > 0
            then assembleOhs target modName raw sig rdefs Nothing
            else Left "kernel derivation forcing failed"

-- | Elaborate, force open and closed derivations, and export a complete 'SProgram' to @.ohs@.
surfaceProgramToOhs :: ModuleName -> OccName -> SProgram -> Either String OhsModule
surfaceProgramToOhs = surfaceProgramAtWidth Nothing

surfaceProgramAtWidth :: Maybe IntWidth -> ModuleName -> OccName -> SProgram -> Either String OhsModule
surfaceProgramAtWidth target modName entryName prog = case elaborateOpenProgram prog of
    ElabErr err -> Left (formatSurfaceError err)
    ElabOk (ElaboratedOpenProgram sig _ openE openA _ _ (MkSigEnv raw _) rdefs ws defs openD closedD) ->
        if wfSigSize ws > 0 && checkedDefsSize defs > 0 && derivSize openD > 0 && derivSize closedD > 0
            then assembleOhs target modName raw sig rdefs (Just (entryName, openA, openE))
            else Left "kernel derivation forcing failed"

-- | Elaborate and export either a 'SModule' (allowing @assume@) or a complete 'SProgram' to @.ohs@.
surfaceFileToOhs :: ModuleName -> OccName -> ParsedFile -> Either String OhsModule
surfaceFileToOhs modName _ (ParsedModule smod) = surfaceAnyModuleToOhs modName smod
surfaceFileToOhs modName entryName (ParsedProgram prog) = surfaceProgramToOhs modName entryName prog
surfaceFileToOhs modName _ (ParsedTargetModule width mdl) = surfaceAnyModuleAtWidth (Just width) modName mdl
surfaceFileToOhs modName entryName (ParsedTargetProgram width prog) = surfaceProgramAtWidth (Just width) modName entryName prog

-- | Parse raw @.dhs@ bytes in-kernel, elaborate, force kernel derivations, and export @.ohs@.
surfaceBytesToOhs :: ModuleName -> OccName -> BS.ByteString -> Either String OhsModule
surfaceBytesToOhs modName entryName bs = do
    pf <- parseSurfaceFileBytes bs
    case pf of
        ParsedProgram prog -> surfaceProgramToOhs modName entryName prog
        ParsedTargetProgram width prog -> surfaceProgramAtWidth (Just width) modName entryName prog
        _ -> Left "expected a surface program with a main entry"

-- | Parse raw @.dhs@ module bytes in-kernel, elaborate, force derivations, and export @.ohs@.
surfaceModuleBytesToOhs :: ModuleName -> BS.ByteString -> Either String OhsModule
surfaceModuleBytesToOhs modName bs = do
    pf <- parseSurfaceFileBytes bs
    case pf of
        ParsedModule mdl -> surfaceModuleToOhs modName mdl
        ParsedTargetModule width mdl -> surfaceModuleAtWidth (Just width) modName mdl
        _ -> Left "expected a surface module without a main entry"

-- | Parse raw @.dhs@ file bytes (module or program) in-kernel, elaborate, and export @.ohs@.
surfaceFileBytesToOhs :: ModuleName -> OccName -> BS.ByteString -> Either String OhsModule
surfaceFileBytesToOhs modName entryName bs = do
    pf <- parseSurfaceFileBytes bs
    surfaceFileToOhs modName entryName pf
