{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Binary @.ohs@ module artifact format for the second kernel.

An @.ohs@ file serializes one translated (or kernel-checked) module: its
named declaration table ('OhsDeclEntry'), its named per-slot global import
table ('OhsGlobalImport'), its ordered bindings with per-item ABI hashes
('OhsBinding'), and an interned topological DAG table of all syntax nodes
('Kind', 'Ty', 'KCo', 'Co', 'RCo', 'RArg', 'Expr').

This module depends only on kernel syntax and boot libraries; it has no GHC
API dependency.

See Note [OHS format version], Note [Topological DAG serialization in .ohs],
and Note [Named .ohs and per-item ABI hashes].
-}
module DHCoreHost.OHS (
    ohsMagic,
    ohsVersion,
    ModuleName,
    OccName,
    NamedKindKey,
    DeclKey (..),
    GlobalKey (..),
    OhsSlotRef (..),
    declKeyModule,
    globalKeyModule,
    encodeNamedKind,
    OhsStatus (..),
    OhsDeclEntry (..),
    declEntryKey,
    declEntryHash,
    OhsGlobalImport (..),
    OhsBinding (..),
    OhsModule (..),
    validateOhsTarget,
    OhsStats (..),
    zeroFingerprint,
    computeDeclAbiHashes,
    computeBindingAbiHashes,
    stampOhsAbiHashes,
    encodeOhs,
    decodeOhs,
    writeOhsFile,
    readOhsFile,
    inspectOhsBytes,
) where

import Control.Monad (foldM, replicateM, unless)
import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Family.Pattern (FamilyMode (..), FamilyPat (..))
import DHCore.Dep.Prim (PrimLit (..), PrimTy (..), Signed (..), UnliftedRep (..))
import DHCore.Dep.Prim.Internal (Binary (..), Bits32 (..), Bits64 (..), CodePoint (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Slot (..))
import DHCore.Dep.Syntax (
    Co (..),
    ExistsFlag (..),
    Expr (..),
    IntWidth (..),
    KCo (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    RetVis (..),
    SizeOrdEv (..),
    SizeOrdRel (..),
    SizeSort (..),
    SizeSubEv (..),
    SlotTag (..),
    SubMultCo (..),
    TermMode (..),
    Ty (..),
 )
import DHCoreHost.Traverse (
    CollectIntSet (..),
    declRefs,
    exprRefs,
    kindRefs,
    reindexExpr,
    reindexTy,
    remapDecl,
    remapExpr,
    remapKind,
    remapTy,
    toNat,
    traverseVarsExpr,
    traverseVarsTy,
    tyRefs,
 )
import Data.Array (Array, listArray, (!))
import Data.Binary (Binary (..), Get, Put, getWord8, putWord8)
import Data.Binary.Get (getByteString, getWord32be, runGetOrFail)
import Data.Binary.Put (putByteString, putWord32be, runPut)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as LBS
import Data.Graph (SCC (..), stronglyConnComp)
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.List (sortOn)
import qualified Data.Map.Strict as Map
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Word (Word32, Word8)
import Foreign.Ptr (castPtr)
import GHC.Fingerprint (Fingerprint (..), fingerprintData)
import GHC.Generics (Generic)
import System.IO.Unsafe (unsafeDupablePerformIO)

{- Note [Topological DAG serialization in .ohs]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Kernel terms and types contain heavy structural sharing (for example shared
recursive-group signatures, types, and Peano 'Nat' spines). Flattening them as
trees on disk blows up file size and loses pointer sharing on reload.

We therefore serialize every 'Kind', 'Ty', 'KCo', 'Co', 'RCo', 'RArg', and 'Expr'
bottom-up into one unified topological node table indexed by 'NodeId'
('Word32'):

1. Every child index inside node @i@ is strictly smaller than @i@.
2. Repeated equal subtrees share a single 'NodeId' in the file and decode to a
   single shared heap closure in the decoded 'Array Int DecodedNode'.
3. Decoding validates @child < i@ and the expected syntax category tag at every
   reference, so malformed or cyclic @.ohs@ files fail cleanly with an error
   message rather than looping or crashing.
4. Peano 'Nat' values serialize as 'Word32' integers and decode through a
   shared spine table so 'Nat.Succ' chains stay shared in memory.
5. The 'ohsKernelChecked' flag is advisory metadata only; 'dhcore-check' never
   trusts it and always re-checks every verified binding from scratch.
-}

{- Note [OHS format version]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'ohsVersion' is the wire-format version number of @.ohs@ artifacts, analogous
to GHC's @hiVersion@ in @GHC.Iface.Binary@.

An @.ohs@ file is an internal, re-exportable build artifact. It does not keep
historical @*Reserved@ wire tags when kernel syntax changes. Whenever kernel
syntax ('Kind', 'Ty', 'Co', 'RCo', 'RArg', 'Expr', 'Slot', 'SlotTag', 'Decl')
or the @.ohs@ header or table layout changes, bump 'ohsVersion' and compact
the flat wire constructors directly.

'getRawOhs' checks the version word immediately after 'ohsMagic' and rejects
any artifact whose version differs from 'ohsVersion' with a message asking
the caller to re-export the module.

Version history:
- v4: introduced canonical names ('DeclKey', 'GlobalKey', 'OhsSlotRef') and
  per-item ABI hashes (Note [Named .ohs and per-item ABI hashes]).
- v5: compacted 'FlatNode', 'FSlot', and 'FSlotTag' after removing nominal
  'CoField', non-binding 'SField'/'SRField' split, and 'TagRet'.
- v6: added 'NKCoFun', 'NCoCApp', and 'NCoCoArr', and replaced 'NTCo' with
  'NTCApp'.
- v7: added 'KCo' ('NKCoRefl'..'NKCoAllDom'), 'NCoKindDom', 'NCoAllD', and
  'NRCoAllD'; switched 'NTCast' and 'NCoGReflFun' to 'KCo'; retired
  'NCoAllDom', 'NCoAllFunFlag', 'NCoAllIndexDom', and 'NCoAllFunBody'.
- v8: added 'NCoLam', 'NCoLamR', 'NCoTLam', 'NCoCoLam', 'NCoFix', 'NCoLet',
  and 'NCoAbsurd' (Slice 9b item 4 expression congruences).
- v9: added graded multiplicities across 'FSlot' ('FSField'), 'Ty'
  ('NTMultiplicity', 'NTMultOne', 'NTMultMany', 'NTMultMul', 'NTArr', 'NTPi'),
  'Co' ('NCoMultMul', 'NCoSelMult', 'NCoSelMultR', 'NCoArr', 'NCoPi',
  'NCoPiD', 'NCoCase', 'NCoCaseR', 'NCoLam', 'NCoLamR', 'NCoLet'), 'RCo'
  ('NRCoArr', 'NRCoPi', 'NRCoPiD'), 'SubMultCo' ('NSMCoRefl'..'NSMCoTrans'),
  and 'Expr' ('NEMultOne', 'NEMultMany', 'NEMultMul', 'NESubMult', 'NELam',
  'NELamR', 'NELet', 'NECase', 'NECaseR', 'NEUnpack', 'NEUnpackPack')
  (Slice 9f Phase 1).
- v10: added termination modes ('FTermMode' across 'NTArr', 'NTAll', 'NTPi',
  'NCoArr', 'NCoAll', 'NCoAllD', 'NCoPi', 'NCoPiD', 'NCoLam', 'NCoLamR',
  'NCoTLam', 'NRCoArr', 'NRCoAll', 'NRCoAllD', 'NRCoPi', 'NRCoPiD',
  'NSMCoOne'..'NSMCoPi', 'NELam', 'NELamR', 'NETLam'), coinductive declarations
  ('FMkCoDecl'), size-ordering constructor slots ('FSSizeOrd'), sized types and
  coercions ('NTSize'..'NTSizeArr', 'NCoSizeUp'..'NCoSizeArrCod',
  'NRCoSizeArr', 'NRCoSizeArrCod'), zero-bit size ordering and subtyping
  evidence ('NSOrdVar'..'NSOrdExtMaxLubLe', 'NSSubVar'..'NSubDelay',
  'NRASizeOrd', 'NRASizeSub'), sized expressions ('NESize0'..'NESizeInfty',
  'NESizeOrdLam'..'NECoerceSize'), and three reserved wire tags
  ('NSubCovReserved', 'NSubContraReserved', 'NECloseCoReserved') for Merge #25b
  (@sizeSubCov#@, @sizeSubContra#@, @closeCo#@).
- v11: added 'NCoFunExt' for the opaque function equality syntax.
- v12: added a target-width byte in the header and 'NEIntAdd'. The byte is
  zero for portable artifacts, or 32 or 64 for native machine integers.
- v13: added the lifted-component singleton representation and its type,
  construction, case and coercion projection nodes.
- v14: added zero-bit unit primitive type and literal tags.
- v15: private capture-order experiment based on the v11 layout.
- v16: retains the v14 header and nodes and binds family captures in pattern
  order. The rightmost capture has de Bruijn index zero.
- v17: promoted patterns on the earlier v15 layout.
- v18: adds promoted patterns to v16. A pattern records the declaration
  index, the constructor tag and the field patterns.
-}

{- Note [Named .ohs and per-item ABI hashes]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Format v3 identified upstream declarations and bindings by position and pinned
each import to a whole-module MD5 hash. Any unrelated change in an upstream
module invalidated every downstream artifact.

Format v4 replaced positional linking and whole-module pins with canonical
names and per-item ABI hashes (analogous to GHC's per-entity interface ABI
fingerprints in @GHC.Iface.Recomp.Binary@):

1. Declarations ('ohsDecls'). Each local declaration index refers to either an
   imported upstream declaration ('DeclImport' key hash) or a defined
   declaration ('DeclDef' key decl hash). 'DeclKey' names every declaration
   without local signature indices: real 'TyCon's carry a module name, an
   occurrence name, and canonical 'NamedKindKey' bytes; mutually recursive
   groups sort their member names; synthetic helper tuples scope to their
   defining module; the Stage-2c proxy uses 'DKProxy'.
2. Globals ('ohsGlobalImports'). Each entry names one upstream slot: a
   'GlobalKey', an 'OhsSlotRef' ('SlotVal' or 'SlotEq'), and the expected ABI
   hash of that slot. The table occupies virtual base levels @0 .. W - 1@ in
   the module's de Bruijn scope. The exporter prunes unused slots, so a module
   that only uses a transparent binding as a value records 'SlotVal' alone and
   does not record 'SlotEq'.
3. Per-item ABI hashes ('computeDeclAbiHashes' and 'computeBindingAbiHashes').
   Every hash canonicalizes referenced declarations by sorted 'DeclKey' and
   referenced global slots by sorted @(GlobalKey, OhsSlotRef)@, so hashes do
   not depend on local declaration order, unrelated declarations, or upstream
   binding order:
     * A 'DeclDef' hashes its strongly connected component together with the
       keys and ABI hashes of external declarations it mentions.
     * 'ohbValAbiHash' hashes @(ohbKey, ohbStatus == OhsAssumed, depDecls,
       depGlobals, canonicalTy)@ and excludes 'ohbBody'. Editing an opaque
       proof body keeps 'ohbValAbiHash' unchanged.
     * 'ohbEqAbiHash' (present only for 'OhsTransparent') hashes @(ohbKey,
       depDecls, depGlobals, canonicalTy, canonicalBody)@ and includes
       'ohbBody'. Editing a transparent body changes 'ohbEqAbiHash' while
       leaving 'ohbValAbiHash' unchanged.
     * Advisory fields ('ohsOptLevel', 'ohsSafeMode', 'ohsKernelChecked',
       'ohbReason') never enter any hash.
4. Trust boundary. ABI hashes detect stale or mismatched interfaces. They are
   not a trust boundary. "DHCoreHost.Link" always recomputes every upstream
   and target ABI hash from decoded syntax on link, and @dhcore-check@ always
   re-verifies every upstream and target binding with the kernel.
-}

-- | 4-byte magic prefix identifying an @.ohs@ artifact.
ohsMagic :: BS.ByteString
ohsMagic = BS.pack [0x4f, 0x48, 0x53, 0x00] -- "OHS\0"

-- | Current binary format version. See Note [OHS format version].
ohsVersion :: Word32
ohsVersion = 18

-- | GHC-free module name used in canonical declaration and global keys.
type ModuleName = String

-- | GHC-free occurrence name used in canonical declaration and global keys.
type OccName = String

{- | Canonical binary serialization of a closed 'Kind' with declaration
references replaced by 'DeclKey' values (never local signature indices).
-}
type NamedKindKey = BS.ByteString

-- | Canonical name identifying a signature declaration across modules.
data DeclKey
    = DKTyCon !ModuleName !OccName ![Maybe NamedKindKey]
    | DKGroup !ModuleName ![OccName]
    | DKSynth !ModuleName !String
    | DKProxy
    deriving (Eq, Ord, Show, Generic)

instance Data.Binary.Binary DeclKey

-- | Canonical name identifying a top-level binding or recursive group across modules.
data GlobalKey
    = GKBinding !ModuleName !OccName
    | GKGroup !ModuleName ![OccName]
    deriving (Eq, Ord, Show, Generic)

instance Data.Binary.Binary GlobalKey

-- | Which telescope slot of an upstream global binding a consumer references.
data OhsSlotRef
    = -- | The value slot ('ETerm' or 'ERet').
      SlotVal
    | -- | The unfolding equation slot ('ECoer') of an 'OhsTransparent' binding.
      SlotEq
    deriving (Eq, Ord, Show, Generic)

instance Data.Binary.Binary OhsSlotRef

-- | Return the owning module of a 'DeclKey', if any ('DKProxy' is shared).
declKeyModule :: DeclKey -> Maybe ModuleName
declKeyModule (DKTyCon m _ _) = Just m
declKeyModule (DKGroup m _) = Just m
declKeyModule (DKSynth m _) = Just m
declKeyModule DKProxy = Nothing

-- | Return the owning module of a 'GlobalKey'.
globalKeyModule :: GlobalKey -> ModuleName
globalKeyModule (GKBinding m _) = m
globalKeyModule (GKGroup m _) = m

-- | Verification status of one binding inside an @.ohs@ module.
data OhsStatus
    = -- | Opaque binding whose body must be checked by the kernel.
      OhsVerified
    | -- | Transparent binding whose body and unfolding equality enter 'CheckedEnv'.
      OhsTransparent
    | -- | Only the type is checked; the body is outside the subset.
      OhsAssumed
    | -- | Both type and body are outside the subset.
      OhsSkipped
    deriving (Eq, Ord, Show, Generic)

instance Data.Binary.Binary OhsStatus

-- | Placeholder fingerprint replaced before serialization by 'stampOhsAbiHashes'.
zeroFingerprint :: Fingerprint
zeroFingerprint = Fingerprint 0 0

-- | One entry in a module's named declaration table ('ohsDecls').
data OhsDeclEntry
    = -- | Reference to an upstream declaration resolved by 'DeclKey' and ABI hash.
      DeclImport !DeclKey !Fingerprint
    | -- | Declaration defined or bundled by this module with its canonical ABI hash.
      DeclDef !DeclKey !Decl !Fingerprint
    deriving (Eq, Show)

-- | Return the canonical 'DeclKey' of an 'OhsDeclEntry'.
declEntryKey :: OhsDeclEntry -> DeclKey
declEntryKey (DeclImport k _) = k
declEntryKey (DeclDef k _ _) = k

-- | Return the stored ABI hash of an 'OhsDeclEntry'.
declEntryHash :: OhsDeclEntry -> Fingerprint
declEntryHash (DeclImport _ h) = h
declEntryHash (DeclDef _ _ h) = h

{- | One imported upstream global slot occupying one virtual base level in
'ohsGlobalImports'. See Note [Named .ohs and per-item ABI hashes].
-}
data OhsGlobalImport = OhsGlobalImport
    { ogiKey :: !GlobalKey
    , ogiSlot :: !OhsSlotRef
    , ogiAbiHash :: !Fingerprint
    }
    deriving (Eq, Ord, Show, Generic)

instance Data.Binary.Binary OhsGlobalImport

-- | One top-level binding stored in an @.ohs@ artifact.
data OhsBinding = OhsBinding
    { ohbName :: !String
    , ohbKey :: !GlobalKey
    , ohbStatus :: !OhsStatus
    , ohbType :: !(Maybe Ty)
    , ohbBody :: !(Maybe Expr)
    , ohbReason :: !String
    , ohbValAbiHash :: !Fingerprint
    , ohbEqAbiHash :: !(Maybe Fingerprint)
    }
    deriving (Eq, Show)

-- | One serialized @.ohs@ module artifact.
data OhsModule = OhsModule
    { ohsFileVersion :: !Word32
    , ohsTargetWidth :: !(Maybe IntWidth)
    , ohsModuleName :: !ModuleName
    , ohsOptLevel :: !Word8
    , ohsSafeMode :: !String
    , ohsImportModules :: ![ModuleName]
    , ohsDecls :: ![OhsDeclEntry]
    , ohsGlobalImports :: ![OhsGlobalImport]
    , ohsBindings :: ![OhsBinding]
    , ohsKernelChecked :: !Bool
    }
    deriving (Eq, Show)

-- | Summary statistics extracted from a serialized @.ohs@ payload.
data OhsStats = OhsStats
    { stVersion :: !Word32
    , stTargetWidth :: !(Maybe IntWidth)
    , stModuleName :: !ModuleName
    , stOptLevel :: !Word8
    , stSafeMode :: !String
    , stImportModules :: ![ModuleName]
    , stKernelChecked :: !Bool
    , stNodeCount :: !Int
    , stDeclImportCount :: !Int
    , stDeclDefCount :: !Int
    , stGlobalImportCount :: !Int
    , stVerifiedCount :: !Int
    , stTransparentCount :: !Int
    , stAssumedCount :: !Int
    , stSkippedCount :: !Int
    , stBytes :: !Int
    }
    deriving (Eq, Show)

type NodeId = Word32

-- | Shared Peano 'Nat' spine cache for decoding.
natCacheSize :: Int
natCacheSize = 4096

natCache :: Array Int Nat
natCache = listArray (0, natCacheSize - 1) (iterate Succ Zero)

decodeNat :: Word32 -> Nat
decodeNat w
    | i < natCacheSize = natCache ! i
    | otherwise = go (i - (natCacheSize - 1)) (natCache ! (natCacheSize - 1))
  where
    i = fromIntegral w
    go 0 acc = acc
    go n acc = go (n - 1) (Succ acc)

encodeNat :: Nat -> Word32
encodeNat = fromIntegral . natToInt

-- ---------------------------------------------------------------------------
-- Flat serializable mirrors for small enums, literals, and declarations
-- ---------------------------------------------------------------------------

-- | Width of the arithmetic on a flat addition node.
data FIntWidth = FInt32Bits | FInt64Bits
    deriving (Eq, Ord, Show, Generic)

instance Data.Binary.Binary FIntWidth

-- | Encode a kernel width in the DAG.
toFIntWidth :: IntWidth -> FIntWidth
toFIntWidth Int32Bits = FInt32Bits
toFIntWidth Int64Bits = FInt64Bits

-- | Recover a kernel width from the DAG.
fromFIntWidth :: FIntWidth -> IntWidth
fromFIntWidth FInt32Bits = Int32Bits
fromFIntWidth FInt64Bits = Int64Bits

data FPrimTy = FPInt | FPChar | FPWord | FPFloat | FPDouble | FPByteArray | FPUnit
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FPrimTy

data FUnliftedRep = FIntRep | FWordRep | FFloatRep | FDoubleRep | FBoxedUnliftedRep | FZeroBitRep | FLiftedSoloRep
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FUnliftedRep

data FBinary = FBZero | FB1 !FBinary | FB2 !FBinary
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FBinary

data FSigned = FNonnegative !FBinary | FNegative !FBinary
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FSigned

data FPrimLit
    = FLInt !FSigned
    | FLChar !FBinary
    | FLWord !FBinary
    | FLFloat !FBinary
    | FLDouble !FBinary
    | FLBigNat !FBinary
    | FLUnit
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FPrimLit

data FMatchFlag = FMatchable | FUnmatchable
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FMatchFlag

data FRetVis = FRequired | FSpecified | FInferred | FDictionary
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FRetVis

data FTermMode = FModeP | FModeL
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FTermMode

toFTermMode :: TermMode -> FTermMode
toFTermMode ModeP = FModeP
toFTermMode ModeL = FModeL

fromFTermMode :: FTermMode -> TermMode
fromFTermMode FModeP = ModeP
fromFTermMode FModeL = ModeL

data FSizeSort = FSortSize | FSortExtSize
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FSizeSort

toFSizeSort :: SizeSort -> FSizeSort
toFSizeSort SortSize = FSortSize
toFSizeSort SortExtSize = FSortExtSize

fromFSizeSort :: FSizeSort -> SizeSort
fromFSizeSort FSortSize = SortSize
fromFSizeSort FSortExtSize = SortExtSize

data FSizeOrdRel = FSizeLt | FSizeLe
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FSizeOrdRel

toFSizeOrdRel :: SizeOrdRel -> FSizeOrdRel
toFSizeOrdRel SizeLt = FSizeLt
toFSizeOrdRel SizeLe = FSizeLe

fromFSizeOrdRel :: FSizeOrdRel -> SizeOrdRel
fromFSizeOrdRel FSizeLt = SizeLt
fromFSizeOrdRel FSizeLe = SizeLe

data FExistsFlag = FExplicitExists | FImplicitExists
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FExistsFlag

-- | Compact wire tags for 'SlotTag'. See Note [OHS format version].
data FSlotTag = FTagTy | FTagTyK | FTagTyArr | FTagCo | FTagTm | FTagPrim
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FSlotTag

data FFamilyMode = FOpenEquations | FClosedEquations
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FFamilyMode

data FFamilyPat
    = FCapture
    | FConstructor !Word32 ![FFamilyPat]
    | FPromoted !Word32 !Word32 ![FFamilyPat]
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FFamilyPat

data FFamilyRule = FMkFamilyRule ![NodeId] ![FFamilyPat] !NodeId
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FFamilyRule

data FEqn = FMkEqn !NodeId !NodeId
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FEqn

-- | Compact wire tags for 'Slot'. See Note [OHS format version].
data FSlot
    = FSEx !NodeId
    | FSEq !FEqn
    | FSEqR !FEqn
    | FSField !NodeId !NodeId
    | FSPrimField !FPrimTy
    | FSSizeOrd !FSizeOrdRel !FSizeSort !NodeId !NodeId
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FSlot

newtype FCon = FMkCon [FSlot]
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FCon

data FDecl
    = FMkDecl ![NodeId] ![FCon]
    | FMkCoDecl ![NodeId] ![FCon]
    | FMkNewDecl ![NodeId] !NodeId
    | FMkFamilyDecl ![NodeId] !FFamilyMode ![FFamilyRule]
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FDecl

data FDeclEntry
    = FDeclImport !DeclKey !Fingerprint
    | FDeclDef !DeclKey !FDecl !Fingerprint
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FDeclEntry

data FBinding = FBinding
    { fbName :: !String
    , fbKey :: !GlobalKey
    , fbStatus :: !OhsStatus
    , fbType :: !(Maybe NodeId)
    , fbBody :: !(Maybe NodeId)
    , fbReason :: !String
    , fbValAbiHash :: !Fingerprint
    , fbEqAbiHash :: !(Maybe Fingerprint)
    }
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FBinding

-- ---------------------------------------------------------------------------
-- Flat hash-consed DAG nodes for Kind, Ty, Co, RCo, RArg, Expr
-- ---------------------------------------------------------------------------

data FlatNode
    = -- Kind
      NKType
    | NKUnboxed !FUnliftedRep
    | NKTy !NodeId
    | NKFun !NodeId !NodeId !NodeId
    | NKCoFun !NodeId !NodeId !NodeId
    | -- Ty
      NTVar !Word32
    | NTMatchability
    | NTMultiplicity
    | NTMultOne
    | NTMultMany
    | NTMultMul !NodeId !NodeId
    | NTSize
    | NTExtSize
    | NTSize0
    | NTSizeUp !NodeId
    | NTSizeMax !NodeId !NodeId
    | NTSizeFin !NodeId
    | NTSizeInfty
    | NTSizeLt !FSizeSort !NodeId !NodeId
    | NTSizeLe !FSizeSort !NodeId !NodeId
    | NTSizeSub !NodeId !NodeId
    | NTDelayed !FSizeSort !NodeId !NodeId
    | NTSizeArr !NodeId !NodeId
    | NTArr !FTermMode !NodeId !NodeId !NodeId !NodeId
    | NTAll !FTermMode !NodeId !NodeId !NodeId
    | NTExists !FExistsFlag !NodeId !NodeId
    | NTPi !FTermMode !FRetVis !NodeId !NodeId !NodeId
    | NTCoArr !NodeId !NodeId !NodeId
    | NTCoArrR !NodeId !NodeId !NodeId
    | NTCon !Word32
    | NTFam !Word32 ![NodeId]
    | NTHidden !NodeId
    | NTPrim !FPrimTy
    | NTApp !NodeId !NodeId
    | NTCast !NodeId !NodeId
    | NTCApp !NodeId !NodeId
    | NTPro !Word32 !Word32 ![NodeId] ![NodeId]
    | NTTm !NodeId
    | -- KCo
      NKCoRefl !NodeId
    | NKCoSym !NodeId
    | NKCoTrans !NodeId !NodeId
    | NKCoTy !NodeId
    | NKCoFunK !NodeId !NodeId !NodeId
    | NKCoCoFun !NodeId !NodeId !NodeId
    | NKCoAllDom !NodeId
    | -- Co
      NCoVar !Word32
    | NCoRefl !NodeId
    | NCoSym !NodeId
    | NCoTrans !NodeId !NodeId
    | NCoCon !Word32 ![NodeId]
    | NCoFamily !Word32 !Word32 ![NodeId] ![NodeId]
    | NCoFamilyCong !Word32 ![NodeId]
    | NCoApp !NodeId !NodeId
    | NCoCApp !NodeId !NodeId !NodeId
    | NCoAppL !NodeId
    | NCoAppR !NodeId
    | NCoPro !Word32 !Word32 ![NodeId] ![NodeId]
    | NCoStep !NodeId !NodeId
    | NCoNth !Word32 !NodeId
    | NCoCall !NodeId ![NodeId]
    | NCoCase !NodeId !NodeId !NodeId ![NodeId]
    | NCoCaseR !NodeId !NodeId !NodeId !NodeId !NodeId !NodeId ![NodeId]
    | NCoFieldR !Word32 !Word32 ![NodeId] ![NodeId] ![NodeId] !NodeId
    | NCoCoArrL !NodeId
    | NCoCoArrR !NodeId
    | NCoKindDom !NodeId
    | NCoMultMul !NodeId !NodeId
    | NCoSelMult !NodeId
    | NCoSelMultR !NodeId
    | NCoSizeUp !NodeId
    | NCoSizeUpDom !NodeId
    | NCoSizeMax !NodeId !NodeId
    | NCoSizeFin !NodeId
    | NCoSizeFinDom !NodeId
    | NCoSizeLt !FSizeSort !NodeId !NodeId
    | NCoSizeLe !FSizeSort !NodeId !NodeId
    | NCoSizeOrdL !NodeId
    | NCoSizeOrdR !NodeId
    | NCoSizeSub !NodeId !NodeId
    | NCoSizeSubL !NodeId
    | NCoSizeSubR !NodeId
    | NCoDelayed !FSizeSort !NodeId !NodeId
    | NCoDelayedSize !NodeId
    | NCoDelayedFn !NodeId
    | NCoSizeArr !NodeId !NodeId
    | NCoSizeArrDom !NodeId
    | NCoSizeArrCod !NodeId
    | NCoArr !FTermMode !NodeId !NodeId !NodeId !NodeId
    | NCoAll !FTermMode !NodeId !NodeId !NodeId
    | NCoAllD !FTermMode !NodeId !NodeId !NodeId
    | NCoExists !FExistsFlag !NodeId
    | NCoPi !FTermMode !FRetVis !FRetVis !NodeId !NodeId !NodeId
    | NCoPiD !FTermMode !FRetVis !FRetVis !NodeId !NodeId !NodeId
    | NCoCoArr !NodeId !NodeId !NodeId
    | NCoPiDom !NodeId
    | NCoDom !NodeId
    | NCoCod !NodeId
    | NCoInst !NodeId !NodeId
    | NCoGRefl !NodeId !NodeId
    | NCoGReflFun !NodeId !NodeId
    | NCoInstR !NodeId !NodeId
    | NCoCoInst !NodeId !NodeId !NodeId
    | NCoLam !FTermMode !NodeId !NodeId !NodeId
    | NCoLamR !FTermMode !FRetVis !FRetVis !NodeId !NodeId !NodeId
    | NCoTLam !FTermMode !NodeId !NodeId
    | NCoCoLam !NodeId !NodeId !NodeId
    | NCoFix !NodeId !NodeId
    | NCoLet !NodeId !NodeId !NodeId !NodeId
    | NCoAbsurd !NodeId !NodeId !NodeId
    | -- RCo
      NRCoVar !Word32
    | NRCoRefl !NodeId
    | NRCoPackPush !NodeId !NodeId !NodeId !NodeId
    | NRCoReplay !NodeId !NodeId !NodeId !NodeId
    | NRCoSym !NodeId
    | NRCoTrans !NodeId !NodeId
    | NRCoSub !NodeId
    | NRCoNew !Word32 ![NodeId]
    | NRCoArr !FTermMode !NodeId !NodeId !NodeId !NodeId
    | NRCoAll !FTermMode !NodeId !NodeId !NodeId
    | NRCoAllD !FTermMode !NodeId !NodeId !NodeId
    | NRCoExists !FExistsFlag !NodeId
    | NRCoPi !FTermMode !FRetVis !FRetVis !NodeId !NodeId !NodeId
    | NRCoPiD !FTermMode !FRetVis !FRetVis !NodeId !NodeId !NodeId
    | NRCoCon !Word32 ![NodeId]
    | NRCoApp !NodeId !NodeId
    | NRCoDom !NodeId
    | NRCoCod !NodeId
    | NRCoInst !NodeId !NodeId
    | NRCoInstK !NodeId !NodeId
    | NRCoInstArr !NodeId !NodeId
    | NRCoPiDom !NodeId
    | NRCoFunDom !NodeId
    | NRCoFunInst !NodeId !NodeId
    | NRCoInstR !NodeId !NodeId
    | NRCoCoInst !NodeId !NodeId
    | NRCoRCoArrL !NodeId
    | NRCoRCoArrR !NodeId
    | NRCoRCoInst !NodeId !NodeId
    | NRCoField !Word32 !Word32 ![NodeId] ![NodeId] ![NodeId] !NodeId
    | NRCoSizeArr !NodeId !NodeId
    | NRCoSizeArrCod !NodeId
    | -- RArg
      NRANom !NodeId
    | NRARep !NodeId
    | NRAPhant !NodeId !NodeId
    | NRASizeOrd !NodeId
    | NRASizeSub !NodeId
    | -- SubMultCo
      NSMCoRefl !NodeId
    | NSMCoOne !FTermMode !NodeId !NodeId !NodeId !NodeId
    | NSMCoArr !FTermMode !NodeId !NodeId !NodeId !NodeId
    | NSMCoAll !FTermMode !NodeId !NodeId !NodeId
    | NSMCoPi !FTermMode !FRetVis !NodeId !NodeId !NodeId
    | NSMCoTrans !NodeId !NodeId
    | -- SizeOrdEv
      NSOrdVar !Word32
    | NSOrdCast !NodeId !NodeId !NodeId
    | NSOrdReflLe !FSizeSort !NodeId
    | NSOrdZeroLe !NodeId
    | NSOrdUpLt !NodeId
    | NSOrdTransLe !FSizeSort !NodeId !NodeId
    | NSOrdTransLt !FSizeSort !NodeId !NodeId
    | NSOrdTransLtLe !FSizeSort !NodeId !NodeId
    | NSOrdTransLeLt !FSizeSort !NodeId !NodeId
    | NSOrdLtToLe !NodeId
    | NSOrdUpMonoLe !NodeId
    | NSOrdUpMonoLt !NodeId
    | NSOrdLtUp !NodeId
    | NSOrdUpLe !NodeId
    | NSOrdMaxL !NodeId !NodeId
    | NSOrdMaxR !NodeId !NodeId
    | NSOrdMaxLubLe !NodeId !NodeId
    | NSOrdMaxLubLt !FSizeSort !NodeId !NodeId
    | NSOrdFinInf !NodeId
    | NSOrdLeInf !NodeId
    | NSOrdExtZeroLe !NodeId
    | NSOrdFinMonoLe !NodeId
    | NSOrdFinUnpackLe !NodeId
    | NSOrdFinLt !NodeId
    | NSOrdFinUnpackLt !NodeId
    | NSOrdExtLtToLe !NodeId
    | NSOrdExtUpLe !NodeId
    | NSOrdExtLtToUpLe !NodeId
    | NSOrdExtMaxLubLe !NodeId !NodeId
    | -- SizeSubEv
      NSSubVar !Word32
    | NSubCast !NodeId !NodeId
    | NSubRefl !NodeId
    | NSubTrans !NodeId !NodeId
    | NSubFun !FTermMode !NodeId !NodeId !NodeId !NodeId
    | NSubDelay !FSizeSort !NodeId !NodeId !NodeId !NodeId !NodeId !NodeId
    | -- Reserved .ohs v10 wire tags for Merge #25b (Phase 2).
      NSubCovReserved
    | NSubContraReserved
    | -- Expr
      NEVar !Word32
    | NEMatch !FMatchFlag
    | NEMultOne
    | NEMultMany
    | NEMultMul !NodeId !NodeId
    | NESize0
    | NESizeUp !NodeId
    | NESizeMax !NodeId !NodeId
    | NESizeFin !NodeId
    | NESizeInfty
    | NELam !FTermMode !NodeId !NodeId !NodeId
    | NELamR !FTermMode !FRetVis !NodeId !NodeId !NodeId
    | NEApp !NodeId !NodeId
    | NETLam !FTermMode !NodeId !NodeId
    | NETApp !NodeId !NodeId
    | NECoLam !NodeId !NodeId !NodeId
    | NECoLamR !NodeId !NodeId !NodeId
    | NEPack !NodeId !NodeId !NodeId
    | NEUnpackPack !NodeId !NodeId !NodeId !NodeId !NodeId
    | NEUnpackCase !NodeId !NodeId !NodeId ![NodeId]
    | NEUnpackNested !NodeId !NodeId !NodeId ![NodeId]
    | NEUnpack !NodeId !NodeId !NodeId !NodeId !NodeId
    | NEPrivateField !NodeId !NodeId !NodeId
    | NEObservedCase !NodeId !NodeId !NodeId !NodeId ![NodeId]
    | NEObservedField !NodeId !NodeId !NodeId
    | NECoApp !NodeId !NodeId
    | NECoAppR !NodeId !NodeId
    | NECast !NodeId !NodeId
    | NECastR !NodeId !NodeId
    | NESubMult !NodeId !NodeId
    | NESizeOrdLam !NodeId !NodeId
    | NESizeSubLam !NodeId !NodeId !NodeId
    | NESizeOrdApp !NodeId !NodeId
    | NESizeSubApp !NodeId !NodeId
    | NEDelay !FSizeSort !NodeId !NodeId !NodeId
    | NEForce !NodeId !NodeId !NodeId
    | NECoerceSize !NodeId !NodeId
    | NECloseCoReserved
    | NECon !Word32 !Word32 ![NodeId] ![FSlotTag] ![NodeId] ![NodeId] ![NodeId]
    | NECase !NodeId !NodeId !NodeId ![NodeId]
    | NECaseMatch !NodeId !NodeId !NodeId !NodeId
    | NECaseR !NodeId !NodeId !NodeId !NodeId !NodeId ![NodeId]
    | NEIntAdd !FIntWidth !NodeId !NodeId
    | NECaseLit !NodeId !NodeId ![FPrimLit] ![NodeId] !NodeId
    | NELet !NodeId !NodeId !NodeId !NodeId
    | NEFix !NodeId !NodeId
    | NELit !FPrimLit
    | NETy !NodeId
    | NEAbsurd !NodeId !NodeId
    | NCoFunExt !Word32 !NodeId !NodeId !NodeId
    | NTSolo !NodeId
    | NESolo !NodeId
    | NECaseSolo !NodeId !NodeId
    | NRCoSoloField !NodeId
    deriving (Eq, Ord, Generic)

instance Data.Binary.Binary FlatNode

-- ---------------------------------------------------------------------------
-- Enum / literal conversions
-- ---------------------------------------------------------------------------

toFPrimTy :: PrimTy -> FPrimTy
toFPrimTy PInt = FPInt
toFPrimTy PChar = FPChar
toFPrimTy PWord = FPWord
toFPrimTy PFloat = FPFloat
toFPrimTy PDouble = FPDouble
toFPrimTy PByteArray = FPByteArray
toFPrimTy PUnit = FPUnit

fromFPrimTy :: FPrimTy -> PrimTy
fromFPrimTy FPInt = PInt
fromFPrimTy FPChar = PChar
fromFPrimTy FPWord = PWord
fromFPrimTy FPFloat = PFloat
fromFPrimTy FPDouble = PDouble
fromFPrimTy FPByteArray = PByteArray
fromFPrimTy FPUnit = PUnit

toFRep :: UnliftedRep -> FUnliftedRep
toFRep IntRep = FIntRep
toFRep WordRep = FWordRep
toFRep FloatRep = FFloatRep
toFRep DoubleRep = FDoubleRep
toFRep BoxedUnliftedRep = FBoxedUnliftedRep
toFRep ZeroBitRep = FZeroBitRep
toFRep LiftedSoloRep = FLiftedSoloRep

fromFRep :: FUnliftedRep -> UnliftedRep
fromFRep FIntRep = IntRep
fromFRep FWordRep = WordRep
fromFRep FFloatRep = FloatRep
fromFRep FDoubleRep = DoubleRep
fromFRep FBoxedUnliftedRep = BoxedUnliftedRep
fromFRep FZeroBitRep = ZeroBitRep
fromFRep FLiftedSoloRep = LiftedSoloRep

toFBinary :: DHCore.Dep.Prim.Internal.Binary -> FBinary
toFBinary BZero = FBZero
toFBinary (B1 b) = FB1 (toFBinary b)
toFBinary (B2 b) = FB2 (toFBinary b)

fromFBinary :: FBinary -> DHCore.Dep.Prim.Internal.Binary
fromFBinary FBZero = BZero
fromFBinary (FB1 b) = B1 (fromFBinary b)
fromFBinary (FB2 b) = B2 (fromFBinary b)

toFSigned :: Signed -> FSigned
toFSigned (Nonnegative b) = FNonnegative (toFBinary b)
toFSigned (Negative b) = FNegative (toFBinary b)

fromFSigned :: FSigned -> Signed
fromFSigned (FNonnegative b) = Nonnegative (fromFBinary b)
fromFSigned (FNegative b) = Negative (fromFBinary b)

toFPrimLit :: PrimLit -> FPrimLit
toFPrimLit (LInt s) = FLInt (toFSigned s)
toFPrimLit (LChar (CodePoint b)) = FLChar (toFBinary b)
toFPrimLit (LWord b) = FLWord (toFBinary b)
toFPrimLit (LFloat (Bits32 b)) = FLFloat (toFBinary b)
toFPrimLit (LDouble (Bits64 b)) = FLDouble (toFBinary b)
toFPrimLit (LBigNat b) = FLBigNat (toFBinary b)
toFPrimLit LUnit = FLUnit

fromFPrimLit :: FPrimLit -> PrimLit
fromFPrimLit (FLInt s) = LInt (fromFSigned s)
fromFPrimLit (FLChar b) = LChar (CodePoint (fromFBinary b))
fromFPrimLit (FLWord b) = LWord (fromFBinary b)
fromFPrimLit (FLFloat b) = LFloat (Bits32 (fromFBinary b))
fromFPrimLit (FLDouble b) = LDouble (Bits64 (fromFBinary b))
fromFPrimLit (FLBigNat b) = LBigNat (fromFBinary b)
fromFPrimLit FLUnit = LUnit

toFMatchFlag :: MatchFlag -> FMatchFlag
toFMatchFlag Matchable = FMatchable
toFMatchFlag Unmatchable = FUnmatchable

fromFMatchFlag :: FMatchFlag -> MatchFlag
fromFMatchFlag FMatchable = Matchable
fromFMatchFlag FUnmatchable = Unmatchable

toFRetVis :: RetVis -> FRetVis
toFRetVis Required = FRequired
toFRetVis Specified = FSpecified
toFRetVis Inferred = FInferred
toFRetVis Dictionary = FDictionary

fromFRetVis :: FRetVis -> RetVis
fromFRetVis FRequired = Required
fromFRetVis FSpecified = Specified
fromFRetVis FInferred = Inferred
fromFRetVis FDictionary = Dictionary

toFExistsFlag :: ExistsFlag -> FExistsFlag
toFExistsFlag ExplicitExists = FExplicitExists
toFExistsFlag ImplicitExists = FImplicitExists

fromFExistsFlag :: FExistsFlag -> ExistsFlag
fromFExistsFlag FExplicitExists = ExplicitExists
fromFExistsFlag FImplicitExists = ImplicitExists

toFSlotTag :: SlotTag -> FSlotTag
toFSlotTag TagTy = FTagTy
toFSlotTag TagTyK = FTagTyK
toFSlotTag TagTyArr = FTagTyArr
toFSlotTag TagCo = FTagCo
toFSlotTag TagTm = FTagTm
toFSlotTag TagPrim = FTagPrim

fromFSlotTag :: FSlotTag -> SlotTag
fromFSlotTag FTagTy = TagTy
fromFSlotTag FTagTyK = TagTyK
fromFSlotTag FTagTyArr = TagTyArr
fromFSlotTag FTagCo = TagCo
fromFSlotTag FTagTm = TagTm
fromFSlotTag FTagPrim = TagPrim

toFFamilyMode :: FamilyMode -> FFamilyMode
toFFamilyMode OpenEquations = FOpenEquations
toFFamilyMode ClosedEquations = FClosedEquations

fromFFamilyMode :: FFamilyMode -> FamilyMode
fromFFamilyMode FOpenEquations = OpenEquations
fromFFamilyMode FClosedEquations = ClosedEquations

toFFamilyPat :: FamilyPat -> FFamilyPat
toFFamilyPat Capture = FCapture
toFFamilyPat (Constructor d ps) = FConstructor (encodeNat d) (map toFFamilyPat ps)
toFFamilyPat (Promoted d j ps) = FPromoted (encodeNat d) (encodeNat j) (map toFFamilyPat ps)

fromFFamilyPat :: FFamilyPat -> FamilyPat
fromFFamilyPat FCapture = Capture
fromFFamilyPat (FConstructor d ps) = Constructor (decodeNat d) (map fromFFamilyPat ps)
fromFFamilyPat (FPromoted d j ps) = Promoted (decodeNat d) (decodeNat j) (map fromFFamilyPat ps)

-- ---------------------------------------------------------------------------
-- Bottom-up DAG interning (encoder)
-- ---------------------------------------------------------------------------

data InternSt = InternSt
    { isMap :: !(Map.Map FlatNode NodeId)
    , isRev :: ![FlatNode]
    , isNext :: !NodeId
    }

emptyIntern :: InternSt
emptyIntern = InternSt Map.empty [] 0

newtype IM a = IM {runIM :: InternSt -> (a, InternSt)}

instance Functor IM where
    fmap f (IM g) = IM $ \s -> let (a, s') = g s in (f a, s')

instance Applicative IM where
    pure a = IM $ \s -> (a, s)
    IM gf <*> IM ga = IM $ \s ->
        let (f, s1) = gf s
            (a, s2) = ga s1
         in (f a, s2)

instance Monad IM where
    IM ga >>= k = IM $ \s ->
        let (a, s1) = ga s
         in runIM (k a) s1

internNode :: FlatNode -> IM NodeId
internNode node = IM $ \st ->
    case Map.lookup node (isMap st) of
        Just nid -> (nid, st)
        Nothing ->
            let !nid = isNext st
                !st' =
                    InternSt
                        { isMap = Map.insert node nid (isMap st)
                        , isRev = node : isRev st
                        , isNext = nid + 1
                        }
             in (nid, st')

internKind :: Kind -> IM NodeId
internKind KType = internNode NKType
internKind (KUnboxed r) = internNode (NKUnboxed (toFRep r))
internKind (KTy t) = internTy t >>= internNode . NKTy
internKind (KFun m k1 k2) = do
    m' <- internTy m
    k1' <- internKind k1
    k2' <- internKind k2
    internNode (NKFun m' k1' k2')
internKind (KCoFun t1 t2 k) = do
    t1' <- internTy t1
    t2' <- internTy t2
    k' <- internKind k
    internNode (NKCoFun t1' t2' k')

internTy :: Ty -> IM NodeId
internTy ty = case ty of
    TVar n -> internNode (NTVar (encodeNat n))
    TMatchability -> internNode NTMatchability
    TMultiplicity -> internNode NTMultiplicity
    TMultOne -> internNode NTMultOne
    TMultMany -> internNode NTMultMany
    TMultMul p q -> do
        p' <- internTy p
        q' <- internTy q
        internNode (NTMultMul p' q')
    TSize -> internNode NTSize
    TExtSize -> internNode NTExtSize
    TSize0 -> internNode NTSize0
    TSizeUp i -> internTy i >>= internNode . NTSizeUp
    TSizeMax i j -> do
        i' <- internTy i
        j' <- internTy j
        internNode (NTSizeMax i' j')
    TSizeFin i -> internTy i >>= internNode . NTSizeFin
    TSizeInfty -> internNode NTSizeInfty
    TSizeLt s i j -> do
        i' <- internTy i
        j' <- internTy j
        internNode (NTSizeLt (toFSizeSort s) i' j')
    TSizeLe s i j -> do
        i' <- internTy i
        j' <- internTy j
        internNode (NTSizeLe (toFSizeSort s) i' j')
    TSizeSub a b -> do
        a' <- internTy a
        b' <- internTy b
        internNode (NTSizeSub a' b')
    TDelayed s i fn -> do
        i' <- internTy i
        fn' <- internTy fn
        internNode (NTDelayed (toFSizeSort s) i' fn')
    TSizeArr p b -> do
        p' <- internTy p
        b' <- internTy b
        internNode (NTSizeArr p' b')
    TArr tm m mp a b -> do
        m' <- internTy m
        mp' <- internTy mp
        a' <- internTy a
        b' <- internTy b
        internNode (NTArr (toFTermMode tm) m' mp' a' b')
    TAll tm m k b -> do
        m' <- internTy m
        k' <- internKind k
        b' <- internTy b
        internNode (NTAll (toFTermMode tm) m' k' b')
    TExists f k b -> do
        k' <- internKind k
        b' <- internTy b
        internNode (NTExists (toFExistsFlag f) k' b')
    TPi tm vis mp a b -> do
        mp' <- internTy mp
        a' <- internTy a
        b' <- internTy b
        internNode (NTPi (toFTermMode tm) (toFRetVis vis) mp' a' b')
    TCoArr t1 t2 b -> do
        t1' <- internTy t1
        t2' <- internTy t2
        b' <- internTy b
        internNode (NTCoArr t1' t2' b')
    TCoArrR t1 t2 b -> do
        t1' <- internTy t1
        t2' <- internTy t2
        b' <- internTy b
        internNode (NTCoArrR t1' t2' b')
    TCon d -> internNode (NTCon (encodeNat d))
    TFam f args -> do
        args' <- mapM internTy args
        internNode (NTFam (encodeNat f) args')
    THidden e -> internExpr e >>= internNode . NTHidden
    TPrim p -> internNode (NTPrim (toFPrimTy p))
    TSolo field -> internTy field >>= internNode . NTSolo
    TApp f a -> do
        f' <- internTy f
        a' <- internTy a
        internNode (NTApp f' a')
    TCast u kco -> do
        u' <- internTy u
        kco' <- internKCo kco
        internNode (NTCast u' kco')
    TCApp f co -> do
        f' <- internTy f
        co' <- internCo co
        internNode (NTCApp f' co')
    TPro d i ts fs -> do
        ts' <- mapM internTy ts
        fs' <- mapM internTy fs
        internNode (NTPro (encodeNat d) (encodeNat i) ts' fs')
    TTm e -> internExpr e >>= internNode . NTTm

internKCo :: KCo -> IM NodeId
internKCo kco = case kco of
    KCoRefl k -> internKind k >>= internNode . NKCoRefl
    KCoSym k -> internKCo k >>= internNode . NKCoSym
    KCoTrans k1 k2 -> do
        k1' <- internKCo k1
        k2' <- internKCo k2
        internNode (NKCoTrans k1' k2')
    KCoTy c -> internCo c >>= internNode . NKCoTy
    KCoFunK cm k1 k2 -> do
        cm' <- internCo cm
        k1' <- internKCo k1
        k2' <- internKCo k2
        internNode (NKCoFunK cm' k1' k2')
    KCoCoFun e1 e2 kb -> do
        e1' <- internCo e1
        e2' <- internCo e2
        kb' <- internKCo kb
        internNode (NKCoCoFun e1' e2' kb')
    KCoAllDom rco -> internRCo rco >>= internNode . NKCoAllDom

internCo :: Co -> IM NodeId
internCo co = case co of
    CoVar n -> internNode (NCoVar (encodeNat n))
    CoRefl t -> internTy t >>= internNode . NCoRefl
    CoSym c -> internCo c >>= internNode . NCoSym
    CoTrans c1 c2 -> do
        c1' <- internCo c1
        c2' <- internCo c2
        internNode (NCoTrans c1' c2')
    CoCon d cs -> mapM internCo cs >>= internNode . NCoCon (encodeNat d)
    CoFamily f br sub lhs -> do
        sub' <- mapM internTy sub
        lhs' <- mapM internTy lhs
        internNode (NCoFamily (encodeNat f) (encodeNat br) sub' lhs')
    CoFamilyCong f cs -> mapM internCo cs >>= internNode . NCoFamilyCong (encodeNat f)
    CoApp c1 c2 -> do
        c1' <- internCo c1
        c2' <- internCo c2
        internNode (NCoApp c1' c2')
    CoCApp c0 c1 c2 -> do
        c0' <- internCo c0
        c1' <- internCo c1
        c2' <- internCo c2
        internNode (NCoCApp c0' c1' c2')
    CoAppL c -> internCo c >>= internNode . NCoAppL
    CoAppR c -> internCo c >>= internNode . NCoAppR
    CoPro d i ts cs -> do
        ts' <- mapM internTy ts
        cs' <- mapM internCo cs
        internNode (NCoPro (encodeNat d) (encodeNat i) ts' cs')
    CoStep e1 e2 -> do
        e1' <- internExpr e1
        e2' <- internExpr e2
        internNode (NCoStep e1' e2')
    CoNth k c -> internCo c >>= internNode . NCoNth (encodeNat k)
    CoCall f cs -> do
        f' <- internExpr f
        cs' <- mapM internCo cs
        internNode (NCoCall f' cs')
    CoFunExt d f g p -> do
        f' <- internTy f
        g' <- internTy g
        p' <- internExpr p
        internNode (NCoFunExt (encodeNat d) f' g' p')
    CoCase q r s cs -> do
        q' <- internTy q
        r' <- internCo r
        s' <- internCo s
        cs' <- mapM internCo cs
        internNode (NCoCase q' r' s' cs')
    CoCaseR q i k1 k2 r s cs -> do
        q' <- internTy q
        i' <- internCo i
        k1' <- internCo k1
        k2' <- internCo k2
        r' <- internCo r
        s' <- internCo s
        cs' <- mapM internCo cs
        internNode (NCoCaseR q' i' k1' k2' r' s' cs')
    CoFieldR j k xs kos es rco -> do
        xs' <- mapM internTy xs
        kos' <- mapM internRArg kos
        es' <- mapM internExpr es
        rco' <- internRCo rco
        internNode (NCoFieldR (encodeNat j) (encodeNat k) xs' kos' es' rco')
    CoCoArrL rco -> internRCo rco >>= internNode . NCoCoArrL
    CoCoArrR rco -> internRCo rco >>= internNode . NCoCoArrR
    CoKindDom kco -> internKCo kco >>= internNode . NCoKindDom
    CoMultMul c1 c2 -> do
        c1' <- internCo c1
        c2' <- internCo c2
        internNode (NCoMultMul c1' c2')
    CoSelMult c -> internCo c >>= internNode . NCoSelMult
    CoSelMultR r -> internRCo r >>= internNode . NCoSelMultR
    CoSizeUp c -> internCo c >>= internNode . NCoSizeUp
    CoSizeUpDom c -> internCo c >>= internNode . NCoSizeUpDom
    CoSizeMax c1 c2 -> do
        c1' <- internCo c1
        c2' <- internCo c2
        internNode (NCoSizeMax c1' c2')
    CoSizeFin c -> internCo c >>= internNode . NCoSizeFin
    CoSizeFinDom c -> internCo c >>= internNode . NCoSizeFinDom
    CoSizeLt s c1 c2 -> do
        c1' <- internCo c1
        c2' <- internCo c2
        internNode (NCoSizeLt (toFSizeSort s) c1' c2')
    CoSizeLe s c1 c2 -> do
        c1' <- internCo c1
        c2' <- internCo c2
        internNode (NCoSizeLe (toFSizeSort s) c1' c2')
    CoSizeOrdL c -> internCo c >>= internNode . NCoSizeOrdL
    CoSizeOrdR c -> internCo c >>= internNode . NCoSizeOrdR
    CoSizeSub c1 c2 -> do
        c1' <- internCo c1
        c2' <- internCo c2
        internNode (NCoSizeSub c1' c2')
    CoSizeSubL c -> internCo c >>= internNode . NCoSizeSubL
    CoSizeSubR c -> internCo c >>= internNode . NCoSizeSubR
    CoDelayed s c1 c2 -> do
        c1' <- internCo c1
        c2' <- internCo c2
        internNode (NCoDelayed (toFSizeSort s) c1' c2')
    CoDelayedSize r -> internRCo r >>= internNode . NCoDelayedSize
    CoDelayedFn r -> internRCo r >>= internNode . NCoDelayedFn
    CoSizeArr c1 c2 -> do
        c1' <- internCo c1
        c2' <- internCo c2
        internNode (NCoSizeArr c1' c2')
    CoSizeArrDom r -> internRCo r >>= internNode . NCoSizeArrDom
    CoSizeArrCod c -> internCo c >>= internNode . NCoSizeArrCod
    CoArr tm m cpi c1 c2 -> do
        m' <- internTy m
        cpi' <- internCo cpi
        c1' <- internCo c1
        c2' <- internCo c2
        internNode (NCoArr (toFTermMode tm) m' cpi' c1' c2')
    CoAll tm m k c -> do
        m' <- internTy m
        k' <- internKind k
        c' <- internCo c
        internNode (NCoAll (toFTermMode tm) m' k' c')
    CoAllD tm cm kco c -> do
        cm' <- internCo cm
        kco' <- internKCo kco
        c' <- internCo c
        internNode (NCoAllD (toFTermMode tm) cm' kco' c')
    CoExists f c -> internCo c >>= internNode . NCoExists (toFExistsFlag f)
    CoPi tm v1 v2 mp a c -> do
        mp' <- internTy mp
        a' <- internTy a
        c' <- internCo c
        internNode (NCoPi (toFTermMode tm) (toFRetVis v1) (toFRetVis v2) mp' a' c')
    CoPiD tm v1 v2 cpi c1 c2 -> do
        cpi' <- internCo cpi
        c1' <- internCo c1
        c2' <- internCo c2
        internNode (NCoPiD (toFTermMode tm) (toFRetVis v1) (toFRetVis v2) cpi' c1' c2')
    CoCoArr e1 e2 b -> do
        e1' <- internCo e1
        e2' <- internCo e2
        b' <- internCo b
        internNode (NCoCoArr e1' e2' b')
    CoPiDom c -> internCo c >>= internNode . NCoPiDom
    CoDom c -> internCo c >>= internNode . NCoDom
    CoCod c -> internCo c >>= internNode . NCoCod
    CoInst c arg -> do
        c' <- internCo c
        arg' <- internCo arg
        internNode (NCoInst c' arg')
    CoInstR c arg -> do
        c' <- internCo c
        arg' <- internCo arg
        internNode (NCoInstR c' arg')
    CoCoInst c c1 c2 -> do
        c' <- internCo c
        c1' <- internCo c1
        c2' <- internCo c2
        internNode (NCoCoInst c' c1' c2')
    CoGRefl t c -> do
        t' <- internTy t
        c' <- internCo c
        internNode (NCoGRefl t' c')
    CoGReflFun t kco -> do
        t' <- internTy t
        kco' <- internKCo kco
        internNode (NCoGReflFun t' kco')
    CoLam tm mp ca cb -> do
        mp' <- internTy mp
        ca' <- internCo ca
        cb' <- internCo cb
        internNode (NCoLam (toFTermMode tm) mp' ca' cb')
    CoLamR tm vl vr mp ca cb -> do
        mp' <- internTy mp
        ca' <- internCo ca
        cb' <- internCo cb
        internNode (NCoLamR (toFTermMode tm) (toFRetVis vl) (toFRetVis vr) mp' ca' cb')
    CoTLam tm kco cb -> do
        kco' <- internKCo kco
        cb' <- internCo cb
        internNode (NCoTLam (toFTermMode tm) kco' cb')
    CoCoLam e1 e2 cb -> do
        e1' <- internCo e1
        e2' <- internCo e2
        cb' <- internCo cb
        internNode (NCoCoLam e1' e2' cb')
    CoFix ca cb -> do
        ca' <- internCo ca
        cb' <- internCo cb
        internNode (NCoFix ca' cb')
    CoLet mp ca ce cb -> do
        mp' <- internTy mp
        ca' <- internCo ca
        ce' <- internCo ce
        cb' <- internCo cb
        internNode (NCoLet mp' ca' ce' cb')
    CoAbsurd dr c1 c2 -> do
        dr' <- internCo dr
        c1' <- internCo c1
        c2' <- internCo c2
        internNode (NCoAbsurd dr' c1' c2')

internRCo :: RCo -> IM NodeId
internRCo rco = case rco of
    RCoVar n -> internNode (NRCoVar (encodeNat n))
    RCoRefl t -> internTy t >>= internNode . NRCoRefl
    RCoPackPush t1 t2 e r -> do
        t1' <- internTy t1
        t2' <- internTy t2
        e' <- internExpr e
        r' <- internRCo r
        internNode (NRCoPackPush t1' t2' e' r')
    RCoReplay t1 t2 e1 e2 -> do
        t1' <- internTy t1
        t2' <- internTy t2
        e1' <- internExpr e1
        e2' <- internExpr e2
        internNode (NRCoReplay t1' t2' e1' e2')
    RCoSym r -> internRCo r >>= internNode . NRCoSym
    RCoTrans r1 r2 -> do
        r1' <- internRCo r1
        r2' <- internRCo r2
        internNode (NRCoTrans r1' r2')
    RCoSub c -> internCo c >>= internNode . NRCoSub
    RCoNew d ts -> mapM internTy ts >>= internNode . NRCoNew (encodeNat d)
    RCoArr tm m cpi r1 r2 -> do
        m' <- internTy m
        cpi' <- internCo cpi
        r1' <- internRCo r1
        r2' <- internRCo r2
        internNode (NRCoArr (toFTermMode tm) m' cpi' r1' r2')
    RCoAll tm m k r -> do
        m' <- internTy m
        k' <- internKind k
        r' <- internRCo r
        internNode (NRCoAll (toFTermMode tm) m' k' r')
    RCoAllD tm cm kco r -> do
        cm' <- internCo cm
        kco' <- internKCo kco
        r' <- internRCo r
        internNode (NRCoAllD (toFTermMode tm) cm' kco' r')
    RCoExists f r -> internRCo r >>= internNode . NRCoExists (toFExistsFlag f)
    RCoPi tm v1 v2 mp a r -> do
        mp' <- internTy mp
        a' <- internTy a
        r' <- internRCo r
        internNode (NRCoPi (toFTermMode tm) (toFRetVis v1) (toFRetVis v2) mp' a' r')
    RCoPiD tm v1 v2 cpi c r -> do
        cpi' <- internCo cpi
        c' <- internCo c
        r' <- internRCo r
        internNode (NRCoPiD (toFTermMode tm) (toFRetVis v1) (toFRetVis v2) cpi' c' r')
    RCoCon d args -> mapM internRArg args >>= internNode . NRCoCon (encodeNat d)
    RCoApp r c -> do
        r' <- internRCo r
        c' <- internCo c
        internNode (NRCoApp r' c')
    RCoDom r -> internRCo r >>= internNode . NRCoDom
    RCoCod r -> internRCo r >>= internNode . NRCoCod
    RCoInst r t -> do
        r' <- internRCo r
        t' <- internTy t
        internNode (NRCoInst r' t')
    RCoInstK r t -> do
        r' <- internRCo r
        t' <- internTy t
        internNode (NRCoInstK r' t')
    RCoInstArr r t -> do
        r' <- internRCo r
        t' <- internTy t
        internNode (NRCoInstArr r' t')
    RCoPiDom r -> internRCo r >>= internNode . NRCoPiDom
    RCoFunDom r -> internRCo r >>= internNode . NRCoFunDom
    RCoFunInst r e -> do
        r' <- internRCo r
        e' <- internExpr e
        internNode (NRCoFunInst r' e')
    RCoInstR r e -> do
        r' <- internRCo r
        e' <- internExpr e
        internNode (NRCoInstR r' e')
    RCoCoInst r c -> do
        r' <- internRCo r
        c' <- internCo c
        internNode (NRCoCoInst r' c')
    RCoRCoArrL r -> internRCo r >>= internNode . NRCoRCoArrL
    RCoRCoArrR r -> internRCo r >>= internNode . NRCoRCoArrR
    RCoRCoInst r1 r2 -> do
        r1' <- internRCo r1
        r2' <- internRCo r2
        internNode (NRCoRCoInst r1' r2')
    RCoField j k xs kos es r -> do
        xs' <- mapM internTy xs
        kos' <- mapM internRArg kos
        es' <- mapM internExpr es
        r' <- internRCo r
        internNode (NRCoField (encodeNat j) (encodeNat k) xs' kos' es' r')
    RCoSizeArr c r -> do
        c' <- internCo c
        r' <- internRCo r
        internNode (NRCoSizeArr c' r')
    RCoSizeArrCod r -> internRCo r >>= internNode . NRCoSizeArrCod
    RCoSoloField r -> internRCo r >>= internNode . NRCoSoloField

internRArg :: RArg -> IM NodeId
internRArg (RANom c) = internCo c >>= internNode . NRANom
internRArg (RARep r) = internRCo r >>= internNode . NRARep
internRArg (RAPhant t1 t2) = do
    t1' <- internTy t1
    t2' <- internTy t2
    internNode (NRAPhant t1' t2')
internRArg (RASizeOrd ev) = internSizeOrdEv ev >>= internNode . NRASizeOrd
internRArg (RASizeSub ev) = internSizeSubEv ev >>= internNode . NRASizeSub

internSizeOrdEv :: SizeOrdEv -> IM NodeId
internSizeOrdEv ev = case ev of
    SOrdVar n -> internNode (NSOrdVar (encodeNat n))
    SOrdCast e1 c1 c2 -> do
        e1' <- internSizeOrdEv e1
        c1' <- internCo c1
        c2' <- internCo c2
        internNode (NSOrdCast e1' c1' c2')
    SOrdReflLe s t -> internTy t >>= internNode . NSOrdReflLe (toFSizeSort s)
    SOrdZeroLe t -> internTy t >>= internNode . NSOrdZeroLe
    SOrdUpLt t -> internTy t >>= internNode . NSOrdUpLt
    SOrdTransLe s e1 e2 -> do
        e1' <- internSizeOrdEv e1
        e2' <- internSizeOrdEv e2
        internNode (NSOrdTransLe (toFSizeSort s) e1' e2')
    SOrdTransLt s e1 e2 -> do
        e1' <- internSizeOrdEv e1
        e2' <- internSizeOrdEv e2
        internNode (NSOrdTransLt (toFSizeSort s) e1' e2')
    SOrdTransLtLe s e1 e2 -> do
        e1' <- internSizeOrdEv e1
        e2' <- internSizeOrdEv e2
        internNode (NSOrdTransLtLe (toFSizeSort s) e1' e2')
    SOrdTransLeLt s e1 e2 -> do
        e1' <- internSizeOrdEv e1
        e2' <- internSizeOrdEv e2
        internNode (NSOrdTransLeLt (toFSizeSort s) e1' e2')
    SOrdLtToLe e1 -> internSizeOrdEv e1 >>= internNode . NSOrdLtToLe
    SOrdUpMonoLe e1 -> internSizeOrdEv e1 >>= internNode . NSOrdUpMonoLe
    SOrdUpMonoLt e1 -> internSizeOrdEv e1 >>= internNode . NSOrdUpMonoLt
    SOrdLtUp e1 -> internSizeOrdEv e1 >>= internNode . NSOrdLtUp
    SOrdUpLe e1 -> internSizeOrdEv e1 >>= internNode . NSOrdUpLe
    SOrdMaxL t1 t2 -> do
        t1' <- internTy t1
        t2' <- internTy t2
        internNode (NSOrdMaxL t1' t2')
    SOrdMaxR t1 t2 -> do
        t1' <- internTy t1
        t2' <- internTy t2
        internNode (NSOrdMaxR t1' t2')
    SOrdMaxLubLe e1 e2 -> do
        e1' <- internSizeOrdEv e1
        e2' <- internSizeOrdEv e2
        internNode (NSOrdMaxLubLe e1' e2')
    SOrdMaxLubLt s e1 e2 -> do
        e1' <- internSizeOrdEv e1
        e2' <- internSizeOrdEv e2
        internNode (NSOrdMaxLubLt (toFSizeSort s) e1' e2')
    SOrdFinInf t -> internTy t >>= internNode . NSOrdFinInf
    SOrdLeInf t -> internTy t >>= internNode . NSOrdLeInf
    SOrdExtZeroLe t -> internTy t >>= internNode . NSOrdExtZeroLe
    SOrdFinMonoLe e1 -> internSizeOrdEv e1 >>= internNode . NSOrdFinMonoLe
    SOrdFinUnpackLe e1 -> internSizeOrdEv e1 >>= internNode . NSOrdFinUnpackLe
    SOrdFinLt e1 -> internSizeOrdEv e1 >>= internNode . NSOrdFinLt
    SOrdFinUnpackLt e1 -> internSizeOrdEv e1 >>= internNode . NSOrdFinUnpackLt
    SOrdExtLtToLe e1 -> internSizeOrdEv e1 >>= internNode . NSOrdExtLtToLe
    SOrdExtUpLe e1 -> internSizeOrdEv e1 >>= internNode . NSOrdExtUpLe
    SOrdExtLtToUpLe e1 -> internSizeOrdEv e1 >>= internNode . NSOrdExtLtToUpLe
    SOrdExtMaxLubLe e1 e2 -> do
        e1' <- internSizeOrdEv e1
        e2' <- internSizeOrdEv e2
        internNode (NSOrdExtMaxLubLe e1' e2')

internSizeSubEv :: SizeSubEv -> IM NodeId
internSizeSubEv ev = case ev of
    SSubVar n -> internNode (NSSubVar (encodeNat n))
    SubCast e1 c1 -> do
        e1' <- internSizeSubEv e1
        c1' <- internCo c1
        internNode (NSubCast e1' c1')
    SubRefl t -> internTy t >>= internNode . NSubRefl
    SubTrans e1 e2 -> do
        e1' <- internSizeSubEv e1
        e2' <- internSizeSubEv e2
        internNode (NSubTrans e1' e2')
    SubFun tm mf mp e1 e2 -> do
        mf' <- internTy mf
        mp' <- internTy mp
        e1' <- internSizeSubEv e1
        e2' <- internSizeSubEv e2
        internNode (NSubFun (toFTermMode tm) mf' mp' e1' e2')
    SubDelay s i j fn1 fn2 ordEv subEv -> do
        i' <- internTy i
        j' <- internTy j
        fn1' <- internTy fn1
        fn2' <- internTy fn2
        ordEv' <- internSizeOrdEv ordEv
        subEv' <- internSizeSubEv subEv
        internNode (NSubDelay (toFSizeSort s) i' j' fn1' fn2' ordEv' subEv')

internSubMultCo :: SubMultCo -> IM NodeId
internSubMultCo sc = case sc of
    SMCoRefl t -> internTy t >>= internNode . NSMCoRefl
    SMCoOne tm mf w a b -> do
        mf' <- internTy mf
        w' <- internTy w
        a' <- internTy a
        b' <- internTy b
        internNode (NSMCoOne (toFTermMode tm) mf' w' a' b')
    SMCoArr tm mf mp sc1 sc2 -> do
        mf' <- internTy mf
        mp' <- internTy mp
        sc1' <- internSubMultCo sc1
        sc2' <- internSubMultCo sc2
        internNode (NSMCoArr (toFTermMode tm) mf' mp' sc1' sc2')
    SMCoAll tm mf k sc1 -> do
        mf' <- internTy mf
        k' <- internKind k
        sc1' <- internSubMultCo sc1
        internNode (NSMCoAll (toFTermMode tm) mf' k' sc1')
    SMCoPi tm vis mp a sc1 -> do
        mp' <- internTy mp
        a' <- internTy a
        sc1' <- internSubMultCo sc1
        internNode (NSMCoPi (toFTermMode tm) (toFRetVis vis) mp' a' sc1')
    SMCoTrans sc1 sc2 -> do
        sc1' <- internSubMultCo sc1
        sc2' <- internSubMultCo sc2
        internNode (NSMCoTrans sc1' sc2')

internExpr :: Expr -> IM NodeId
internExpr expr = case expr of
    EVar n -> internNode (NEVar (encodeNat n))
    EMatch f -> internNode (NEMatch (toFMatchFlag f))
    EMultOne -> internNode NEMultOne
    EMultMany -> internNode NEMultMany
    EMultMul p q -> do
        p' <- internExpr p
        q' <- internExpr q
        internNode (NEMultMul p' q')
    ESize0 -> internNode NESize0
    ESizeUp e -> internExpr e >>= internNode . NESizeUp
    ESizeMax e1 e2 -> do
        e1' <- internExpr e1
        e2' <- internExpr e2
        internNode (NESizeMax e1' e2')
    ESizeFin e -> internExpr e >>= internNode . NESizeFin
    ESizeInfty -> internNode NESizeInfty
    ELam tm mp a b -> do
        mp' <- internTy mp
        a' <- internTy a
        b' <- internExpr b
        internNode (NELam (toFTermMode tm) mp' a' b')
    ELamR tm vis mp a b -> do
        mp' <- internTy mp
        a' <- internTy a
        b' <- internExpr b
        internNode (NELamR (toFTermMode tm) (toFRetVis vis) mp' a' b')
    EApp f a -> do
        f' <- internExpr f
        a' <- internExpr a
        internNode (NEApp f' a')
    ETLam tm k b -> do
        k' <- internKind k
        b' <- internExpr b
        internNode (NETLam (toFTermMode tm) k' b')
    ETApp e t -> do
        e' <- internExpr e
        t' <- internTy t
        internNode (NETApp e' t')
    ECoLam t1 t2 b -> do
        t1' <- internTy t1
        t2' <- internTy t2
        b' <- internExpr b
        internNode (NECoLam t1' t2' b')
    ECoLamR t1 t2 b -> do
        t1' <- internTy t1
        t2' <- internTy t2
        b' <- internExpr b
        internNode (NECoLamR t1' t2' b')
    EPack d w e -> do
        d' <- internTy d
        w' <- internTy w
        e' <- internExpr e
        internNode (NEPack d' w' e')
    EUnpackPack q d w e b -> do
        q' <- internTy q
        d' <- internTy d
        w' <- internTy w
        e' <- internExpr e
        b' <- internExpr b
        internNode (NEUnpackPack q' d' w' e' b')
    EUnpackCase sc p r arms -> do
        sc' <- internTy sc
        p' <- internExpr p
        r' <- internTy r
        arms' <- mapM internExpr arms
        internNode (NEUnpackCase sc' p' r' arms')
    EUnpackNested sc p r arms -> do
        sc' <- internTy sc
        p' <- internExpr p
        r' <- internTy r
        arms' <- mapM internExpr arms
        internNode (NEUnpackNested sc' p' r' arms')
    EUnpack q sc p r b -> do
        q' <- internTy q
        sc' <- internTy sc
        p' <- internExpr p
        r' <- internTy r
        b' <- internExpr b
        internNode (NEUnpack q' sc' p' r' b')
    EPrivateField sc o c -> do
        sc' <- internTy sc
        o' <- internExpr o
        c' <- internExpr c
        internNode (NEPrivateField sc' o' c')
    EObservedCase sc o c r arms -> do
        sc' <- internTy sc
        o' <- internExpr o
        c' <- internExpr c
        r' <- internTy r
        arms' <- mapM internExpr arms
        internNode (NEObservedCase sc' o' c' r' arms')
    EObservedField sc o c -> do
        sc' <- internTy sc
        o' <- internExpr o
        c' <- internExpr c
        internNode (NEObservedField sc' o' c')
    ECoApp f c -> do
        f' <- internExpr f
        c' <- internCo c
        internNode (NECoApp f' c')
    ECoAppR f r -> do
        f' <- internExpr f
        r' <- internRCo r
        internNode (NECoAppR f' r')
    ECast e c -> do
        e' <- internExpr e
        c' <- internCo c
        internNode (NECast e' c')
    ECastR e r -> do
        e' <- internExpr e
        r' <- internRCo r
        internNode (NECastR e' r')
    ESubMult e sc -> do
        e' <- internExpr e
        sc' <- internSubMultCo sc
        internNode (NESubMult e' sc')
    ESizeOrdLam p b -> do
        p' <- internTy p
        b' <- internExpr b
        internNode (NESizeOrdLam p' b')
    ESizeSubLam a b body -> do
        a' <- internTy a
        b' <- internTy b
        body' <- internExpr body
        internNode (NESizeSubLam a' b' body')
    ESizeOrdApp f ev -> do
        f' <- internExpr f
        ev' <- internSizeOrdEv ev
        internNode (NESizeOrdApp f' ev')
    ESizeSubApp f ev -> do
        f' <- internExpr f
        ev' <- internSizeSubEv ev
        internNode (NESizeSubApp f' ev')
    EDelay s i fn e -> do
        i' <- internTy i
        fn' <- internTy fn
        e' <- internExpr e
        internNode (NEDelay (toFSizeSort s) i' fn' e')
    EForce j ev e -> do
        j' <- internTy j
        ev' <- internSizeOrdEv ev
        e' <- internExpr e
        internNode (NEForce j' ev' e')
    ECoerceSize e ev -> do
        e' <- internExpr e
        ev' <- internSizeSubEv ev
        internNode (NECoerceSize e' ev')
    ECon d i ts ord xs kos es -> do
        ts' <- mapM internTy ts
        xs' <- mapM internTy xs
        kos' <- mapM internRArg kos
        es' <- mapM internExpr es
        internNode (NECon (encodeNat d) (encodeNat i) ts' (map toFSlotTag ord) xs' kos' es')
    ECase q s r alts -> do
        q' <- internTy q
        s' <- internExpr s
        r' <- internTy r
        alts' <- mapM internExpr alts
        internNode (NECase q' s' r' alts')
    ECaseMatch s r m u -> do
        s' <- internExpr s
        r' <- internTy r
        m' <- internExpr m
        u' <- internExpr u
        internNode (NECaseMatch s' r' m' u')
    ECaseR q i s c r alts -> do
        q' <- internTy q
        i' <- internTy i
        s' <- internExpr s
        c' <- internCo c
        r' <- internTy r
        alts' <- mapM internExpr alts
        internNode (NECaseR q' i' s' c' r' alts')
    ESolo field -> internExpr field >>= internNode . NESolo
    ECaseSolo producer arm -> do
        producer' <- internExpr producer
        arm' <- internExpr arm
        internNode (NECaseSolo producer' arm')
    EIntAdd w a b -> do
        a' <- internExpr a
        b' <- internExpr b
        internNode (NEIntAdd (toFIntWidth w) a' b')
    ECaseLit s r keys arms def -> do
        s' <- internExpr s
        r' <- internTy r
        arms' <- mapM internExpr arms
        def' <- internExpr def
        internNode (NECaseLit s' r' (map toFPrimLit keys) arms' def')
    ELet mp a e b -> do
        mp' <- internTy mp
        a' <- internTy a
        e' <- internExpr e
        b' <- internExpr b
        internNode (NELet mp' a' e' b')
    EFix a e -> do
        a' <- internTy a
        e' <- internExpr e
        internNode (NEFix a' e')
    ELit l -> internNode (NELit (toFPrimLit l))
    ETy t -> internTy t >>= internNode . NETy
    EAbsurd r c -> do
        r' <- internTy r
        c' <- internCo c
        internNode (NEAbsurd r' c')

internSlot :: Slot -> IM FSlot
internSlot (SEx k) = FSEx <$> internKind k
internSlot (SEq (MkEqn l r)) = do
    l' <- internTy l
    r' <- internTy r
    pure (FSEq (FMkEqn l' r'))
internSlot (SEqR (MkEqn l r)) = do
    l' <- internTy l
    r' <- internTy r
    pure (FSEqR (FMkEqn l' r'))
internSlot (SField mp t) = FSField <$> internTy mp <*> internTy t
internSlot (SPrimField p) = pure (FSPrimField (toFPrimTy p))
internSlot (SSizeOrd rel s l r) = FSSizeOrd (toFSizeOrdRel rel) (toFSizeSort s) <$> internTy l <*> internTy r

internDecl :: Decl -> IM FDecl
internDecl (MkDecl ks cs) = do
    ks' <- mapM internKind ks
    cs' <- mapM (\(MkCon slots) -> FMkCon <$> mapM internSlot slots) cs
    pure (FMkDecl ks' cs')
internDecl (MkCoDecl ks cs) = do
    ks' <- mapM internKind ks
    cs' <- mapM (\(MkCon slots) -> FMkCon <$> mapM internSlot slots) cs
    pure (FMkCoDecl ks' cs')
internDecl (MkNewDecl ks rep) = do
    ks' <- mapM internKind ks
    rep' <- internTy rep
    pure (FMkNewDecl ks' rep')
internDecl (MkFamilyDecl ks mode rules) = do
    ks' <- mapM internKind ks
    rules' <-
        mapM
            ( \(MkFamilyRule rks pats rhs) -> do
                rks' <- mapM internKind rks
                rhs' <- internTy rhs
                pure (FMkFamilyRule rks' (map toFFamilyPat pats) rhs')
            )
            rules
    pure (FMkFamilyDecl ks' (toFFamilyMode mode) rules')

internDeclEntry :: OhsDeclEntry -> IM FDeclEntry
internDeclEntry (DeclImport k h) = pure (FDeclImport k h)
internDeclEntry (DeclDef k d h) = (\fd -> FDeclDef k fd h) <$> internDecl d

internBinding :: OhsBinding -> IM FBinding
internBinding b = do
    tyId <- traverse internTy (ohbType b)
    bodyId <- traverse internExpr (ohbBody b)
    pure
        FBinding
            { fbName = ohbName b
            , fbKey = ohbKey b
            , fbStatus = ohbStatus b
            , fbType = tyId
            , fbBody = bodyId
            , fbReason = ohbReason b
            , fbValAbiHash = ohbValAbiHash b
            , fbEqAbiHash = ohbEqAbiHash b
            }

-- ---------------------------------------------------------------------------
-- Topological DAG decoding (cycle-safe and category-checked)
-- ---------------------------------------------------------------------------

data DecodedNode
    = DK !Kind
    | DT !Ty
    | DKC !KCo
    | DC !Co
    | DR !RCo
    | DA !RArg
    | DSM !SubMultCo
    | DSO !SizeOrdEv
    | DSS !SizeSubEv
    | DE !Expr

decodeTableFast :: Int -> [FlatNode] -> Either String (Array Int DecodedNode)
decodeTableFast total flatNodes = do
    (imap, revVals) <- foldM step (IntMap.empty, []) (zip [0 ..] flatNodes)
    let _ = imap
    pure (listArray (0, total - 1) (reverse revVals))
  where
    step (!imap, acc) (!idx, node) = do
        let getNode :: NodeId -> Either String DecodedNode
            getNode w =
                let j = fromIntegral w
                 in if j < idx
                        then case IntMap.lookup j imap of
                            Just v -> Right v
                            Nothing -> Left ("missing node " ++ show w ++ " at node " ++ show idx)
                        else Left ("invalid or cyclic node reference " ++ show w ++ " at node " ++ show idx)
            getK w = getNode w >>= \case DK k -> Right k; _ -> Left ("expected Kind at node " ++ show w)
            getT w = getNode w >>= \case DT t -> Right t; _ -> Left ("expected Ty at node " ++ show w)
            getKC w = getNode w >>= \case DKC k -> Right k; _ -> Left ("expected KCo at node " ++ show w)
            getC w = getNode w >>= \case DC c -> Right c; _ -> Left ("expected Co at node " ++ show w)
            getR w = getNode w >>= \case DR r -> Right r; _ -> Left ("expected RCo at node " ++ show w)
            getA w = getNode w >>= \case DA a -> Right a; _ -> Left ("expected RArg at node " ++ show w)
            getSM w = getNode w >>= \case DSM s -> Right s; _ -> Left ("expected SubMultCo at node " ++ show w)
            getSO w = getNode w >>= \case DSO s -> Right s; _ -> Left ("expected SizeOrdEv at node " ++ show w)
            getSS w = getNode w >>= \case DSS s -> Right s; _ -> Left ("expected SizeSubEv at node " ++ show w)
            getE w = getNode w >>= \case DE e -> Right e; _ -> Left ("expected Expr at node " ++ show w)
        val <- case node of
            NKType -> Right (DK KType)
            NKUnboxed r -> Right (DK (KUnboxed (fromFRep r)))
            NKTy t -> DK . KTy <$> getT t
            NKFun m k1 k2 -> (\m' k1' k2' -> DK (KFun m' k1' k2')) <$> getT m <*> getK k1 <*> getK k2
            NKCoFun t1 t2 k -> (\t1' t2' k' -> DK (KCoFun t1' t2' k')) <$> getT t1 <*> getT t2 <*> getK k
            NTVar n -> Right (DT (TVar (decodeNat n)))
            NTMatchability -> Right (DT TMatchability)
            NTMultiplicity -> Right (DT TMultiplicity)
            NTMultOne -> Right (DT TMultOne)
            NTMultMany -> Right (DT TMultMany)
            NTMultMul p q -> (\p' q' -> DT (TMultMul p' q')) <$> getT p <*> getT q
            NTSize -> Right (DT TSize)
            NTExtSize -> Right (DT TExtSize)
            NTSize0 -> Right (DT TSize0)
            NTSizeUp i -> DT . TSizeUp <$> getT i
            NTSizeMax i j -> (\i' j' -> DT (TSizeMax i' j')) <$> getT i <*> getT j
            NTSizeFin i -> DT . TSizeFin <$> getT i
            NTSizeInfty -> Right (DT TSizeInfty)
            NTSizeLt s i j -> (\i' j' -> DT (TSizeLt (fromFSizeSort s) i' j')) <$> getT i <*> getT j
            NTSizeLe s i j -> (\i' j' -> DT (TSizeLe (fromFSizeSort s) i' j')) <$> getT i <*> getT j
            NTSizeSub a b -> (\a' b' -> DT (TSizeSub a' b')) <$> getT a <*> getT b
            NTDelayed s i fn -> (\i' fn' -> DT (TDelayed (fromFSizeSort s) i' fn')) <$> getT i <*> getT fn
            NTSizeArr p b -> (\p' b' -> DT (TSizeArr p' b')) <$> getT p <*> getT b
            NTArr tm m mp a b -> (\m' mp' a' b' -> DT (TArr (fromFTermMode tm) m' mp' a' b')) <$> getT m <*> getT mp <*> getT a <*> getT b
            NTAll tm m k b -> (\m' k' b' -> DT (TAll (fromFTermMode tm) m' k' b')) <$> getT m <*> getK k <*> getT b
            NTExists f k b -> (\k' b' -> DT (TExists (fromFExistsFlag f) k' b')) <$> getK k <*> getT b
            NTPi tm vis mp a b -> (\mp' a' b' -> DT (TPi (fromFTermMode tm) (fromFRetVis vis) mp' a' b')) <$> getT mp <*> getT a <*> getT b
            NTCoArr t1 t2 b -> (\t1' t2' b' -> DT (TCoArr t1' t2' b')) <$> getT t1 <*> getT t2 <*> getT b
            NTCoArrR t1 t2 b -> (\t1' t2' b' -> DT (TCoArrR t1' t2' b')) <$> getT t1 <*> getT t2 <*> getT b
            NTCon d -> Right (DT (TCon (decodeNat d)))
            NTFam f args -> DT . TFam (decodeNat f) <$> mapM getT args
            NTHidden e -> DT . THidden <$> getE e
            NTPrim p -> Right (DT (TPrim (fromFPrimTy p)))
            NTSolo field -> DT . TSolo <$> getT field
            NTApp f a -> (\f' a' -> DT (TApp f' a')) <$> getT f <*> getT a
            NTCast u k -> (\u' k' -> DT (TCast u' k')) <$> getT u <*> getKC k
            NTCApp f c -> (\f' c' -> DT (TCApp f' c')) <$> getT f <*> getC c
            NTPro d i ts fs -> (\ts' fs' -> DT (TPro (decodeNat d) (decodeNat i) ts' fs')) <$> mapM getT ts <*> mapM getT fs
            NTTm e -> DT . TTm <$> getE e
            NKCoRefl k -> DKC . KCoRefl <$> getK k
            NKCoSym k -> DKC . KCoSym <$> getKC k
            NKCoTrans k1 k2 -> (\k1' k2' -> DKC (KCoTrans k1' k2')) <$> getKC k1 <*> getKC k2
            NKCoTy c -> DKC . KCoTy <$> getC c
            NKCoFunK cm k1 k2 -> (\cm' k1' k2' -> DKC (KCoFunK cm' k1' k2')) <$> getC cm <*> getKC k1 <*> getKC k2
            NKCoCoFun e1 e2 kb -> (\e1' e2' kb' -> DKC (KCoCoFun e1' e2' kb')) <$> getC e1 <*> getC e2 <*> getKC kb
            NKCoAllDom r -> DKC . KCoAllDom <$> getR r
            NCoVar n -> Right (DC (CoVar (decodeNat n)))
            NCoRefl t -> DC . CoRefl <$> getT t
            NCoSym c -> DC . CoSym <$> getC c
            NCoTrans c1 c2 -> (\c1' c2' -> DC (CoTrans c1' c2')) <$> getC c1 <*> getC c2
            NCoCon d cs -> DC . CoCon (decodeNat d) <$> mapM getC cs
            NCoFamily f br sub lhs -> (\sub' lhs' -> DC (CoFamily (decodeNat f) (decodeNat br) sub' lhs')) <$> mapM getT sub <*> mapM getT lhs
            NCoFamilyCong f cs -> DC . CoFamilyCong (decodeNat f) <$> mapM getC cs
            NCoApp c1 c2 -> (\c1' c2' -> DC (CoApp c1' c2')) <$> getC c1 <*> getC c2
            NCoCApp c0 c1 c2 -> (\c0' c1' c2' -> DC (CoCApp c0' c1' c2')) <$> getC c0 <*> getC c1 <*> getC c2
            NCoAppL c -> DC . CoAppL <$> getC c
            NCoAppR c -> DC . CoAppR <$> getC c
            NCoPro d i ts cs -> (\ts' cs' -> DC (CoPro (decodeNat d) (decodeNat i) ts' cs')) <$> mapM getT ts <*> mapM getC cs
            NCoStep e1 e2 -> (\e1' e2' -> DC (CoStep e1' e2')) <$> getE e1 <*> getE e2
            NCoNth k c -> DC . CoNth (decodeNat k) <$> getC c
            NCoCall f cs -> (\f' cs' -> DC (CoCall f' cs')) <$> getE f <*> mapM getC cs
            NCoFunExt d f g p -> (\f' g' p' -> DC (CoFunExt (decodeNat d) f' g' p')) <$> getT f <*> getT g <*> getE p
            NCoCase q r s cs -> (\q' r' s' cs' -> DC (CoCase q' r' s' cs')) <$> getT q <*> getC r <*> getC s <*> mapM getC cs
            NCoCaseR q i k1 k2 r s cs ->
                (\q' i' k1' k2' r' s' cs' -> DC (CoCaseR q' i' k1' k2' r' s' cs'))
                    <$> getT q
                    <*> getC i
                    <*> getC k1
                    <*> getC k2
                    <*> getC r
                    <*> getC s
                    <*> mapM getC cs
            NCoFieldR j k xs kos es r ->
                (\xs' kos' es' r' -> DC (CoFieldR (decodeNat j) (decodeNat k) xs' kos' es' r'))
                    <$> mapM getT xs
                    <*> mapM getA kos
                    <*> mapM getE es
                    <*> getR r
            NCoCoArrL r -> DC . CoCoArrL <$> getR r
            NCoCoArrR r -> DC . CoCoArrR <$> getR r
            NCoKindDom k -> DC . CoKindDom <$> getKC k
            NCoMultMul c1 c2 -> (\c1' c2' -> DC (CoMultMul c1' c2')) <$> getC c1 <*> getC c2
            NCoSelMult c -> DC . CoSelMult <$> getC c
            NCoSelMultR r -> DC . CoSelMultR <$> getR r
            NCoSizeUp c -> DC . CoSizeUp <$> getC c
            NCoSizeUpDom c -> DC . CoSizeUpDom <$> getC c
            NCoSizeMax c1 c2 -> (\c1' c2' -> DC (CoSizeMax c1' c2')) <$> getC c1 <*> getC c2
            NCoSizeFin c -> DC . CoSizeFin <$> getC c
            NCoSizeFinDom c -> DC . CoSizeFinDom <$> getC c
            NCoSizeLt s c1 c2 -> (\c1' c2' -> DC (CoSizeLt (fromFSizeSort s) c1' c2')) <$> getC c1 <*> getC c2
            NCoSizeLe s c1 c2 -> (\c1' c2' -> DC (CoSizeLe (fromFSizeSort s) c1' c2')) <$> getC c1 <*> getC c2
            NCoSizeOrdL c -> DC . CoSizeOrdL <$> getC c
            NCoSizeOrdR c -> DC . CoSizeOrdR <$> getC c
            NCoSizeSub c1 c2 -> (\c1' c2' -> DC (CoSizeSub c1' c2')) <$> getC c1 <*> getC c2
            NCoSizeSubL c -> DC . CoSizeSubL <$> getC c
            NCoSizeSubR c -> DC . CoSizeSubR <$> getC c
            NCoDelayed s c1 c2 -> (\c1' c2' -> DC (CoDelayed (fromFSizeSort s) c1' c2')) <$> getC c1 <*> getC c2
            NCoDelayedSize r -> DC . CoDelayedSize <$> getR r
            NCoDelayedFn r -> DC . CoDelayedFn <$> getR r
            NCoSizeArr c1 c2 -> (\c1' c2' -> DC (CoSizeArr c1' c2')) <$> getC c1 <*> getC c2
            NCoSizeArrDom r -> DC . CoSizeArrDom <$> getR r
            NCoSizeArrCod c -> DC . CoSizeArrCod <$> getC c
            NCoArr tm m cpi c1 c2 -> (\m' cpi' c1' c2' -> DC (CoArr (fromFTermMode tm) m' cpi' c1' c2')) <$> getT m <*> getC cpi <*> getC c1 <*> getC c2
            NCoAll tm m k c -> (\m' k' c' -> DC (CoAll (fromFTermMode tm) m' k' c')) <$> getT m <*> getK k <*> getC c
            NCoAllD tm cm k c -> (\cm' k' c' -> DC (CoAllD (fromFTermMode tm) cm' k' c')) <$> getC cm <*> getKC k <*> getC c
            NCoExists f c -> DC . CoExists (fromFExistsFlag f) <$> getC c
            NCoPi tm v1 v2 mp a c -> (\mp' a' c' -> DC (CoPi (fromFTermMode tm) (fromFRetVis v1) (fromFRetVis v2) mp' a' c')) <$> getT mp <*> getT a <*> getC c
            NCoPiD tm v1 v2 cpi c1 c2 -> (\cpi' c1' c2' -> DC (CoPiD (fromFTermMode tm) (fromFRetVis v1) (fromFRetVis v2) cpi' c1' c2')) <$> getC cpi <*> getC c1 <*> getC c2
            NCoCoArr e1 e2 b -> (\e1' e2' b' -> DC (CoCoArr e1' e2' b')) <$> getC e1 <*> getC e2 <*> getC b
            NCoPiDom c -> DC . CoPiDom <$> getC c
            NCoDom c -> DC . CoDom <$> getC c
            NCoCod c -> DC . CoCod <$> getC c
            NCoInst c arg -> (\c' arg' -> DC (CoInst c' arg')) <$> getC c <*> getC arg
            NCoGRefl t c -> (\t' c' -> DC (CoGRefl t' c')) <$> getT t <*> getC c
            NCoGReflFun t k -> (\t' k' -> DC (CoGReflFun t' k')) <$> getT t <*> getKC k
            NCoInstR c arg -> (\c' arg' -> DC (CoInstR c' arg')) <$> getC c <*> getC arg
            NCoCoInst c c1 c2 -> (\c' c1' c2' -> DC (CoCoInst c' c1' c2')) <$> getC c <*> getC c1 <*> getC c2
            NCoLam tm mp ca cb -> (\mp' ca' cb' -> DC (CoLam (fromFTermMode tm) mp' ca' cb')) <$> getT mp <*> getC ca <*> getC cb
            NCoLamR tm vl vr mp ca cb -> (\mp' ca' cb' -> DC (CoLamR (fromFTermMode tm) (fromFRetVis vl) (fromFRetVis vr) mp' ca' cb')) <$> getT mp <*> getC ca <*> getC cb
            NCoTLam tm kco cb -> (\kco' cb' -> DC (CoTLam (fromFTermMode tm) kco' cb')) <$> getKC kco <*> getC cb
            NCoCoLam e1 e2 cb -> (\e1' e2' cb' -> DC (CoCoLam e1' e2' cb')) <$> getC e1 <*> getC e2 <*> getC cb
            NCoFix ca cb -> (\ca' cb' -> DC (CoFix ca' cb')) <$> getC ca <*> getC cb
            NCoLet mp ca ce cb -> (\mp' ca' ce' cb' -> DC (CoLet mp' ca' ce' cb')) <$> getT mp <*> getC ca <*> getC ce <*> getC cb
            NCoAbsurd dr c1 c2 -> (\dr' c1' c2' -> DC (CoAbsurd dr' c1' c2')) <$> getC dr <*> getC c1 <*> getC c2
            NRCoVar n -> Right (DR (RCoVar (decodeNat n)))
            NRCoRefl t -> DR . RCoRefl <$> getT t
            NRCoPackPush t1 t2 e r -> (\t1' t2' e' r' -> DR (RCoPackPush t1' t2' e' r')) <$> getT t1 <*> getT t2 <*> getE e <*> getR r
            NRCoReplay t1 t2 e1 e2 -> (\t1' t2' e1' e2' -> DR (RCoReplay t1' t2' e1' e2')) <$> getT t1 <*> getT t2 <*> getE e1 <*> getE e2
            NRCoSym r -> DR . RCoSym <$> getR r
            NRCoTrans r1 r2 -> (\r1' r2' -> DR (RCoTrans r1' r2')) <$> getR r1 <*> getR r2
            NRCoSub c -> DR . RCoSub <$> getC c
            NRCoNew d ts -> DR . RCoNew (decodeNat d) <$> mapM getT ts
            NRCoArr tm m cpi r1 r2 -> (\m' cpi' r1' r2' -> DR (RCoArr (fromFTermMode tm) m' cpi' r1' r2')) <$> getT m <*> getC cpi <*> getR r1 <*> getR r2
            NRCoAll tm m k r -> (\m' k' r' -> DR (RCoAll (fromFTermMode tm) m' k' r')) <$> getT m <*> getK k <*> getR r
            NRCoAllD tm cm k r -> (\cm' k' r' -> DR (RCoAllD (fromFTermMode tm) cm' k' r')) <$> getC cm <*> getKC k <*> getR r
            NRCoExists f r -> DR . RCoExists (fromFExistsFlag f) <$> getR r
            NRCoPi tm v1 v2 mp a r -> (\mp' a' r' -> DR (RCoPi (fromFTermMode tm) (fromFRetVis v1) (fromFRetVis v2) mp' a' r')) <$> getT mp <*> getT a <*> getR r
            NRCoPiD tm v1 v2 cpi c r -> (\cpi' c' r' -> DR (RCoPiD (fromFTermMode tm) (fromFRetVis v1) (fromFRetVis v2) cpi' c' r')) <$> getC cpi <*> getC c <*> getR r
            NRCoCon d args -> DR . RCoCon (decodeNat d) <$> mapM getA args
            NRCoApp r c -> (\r' c' -> DR (RCoApp r' c')) <$> getR r <*> getC c
            NRCoDom r -> DR . RCoDom <$> getR r
            NRCoCod r -> DR . RCoCod <$> getR r
            NRCoInst r t -> (\r' t' -> DR (RCoInst r' t')) <$> getR r <*> getT t
            NRCoInstK r t -> (\r' t' -> DR (RCoInstK r' t')) <$> getR r <*> getT t
            NRCoInstArr r t -> (\r' t' -> DR (RCoInstArr r' t')) <$> getR r <*> getT t
            NRCoPiDom r -> DR . RCoPiDom <$> getR r
            NRCoFunDom r -> DR . RCoFunDom <$> getR r
            NRCoFunInst r e -> (\r' e' -> DR (RCoFunInst r' e')) <$> getR r <*> getE e
            NRCoInstR r e -> (\r' e' -> DR (RCoInstR r' e')) <$> getR r <*> getE e
            NRCoCoInst r c -> (\r' c' -> DR (RCoCoInst r' c')) <$> getR r <*> getC c
            NRCoRCoArrL r -> DR . RCoRCoArrL <$> getR r
            NRCoRCoArrR r -> DR . RCoRCoArrR <$> getR r
            NRCoRCoInst r1 r2 -> (\r1' r2' -> DR (RCoRCoInst r1' r2')) <$> getR r1 <*> getR r2
            NRCoField j k xs kos es r ->
                (\xs' kos' es' r' -> DR (RCoField (decodeNat j) (decodeNat k) xs' kos' es' r'))
                    <$> mapM getT xs
                    <*> mapM getA kos
                    <*> mapM getE es
                    <*> getR r
            NRCoSizeArr c r -> (\c' r' -> DR (RCoSizeArr c' r')) <$> getC c <*> getR r
            NRCoSizeArrCod r -> DR . RCoSizeArrCod <$> getR r
            NRCoSoloField r -> DR . RCoSoloField <$> getR r
            NRANom c -> DA . RANom <$> getC c
            NRARep r -> DA . RARep <$> getR r
            NRAPhant t1 t2 -> (\t1' t2' -> DA (RAPhant t1' t2')) <$> getT t1 <*> getT t2
            NRASizeOrd ev -> DA . RASizeOrd <$> getSO ev
            NRASizeSub ev -> DA . RASizeSub <$> getSS ev
            NSMCoRefl t -> DSM . SMCoRefl <$> getT t
            NSMCoOne tm mf w a b -> (\mf' w' a' b' -> DSM (SMCoOne (fromFTermMode tm) mf' w' a' b')) <$> getT mf <*> getT w <*> getT a <*> getT b
            NSMCoArr tm mf mp sc1 sc2 -> (\mf' mp' sc1' sc2' -> DSM (SMCoArr (fromFTermMode tm) mf' mp' sc1' sc2')) <$> getT mf <*> getT mp <*> getSM sc1 <*> getSM sc2
            NSMCoAll tm mf k sc -> (\mf' k' sc' -> DSM (SMCoAll (fromFTermMode tm) mf' k' sc')) <$> getT mf <*> getK k <*> getSM sc
            NSMCoPi tm vis mp a sc -> (\mp' a' sc' -> DSM (SMCoPi (fromFTermMode tm) (fromFRetVis vis) mp' a' sc')) <$> getT mp <*> getT a <*> getSM sc
            NSMCoTrans sc1 sc2 -> (\sc1' sc2' -> DSM (SMCoTrans sc1' sc2')) <$> getSM sc1 <*> getSM sc2
            NSOrdVar n -> Right (DSO (SOrdVar (decodeNat n)))
            NSOrdCast ev c1 c2 -> (\ev' c1' c2' -> DSO (SOrdCast ev' c1' c2')) <$> getSO ev <*> getC c1 <*> getC c2
            NSOrdReflLe s t -> DSO . SOrdReflLe (fromFSizeSort s) <$> getT t
            NSOrdZeroLe t -> DSO . SOrdZeroLe <$> getT t
            NSOrdUpLt t -> DSO . SOrdUpLt <$> getT t
            NSOrdTransLe s e1 e2 -> (\e1' e2' -> DSO (SOrdTransLe (fromFSizeSort s) e1' e2')) <$> getSO e1 <*> getSO e2
            NSOrdTransLt s e1 e2 -> (\e1' e2' -> DSO (SOrdTransLt (fromFSizeSort s) e1' e2')) <$> getSO e1 <*> getSO e2
            NSOrdTransLtLe s e1 e2 -> (\e1' e2' -> DSO (SOrdTransLtLe (fromFSizeSort s) e1' e2')) <$> getSO e1 <*> getSO e2
            NSOrdTransLeLt s e1 e2 -> (\e1' e2' -> DSO (SOrdTransLeLt (fromFSizeSort s) e1' e2')) <$> getSO e1 <*> getSO e2
            NSOrdLtToLe e1 -> DSO . SOrdLtToLe <$> getSO e1
            NSOrdUpMonoLe e1 -> DSO . SOrdUpMonoLe <$> getSO e1
            NSOrdUpMonoLt e1 -> DSO . SOrdUpMonoLt <$> getSO e1
            NSOrdLtUp e1 -> DSO . SOrdLtUp <$> getSO e1
            NSOrdUpLe e1 -> DSO . SOrdUpLe <$> getSO e1
            NSOrdMaxL t1 t2 -> (\t1' t2' -> DSO (SOrdMaxL t1' t2')) <$> getT t1 <*> getT t2
            NSOrdMaxR t1 t2 -> (\t1' t2' -> DSO (SOrdMaxR t1' t2')) <$> getT t1 <*> getT t2
            NSOrdMaxLubLe e1 e2 -> (\e1' e2' -> DSO (SOrdMaxLubLe e1' e2')) <$> getSO e1 <*> getSO e2
            NSOrdMaxLubLt s e1 e2 -> (\e1' e2' -> DSO (SOrdMaxLubLt (fromFSizeSort s) e1' e2')) <$> getSO e1 <*> getSO e2
            NSOrdFinInf t -> DSO . SOrdFinInf <$> getT t
            NSOrdLeInf t -> DSO . SOrdLeInf <$> getT t
            NSOrdExtZeroLe t -> DSO . SOrdExtZeroLe <$> getT t
            NSOrdFinMonoLe e1 -> DSO . SOrdFinMonoLe <$> getSO e1
            NSOrdFinUnpackLe e1 -> DSO . SOrdFinUnpackLe <$> getSO e1
            NSOrdFinLt e1 -> DSO . SOrdFinLt <$> getSO e1
            NSOrdFinUnpackLt e1 -> DSO . SOrdFinUnpackLt <$> getSO e1
            NSOrdExtLtToLe e1 -> DSO . SOrdExtLtToLe <$> getSO e1
            NSOrdExtUpLe e1 -> DSO . SOrdExtUpLe <$> getSO e1
            NSOrdExtLtToUpLe e1 -> DSO . SOrdExtLtToUpLe <$> getSO e1
            NSOrdExtMaxLubLe e1 e2 -> (\e1' e2' -> DSO (SOrdExtMaxLubLe e1' e2')) <$> getSO e1 <*> getSO e2
            NSSubVar n -> Right (DSS (SSubVar (decodeNat n)))
            NSubCast ev co -> (\ev' co' -> DSS (SubCast ev' co')) <$> getSS ev <*> getC co
            NSubRefl t -> DSS . SubRefl <$> getT t
            NSubTrans e1 e2 -> (\e1' e2' -> DSS (SubTrans e1' e2')) <$> getSS e1 <*> getSS e2
            NSubFun tm mf mp e1 e2 -> (\mf' mp' e1' e2' -> DSS (SubFun (fromFTermMode tm) mf' mp' e1' e2')) <$> getT mf <*> getT mp <*> getSS e1 <*> getSS e2
            NSubDelay s i j fn1 fn2 ordEv subEv ->
                (\i' j' fn1' fn2' ordEv' subEv' -> DSS (SubDelay (fromFSizeSort s) i' j' fn1' fn2' ordEv' subEv'))
                    <$> getT i
                    <*> getT j
                    <*> getT fn1
                    <*> getT fn2
                    <*> getSO ordEv
                    <*> getSS subEv
            NSubCovReserved -> Left "reserved .ohs v10 tag NSubCovReserved (Merge #25b sizeSubCov# is not enabled)"
            NSubContraReserved -> Left "reserved .ohs v10 tag NSubContraReserved (Merge #25b sizeSubContra# is not enabled)"
            NEVar n -> Right (DE (EVar (decodeNat n)))
            NEMatch f -> Right (DE (EMatch (fromFMatchFlag f)))
            NEMultOne -> Right (DE EMultOne)
            NEMultMany -> Right (DE EMultMany)
            NEMultMul p q -> (\p' q' -> DE (EMultMul p' q')) <$> getE p <*> getE q
            NESize0 -> Right (DE ESize0)
            NESizeUp e -> DE . ESizeUp <$> getE e
            NESizeMax e1 e2 -> (\e1' e2' -> DE (ESizeMax e1' e2')) <$> getE e1 <*> getE e2
            NESizeFin e -> DE . ESizeFin <$> getE e
            NESizeInfty -> Right (DE ESizeInfty)
            NELam tm mp a b -> (\mp' a' b' -> DE (ELam (fromFTermMode tm) mp' a' b')) <$> getT mp <*> getT a <*> getE b
            NELamR tm vis mp a b -> (\mp' a' b' -> DE (ELamR (fromFTermMode tm) (fromFRetVis vis) mp' a' b')) <$> getT mp <*> getT a <*> getE b
            NEApp f a -> (\f' a' -> DE (EApp f' a')) <$> getE f <*> getE a
            NETLam tm k b -> (\k' b' -> DE (ETLam (fromFTermMode tm) k' b')) <$> getK k <*> getE b
            NETApp e t -> (\e' t' -> DE (ETApp e' t')) <$> getE e <*> getT t
            NECoLam t1 t2 b -> (\t1' t2' b' -> DE (ECoLam t1' t2' b')) <$> getT t1 <*> getT t2 <*> getE b
            NECoLamR t1 t2 b -> (\t1' t2' b' -> DE (ECoLamR t1' t2' b')) <$> getT t1 <*> getT t2 <*> getE b
            NEPack d w e -> (\d' w' e' -> DE (EPack d' w' e')) <$> getT d <*> getT w <*> getE e
            NEUnpackPack q d w e b -> (\q' d' w' e' b' -> DE (EUnpackPack q' d' w' e' b')) <$> getT q <*> getT d <*> getT w <*> getE e <*> getE b
            NEUnpackCase sc p r arms -> (\sc' p' r' arms' -> DE (EUnpackCase sc' p' r' arms')) <$> getT sc <*> getE p <*> getT r <*> mapM getE arms
            NEUnpackNested sc p r arms -> (\sc' p' r' arms' -> DE (EUnpackNested sc' p' r' arms')) <$> getT sc <*> getE p <*> getT r <*> mapM getE arms
            NEUnpack q sc p r b -> (\q' sc' p' r' b' -> DE (EUnpack q' sc' p' r' b')) <$> getT q <*> getT sc <*> getE p <*> getT r <*> getE b
            NEPrivateField sc o c -> (\sc' o' c' -> DE (EPrivateField sc' o' c')) <$> getT sc <*> getE o <*> getE c
            NEObservedCase sc o c r arms ->
                (\sc' o' c' r' arms' -> DE (EObservedCase sc' o' c' r' arms')) <$> getT sc <*> getE o <*> getE c <*> getT r <*> mapM getE arms
            NEObservedField sc o c -> (\sc' o' c' -> DE (EObservedField sc' o' c')) <$> getT sc <*> getE o <*> getE c
            NECoApp f c -> (\f' c' -> DE (ECoApp f' c')) <$> getE f <*> getC c
            NECoAppR f r -> (\f' r' -> DE (ECoAppR f' r')) <$> getE f <*> getR r
            NECast e c -> (\e' c' -> DE (ECast e' c')) <$> getE e <*> getC c
            NECastR e r -> (\e' r' -> DE (ECastR e' r')) <$> getE e <*> getR r
            NESubMult e sc -> (\e' sc' -> DE (ESubMult e' sc')) <$> getE e <*> getSM sc
            NESizeOrdLam p b -> (\p' b' -> DE (ESizeOrdLam p' b')) <$> getT p <*> getE b
            NESizeSubLam a b body -> (\a' b' body' -> DE (ESizeSubLam a' b' body')) <$> getT a <*> getT b <*> getE body
            NESizeOrdApp f ev -> (\f' ev' -> DE (ESizeOrdApp f' ev')) <$> getE f <*> getSO ev
            NESizeSubApp f ev -> (\f' ev' -> DE (ESizeSubApp f' ev')) <$> getE f <*> getSS ev
            NEDelay s i fn e -> (\i' fn' e' -> DE (EDelay (fromFSizeSort s) i' fn' e')) <$> getT i <*> getT fn <*> getE e
            NEForce j ev e -> (\j' ev' e' -> DE (EForce j' ev' e')) <$> getT j <*> getSO ev <*> getE e
            NECoerceSize e ev -> (\e' ev' -> DE (ECoerceSize e' ev')) <$> getE e <*> getSS ev
            NECloseCoReserved -> Left "reserved .ohs v10 tag NECloseCoReserved (Merge #25b closeCo# is not enabled)"
            NECon d i ts ord xs kos es ->
                (\ts' xs' kos' es' -> DE (ECon (decodeNat d) (decodeNat i) ts' (map fromFSlotTag ord) xs' kos' es'))
                    <$> mapM getT ts
                    <*> mapM getT xs
                    <*> mapM getA kos
                    <*> mapM getE es
            NECase q s r alts -> (\q' s' r' alts' -> DE (ECase q' s' r' alts')) <$> getT q <*> getE s <*> getT r <*> mapM getE alts
            NECaseMatch s r m u -> (\s' r' m' u' -> DE (ECaseMatch s' r' m' u')) <$> getE s <*> getT r <*> getE m <*> getE u
            NECaseR q i s c r alts -> (\q' i' s' c' r' alts' -> DE (ECaseR q' i' s' c' r' alts')) <$> getT q <*> getT i <*> getE s <*> getC c <*> getT r <*> mapM getE alts
            NESolo field -> DE . ESolo <$> getE field
            NECaseSolo producer arm -> (\p a -> DE (ECaseSolo p a)) <$> getE producer <*> getE arm
            NEIntAdd w a b -> (\a' b' -> DE (EIntAdd (fromFIntWidth w) a' b')) <$> getE a <*> getE b
            NECaseLit s r keys arms def ->
                (\s' r' arms' def' -> DE (ECaseLit s' r' (map fromFPrimLit keys) arms' def'))
                    <$> getE s
                    <*> getT r
                    <*> mapM getE arms
                    <*> getE def
            NELet mp a e b -> (\mp' a' e' b' -> DE (ELet mp' a' e' b')) <$> getT mp <*> getT a <*> getE e <*> getE b
            NEFix a e -> (\a' e' -> DE (EFix a' e')) <$> getT a <*> getE e
            NELit l -> Right (DE (ELit (fromFPrimLit l)))
            NETy t -> DE . ETy <$> getT t
            NEAbsurd r c -> (\r' c' -> DE (EAbsurd r' c')) <$> getT r <*> getC c
        pure (IntMap.insert idx val imap, val : acc)

-- ---------------------------------------------------------------------------
-- Public encode / decode API
-- ---------------------------------------------------------------------------

data RawOhs = RawOhs
    { rawVersion :: !Word32
    , rawTargetWidth :: !(Maybe IntWidth)
    , rawModuleName :: !ModuleName
    , rawOptLevel :: !Word8
    , rawSafeMode :: !String
    , rawImportModules :: ![ModuleName]
    , rawGlobalImports :: ![OhsGlobalImport]
    , rawKernelChecked :: !Bool
    , rawNodes :: ![FlatNode]
    , rawDecls :: ![FDeclEntry]
    , rawBindings :: ![FBinding]
    }

putRawOhs :: RawOhs -> Put
putRawOhs r = do
    putByteString ohsMagic
    putWord32be (rawVersion r)
    putWord8 $ case rawTargetWidth r of
        Nothing -> 0
        Just Int32Bits -> 32
        Just Int64Bits -> 64
    put (rawModuleName r)
    putWord8 (rawOptLevel r)
    put (rawSafeMode r)
    put (rawImportModules r)
    put (rawGlobalImports r)
    put (rawKernelChecked r)
    putWord32be (fromIntegral (length (rawNodes r)))
    mapM_ put (rawNodes r)
    put (rawDecls r)
    put (rawBindings r)

getRawOhs :: Get RawOhs
getRawOhs = do
    magic <- getByteString 4
    if magic /= ohsMagic
        then fail "not an .ohs file (bad magic header)"
        else do
            ver <- getWord32be
            if ver /= ohsVersion
                then
                    fail
                        ( "unsupported .ohs version "
                            ++ show ver
                            ++ " (expected "
                            ++ show ohsVersion
                            ++ "): re-export the module with the current dhcore-export"
                        )
                else do
                    widthTag <- getWord8
                    width <- case widthTag of
                        0 -> pure Nothing
                        32 -> pure (Just Int32Bits)
                        64 -> pure (Just Int64Bits)
                        _ -> fail ("invalid .ohs target-width byte: " ++ show widthTag)
                    modName <- get
                    optLvl <- getWord8
                    safeMode <- get
                    impMods <- get
                    globImps <- get
                    checked <- get
                    nNodes <- fromIntegral <$> getWord32be
                    nodes <- replicateM nNodes get
                    decls <- get
                    bindings <- get
                    pure
                        RawOhs
                            { rawVersion = ver
                            , rawTargetWidth = width
                            , rawModuleName = modName
                            , rawOptLevel = optLvl
                            , rawSafeMode = safeMode
                            , rawImportModules = impMods
                            , rawGlobalImports = globImps
                            , rawKernelChecked = checked
                            , rawNodes = nodes
                            , rawDecls = decls
                            , rawBindings = bindings
                            }

-- | Pure MD5 fingerprint over a strict byte string.
fingerprintBytes :: BS.ByteString -> Fingerprint
fingerprintBytes bytes =
    -- The MD5 hash of an immutable buffer is a pure function of the bytes.
    unsafeDupablePerformIO (BS.useAsCStringLen bytes (\(p, n) -> fingerprintData (castPtr p) n))

-- | Pure MD5 fingerprint over a 'Put' builder.
fingerprintPut :: Put -> Fingerprint
fingerprintPut = fingerprintBytes . LBS.toStrict . runPut

-- | Serialize a closed 'Kind' canonically with 'DeclKey' names instead of local indices.
encodeNamedKind :: IntMap.IntMap DeclKey -> Kind -> Either String NamedKindKey
encodeNamedKind declKeys k = do
    let refIdxs = IntSet.toList (kindRefs k)
    keyPairs <-
        mapM
            ( \i -> case IntMap.lookup i declKeys of
                Just dk -> Right (dk, i)
                Nothing -> Left ("encodeNamedKind: missing declaration key for index " ++ show i)
            )
            refIdxs
    let sortedKeys = Map.keys (Map.fromList keyPairs)
        keyToPos = Map.fromList (zip sortedKeys [0 :: Int ..])
        idxToPos = IntMap.fromList [(i, keyToPos Map.! dk) | (dk, i) <- keyPairs]
    canonK <- remapKind idxToPos k
    let (rootId, st) = runIM (internKind canonK) emptyIntern
        nodes = reverse (isRev st)
        payload = runPut $ do
            put sortedKeys
            putWord32be (fromIntegral (length nodes))
            mapM_ put nodes
            putWord32be rootId
    Right (LBS.toStrict payload)

{- | Compute canonical ABI hashes for every entry in 'ohsDecls', resolving
defined declarations SCC-by-SCC in topological dependency order. See Note
[Named .ohs and per-item ABI hashes].
-}
computeDeclAbiHashes :: [OhsDeclEntry] -> Either String (IntMap.IntMap Fingerprint)
computeDeclAbiHashes entries = do
    let n = length entries
        indexed = zip [0 ..] entries
        entryArr = IntMap.fromList indexed
        keyArr = IntMap.fromList [(i, declEntryKey e) | (i, e) <- indexed]
    -- Every declaration entry in one module must carry a distinct DeclKey.
    _ <-
        foldM
            ( \seen (i, e) ->
                let k = declEntryKey e
                 in if Map.member k seen
                        then Left ("duplicate declaration key in .ohs decl table: " ++ show k)
                        else Right (Map.insert k i seen)
            )
            Map.empty
            indexed
    -- Check that all declaration references stay within [0 .. n - 1].
    mapM_
        ( \(i, e) -> case e of
            DeclImport{} -> Right ()
            DeclDef k d _ ->
                let bad = [r | r <- IntSet.toList (declRefs d), r < 0 || r >= n]
                 in unless (null bad) $
                        Left ("declaration " ++ show k ++ " (index " ++ show i ++ ") references out-of-bounds declaration(s): " ++ show bad)
        )
        indexed
    let initHashes = IntMap.fromList [(i, h) | (i, DeclImport _ h) <- indexed]
        defIdxs = [i | (i, DeclDef{}) <- indexed]
        defSet = IntSet.fromList defIdxs
        sccNodes =
            [ ( i
              , i
              , case entryArr IntMap.! i of
                    DeclDef _ d _ -> [r | r <- IntSet.toList (declRefs d), r `IntSet.member` defSet]
                    DeclImport{} -> []
              )
            | i <- defIdxs
            ]
        sccs = stronglyConnComp sccNodes
    foldM (hashScc entryArr keyArr) initHashes sccs
  where
    hashScc entryArr keyArr hashes scc = do
        let rawMembers = case scc of
                AcyclicSCC i -> [i]
                CyclicSCC is -> is
            members = sortOn (keyArr IntMap.!) rawMembers
            memberSet = IntSet.fromList members
            k = length members
            extIdxs =
                IntSet.unions
                    [ IntSet.difference (declRefs d) memberSet
                    | i <- members
                    , DeclDef _ d _ <- [entryArr IntMap.! i]
                    ]
            extSorted = sortOn (keyArr IntMap.!) (IntSet.toList extIdxs)
            canonMap =
                IntMap.fromList $
                    zip members [0 :: Int ..] ++ zip extSorted [k ..]
        extDeps <-
            mapM
                ( \j -> case IntMap.lookup j hashes of
                    Just h -> Right (keyArr IntMap.! j, h)
                    Nothing -> Left ("computeDeclAbiHashes: missing dependency hash for decl index " ++ show j)
                )
                extSorted
        canonMembers <-
            mapM
                ( \i -> case entryArr IntMap.! i of
                    DeclDef dk d _ -> (,) dk <$> remapDecl canonMap d
                    DeclImport dk _ -> Left ("computeDeclAbiHashes: unexpected import in SCC: " ++ show dk)
                )
                members
        let (fMembers, internSt) =
                runIM
                    (mapM (\(dk, cd) -> (,) dk <$> internDecl cd) canonMembers)
                    emptyIntern
            nodes = reverse (isRev internSt)
            sccHash = fingerprintPut $ do
                putWord8 0x01
                put extDeps
                putWord32be (fromIntegral (length nodes))
                mapM_ put nodes
                put fMembers
            insertMember acc i =
                let dk = keyArr IntMap.! i
                    h = fingerprintPut (putWord8 0x02 >> put dk >> put sccHash)
                 in IntMap.insert i h acc
        Right (foldl insertMember hashes members)

{- | Compute canonical @(valAbiHash, eqAbiHash)@ pairs for every binding in
'ohsBindings', using the verified declaration hashes and virtual base global
imports. See Note [Named .ohs and per-item ABI hashes].
-}
computeBindingAbiHashes ::
    [OhsDeclEntry] ->
    [OhsGlobalImport] ->
    [OhsBinding] ->
    Either String [(Fingerprint, Maybe Fingerprint)]
computeBindingAbiHashes declEntries globImps binds = do
    declHashes <- computeDeclAbiHashes declEntries
    let declKeys = IntMap.fromList [(i, declEntryKey e) | (i, e) <- zip [0 ..] declEntries]
        w = length globImps
        initSlots =
            IntMap.fromList
                [ (k, (ogiKey gi, ogiSlot gi, ogiAbiHash gi))
                | (k, gi) <- zip [0 ..] globImps
                ]
    (_, _, revRes) <- foldM (stepBind declKeys declHashes) (w, initSlots, []) binds
    Right (reverse revRes)
  where
    collectFreeLvls ::
        Int ->
        ((Int -> Nat -> CollectIntSet Nat) -> Int -> a -> CollectIntSet a) ->
        a ->
        IntSet.IntSet
    collectFreeLvls tot trav x =
        runCollectIntSet
            ( trav
                ( \c v ->
                    let vi = natToInt v
                     in if vi >= c && vi < c + tot
                            then CollectIntSet (IntSet.insert (tot - 1 - (vi - c)))
                            else CollectIntSet id
                )
                0
                x
            )
            IntSet.empty

    canonicalVarMap :: Int -> Int -> IntMap.IntMap Int -> Int -> Nat -> Nat
    canonicalVarMap tot p lvlToPos c v =
        let vi = natToInt v
         in if vi < c
                then toNat vi
                else
                    if vi < c + tot
                        then
                            let lvl = tot - 1 - (vi - c)
                                pos = IntMap.findWithDefault 0 lvl lvlToPos
                             in toNat (c + pos)
                        else toNat (c + p + (vi - c - tot))

    resolveDeclDeps declKeys declHashes declSet = do
        let raw = IntSet.toList declSet
        pairs <-
            mapM
                ( \d -> case (IntMap.lookup d declKeys, IntMap.lookup d declHashes) of
                    (Just dk, Just h) -> Right (d, dk, h)
                    _ -> Left ("computeBindingAbiHashes: declaration index out of bounds: " ++ show d)
                )
                raw
        let sorted = sortOn (\(_, dk, _) -> dk) pairs
            dMap = IntMap.fromList [(d, pos) | (pos, (d, _, _)) <- zip [0 :: Int ..] sorted]
            deps = [(dk, h) | (_, dk, h) <- sorted]
        Right (dMap, deps)

    resolveGlobalDeps slotMap lvlSet =
        let raw = IntSet.toList lvlSet
            items = [(lvl, slotMap IntMap.! lvl) | lvl <- raw]
            sorted = sortOn (\(_, (gk, sr, _)) -> (gk, sr)) items
            p = length sorted
            lvlToPos = IntMap.fromList [(lvl, pos) | (pos, (lvl, _)) <- zip [0 :: Int ..] sorted]
            deps = [info | (_, info) <- sorted]
         in (p, lvlToPos, deps)

    stepBind declKeys declHashes (!tot, !slotMap, accRev) b = case ohbStatus b of
        OhsSkipped ->
            let vh = fingerprintPut (putWord8 0x03 >> put (ohbKey b))
             in Right (tot, slotMap, (vh, Nothing) : accRev)
        OhsAssumed -> case ohbType b of
            Nothing -> Left (ohbName b ++ ": assumed binding missing type")
            Just ty -> do
                vh <- hashVal declKeys declHashes tot slotMap (ohbKey b) True ty
                let slotMap' = IntMap.insert tot (ohbKey b, SlotVal, vh) slotMap
                Right (tot + 1, slotMap', (vh, Nothing) : accRev)
        OhsVerified -> case ohbType b of
            Nothing -> Left (ohbName b ++ ": verified binding missing type")
            Just ty -> do
                vh <- hashVal declKeys declHashes tot slotMap (ohbKey b) False ty
                let slotMap' = IntMap.insert tot (ohbKey b, SlotVal, vh) slotMap
                Right (tot + 1, slotMap', (vh, Nothing) : accRev)
        OhsTransparent -> case (ohbType b, ohbBody b) of
            (Just ty, Just body) -> do
                vh <- hashVal declKeys declHashes tot slotMap (ohbKey b) False ty
                eh <- hashEq declKeys declHashes tot slotMap (ohbKey b) ty body
                let slotMap' =
                        IntMap.insert
                            (tot + 1)
                            (ohbKey b, SlotEq, eh)
                            (IntMap.insert tot (ohbKey b, SlotVal, vh) slotMap)
                Right (tot + 2, slotMap', (vh, Just eh) : accRev)
            _ -> Left (ohbName b ++ ": transparent binding missing type or body")

    hashVal declKeys declHashes tot slotMap gk isAssumed ty = do
        (dMap, dDeps) <- resolveDeclDeps declKeys declHashes (tyRefs ty)
        let lvlSet = collectFreeLvls tot traverseVarsTy ty
            (p, lvlToPos, gDeps) = resolveGlobalDeps slotMap lvlSet
        tyD <- remapTy dMap ty
        let tyC = reindexTy (canonicalVarMap tot p lvlToPos) 0 tyD
            (tyId, st) = runIM (internTy tyC) emptyIntern
            nodes = reverse (isRev st)
        Right $ fingerprintPut $ do
            putWord8 0x04
            put gk
            put isAssumed
            put dDeps
            put gDeps
            putWord32be (fromIntegral (length nodes))
            mapM_ put nodes
            putWord32be tyId

    hashEq declKeys declHashes tot slotMap gk ty body = do
        let allDecls = IntSet.union (tyRefs ty) (exprRefs body)
        (dMap, dDeps) <- resolveDeclDeps declKeys declHashes allDecls
        let allLvls =
                IntSet.union
                    (collectFreeLvls tot traverseVarsTy ty)
                    (collectFreeLvls tot traverseVarsExpr body)
            (p, lvlToPos, gDeps) = resolveGlobalDeps slotMap allLvls
        tyD <- remapTy dMap ty
        bodyD <- remapExpr dMap body
        let vmap = canonicalVarMap tot p lvlToPos
            tyC = reindexTy vmap 0 tyD
            bodyC = reindexExpr vmap 0 bodyD
            ((tyId, bodyId), st) =
                runIM ((,) <$> internTy tyC <*> internExpr bodyC) emptyIntern
            nodes = reverse (isRev st)
        Right $ fingerprintPut $ do
            putWord8 0x05
            put gk
            put dDeps
            put gDeps
            putWord32be (fromIntegral (length nodes))
            mapM_ put nodes
            putWord32be tyId
            putWord32be bodyId

-- | Compute and stamp canonical ABI hashes on every 'DeclDef' and 'OhsBinding' of an 'OhsModule'.
stampOhsAbiHashes :: OhsModule -> Either String OhsModule
stampOhsAbiHashes m = do
    declHashes <- computeDeclAbiHashes (ohsDecls m)
    let decls' =
            [ case e of
                DeclImport k h -> DeclImport k h
                DeclDef k d _ -> DeclDef k d (declHashes IntMap.! i)
            | (i, e) <- zip [0 ..] (ohsDecls m)
            ]
    bindHashes <- computeBindingAbiHashes decls' (ohsGlobalImports m) (ohsBindings m)
    let binds' =
            [ b{ohbValAbiHash = vh, ohbEqAbiHash = eh}
            | (b, (vh, eh)) <- zip (ohsBindings m) bindHashes
            ]
    Right m{ohsDecls = decls', ohsBindings = binds'}

-- | Serialize a module into a hash-consed binary @.ohs@ byte string.
encodeOhs :: OhsModule -> LBS.ByteString
encodeOhs = runPut . putRawOhs . flattenOhs

-- | Intern the syntax once for wire encoding or target validation.
flattenOhs :: OhsModule -> RawOhs
flattenOhs m =
    let ((fDecls, fBinds), st) =
            runIM
                ( do
                    ds <- mapM internDeclEntry (ohsDecls m)
                    bs <- mapM internBinding (ohsBindings m)
                    pure (ds, bs)
                )
                emptyIntern
        raw =
            RawOhs
                { rawVersion = ohsVersion
                , rawTargetWidth = ohsTargetWidth m
                , rawModuleName = ohsModuleName m
                , rawOptLevel = ohsOptLevel m
                , rawSafeMode = ohsSafeMode m
                , rawImportModules = ohsImportModules m
                , rawGlobalImports = ohsGlobalImports m
                , rawKernelChecked = ohsKernelChecked m
                , rawNodes = reverse (isRev st)
                , rawDecls = fDecls
                , rawBindings = fBinds
                }
     in raw

-- | Validate an in-memory module whose nodes can bypass the wire decoder.
validateOhsTarget :: OhsModule -> Either String ()
validateOhsTarget m
    | ohsFileVersion m /= ohsVersion = Left "unsupported .ohs version; re-export this module"
    | otherwise = let raw = flattenOhs m in validateTargetNodes (rawTargetWidth raw) (rawNodes raw)

-- | Enforce exact addition width and the literal range in this artifact.
-- A portable artifact uses the range common to both native widths.
validateTargetNodes :: Maybe IntWidth -> [FlatNode] -> Either String ()
validateTargetNodes width = mapM_ check
  where
    bits = case width of
        Just Int64Bits -> 64
        _ -> 32
    intBound = 2 ^ (bits - 1 :: Int) - 1
    wordBound = 2 ^ bits - 1
    check (NEIntAdd w _ _)
        | Just (fromFIntWidth w) /= width = Left "IntAdd width disagrees with .ohs target"
    check (NELit lit) = checkLit lit
    check (NECaseLit _ _ keys _ _) = mapM_ checkLit keys
    check _ = Right ()
    checkLit (FLInt (FNonnegative n)) = inRange "Int#" intBound n
    checkLit (FLInt (FNegative n)) = inRange "Int#" intBound n
    checkLit (FLWord n) = inRange "Word#" wordBound n
    checkLit _ = Right ()
    inRange label bound n
        | fitsBijective bound n = Right ()
        | otherwise = Left (label ++ " literal outside .ohs target range")

-- | Bound a bijective-binary magnitude without expanding it.
fitsBijective :: Integer -> FBinary -> Bool
fitsBijective _ FBZero = True
fitsBijective maxValue (FB1 n) = maxValue >= 1 && fitsBijective ((maxValue - 1) `div` 2) n
fitsBijective maxValue (FB2 n) = maxValue >= 2 && fitsBijective ((maxValue - 2) `div` 2) n

-- | Inspect header and table statistics without rebuilding all syntax trees.
inspectOhsBytes :: LBS.ByteString -> Either String OhsStats
inspectOhsBytes lbs = case runGetOrFail getRawOhs lbs of
    Left (_, _, err) -> Left err
    Right (rest, _, raw)
        | not (LBS.null rest) -> Left "trailing bytes after .ohs payload"
        | otherwise -> do
            validateTargetNodes (rawTargetWidth raw) (rawNodes raw)
            let bs = rawBindings raw
                ds = rawDecls raw
                count st = length (filter ((== st) . fbStatus) bs)
                nDeclImps = length [() | FDeclImport{} <- ds]
                nDeclDefs = length [() | FDeclDef{} <- ds]
            Right
                    OhsStats
                        { stVersion = rawVersion raw
                        , stTargetWidth = rawTargetWidth raw
                        , stModuleName = rawModuleName raw
                        , stOptLevel = rawOptLevel raw
                        , stSafeMode = rawSafeMode raw
                        , stImportModules = rawImportModules raw
                        , stKernelChecked = rawKernelChecked raw
                        , stNodeCount = length (rawNodes raw)
                        , stDeclImportCount = nDeclImps
                        , stDeclDefCount = nDeclDefs
                        , stGlobalImportCount = length (rawGlobalImports raw)
                        , stVerifiedCount = count OhsVerified
                        , stTransparentCount = count OhsTransparent
                        , stAssumedCount = count OhsAssumed
                        , stSkippedCount = count OhsSkipped
                        , stBytes = fromIntegral (LBS.length lbs)
                        }

-- | Decode a binary @.ohs@ payload, validating DAG acyclicity and node tags.
decodeOhs :: LBS.ByteString -> Either String OhsModule
decodeOhs lbs = case runGetOrFail getRawOhs lbs of
    Left (_, _, err) -> Left err
    Right (rest, _, raw)
        | not (LBS.null rest) -> Left "trailing bytes after .ohs payload"
        | otherwise -> do
            validateTargetNodes (rawTargetWidth raw) (rawNodes raw)
            let nNodes = length (rawNodes raw)
            arr <- decodeTableFast nNodes (rawNodes raw)
            let lookupNode w =
                    let j = fromIntegral w
                     in if j < nNodes
                            then Right (arr ! j)
                            else Left ("node reference out of bounds: " ++ show w)
                getK w = lookupNode w >>= \case DK k -> Right k; _ -> Left ("expected Kind at node " ++ show w)
                getT w = lookupNode w >>= \case DT t -> Right t; _ -> Left ("expected Ty at node " ++ show w)
                getE w = lookupNode w >>= \case DE e -> Right e; _ -> Left ("expected Expr at node " ++ show w)
                decSlot (FSEx k) = SEx <$> getK k
                decSlot (FSEq (FMkEqn l r)) = (\l' r' -> SEq (MkEqn l' r')) <$> getT l <*> getT r
                decSlot (FSEqR (FMkEqn l r)) = (\l' r' -> SEqR (MkEqn l' r')) <$> getT l <*> getT r
                decSlot (FSField mp t) = SField <$> getT mp <*> getT t
                decSlot (FSPrimField p) = Right (SPrimField (fromFPrimTy p))
                decSlot (FSSizeOrd rel s l r) = SSizeOrd (fromFSizeOrdRel rel) (fromFSizeSort s) <$> getT l <*> getT r
                decDecl (FMkDecl ks cs) = do
                    ks' <- mapM getK ks
                    cs' <- mapM (\(FMkCon ss) -> MkCon <$> mapM decSlot ss) cs
                    Right (MkDecl ks' cs')
                decDecl (FMkCoDecl ks cs) = do
                    ks' <- mapM getK ks
                    cs' <- mapM (\(FMkCon ss) -> MkCon <$> mapM decSlot ss) cs
                    Right (MkCoDecl ks' cs')
                decDecl (FMkNewDecl ks rep) = MkNewDecl <$> mapM getK ks <*> getT rep
                decDecl (FMkFamilyDecl ks mode rules) = do
                    ks' <- mapM getK ks
                    rules' <-
                        mapM
                            ( \(FMkFamilyRule rks pats rhs) ->
                                MkFamilyRule <$> mapM getK rks <*> pure (map fromFFamilyPat pats) <*> getT rhs
                            )
                            rules
                    Right (MkFamilyDecl ks' (fromFFamilyMode mode) rules')
                decDeclEntry (FDeclImport k h) = Right (DeclImport k h)
                decDeclEntry (FDeclDef k fd h) = (\d -> DeclDef k d h) <$> decDecl fd
                decBind b = do
                    ty' <- traverse getT (fbType b)
                    body' <- traverse getE (fbBody b)
                    Right
                        OhsBinding
                            { ohbName = fbName b
                            , ohbKey = fbKey b
                            , ohbStatus = fbStatus b
                            , ohbType = ty'
                            , ohbBody = body'
                            , ohbReason = fbReason b
                            , ohbValAbiHash = fbValAbiHash b
                            , ohbEqAbiHash = fbEqAbiHash b
                            }
            decls <- mapM decDeclEntry (rawDecls raw)
            binds <- mapM decBind (rawBindings raw)
            Right
                OhsModule
                    { ohsFileVersion = rawVersion raw
                    , ohsTargetWidth = rawTargetWidth raw
                    , ohsModuleName = rawModuleName raw
                    , ohsOptLevel = rawOptLevel raw
                    , ohsSafeMode = rawSafeMode raw
                    , ohsImportModules = rawImportModules raw
                    , ohsDecls = decls
                    , ohsGlobalImports = rawGlobalImports raw
                    , ohsBindings = binds
                    , ohsKernelChecked = rawKernelChecked raw
                    }

-- | Write an @.ohs@ artifact to disk.
writeOhsFile :: FilePath -> OhsModule -> IO ()
writeOhsFile path m = LBS.writeFile path (encodeOhs m)

-- | Read and decode an @.ohs@ artifact from disk.
readOhsFile :: FilePath -> IO (Either String OhsModule)
readOhsFile path = decodeOhs <$> LBS.readFile path
