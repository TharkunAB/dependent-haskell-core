{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | GHC-free multi-module @.ohs@ linking, packing, and independent
verification.

This module links a topological list of upstream @.ohs@ artifacts together
with a target @.ohs@ module without any @-package ghc@ dependency:

1. Resolves every module's named declaration table ('ohsDecls') by 'DeclKey'
   and recomputed canonical ABI hash, deduplicating identical bundled non-home
   declarations across diamond branches and rejecting conflicting definitions.
2. Resolves every module's per-slot global import table ('ohsGlobalImports')
   by @(GlobalKey, OhsSlotRef)@ and recomputed upstream ABI hash, re-indexing
   de Bruijn variables from the compact virtual base @0 .. W - 1@ into the
   combined 'CheckedEnv' telescope.
3. Recomputes every declaration and binding ABI hash from decoded syntax on
   link (never trusting disk hashes or the advisory 'ohsKernelChecked' flag)
   and independently verifies every upstream and target binding with the
   kernel into 'CheckedEnv'.

See Note [Named .ohs linking and pruning] and
Note [Per-slot virtual base re-indexing].
-}
module DHCoreHost.Link (
    LinkedModule (..),
    LinkedOhs (..),
    LinkedUpstream (..),
    bindingSlotWidth,
    moduleSlotWidth,
    traverseDeclsDecl,
    traverseDeclsCon,
    traverseDeclsSlot,
    traverseDeclsRule,
    traverseDeclsPat,
    traverseDeclsKind,
    traverseDeclsTy,
    traverseDeclsCo,
    traverseDeclsRCo,
    traverseDeclsRArg,
    traverseDeclsExpr,
    traverseVarsKind,
    traverseVarsTy,
    traverseVarsCo,
    traverseVarsRCo,
    traverseVarsRArg,
    traverseVarsExpr,
    declRefs,
    remapDecl,
    remapKind,
    remapTy,
    remapCo,
    remapRCo,
    remapRArg,
    remapExpr,
    remapBinding,
    reindexBinding,
    packOhsModuleAtWidth,
    checkUpstreamTarget,
    packOhsModule,
    linkUpstreamOhs,
    linkOhsModules,
    verifyLinkedUpstreams,
    verifyUpstreamModules,
    checkLinkedOhs,
    ohsCandidatePaths,
    discoverOhsWith,
    discoverOhsDeps,
    discoverOhsUpstreamRoots,
    bundleLinkedOhs,
) where

import Control.Monad (foldM, unless, when)
import DHCore.Dep.Prim.IntAdd (IntWidth)
import DHCore.Dep.Sig (Decl, Sig)
import DHCoreHost.CheckedEnv (
    CheckOutcome (..),
    CheckedEnv,
    checkAndExtendEnv,
    extendAssumedInEnv,
    initCheckedEnv,
    setCheckedEnvEval,
 )
import DHCoreHost.OHS (
    DeclKey,
    GlobalKey,
    ModuleName,
    OhsBinding (..),
    OhsDeclEntry (..),
    OhsGlobalImport (..),
    OhsModule (..),
    OhsSlotRef (..),
    OhsStats (..),
    OhsStatus (..),
    computeBindingAbiHashes,
    computeDeclAbiHashes,
    declEntryKey,
    declKeyModule,
    decodeOhs,
    globalKeyModule,
    inspectOhsBytes,
    validateOhsTarget,
    ohsVersion,
    stampOhsAbiHashes,
    zeroFingerprint,
 )
import DHCoreHost.Traverse (
    CollectIntSet (..),
    declRefs,
    exprRefs,
    reindexExpr,
    reindexTy,
    remapCo,
    remapDecl,
    remapExpr,
    remapKind,
    remapRArg,
    remapRCo,
    remapTy,
    toNat,
    traverseDeclsCo,
    traverseDeclsCon,
    traverseDeclsDecl,
    traverseDeclsExpr,
    traverseDeclsKind,
    traverseDeclsPat,
    traverseDeclsRArg,
    traverseDeclsRCo,
    traverseDeclsRule,
    traverseDeclsSlot,
    traverseDeclsTy,
    traverseVarsCo,
    traverseVarsExpr,
    traverseVarsKind,
    traverseVarsRArg,
    traverseVarsRCo,
    traverseVarsTy,
    tyRefs,
 )
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as LBS
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.List (intercalate, isPrefixOf, sortOn)
import qualified Data.Map.Strict as Map
import Data.Nat.Dependent (Nat, natToInt)
import qualified Data.Set as Set
import Data.Word (Word8)
import GHC.Fingerprint (Fingerprint)
import GHC.IO.Exception (IOErrorType (InappropriateType))
import System.IO.Error (ioeGetErrorType, isDoesNotExistError, tryIOError)

{- Note [Named .ohs linking and pruning]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following the decoupled binary-artifact architecture of Lean4Lean (Carneiro
2024, arXiv:2403.14064), MetaCoq's global-environment checking (Sozeau et al.
2020, POPL; DOI: 10.1145/3371076), and GHC's per-entity ABI fingerprinting
(@GHC.Iface.Recomp.Binary@), named @.ohs@ artifacts (introduced in format v4)
name every declaration ('DeclKey') and every global binding ('GlobalKey')
instead of relying on positional prefix matching or whole-module fingerprints.

1. Declaration resolution ('resolveDecls'). Each module's 'ohsDecls' holds
   'DeclImport' entries (resolved by 'DeclKey' against 'lsDeclsByKey' with an
   exact ABI hash check) and 'DeclDef' entries (whose canonical ABI hashes are
   always recomputed from decoded syntax and checked against disk). Bundled
   declarations from non-@.ohs@ libraries (for example @GHC.Internal.Types.Bool@
   or 'DKProxy') appear as 'DeclDef' in each module that uses them so that an
   upstream edit removing an unrelated dependency does not break downstream
   consumers. Across diamond branches, 'resolveDecls' deduplicates identical
   already-placed declarations after verifying both matching ABI hash and exact
   remapped 'Decl' equality, and rejects conflicting definitions. Structural
   twins (such as @Bool@ and a local two-constructor enum) carry distinct
   'DeclKey's and never collide.
2. Pruning and packing ('packOhsModule'). On export, 'packOhsModule' keeps only
   the upstream global slots and declarations actually referenced by the
   module's bindings (plus home declarations and transitive dependencies of
   'DeclDef' entries), sorts imported slots canonically by @(GlobalKey,
   OhsSlotRef)@, emits 'DeclImport' only for declarations owned by linked
   @--dep@ modules, compacts all indices, and stamps canonical ABI hashes.
-}

{- Note [Per-slot virtual base re-indexing]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each binding in an @.ohs@ module extends 'CheckedEnv' by a fixed number of de
Bruijn slots ('bindingSlotWidth'):

  * 'OhsSkipped'     -> 0 slots
  * 'OhsAssumed'     -> 1 slot  (@SlotVal@: @ETerm a@)
  * 'OhsVerified'    -> 1 slot  (@SlotVal@: @ETerm a@)
  * 'OhsTransparent' -> 2 slots (@SlotVal@: @ERet a@, then @SlotEq@: @ECoer ...@)

In a named @.ohs@ module @M@, 'ohsGlobalImports' of length @W@ defines a compact
virtual base telescope at levels @0 .. W - 1@ (one slot per entry). When
linking @M@ on top of a combined telescope of current depth @currentTotal@,
'resolveGlobals' maps each virtual level @k@ in @[0 .. W - 1]@ to the actual
combined level @actualLvl@ of @(ogiKey, ogiSlot)@, checking that the recomputed
upstream ABI hash matches @ogiAbiHash@.

For a binding in @M@ after @localSlots@ local slots, at binder depth @c@:

  * @x < c + localSlots@ refers to a local binder or an earlier binding of @M@
    and stays unchanged.
  * @c + localSlots <= x < c + localSlots + W@ refers to virtual base level
    @expLvl = W - 1 - (x - c - localSlots)@, which maps to
    @actualLvl = levelMap ! expLvl@ and re-indexes to
    @c + (currentTotal + localSlots - 1 - actualLvl)@.
  * @x >= c + localSlots + W@ is out of scope and shifts by @currentTotal@ so
    it remains strictly out of scope for the kernel to reject.
-}

-- | One remapped module ready for replay in a combined 'CheckedEnv'.
data LinkedModule = LinkedModule
    { lmName :: !ModuleName
    , lmTargetWidth :: !(Maybe IntWidth)
    , lmOptLevel :: !Word8
    , lmSafeMode :: !String
    , lmImportModules :: ![ModuleName]
    , lmDeclMap :: !(IntMap.IntMap Int)
    , lmBaseLevel :: !Int
    , lmSlotWidth :: !Int
    , lmBindings :: ![OhsBinding]
    }
    deriving (Eq, Show)

-- | Result of linking upstream @.ohs@ modules together with a target module.
data LinkedOhs = LinkedOhs
    { loSig :: !Sig
    , loDeclKeys :: !(IntMap.IntMap DeclKey)
    , loUpstreams :: ![LinkedModule]
    , loTargetWidth :: !(Maybe IntWidth)
    , loTarget :: !LinkedModule
    }
    deriving (Eq, Show)

-- | Result of linking upstream @.ohs@ modules alone for exporter seeding.
data LinkedUpstream = LinkedUpstream
    { luSig :: !Sig
    , luDeclKeys :: !(IntMap.IntMap DeclKey)
    , luDeclsByKey :: !(Map.Map DeclKey (Int, Fingerprint, ModuleName))
    , luSlots :: ![(ModuleName, GlobalKey, OhsSlotRef, Fingerprint)]
    , luTargetWidth :: !(Maybe (ModuleName, IntWidth))
    , luModules :: ![LinkedModule]
    , luTotalSlots :: !Int
    }
    deriving (Eq, Show)

-- | Number of de Bruijn telescope entries added to 'CheckedEnv' by one binding status.
bindingSlotWidth :: OhsStatus -> Int
bindingSlotWidth OhsSkipped = 0
bindingSlotWidth OhsAssumed = 1
bindingSlotWidth OhsVerified = 1
bindingSlotWidth OhsTransparent = 2

-- | Total number of de Bruijn telescope entries contributed by a module.
moduleSlotWidth :: OhsModule -> Int
moduleSlotWidth m = sum (map (bindingSlotWidth . ohbStatus) (ohsBindings m))

-- | Remap all declaration indices inside one binding.
remapBinding :: IntMap.IntMap Int -> OhsBinding -> Either String OhsBinding
remapBinding dm b = do
    ty' <- traverse (remapTy dm) (ohbType b)
    body' <- traverse (remapExpr dm) (ohbBody b)
    Right b{ohbType = ty', ohbBody = body'}

-- | Re-index de Bruijn variables in one binding given a binder-depth-aware mapping.
reindexBinding :: (Int -> Nat -> Nat) -> OhsBinding -> OhsBinding
reindexBinding f b =
    b
        { ohbType = fmap (reindexTy f 0) (ohbType b)
        , ohbBody = fmap (reindexExpr f 0) (ohbBody b)
        }

-- ---------------------------------------------------------------------------
-- Named declaration and per-slot global linking
-- ---------------------------------------------------------------------------

data LinkState = LinkState
    { lsDecls :: !(IntMap.IntMap Decl)
    , lsDeclKeys :: !(IntMap.IntMap DeclKey)
    , lsDeclsByKey :: !(Map.Map DeclKey (Int, Fingerprint, ModuleName))
    , lsNextDecl :: !Int
    , lsTotalSlots :: !Int
    , lsGlobals :: !(Map.Map (GlobalKey, OhsSlotRef) (Int, Fingerprint, ModuleName))
    , lsSlotsRev :: ![(ModuleName, GlobalKey, OhsSlotRef, Fingerprint)]
    , lsPlaced :: !(Set.Set ModuleName)
    , lsTargetWidth :: !(Maybe (ModuleName, IntWidth))
    , lsLinkedRev :: ![LinkedModule]
    }

emptyLinkState :: LinkState
emptyLinkState =
    LinkState
        { lsDecls = IntMap.empty
        , lsDeclKeys = IntMap.empty
        , lsDeclsByKey = Map.empty
        , lsNextDecl = 0
        , lsTotalSlots = 0
        , lsGlobals = Map.empty
        , lsSlotsRev = []
        , lsPlaced = Set.empty
        , lsTargetWidth = Nothing
        , lsLinkedRev = []
        }

validateOhsBindings :: ModuleName -> [OhsBinding] -> Either String ()
validateOhsBindings modName binds = do
    _ <-
        foldM
            ( \seen b -> do
                let gk = ohbKey b
                when (gk `Set.member` seen) $
                    Left ("duplicate binding key " ++ show gk ++ " in module " ++ modName)
                checkOne b
                Right (Set.insert gk seen)
            )
            Set.empty
            binds
    Right ()
  where
    checkOne b = case ohbStatus b of
        OhsSkipped -> case ohbEqAbiHash b of
            Nothing -> Right ()
            Just _ -> Left (modName ++ "." ++ ohbName b ++ ": skipped binding must not carry an eq ABI hash")
        OhsAssumed -> case (ohbType b, ohbEqAbiHash b) of
            (Just _, Nothing) -> Right ()
            (Nothing, _) -> Left (modName ++ "." ++ ohbName b ++ ": assumed binding missing type in .ohs")
            (_, Just _) -> Left (modName ++ "." ++ ohbName b ++ ": assumed binding must not carry an eq ABI hash")
        OhsVerified -> case (ohbType b, ohbBody b, ohbEqAbiHash b) of
            (Just _, Just _, Nothing) -> Right ()
            (_, _, Just _) -> Left (modName ++ "." ++ ohbName b ++ ": verified binding must not carry an eq ABI hash")
            _ -> Left (modName ++ "." ++ ohbName b ++ ": verified binding missing type or body in .ohs")
        OhsTransparent -> case (ohbType b, ohbBody b, ohbEqAbiHash b) of
            (Just _, Just _, Just _) -> Right ()
            (_, _, Nothing) -> Left (modName ++ "." ++ ohbName b ++ ": transparent binding missing eq ABI hash in .ohs")
            _ -> Left (modName ++ "." ++ ohbName b ++ ": transparent binding missing type or body in .ohs")

{- | Resolve a module's named declaration table against the accumulated link
state, verifying all 'DeclImport' hashes, recomputing all 'DeclDef' ABI hashes,
and deduplicating identical non-home bundled declarations.
-}
resolveDecls ::
    LinkState ->
    OhsModule ->
    Either
        String
        ( IntMap.IntMap Decl
        , IntMap.IntMap DeclKey
        , Map.Map DeclKey (Int, Fingerprint, ModuleName)
        , Int
        , IntMap.IntMap Int
        )
resolveDecls st m = do
    let modName = ohsModuleName m
        entries = ohsDecls m
        indexed = zip [0 :: Int ..] entries
    -- 1. Verify every DeclImport resolves to a placed declaration with matching ABI hash.
    impMap <-
        foldM
            ( \dm (i, e) -> case e of
                DeclDef{} -> Right dm
                DeclImport dk expectedHash -> case Map.lookup dk (lsDeclsByKey st) of
                    Nothing ->
                        Left ("missing imported declaration " ++ show dk ++ " (required by " ++ modName ++ ")")
                    Just (combIdx, upHash, ownerMod)
                        | upHash /= expectedHash ->
                            Left
                                ( "ABI hash mismatch for imported declaration "
                                    ++ show dk
                                    ++ " from "
                                    ++ ownerMod
                                    ++ " (required by "
                                    ++ modName
                                    ++ "): expected "
                                    ++ show expectedHash
                                    ++ ", got "
                                    ++ show upHash
                                )
                        | otherwise -> Right (IntMap.insert i combIdx dm)
            )
            IntMap.empty
            indexed
    -- 2. Recompute canonical ABI hashes for every DeclDef from decoded syntax.
    computedHashes <- computeDeclAbiHashes entries
    mapM_
        ( \(i, e) -> case e of
            DeclImport{} -> Right ()
            DeclDef dk _ storedHash ->
                let recomp = computedHashes IntMap.! i
                 in unless (recomp == storedHash) $
                        Left
                            ( "ABI hash mismatch in "
                                ++ modName
                                ++ " for declaration "
                                ++ show dk
                                ++ ": disk hash "
                                ++ show storedHash
                                ++ " /= recomputed "
                                ++ show recomp
                            )
        )
        indexed
    -- 3. Assign combined indices for every DeclDef (dedup if already placed, else fresh).
    let stepAssign (!dm, !nextIdx, !dedups, !fresh) (i, e) = case e of
            DeclImport{} -> Right (dm, nextIdx, dedups, fresh)
            DeclDef dk decl _ ->
                let recomp = computedHashes IntMap.! i
                 in case Map.lookup dk (lsDeclsByKey st) of
                        Just (combIdx, existingHash, existingOwner)
                            | existingHash /= recomp ->
                                Left
                                    ( "conflicting declaration for "
                                        ++ show dk
                                        ++ " in "
                                        ++ modName
                                        ++ " (already defined by "
                                        ++ existingOwner
                                        ++ " with ABI hash "
                                        ++ show existingHash
                                        ++ ", got "
                                        ++ show recomp
                                        ++ ")"
                                    )
                            | otherwise ->
                                Right (IntMap.insert i combIdx dm, nextIdx, (dk, decl, combIdx) : dedups, fresh)
                        Nothing ->
                            Right
                                ( IntMap.insert i nextIdx dm
                                , nextIdx + 1
                                , dedups
                                , (dk, decl, nextIdx, recomp) : fresh
                                )
    (declMap, next', dedupsRev, freshRev) <- foldM stepAssign (impMap, lsNextDecl st, [], []) indexed
    -- 4. Verify deduplicated declarations match the already-placed body verbatim after remapping.
    mapM_
        ( \(dk, decl, combIdx) -> do
            remapped <- remapDecl declMap decl
            let existing = lsDecls st IntMap.! combIdx
            unless (remapped == existing) $
                Left ("conflicting declaration body for " ++ show dk ++ " in " ++ modName)
        )
        (reverse dedupsRev)
    -- 5. Remap and insert fresh declarations into the combined signature.
    (decls', declKeys', byKey') <-
        foldM
            ( \(accD, accK, accBy) (dk, decl, freshIdx, h) -> do
                remapped <- remapDecl declMap decl
                Right
                    ( IntMap.insert freshIdx remapped accD
                    , IntMap.insert freshIdx dk accK
                    , Map.insert dk (freshIdx, h, modName) accBy
                    )
            )
            (lsDecls st, lsDeclKeys st, lsDeclsByKey st)
            (reverse freshRev)
    Right (decls', declKeys', byKey', next', declMap)

{- | Resolve a module's per-slot global import table ('ohsGlobalImports')
against the recomputed upstream globals in 'lsGlobals'.
-}
resolveGlobals ::
    ModuleName ->
    Map.Map (GlobalKey, OhsSlotRef) (Int, Fingerprint, ModuleName) ->
    [OhsGlobalImport] ->
    Either String (IntMap.IntMap Int)
resolveGlobals modName globals = go 0 IntMap.empty Set.empty
  where
    go !_ !lmap _ [] = Right lmap
    go !k !lmap !seen (OhsGlobalImport gk sr expectedHash : rest)
        | (gk, sr) `Set.member` seen =
            Left ("duplicate global import " ++ show gk ++ " (" ++ show sr ++ ") in module " ++ modName)
        | otherwise = case Map.lookup (gk, sr) globals of
            Nothing ->
                Left
                    ( "missing imported global "
                        ++ show gk
                        ++ " ("
                        ++ show sr
                        ++ ") required by "
                        ++ modName
                    )
            Just (actualLvl, upHash, ownerMod)
                | upHash /= expectedHash ->
                    Left
                        ( "ABI hash mismatch for imported global "
                            ++ show gk
                            ++ " ("
                            ++ show sr
                            ++ ") from "
                            ++ ownerMod
                            ++ " (required by "
                            ++ modName
                            ++ "): expected "
                            ++ show expectedHash
                            ++ ", got "
                            ++ show upHash
                        )
                | otherwise ->
                    go (k + 1) (IntMap.insert k actualLvl lmap) (Set.insert (gk, sr) seen) rest

-- | Check a new native width against the width of the link set.
checkTargetWidth :: ModuleName -> Maybe IntWidth -> Maybe (ModuleName, IntWidth) -> Either String (Maybe (ModuleName, IntWidth))
checkTargetWidth _ Nothing prior = Right prior
checkTargetWidth name (Just width) Nothing = Right (Just (name, width))
checkTargetWidth name (Just width) prior@(Just (other, wanted))
    | width == wanted = Right prior
    | otherwise =
        Left ("mixed .ohs target widths: " ++ name ++ " has " ++ show width ++ ", " ++ other ++ " has " ++ show wanted)

-- | Check the target of an importer before using the upstream terms.
checkUpstreamTarget :: ModuleName -> IntWidth -> Maybe LinkedUpstream -> Either String ()
checkUpstreamTarget name width upstream =
    () <$ checkTargetWidth name (Just width) (upstream >>= luTargetWidth)

-- | Link one module into the accumulated link state, recomputing and checking all ABI hashes.
linkOneModule :: LinkState -> OhsModule -> Either String LinkState
linkOneModule st m = do
    validateOhsTarget m
    let name = ohsModuleName m
    width <- checkTargetWidth name (ohsTargetWidth m) (lsTargetWidth st)
    when (name `Set.member` lsPlaced st) $
        Left ("duplicate module name in link set: " ++ name)
    -- Verify every declared upstream module is unique and already placed.
    _ <-
        foldM
            ( \seen imp -> do
                when (imp `Set.member` seen) $
                    Left ("duplicate import " ++ imp ++ " in module " ++ name)
                unless (imp `Set.member` lsPlaced st) $
                    Left ("missing imported .ohs dependency: " ++ imp ++ " (required by " ++ name ++ ")")
                Right (Set.insert imp seen)
            )
            Set.empty
            (ohsImportModules m)
    validateOhsBindings name (ohsBindings m)
    (decls', declKeys', byKey', next', declMap) <- resolveDecls st m
    levelMap <- resolveGlobals name (lsGlobals st) (ohsGlobalImports m)
    -- Recompute every binding's ABI hash from decoded syntax and reject disk mismatches.
    recompBindHashes <- computeBindingAbiHashes (ohsDecls m) (ohsGlobalImports m) (ohsBindings m)
    mapM_
        ( \(b, (rv, re)) -> do
            unless (rv == ohbValAbiHash b) $
                Left
                    ( "ABI hash mismatch in "
                        ++ name
                        ++ " for binding "
                        ++ ohbName b
                        ++ " (val): disk hash "
                        ++ show (ohbValAbiHash b)
                        ++ " /= recomputed "
                        ++ show rv
                    )
            unless (re == ohbEqAbiHash b) $
                Left
                    ( "ABI hash mismatch in "
                        ++ name
                        ++ " for binding "
                        ++ ohbName b
                        ++ " (eq): disk hash "
                        ++ show (ohbEqAbiHash b)
                        ++ " /= recomputed "
                        ++ show re
                    )
        )
        (zip (ohsBindings m) recompBindHashes)
    let expectedBase = length (ohsGlobalImports m)
        currentTotal = lsTotalSlots st
        isIdentityBase =
            expectedBase == currentTotal
                && all (\(k, v) -> k == v) (IntMap.toList levelMap)
        stepBinding (localSlots, bindsRev, globAcc, slotsRev) (b, (rv, re)) = do
            bDecl <- remapBinding declMap b
            let varMap c x =
                    let xi = natToInt x
                     in if xi < c + localSlots
                            then toNat xi
                            else
                                let relIdx = xi - c - localSlots
                                 in if relIdx < expectedBase
                                        then
                                            let expLvl = expectedBase - 1 - relIdx
                                                actualLvl = IntMap.findWithDefault expLvl expLvl levelMap
                                             in toNat (c + currentTotal + localSlots - 1 - actualLvl)
                                        else toNat (xi + currentTotal)
                bFinal =
                    if isIdentityBase
                        then bDecl
                        else reindexBinding varMap bDecl
                !baseLvl = currentTotal + localSlots
                gk = ohbKey bFinal
            (globAcc', slotsRev', width) <- case ohbStatus bFinal of
                OhsSkipped -> Right (globAcc, slotsRev, 0)
                OhsAssumed -> do
                    glob1 <- insertGlobal name globAcc (gk, SlotVal) (baseLvl, rv, name)
                    Right (glob1, (name, gk, SlotVal, rv) : slotsRev, 1)
                OhsVerified -> do
                    glob1 <- insertGlobal name globAcc (gk, SlotVal) (baseLvl, rv, name)
                    Right (glob1, (name, gk, SlotVal, rv) : slotsRev, 1)
                OhsTransparent -> case re of
                    Nothing -> Left (name ++ "." ++ ohbName bFinal ++ ": missing recomputed eq ABI hash")
                    Just eh -> do
                        glob1 <- insertGlobal name globAcc (gk, SlotVal) (baseLvl, rv, name)
                        glob2 <- insertGlobal name glob1 (gk, SlotEq) (baseLvl + 1, eh, name)
                        Right (glob2, (name, gk, SlotEq, eh) : (name, gk, SlotVal, rv) : slotsRev, 2)
            Right (localSlots + width, bFinal : bindsRev, globAcc', slotsRev')
    (modWidth, bindsRev, globals', slotsRev') <-
        foldM stepBinding (0, [], lsGlobals st, lsSlotsRev st) (zip (ohsBindings m) recompBindHashes)
    let lm =
            LinkedModule
                { lmName = name
                , lmTargetWidth = ohsTargetWidth m
                , lmOptLevel = ohsOptLevel m
                , lmSafeMode = ohsSafeMode m
                , lmImportModules = ohsImportModules m
                , lmDeclMap = declMap
                , lmBaseLevel = currentTotal
                , lmSlotWidth = modWidth
                , lmBindings = reverse bindsRev
                }
    Right
        LinkState
            { lsDecls = decls'
            , lsDeclKeys = declKeys'
            , lsDeclsByKey = byKey'
            , lsNextDecl = next'
            , lsTotalSlots = currentTotal + modWidth
            , lsGlobals = globals'
            , lsSlotsRev = slotsRev'
            , lsPlaced = Set.insert name (lsPlaced st)
            , lsTargetWidth = width
            , lsLinkedRev = lm : lsLinkedRev st
            }
  where
    insertGlobal modName globMap key val =
        case Map.lookup key globMap of
            Just (_, _, prevMod) ->
                Left ("duplicate global " ++ show key ++ " in " ++ modName ++ " (already defined by " ++ prevMod ++ ")")
            Nothing -> Right (Map.insert key val globMap)

linkStateSig :: LinkState -> Sig
linkStateSig st = [lsDecls st IntMap.! i | i <- [0 .. lsNextDecl st - 1]]

-- ---------------------------------------------------------------------------
-- Pruning, compaction, and ABI stamping on export
-- ---------------------------------------------------------------------------

{- | Pack a translated module into a compact named @.ohs@ artifact:
prunes unused upstream globals and declarations, emits 'DeclImport' for
declarations owned by linked @--dep@ modules, compacts declaration and virtual
base indices, computes 'ohsImportModules', and stamps canonical per-item ABI
hashes. See Note [Named .ohs linking and pruning].
-}
packOhsModule ::
    ModuleName ->
    Word8 ->
    String ->
    Bool ->
    Maybe LinkedUpstream ->
    Sig ->
    IntMap.IntMap DeclKey ->
    [OhsBinding] ->
    Either String OhsModule
packOhsModule = packOhsModuleAtWidth Nothing

-- | Pack a native module at the given width, or inherit its upstream width.
packOhsModuleAtWidth ::
    Maybe IntWidth ->
    ModuleName ->
    Word8 ->
    String ->
    Bool ->
    Maybe LinkedUpstream ->
    Sig ->
    IntMap.IntMap DeclKey ->
    [OhsBinding] ->
    Either String OhsModule
packOhsModuleAtWidth nativeWidth curMod optLvl safeMode kernelChecked mUp rawSig declKeys rawBinds = do
    width <- checkTargetWidth curMod nativeWidth (mUp >>= luTargetWidth)
    let rawBaseWidth = maybe 0 luTotalSlots mUp
        upSlotsArr = IntMap.fromList (zip [0 :: Int ..] (maybe [] luSlots mUp))
        upDeclsByKey = maybe Map.empty luDeclsByKey mUp
        depModNames = Set.fromList (maybe [] (map lmName . luModules) mUp)
        sigLen = length rawSig
        sigArr = IntMap.fromList (zip [0 :: Int ..] rawSig)
    -- Every index in rawSig must carry a DeclKey.
    mapM_
        ( \i ->
            unless (IntMap.member i declKeys) $
                Left ("packOhsModule: missing DeclKey for declaration index " ++ show i)
        )
        [0 .. sigLen - 1]
    -- 1. Collect all referenced upstream global slot levels in [0 .. rawBaseWidth - 1].
    let collectBindUpLvls (localSlots, acc) b =
            let visit c v =
                    let vi = natToInt v
                     in if vi >= c + localSlots && vi < c + localSlots + rawBaseWidth
                            then CollectIntSet (IntSet.insert (rawBaseWidth - 1 - (vi - c - localSlots)))
                            else CollectIntSet id
                tyLvls = maybe IntSet.empty (\t -> runCollectIntSet (traverseVarsTy visit 0 t) IntSet.empty) (ohbType b)
                bodyLvls = maybe IntSet.empty (\e -> runCollectIntSet (traverseVarsExpr visit 0 e) IntSet.empty) (ohbBody b)
             in (localSlots + bindingSlotWidth (ohbStatus b), IntSet.unions [acc, tyLvls, bodyLvls])
        (_, usedUpLvls) = foldl collectBindUpLvls (0, IntSet.empty) rawBinds
        sortedUpLvls =
            sortOn
                (\lvl -> let (_, gk, sr, _) = upSlotsArr IntMap.! lvl in (gk, sr))
                (IntSet.toList usedUpLvls)
        packedW = length sortedUpLvls
        upLvlToPacked = IntMap.fromList (zip sortedUpLvls [0 :: Int ..])
        packedGlobalImps =
            [ OhsGlobalImport gk sr h
            | lvl <- sortedUpLvls
            , let (_, gk, sr, h) = upSlotsArr IntMap.! lvl
            ]
        usedGlobalMods =
            Set.fromList
                [ ownerMod
                | lvl <- sortedUpLvls
                , let (ownerMod, _, _, _) = upSlotsArr IntMap.! lvl
                ]
    -- Re-index bindings from raw base [0 .. rawBaseWidth - 1] to compact virtual base [0 .. packedW - 1].
    let reindexStep (localSlots, accRev) b =
            let varMap c x =
                    let xi = natToInt x
                     in if xi < c + localSlots
                            then toNat xi
                            else
                                let relIdx = xi - c - localSlots
                                 in if relIdx < rawBaseWidth
                                        then
                                            let oldLvl = rawBaseWidth - 1 - relIdx
                                                newLvl = upLvlToPacked IntMap.! oldLvl
                                             in toNat (c + localSlots + (packedW - 1 - newLvl))
                                        else toNat (c + localSlots + packedW + (relIdx - rawBaseWidth))
                b' = if rawBaseWidth == 0 then b else reindexBinding varMap b
             in (localSlots + bindingSlotWidth (ohbStatus b'), b' : accRev)
        reindexedBinds = reverse (snd (foldl reindexStep (0, []) rawBinds))
    -- 2. Collect referenced declarations + home declarations and close under DeclDef references.
    let lookupImportDecl dk = case declKeyModule dk of
            Just m | m /= curMod && m `Set.member` depModNames -> Map.lookup dk upDeclsByKey
            _ -> Nothing
        bindDecls =
            IntSet.unions
                [ IntSet.union
                    (maybe IntSet.empty tyRefs (ohbType b))
                    (maybe IntSet.empty exprRefs (ohbBody b))
                | b <- reindexedBinds
                ]
        homeDecls =
            IntSet.fromList
                [ i
                | i <- [0 .. sigLen - 1]
                , declKeyModule (declKeys IntMap.! i) == Just curMod
                ]
        closeDecls seen [] = seen
        closeDecls seen (i : rest)
            | i `IntSet.member` seen || i < 0 || i >= sigLen = closeDecls seen rest
            | otherwise =
                let seen' = IntSet.insert i seen
                    dk = declKeys IntMap.! i
                 in case lookupImportDecl dk of
                        Just _ -> closeDecls seen' rest
                        Nothing ->
                            let refs = IntSet.toList (declRefs (sigArr IntMap.! i))
                             in closeDecls seen' (refs ++ rest)
        usedDeclSet = closeDecls IntSet.empty (IntSet.toList (IntSet.union bindDecls homeDecls))
        orderedDecls = sortOn (declKeys IntMap.!) (IntSet.toList usedDeclSet)
        declToPacked = IntMap.fromList (zip orderedDecls [0 :: Int ..])
    packedDecls0 <-
        mapM
            ( \oldIdx ->
                let dk = declKeys IntMap.! oldIdx
                 in case lookupImportDecl dk of
                        Just (_, upHash, _) -> Right (DeclImport dk upHash)
                        Nothing -> (\d' -> DeclDef dk d' zeroFingerprint) <$> remapDecl declToPacked (sigArr IntMap.! oldIdx)
            )
            orderedDecls
    packedBinds0 <- mapM (remapBinding declToPacked) reindexedBinds
    -- 3. Record every upstream module that supplied a DeclImport or OhsGlobalImport.
    let usedDeclMods =
            Set.fromList
                [ ownerMod
                | DeclImport dk _ <- packedDecls0
                , Just (_, _, ownerMod) <- [Map.lookup dk upDeclsByKey]
                ]
        usedMods = Set.union usedGlobalMods usedDeclMods
        impModules = [lmName lm | lm <- maybe [] luModules mUp, lmName lm `Set.member` usedMods]
    -- 4. Stamp canonical per-item ABI hashes on all DeclDef and OhsBinding entries.
    let artifact = OhsModule
            { ohsFileVersion = ohsVersion
            , ohsTargetWidth = snd <$> width
            , ohsModuleName = curMod
            , ohsOptLevel = optLvl
            , ohsSafeMode = safeMode
            , ohsImportModules = impModules
            , ohsDecls = packedDecls0
            , ohsGlobalImports = packedGlobalImps
            , ohsBindings = packedBinds0
            , ohsKernelChecked = kernelChecked
            }
    validateOhsTarget artifact
    stampOhsAbiHashes artifact

-- ---------------------------------------------------------------------------
-- Public linking and independent verification API
-- ---------------------------------------------------------------------------

-- | Link a topological list of upstream @.ohs@ modules alone (for exporter seeding).
linkUpstreamOhs :: [OhsModule] -> Either String LinkedUpstream
linkUpstreamOhs ups = do
    st <- foldM linkOneModule emptyLinkState ups
    Right
        LinkedUpstream
            { luSig = linkStateSig st
            , luDeclKeys = lsDeclKeys st
            , luDeclsByKey = lsDeclsByKey st
            , luSlots = reverse (lsSlotsRev st)
            , luTargetWidth = lsTargetWidth st
            , luModules = reverse (lsLinkedRev st)
            , luTotalSlots = lsTotalSlots st
            }

-- | Link a topological list of upstream @.ohs@ modules with a target @.ohs@ module.
linkOhsModules :: [OhsModule] -> OhsModule -> Either String LinkedOhs
linkOhsModules ups target = do
    stUp <- foldM linkOneModule emptyLinkState ups
    stAll <- linkOneModule stUp target
    case lsLinkedRev stAll of
        tMod : revUps ->
            Right
                LinkedOhs
                    { loSig = linkStateSig stAll
                    , loDeclKeys = lsDeclKeys stAll
                    , loUpstreams = reverse revUps
                    , loTargetWidth = snd <$> lsTargetWidth stAll
                    , loTarget = tMod
                    }
        [] -> Left "internal linking error: empty linked module list"

-- | Verify every binding of one linked module into an existing 'CheckedEnv'.
verifyLinkedModule :: CheckedEnv -> LinkedModule -> Either String CheckedEnv
verifyLinkedModule env0 lm = foldM step env0 (lmBindings lm)
  where
    qual b = lmName lm ++ "." ++ ohbName b
    step env b = case ohbStatus b of
        OhsSkipped -> Right env
        OhsAssumed -> case ohbType b of
            Nothing -> Left (qual b ++ ": assumed binding missing type in .ohs")
            Just ty -> case extendAssumedInEnv env (qual b) ty (ohbReason b) of
                CheckPassed env' _ _ -> Right env'
                CheckFailed _ msg -> Left ("verification failed in " ++ lmName lm ++ ": " ++ msg)
                CheckScopeError msg -> Left ("scope error in " ++ lmName lm ++ ": " ++ msg)
        st -> case (ohbType b, ohbBody b) of
            (Just ty, Just expr) -> case checkAndExtendEnv env (qual b) st ty expr of
                CheckPassed env' _ _ -> Right env'
                CheckFailed _ msg -> Left ("verification failed in " ++ lmName lm ++ ": " ++ msg)
                CheckScopeError msg -> Left ("scope error in " ++ lmName lm ++ ": " ++ msg)
            _ -> Left (qual b ++ ": verified binding missing type or body in .ohs")

{- | Validate the merged signature and independently verify every upstream
@.ohs@ module into one 'CheckedEnv', never trusting 'ohsKernelChecked'.
-}
verifyLinkedUpstreams :: Bool -> Bool -> Bool -> LinkedOhs -> Either String CheckedEnv
verifyLinkedUpstreams keepBodies evalEnabled trackAssumptions linked =
    verifyUpstreamModules keepBodies evalEnabled trackAssumptions (loSig linked) (loUpstreams linked)

{- | Validate a signature and independently verify the given upstream modules
into one 'CheckedEnv'. The signature must extend the signature of the modules.
-}
verifyUpstreamModules :: Bool -> Bool -> Bool -> Sig -> [LinkedModule] -> Either String CheckedEnv
verifyUpstreamModules keepBodies evalEnabled trackAssumptions sig ups = do
    -- Keep bodies for cross-module closure when evalEnabled is set, but defer
    -- closed-term evaluation until target-module checking.
    env0 <- initCheckedEnv (keepBodies || evalEnabled) False trackAssumptions sig
    envUp <- foldM verifyLinkedModule env0 ups
    Right (setCheckedEnvEval evalEnabled envUp)

{- | Link and independently verify all upstream @.ohs@ modules and the target
@.ohs@ module from scratch into one combined 'CheckedEnv'.
-}
checkLinkedOhs :: Bool -> Bool -> Bool -> [OhsModule] -> OhsModule -> Either String (LinkedOhs, CheckedEnv)
checkLinkedOhs keepBodies evalEnabled trackAssumptions ups target = do
    linked <- linkOhsModules ups target
    envUp <- verifyLinkedUpstreams keepBodies evalEnabled trackAssumptions linked
    envFinal <- verifyLinkedModule envUp (loTarget linked)
    Right (linked, envFinal)

-- ---------------------------------------------------------------------------
-- Search-path auto-discovery (-I / -i)
-- ---------------------------------------------------------------------------

{- Note [Search-path .ohs discovery]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Callers can pass repeatable @-I DIR@ or @-i DIR@ search directories alongside
explicit @--dep FILE.ohs@ arguments. Discovery resolves the transitive
@ohsImportModules@ graph before linking:

1. Explicit @--dep@ files are loaded first and indexed by 'stModuleName' from
   'inspectOhsBytes'. Duplicate identical paths are ignored; two distinct
   explicit files with the same module name fail. Explicit @--dep@ entries take
   precedence over search directories, so a module supplied via @--dep@ is not
   loaded a second time from @-I@/@-i@.
2. Each remaining imported module @M@ is searched across every deduplicated
   search directory under both @DIR/M.ohs@ and @DIR/M-with-slashes.ohs@ (for
   example @Foo.Bar@ checks both @DIR/Foo.Bar.ohs@ and @DIR/Foo/Bar.ohs@). All
   directories are checked so duplicate copies across search paths fail cleanly
   as ambiguous instead of shadowing silently.
3. Discovery inspects each header with 'inspectOhsBytes' to verify
   @stModuleName == M@ and to walk @stImportModules@ with an explicit cycle
   stack (seeded with the target module name when present), catching cycles,
   missing dependencies, and module-name mismatches before full decoding.
4. Decoded modules are returned in post-order topological order (dependencies
   before dependents), ready for 'linkOhsModules' or 'linkUpstreamOhs'.
-}

-- | Remove trailing path separators while preserving @"/"@.
trimTrailingSlashes :: FilePath -> FilePath
trimTrailingSlashes p =
    case reverse (dropWhile (== '/') (reverse p)) of
        "" | not (null p) -> "/"
        trimmed -> trimmed

-- | Join a search directory and a relative file path.
joinSearchPath :: FilePath -> FilePath -> FilePath
joinSearchPath "" rel = rel
joinSearchPath "/" rel = '/' : rel
joinSearchPath dir rel = dir ++ "/" ++ rel

-- | Keep the first occurrence of each element in order.
dedupOrd :: (Ord a) => [a] -> [a]
dedupOrd = go Set.empty
  where
    go _ [] = []
    go seen (x : xs)
        | x `Set.member` seen = go seen xs
        | otherwise = x : go (Set.insert x seen) xs

-- | Check that a module name contains no path separators or empty segments.
validModuleName :: ModuleName -> Bool
validModuleName [] = False
validModuleName (c0 : rest) = c0 /= '.' && go c0 rest
  where
    go prev [] = prev /= '.' && prev /= '/' && prev /= '\\'
    go prev (c : cs)
        | prev == '/' || prev == '\\' = False
        | prev == '.' && c == '.' = False
        | otherwise = go c cs

{- | Compute candidate @.ohs@ file paths for @modName@ across @searchDirs@.
Each directory checks both @<Mod.Name>.ohs@ and @<Mod/Name>.ohs@ (deduplicated
when @modName@ contains no dots).
-}
ohsCandidatePaths :: [FilePath] -> ModuleName -> [FilePath]
ohsCandidatePaths searchDirs modName =
    let dirs = dedupOrd (map trimTrailingSlashes searchDirs)
        dotted = modName ++ ".ohs"
        slashed = map (\c -> if c == '.' then '/' else c) modName ++ ".ohs"
        rels = if dotted == slashed then [dotted] else [dotted, slashed]
     in dedupOrd [joinSearchPath d r | d <- dirs, r <- rels]

-- | Read a candidate file if present; return 'Right Nothing' if absent or a directory.
tryReadCandidate :: FilePath -> IO (Either String (Maybe LBS.ByteString))
tryReadCandidate path = do
    res <- tryIOError (BS.readFile path)
    case res of
        Right bs -> pure (Right (Just (LBS.fromStrict bs)))
        Left err
            | isDoesNotExistError err || ioeGetErrorType err == InappropriateType ->
                pure (Right Nothing)
            | otherwise ->
                pure (Left ("cannot read .ohs file " ++ path ++ ": " ++ show err))

data DiscoverState = DiscoverState
    { dsVisited :: !(Set.Set ModuleName)
    , dsOrderRev :: ![OhsModule]
    }

{- | Resolve explicit @--dep@ artifacts and transitive @ohsImportModules@ using
a caller-supplied file reader, returning upstreams in topological order.
See Note [Search-path .ohs discovery].
-}
discoverOhsWith ::
    (Monad m) =>
    (FilePath -> m (Either String (Maybe LBS.ByteString))) ->
    [FilePath] ->
    [FilePath] ->
    Maybe OhsModule ->
    m (Either String [OhsModule])
discoverOhsWith tryRead searchDirs depPaths mTarget = do
    expRes <- loadExplicit Set.empty Map.empty [] depPaths
    case expRes of
        Left err -> pure (Left err)
        Right (expMap, expOrder) ->
            case mTarget of
                Just t
                    | Map.member (ohsModuleName t) expMap ->
                        pure (Left ("duplicate module name in link set: " ++ ohsModuleName t))
                _ -> do
                    let initVisiting = maybe [] (\t -> [ohsModuleName t]) mTarget
                        initState = DiscoverState Set.empty []
                    rExp <- visitList expMap "--dep" initVisiting expOrder initState
                    case rExp of
                        Left err -> pure (Left err)
                        Right stExp -> case mTarget of
                            Nothing -> pure (Right (reverse (dsOrderRev stExp)))
                            Just target -> do
                                rTgt <- visitList expMap (ohsModuleName target) initVisiting (ohsImportModules target) stExp
                                pure (fmap (reverse . dsOrderRev) rTgt)
  where
    loadExplicit _ expMap orderRev [] = pure (Right (expMap, reverse orderRev))
    loadExplicit seenPaths expMap orderRev (p : ps)
        | p `Set.member` seenPaths = loadExplicit seenPaths expMap orderRev ps
        | otherwise = do
            mBytes <- tryRead p
            case mBytes of
                Left err -> pure (Left err)
                Right Nothing -> pure (Left ("missing --dep .ohs file: " ++ p))
                Right (Just lbs) -> case inspectOhsBytes lbs of
                    Left err -> pure (Left ("invalid --dep .ohs (" ++ p ++ "): " ++ err))
                    Right st ->
                        let mName = stModuleName st
                         in case Map.lookup mName expMap of
                                Just (prevPath, _, _) ->
                                    pure (Left ("duplicate --dep module " ++ mName ++ ": " ++ prevPath ++ " and " ++ p))
                                Nothing ->
                                    loadExplicit
                                        (Set.insert p seenPaths)
                                        (Map.insert mName (p, lbs, st) expMap)
                                        (mName : orderRev)
                                        ps

    collectMatches [] = pure (Right [])
    collectMatches (p : ps) = do
        r <- tryRead p
        case r of
            Left err -> pure (Left err)
            Right Nothing -> collectMatches ps
            Right (Just lbs) -> do
                rest <- collectMatches ps
                pure (fmap ((p, lbs) :) rest)

    resolveMod expMap reqMod modName = case Map.lookup modName expMap of
        Just found -> pure (Right found)
        Nothing -> do
            let cands = ohsCandidatePaths searchDirs modName
            matchesRes <- collectMatches cands
            case matchesRes of
                Left err -> pure (Left err)
                Right [] ->
                    let dirHint =
                            if null searchDirs
                                then ""
                                else "; searched: " ++ intercalate ", " (dedupOrd (map trimTrailingSlashes searchDirs))
                     in pure
                            ( Left
                                ( "missing imported .ohs dependency: "
                                    ++ modName
                                    ++ " (required by "
                                    ++ reqMod
                                    ++ ")"
                                    ++ dirHint
                                )
                            )
                Right [(path, lbs)] -> case inspectOhsBytes lbs of
                    Left err -> pure (Left ("invalid .ohs (" ++ path ++ "): " ++ err))
                    Right stats
                        | stModuleName stats /= modName ->
                            pure
                                ( Left
                                    ( "module name mismatch in "
                                        ++ path
                                        ++ ": expected "
                                        ++ modName
                                        ++ ", found "
                                        ++ stModuleName stats
                                    )
                                )
                        | otherwise -> pure (Right (path, lbs, stats))
                Right many ->
                    pure
                        ( Left
                            ( "ambiguous .ohs dependency for "
                                ++ modName
                                ++ " (required by "
                                ++ reqMod
                                ++ "): "
                                ++ intercalate ", " (map fst many)
                            )
                        )

    visitList _ _ _ [] st = pure (Right st)
    visitList expMap reqMod visiting (m : ms) st = do
        r <- visitMod expMap reqMod visiting m st
        case r of
            Left err -> pure (Left err)
            Right st' -> visitList expMap reqMod visiting ms st'

    visitMod expMap reqMod visiting modName st
        | modName `elem` visiting =
            let cyc = modName : reverse (takeWhile (/= modName) visiting) ++ [modName]
             in pure (Left ("cyclic .ohs dependency: " ++ intercalate " -> " cyc))
        | modName `Set.member` dsVisited st =
            pure (Right st)
        | not (validModuleName modName) =
            pure (Left ("invalid imported module name: " ++ show modName ++ " (required by " ++ reqMod ++ ")"))
        | otherwise = do
            resolved <- resolveMod expMap reqMod modName
            case resolved of
                Left err -> pure (Left err)
                Right (path, lbs, stats) -> do
                    rDeps <- visitList expMap modName (modName : visiting) (stImportModules stats) st
                    case rDeps of
                        Left err -> pure (Left err)
                        Right stDeps -> case decodeOhs lbs of
                            Left err -> pure (Left ("invalid .ohs (" ++ path ++ "): " ++ err))
                            Right decoded ->
                                pure
                                    ( Right
                                        DiscoverState
                                            { dsVisited = Set.insert modName (dsVisited stDeps)
                                            , dsOrderRev = decoded : dsOrderRev stDeps
                                            }
                                    )

{- | Discover and load all upstream @.ohs@ dependencies for a target module
from explicit @--dep@ paths and @-I@/@-i@ search directories, returning them in
topological order. See Note [Search-path .ohs discovery].
-}
discoverOhsDeps :: [FilePath] -> [FilePath] -> OhsModule -> IO (Either String [OhsModule])
discoverOhsDeps searchDirs depPaths target =
    discoverOhsWith tryReadCandidate searchDirs depPaths (Just target)

{- | Discover and load explicit @--dep@ root artifacts together with their
transitive @ohsImportModules@ dependencies from @-I@/@-i@ search directories,
returning them in topological order. Returns @Right []@ when @depPaths@ is
empty. See Note [Search-path .ohs discovery].
-}
discoverOhsUpstreamRoots :: [FilePath] -> [FilePath] -> IO (Either String [OhsModule])
discoverOhsUpstreamRoots _ [] = pure (Right [])
discoverOhsUpstreamRoots searchDirs depPaths =
    discoverOhsWith tryReadCandidate searchDirs depPaths Nothing

-- ---------------------------------------------------------------------------
-- Standalone closed .ohs bundling and --entry tree-shaking
-- ---------------------------------------------------------------------------

{- Note [Standalone closed .ohs bundling and tree-shaking]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A linked multi-module closure ('LinkedOhs') can be compacted into one closed
@.ohs@ module with zero format changes: @ohsImportModules = []@,
@ohsGlobalImports = []@, and only 'DeclDef' entries in 'ohsDecls'.

1. Verification boundary. 'bundleLinkedOhs' is a pure compaction over a
   'LinkedOhs'. The CLI driver (@dhcore-check --bundle@) must verify every
   upstream and target binding with the kernel first and abort on any failure
   before writing the bundle. Even when written with @ohsKernelChecked = True@,
   downstream checkers still re-verify every binding from scratch.
2. Entry selection and reachability. When @entries@ is empty, every non-skipped
   binding and every declaration in 'loSig' survives. When @entries@ is
   non-empty, each entry matches one binding of 'loTarget' (by plain 'ohbName'
   or qualified @TargetMod.name@) and fails on unknown or 'OhsSkipped' entries.
   A backward worklist follows free de Bruijn references across the combined
   telescope via 'traverseVarsTy' and 'traverseVarsExpr'. Both @SlotVal@ and
   @SlotEq@ levels of an 'OhsTransparent' binding map to that binding, so any
   reachable transparent binding keeps both slots and replays its equation in
   'CheckedEnv'. Reachable declarations close transitively under 'declRefs'
   from 'tyRefs' and 'exprRefs' of surviving bindings.
3. Soundness and naming. Surviving 'OhsAssumed' bindings stay 'OhsAssumed' so
   re-checking the standalone bundle preserves @[assumes: ...]@ reporting.
   Surviving bindings keep their original canonical 'ohbKey'; upstream binding
   display names qualify with their owning module (@Mod.name@) while target
   bindings keep their plain 'ohbName' so @dhcore-comb --entry@ and
   @dhcore-check@ see the expected entry names without collisions.
4. Compaction. Surviving bindings re-index into the compacted telescope via
   'traverseVarsTy' / 'traverseVarsExpr' (failing cleanly on any unmapped
   level), surviving declarations keep their original 'loSig' order (preserving
   declaration-order signature validation), and 'stampOhsAbiHashes' stamps
   canonical per-item ABI hashes.
-}

data FlatBind = FlatBind
    { fbId :: !Int
    , fbIsTarget :: !Bool
    , fbModName :: !ModuleName
    , fbBind :: !OhsBinding
    , fbBaseLvl :: !Int
    , fbWidth :: !Int
    }

{- | Compact a linked multi-module @.ohs@ closure into one standalone closed
@.ohs@ module. When @entries@ is empty, bundles the full linked closure;
when non-empty, tree-shakes bindings and declarations to the backward
transitive closure of the named target-module entries.
See Note [Standalone closed .ohs bundling and tree-shaking].
-}
bundleLinkedOhs :: Bool -> [String] -> LinkedOhs -> Either String OhsModule
bundleLinkedOhs kernelChecked entries linked = do
    let target = loTarget linked
        targetMod = lmName target
        (flatBinds, lvlToBind) = flattenLinked linked
        fbArr = IntMap.fromList [(fbId fb, fb) | fb <- flatBinds]
    keepBindIds <-
        if null entries
            then
                Right
                    ( IntSet.fromList
                        [ fbId fb
                        | fb <- flatBinds
                        , ohbStatus (fbBind fb) /= OhsSkipped
                        ]
                    )
            else do
                seeds <- resolveEntrySeeds targetMod flatBinds entries
                closeReachableBinds fbArr lvlToBind seeds
    let keptFbs = [fb | fb <- flatBinds, fbId fb `IntSet.member` keepBindIds]
    compactedBinds <- compactBindings keptFbs
    let sig = loSig linked
        sigLen = length sig
        sigArr = IntMap.fromList (zip [0 :: Int ..] sig)
        declKeys = loDeclKeys linked
        usedDeclSet =
            if null entries
                then IntSet.fromList [0 .. sigLen - 1]
                else
                    let seedDecls =
                            IntSet.unions
                                [ IntSet.union
                                    (maybe IntSet.empty tyRefs (ohbType b))
                                    (maybe IntSet.empty exprRefs (ohbBody b))
                                | b <- compactedBinds
                                ]
                     in closeDeclRefs sigLen sigArr IntSet.empty (IntSet.toList seedDecls)
        keptDeclIndices = [i | i <- [0 .. sigLen - 1], i `IntSet.member` usedDeclSet]
        declToPacked = IntMap.fromList (zip keptDeclIndices [0 :: Int ..])
    packedDecls <-
        mapM
            ( \oldIdx -> do
                dk <- case IntMap.lookup oldIdx declKeys of
                    Just k -> Right k
                    Nothing -> Left ("bundleLinkedOhs: missing DeclKey for declaration index " ++ show oldIdx)
                d' <- remapDecl declToPacked (sigArr IntMap.! oldIdx)
                Right (DeclDef dk d' zeroFingerprint)
            )
            keptDeclIndices
    packedBinds <- mapM (remapBinding declToPacked) compactedBinds
    stampOhsAbiHashes
        OhsModule
            { ohsFileVersion = ohsVersion
            , ohsTargetWidth = loTargetWidth linked
            , ohsModuleName = targetMod
            , ohsOptLevel = lmOptLevel target
            , ohsSafeMode = lmSafeMode target
            , ohsImportModules = []
            , ohsDecls = packedDecls
            , ohsGlobalImports = []
            , ohsBindings = packedBinds
            , ohsKernelChecked = kernelChecked
            }
  where
    flattenLinked lo =
        let taggedMods = [(False, lm) | lm <- loUpstreams lo] ++ [(True, loTarget lo)]
            stepMod acc (isTgt, lm) =
                foldl (stepBind isTgt (lmName lm)) acc (lmBindings lm)
            stepBind isTgt modName (!bid, !baseLvl, !lmap, accRev) b =
                let !w = bindingSlotWidth (ohbStatus b)
                    fb = FlatBind bid isTgt modName b baseLvl w
                    lmap' = case w of
                        0 -> lmap
                        1 -> IntMap.insert baseLvl bid lmap
                        _ -> IntMap.insert (baseLvl + 1) bid (IntMap.insert baseLvl bid lmap)
                 in (bid + 1, baseLvl + w, lmap', fb : accRev)
            (_, _, finalMap, revFbs) = foldl stepMod (0, 0, IntMap.empty, []) taggedMods
         in (reverse revFbs, finalMap)

    resolveEntrySeeds targetMod flatBinds reqEntries =
        let targetBinds = filter fbIsTarget flatBinds
            matchOne entryName =
                let matches =
                        [ fb
                        | fb <- targetBinds
                        , let plain = ohbName (fbBind fb)
                              qual = targetMod ++ "." ++ plain
                        , entryName == plain || entryName == qual
                        ]
                 in case matches of
                        [] -> Left ("unknown --entry binding in " ++ targetMod ++ ": " ++ entryName)
                        [fb] -> case ohbStatus (fbBind fb) of
                            OhsSkipped ->
                                Left
                                    ( "cannot bundle skipped --entry binding "
                                        ++ targetMod
                                        ++ "."
                                        ++ ohbName (fbBind fb)
                                        ++ ": "
                                        ++ ohbReason (fbBind fb)
                                    )
                            _ -> Right (fbId fb)
                        _ -> Left ("ambiguous --entry binding in " ++ targetMod ++ ": " ++ entryName)
         in mapM matchOne reqEntries

    collectFreeLevels baseLvl b =
        let visit c v =
                let vi = natToInt v
                 in if vi >= c && vi < c + baseLvl
                        then CollectIntSet (IntSet.insert (baseLvl - 1 - (vi - c)))
                        else CollectIntSet id
            tyLvls = maybe IntSet.empty (\t -> runCollectIntSet (traverseVarsTy visit 0 t) IntSet.empty) (ohbType b)
            bodyLvls = maybe IntSet.empty (\e -> runCollectIntSet (traverseVarsExpr visit 0 e) IntSet.empty) (ohbBody b)
         in IntSet.union tyLvls bodyLvls

    closeReachableBinds fbArr lvlToBind = go IntSet.empty
      where
        go seen [] = Right seen
        go seen (bid : rest)
            | bid `IntSet.member` seen = go seen rest
            | otherwise = case IntMap.lookup bid fbArr of
                Nothing -> Left ("internal bundling error: unknown binding id " ++ show bid)
                Just fb
                    | ohbStatus (fbBind fb) == OhsSkipped -> go seen rest
                    | otherwise -> do
                        let lvls = IntSet.toList (collectFreeLevels (fbBaseLvl fb) (fbBind fb))
                        deps <-
                            mapM
                                ( \lvl -> case IntMap.lookup lvl lvlToBind of
                                    Just depBid -> Right depBid
                                    Nothing -> Left ("internal bundling error: unmapped telescope level " ++ show lvl)
                                )
                                lvls
                        go (IntSet.insert bid seen) (deps ++ rest)

    compactBindings keptFbs = do
        (_, _, revBinds) <- foldM step (0, IntMap.empty, []) keptFbs
        Right (reverse revBinds)
      where
        step (!newTotal, !oldToNew, accRev) fb = do
            let b = fbBind fb
                oldBase = fbBaseLvl fb
                w = fbWidth fb
                varMap c x =
                    let xi = natToInt x
                     in if xi < c
                            then Right (toNat xi)
                            else
                                let rel = xi - c
                                 in if rel < oldBase
                                        then
                                            let oldLvl = oldBase - 1 - rel
                                             in case IntMap.lookup oldLvl oldToNew of
                                                    Just newLvl -> Right (toNat (c + (newTotal - 1 - newLvl)))
                                                    Nothing ->
                                                        Left
                                                            ( "internal bundling error: missing compacted level "
                                                                ++ show oldLvl
                                                                ++ " in "
                                                                ++ fbModName fb
                                                                ++ "."
                                                                ++ ohbName b
                                                            )
                                        else Right (toNat (c + newTotal + (rel - oldBase)))
            ty' <- traverse (traverseVarsTy varMap 0) (ohbType b)
            body' <- traverse (traverseVarsExpr varMap 0) (ohbBody b)
            let origMod = globalKeyModule (ohbKey b)
                newName =
                    if fbIsTarget fb
                        then ohbName b
                        else
                            if (origMod ++ ".") `isPrefixOf` ohbName b
                                then ohbName b
                                else origMod ++ "." ++ ohbName b
                b' =
                    b
                        { ohbName = newName
                        , ohbType = ty'
                        , ohbBody = body'
                        , ohbValAbiHash = zeroFingerprint
                        , ohbEqAbiHash = Nothing
                        }
                oldToNew' = case w of
                    0 -> oldToNew
                    1 -> IntMap.insert oldBase newTotal oldToNew
                    _ ->
                        IntMap.insert
                            (oldBase + 1)
                            (newTotal + 1)
                            (IntMap.insert oldBase newTotal oldToNew)
            Right (newTotal + w, oldToNew', b' : accRev)

    closeDeclRefs _ _ seen [] = seen
    closeDeclRefs sigLen sigArr seen (i : rest)
        | i `IntSet.member` seen || i < 0 || i >= sigLen = closeDeclRefs sigLen sigArr seen rest
        | otherwise =
            let refs = IntSet.toList (declRefs (sigArr IntMap.! i))
             in closeDeclRefs sigLen sigArr (IntSet.insert i seen) (refs ++ rest)
