{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | GHC-free multi-module @.ohs@ linking and independent verification.

This module links a topological list of upstream @.ohs@ artifacts together
with a target @.ohs@ module without any @-package ghc@ dependency:

1. Merges all module signatures ('Sig') into one combined signature, building
   an injective declaration-index map per module and remapping all declaration
   references across 'Decl', 'Kind', 'Ty', 'Co', 'RCo', 'RArg', and 'Expr'.
2. Re-indexes de Bruijn variables in every binding so upstream bindings sit at
   the base of one shared 'CheckedEnv' telescope in dependency order.
3. Independently verifies every upstream @.ohs@ artifact from scratch into
   'CheckedEnv', never trusting the advisory 'ohsKernelChecked' flag on disk.

Each import must match the fingerprint of the linked upstream module (see
Note [Pinned .ohs imports] in "DHCoreHost.OHS"). @dhcore-export@,
@dhcore-check@ and @dhcore-comb@ share this check through 'linkOneModule'.

See Note [Multi-module .ohs signature merging] and
Note [Multi-module de Bruijn telescope re-indexing].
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
    linkUpstreamOhs,
    linkOhsModules,
    verifyLinkedUpstreams,
    verifyUpstreamModules,
    checkLinkedOhs,
) where

import Control.Monad (foldM, unless)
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
    OhsBinding (..),
    OhsImport (..),
    OhsModule (..),
    OhsStatus (..),
    ohsFingerprint,
 )
import DHCoreHost.Traverse (
    declRefs,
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
 )
import Data.Graph (SCC (..), stronglyConnComp)
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.List (permutations)
import qualified Data.Map.Strict as Map
import Data.Nat.Dependent (Nat, natToInt)
import Data.Word (Word8)
import GHC.Fingerprint (Fingerprint)

{- Note [Multi-module .ohs signature merging]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following the decoupled binary-artifact architecture of Lean4Lean (Carneiro
2024, arXiv:2403.14064) and MetaCoq's global-environment checking (Sozeau et
al. 2020, POPL; DOI: 10.1145/3371076), each @.ohs@ file carries its own
0-indexed 'Sig' of anonymous 'Decl' values (following Pico's nominal
signatures; Eisenberg 2016, Ch. 5). In the kernel ("DHCore.Dep.Typing"),
datatypes, newtypes, and type families are nominal by their 'Sig' index. When
downstream module @B@ calls an upstream binding from module @A@, every shared
datatype in @B@ must map to the exact same declaration index in the combined
signature as in @A@. At the same time, two distinct datatypes with the same
structural shape (for example @Bool@ and a local two-constructor enumeration)
must never collide within the same module.

We preserve both invariants with two rules:

1. Exact import-prefix match. When module @M@ has non-empty 'ohsImports', we
   compute the linked signature @impSig@ of its declared imports in import
   order. If @ohsSig M@ starts with @impSig@ verbatim (which @dhcore-export
   --dep@ always guarantees), indices @0 .. length impSig - 1@ map directly to
   the corresponding merged indices of those imported modules. Because this
   prefix mapping is injective and verified against the merged signature, even
   structurally identical imported datatypes retain distinct indices.
2. Injective SCC-by-SCC structural matching. Any remaining declarations in @M@
   (or all declarations when @M@ has no matching prefix) are grouped into
   strongly connected components in topological dependency order. Each SCC is
   matched against unused indices in the merged signature so that:
     * self-recursive and mutually recursive declarations match modulo their
       internal index renaming;
     * the per-module map @oldDeclIdx -> mergedDeclIdx@ is always injective,
       preventing local structural twins from colliding with imported
       declarations;
     * unmatched declarations receive fresh indices at the end of the merged
       signature.
-}

{- Note [Multi-module de Bruijn telescope re-indexing]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each binding in an @.ohs@ module extends 'CheckedEnv' by a fixed number of de
Bruijn slots ('bindingSlotWidth'):

  * 'OhsSkipped'     -> 0 slots
  * 'OhsAssumed'     -> 1 slot  (@ETerm a@)
  * 'OhsVerified'    -> 1 slot  (@ETerm a@)
  * 'OhsTransparent' -> 2 slots (@ERet a@ followed by @ECoer (TVar 0) ...@)

When module @M@ is exported with @ohsImports = [U_1, ..., U_r]@, its bindings
expect a base telescope of width @expectedBase = sum (width U_p)@ formed by
placing @U_1, ..., U_r@ at the bottom in that order. When linking a module
graph (including chains, diamond dependencies, or reordered independent
@--dep@ arguments), each upstream module @U_p@ occupies some actual level range
@[baseLevel U_p .. baseLevel U_p + width U_p - 1]@ in the combined telescope of
current depth @currentTotal@.

For a binding in @M@ after @localSlots@ local slots, at binder depth @c@:

  * @x < c + localSlots@ refers to a local binder or an earlier binding of @M@
    and stays unchanged.
  * @c + localSlots <= x < c + localSlots + expectedBase@ refers to an upstream
    slot at expected level @expLvl = expectedBase - 1 - (x - c - localSlots)@,
    which maps to @actualLvl = levelMap ! expLvl@ and re-indexes to
    @c + (currentTotal + localSlots - 1 - actualLvl)@.
  * @x >= c + localSlots + expectedBase@ is out of scope and shifts by
    @currentTotal@ so it remains strictly out of scope for the kernel to reject.
-}

-- | One remapped module ready for replay in a combined 'CheckedEnv'.
data LinkedModule = LinkedModule
    { lmName :: !String
    , lmOptLevel :: !Word8
    , lmSafeMode :: !String
    , lmImports :: ![String]
    , lmDeclMap :: !(IntMap.IntMap Int)
    , lmBaseLevel :: !Int
    , lmSlotWidth :: !Int
    , lmBindings :: ![OhsBinding]
    }
    deriving (Eq, Show)

-- | Result of linking upstream @.ohs@ modules together with a target @.ohs@ module.
data LinkedOhs = LinkedOhs
    { loSig :: !Sig
    , loUpstreams :: ![LinkedModule]
    , loTarget :: !LinkedModule
    }
    deriving (Eq, Show)

-- | Result of linking upstream @.ohs@ modules alone for exporter seeding.
data LinkedUpstream = LinkedUpstream
    { luSig :: !Sig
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
-- Signature merging and module-graph linking
-- ---------------------------------------------------------------------------

data PlacedMod = PlacedMod
    { pmOrig :: !OhsModule
    , pmFingerprint :: Fingerprint
    -- ^ Lazy: only a module that another module imports needs it.
    , pmDeclMap :: !(IntMap.IntMap Int)
    , pmBaseLevel :: !Int
    , pmSlotWidth :: !Int
    }

data LinkState = LinkState
    { lsDecls :: !(IntMap.IntMap Decl)
    , lsNextDecl :: !Int
    , lsTotalSlots :: !Int
    , lsPlaced :: !(Map.Map String PlacedMod)
    , lsLinkedRev :: ![LinkedModule]
    }

emptyLinkState :: LinkState
emptyLinkState = LinkState IntMap.empty 0 0 Map.empty []

validateOhsBindings :: String -> [OhsBinding] -> Either String ()
validateOhsBindings modName = mapM_ checkOne
  where
    checkOne b = case ohbStatus b of
        OhsSkipped -> Right ()
        OhsAssumed -> case ohbType b of
            Just _ -> Right ()
            Nothing -> Left (modName ++ "." ++ ohbName b ++ ": assumed binding missing type in .ohs")
        OhsVerified -> case (ohbType b, ohbBody b) of
            (Just _, Just _) -> Right ()
            _ -> Left (modName ++ "." ++ ohbName b ++ ": verified binding missing type or body in .ohs")
        OhsTransparent -> case (ohbType b, ohbBody b) of
            (Just _, Just _) -> Right ()
            _ -> Left (modName ++ "." ++ ohbName b ++ ": transparent binding missing type or body in .ohs")

{- | Compute a verified prefix declaration map when @m@'s signature starts with
the linked signature of its declared 'ohsImports'.
-}
computePrefixMap :: LinkState -> OhsModule -> Maybe (IntMap.IntMap Int)
computePrefixMap st m
    | null (ohsImports m) = Nothing
    | otherwise = do
        impPlaced <- mapM ((`Map.lookup` lsPlaced st) . oiModule) (ohsImports m)
        Right impSt <- Just (foldM linkOneModule emptyLinkState (map pmOrig impPlaced))
        let impLen = lsNextDecl impSt
            impSig = [lsDecls impSt IntMap.! k | k <- [0 .. impLen - 1]]
        if length (ohsSig m) < impLen || take impLen (ohsSig m) /= impSig
            then Nothing
            else do
                let rawPairs =
                        [ (impIdx, actualIdx)
                        | impLm <- reverse (lsLinkedRev impSt)
                        , Just placed <- [Map.lookup (lmName impLm) (lsPlaced st)]
                        , (origIdx, impIdx) <- IntMap.toList (lmDeclMap impLm)
                        , Just actualIdx <- [IntMap.lookup origIdx (pmDeclMap placed)]
                        ]
                    candMap = IntMap.fromList rawPairs
                    targets = IntSet.fromList (IntMap.elems candMap)
                    consistent =
                        IntMap.size candMap == impLen
                            && IntSet.size targets == impLen
                            && all
                                ( \(k, d) ->
                                    case IntMap.lookup k candMap >>= (`IntMap.lookup` lsDecls st) of
                                        Just existing -> remapDecl candMap d == Right existing
                                        Nothing -> False
                                )
                                (zip [0 ..] impSig)
                if consistent then Just candMap else Nothing

{- | Merge one module's signature into the combined signature, returning an
injective map from local declaration indices to merged indices.
-}
mergeSig ::
    IntMap.IntMap Decl ->
    Int ->
    Maybe (IntMap.IntMap Int) ->
    Sig ->
    Either String (IntMap.IntMap Decl, Int, IntMap.IntMap Int)
mergeSig accDecls0 next0 mPrefix modSig = do
    let modLen = length modSig
        modArr = IntMap.fromList (zip [0 ..] modSig)
    -- Verify all internal declaration references stay within modSig.
    mapM_
        ( \(i, d) ->
            let bad = [r | r <- IntSet.toList (declRefs d), r < 0 || r >= modLen]
             in unless (null bad) $
                    Left ("declaration " ++ show i ++ " references out-of-bounds declaration(s): " ++ show bad)
        )
        (zip [0 ..] modSig)
    case (next0, mPrefix) of
        (0, Nothing) ->
            let idMap = IntMap.fromList [(i, i) | i <- [0 .. modLen - 1]]
             in Right (modArr, modLen, idMap)
        _ -> do
            let initMap = maybe IntMap.empty id mPrefix
                initUsed = IntSet.fromList (IntMap.elems initMap)
                remIdxs = [i | i <- [0 .. modLen - 1], not (IntMap.member i initMap)]
                remSet = IntSet.fromList remIdxs
                nodes =
                    [ (i, i, [r | r <- IntSet.toList (declRefs (modArr IntMap.! i)), r `IntSet.member` remSet])
                    | i <- remIdxs
                    ]
                sccs = stronglyConnComp nodes
            (decls1, next1, dm1, _) <- foldM (placeScc modArr) (accDecls0, next0, initMap, initUsed) sccs
            Right (decls1, next1, dm1)
  where
    placeScc modArr (decls, next, dm, used) scc = case scc of
        AcyclicSCC i -> placeSingle modArr (decls, next, dm, used) i
        CyclicSCC [i] -> placeSingle modArr (decls, next, dm, used) i
        CyclicSCC is -> placeMutual modArr (decls, next, dm, used) is

    placeSingle modArr (decls, next, dm, used) i =
        let d = modArr IntMap.! i
            matches j =
                not (j `IntSet.member` used)
                    && remapDecl (IntMap.insert i j dm) d == Right (decls IntMap.! j)
         in case filter matches [0 .. next - 1] of
                j : _ ->
                    Right (decls, next, IntMap.insert i j dm, IntSet.insert j used)
                [] -> do
                    let dm' = IntMap.insert i next dm
                    d' <- remapDecl dm' d
                    Right (IntMap.insert next d' decls, next + 1, dm', IntSet.insert next used)

    placeMutual modArr (decls, next, dm, used) is =
        let k = length is
            unusedIdxs = [j | j <- [0 .. next - 1], not (j `IntSet.member` used)]
            unusedSet = IntSet.fromList unusedIdxs
            existingSccs =
                [ js
                | CyclicSCC js <-
                    stronglyConnComp
                        [ (j, j, [r | r <- IntSet.toList (declRefs (decls IntMap.! j)), r `IntSet.member` unusedSet])
                        | j <- unusedIdxs
                        ]
                , length js == k
                ]
            candMappings =
                [ zip is perm
                | js <- existingSccs
                , perm <- if k <= 4 then permutations js else [js]
                ]
            matchesCand pairs =
                let dmCand = foldr (uncurry IntMap.insert) dm pairs
                 in all (\i -> remapDecl dmCand (modArr IntMap.! i) == Right (decls IntMap.! (dmCand IntMap.! i))) is
         in case filter matchesCand candMappings of
                pairs : _ ->
                    let dm' = foldr (uncurry IntMap.insert) dm pairs
                        used' = foldr (IntSet.insert . snd) used pairs
                     in Right (decls, next, dm', used')
                [] -> do
                    let pairs = zip is [next .. next + k - 1]
                        dm' = foldr (uncurry IntMap.insert) dm pairs
                        used' = foldr (IntSet.insert . snd) used pairs
                    remapped <- mapM (\i -> (,) (dm' IntMap.! i) <$> remapDecl dm' (modArr IntMap.! i)) is
                    let decls' = foldr (uncurry IntMap.insert) decls remapped
                    Right (decls', next + k, dm', used')

-- | Link one module into the accumulated link state.
linkOneModule :: LinkState -> OhsModule -> Either String LinkState
linkOneModule st m = do
    let name = ohsModuleName m
    unless (not (Map.member name (lsPlaced st))) $
        Left ("duplicate module name in link set: " ++ name)
    validateOhsBindings name (ohsBindings m)
    -- Verify every declared import is already present, unique and pinned to
    -- the placed module. See Note [Pinned .ohs imports] in "DHCoreHost.OHS".
    (expectedBase, levelMap) <- buildImportLevelMap name (lsPlaced st) (ohsImports m)
    let mPrefix = computePrefixMap st m
    (decls', next', declMap) <- mergeSig (lsDecls st) (lsNextDecl st) mPrefix (ohsSig m)
    let currentTotal = lsTotalSlots st
        stepBinding (localSlots, accRev) b = do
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
                    if expectedBase == currentTotal && all (\(k, v) -> k == v) (IntMap.toList levelMap)
                        then bDecl
                        else reindexBinding varMap bDecl
                !localSlots' = localSlots + bindingSlotWidth (ohbStatus bFinal)
            Right (localSlots', bFinal : accRev)
    (modWidth, bindsRev) <- foldM stepBinding (0, []) (ohsBindings m)
    let placed =
            PlacedMod
                { pmOrig = m
                , pmFingerprint = ohsFingerprint m
                , pmDeclMap = declMap
                , pmBaseLevel = currentTotal
                , pmSlotWidth = modWidth
                }
        lm =
            LinkedModule
                { lmName = name
                , lmOptLevel = ohsOptLevel m
                , lmSafeMode = ohsSafeMode m
                , lmImports = map oiModule (ohsImports m)
                , lmDeclMap = declMap
                , lmBaseLevel = currentTotal
                , lmSlotWidth = modWidth
                , lmBindings = reverse bindsRev
                }
    Right
        LinkState
            { lsDecls = decls'
            , lsNextDecl = next'
            , lsTotalSlots = currentTotal + modWidth
            , lsPlaced = Map.insert name placed (lsPlaced st)
            , lsLinkedRev = lm : lsLinkedRev st
            }

buildImportLevelMap ::
    String ->
    Map.Map String PlacedMod ->
    [OhsImport] ->
    Either String (Int, IntMap.IntMap Int)
buildImportLevelMap modName placed = go 0 IntMap.empty Map.empty
  where
    go !expOff !lmap _ [] = Right (expOff, lmap)
    go !expOff !lmap !seen (OhsImport imp pin : rest)
        | Map.member imp seen =
            Left ("duplicate import " ++ imp ++ " in module " ++ modName)
        | otherwise = case Map.lookup imp placed of
            Nothing ->
                Left ("missing imported .ohs dependency: " ++ imp ++ " (required by " ++ modName ++ ")")
            Just pm
                | pmFingerprint pm /= pin ->
                    Left
                        ( "fingerprint mismatch for import "
                            ++ imp
                            ++ " of "
                            ++ modName
                            ++ ": "
                            ++ modName
                            ++ " was exported against "
                            ++ show pin
                            ++ ", the linked "
                            ++ imp
                            ++ " has "
                            ++ show (pmFingerprint pm)
                        )
            Just pm ->
                let w = pmSlotWidth pm
                    base = pmBaseLevel pm
                    lmap' =
                        foldr
                            (\k acc -> IntMap.insert (expOff + k) (base + k) acc)
                            lmap
                            [0 .. w - 1]
                 in go (expOff + w) lmap' (Map.insert imp () seen) rest

linkStateSig :: LinkState -> Sig
linkStateSig st = [lsDecls st IntMap.! i | i <- [0 .. lsNextDecl st - 1]]

-- | Link a topological list of upstream @.ohs@ modules alone (for exporter seeding).
linkUpstreamOhs :: [OhsModule] -> Either String LinkedUpstream
linkUpstreamOhs ups = do
    st <- foldM linkOneModule emptyLinkState ups
    Right
        LinkedUpstream
            { luSig = linkStateSig st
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
                    , loUpstreams = reverse revUps
                    , loTarget = tMod
                    }
        [] -> Left "internal linking error: empty linked module list"

-- ---------------------------------------------------------------------------
-- Independent verification of linked .ohs modules (never trusting disk flags)
-- ---------------------------------------------------------------------------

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
