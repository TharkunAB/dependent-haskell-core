{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | One-point groups for a checked chain of opaque definitions.
module DHCoreHost.TierBatch (
    TierBatch (..),
    TierGroup (..),
    checkOpaqueTierBatch,
    verifyOpaqueTierBatch,
    formatTierBatch,
) where

import Control.Monad (unless, when)
import DHCore.Dep.Check (Checked (..), Stepped (..), checkClosed, stepPure)
import DHCore.Dep.Comb.Lambda (rtermToLam)
import DHCore.Dep.EraseThm.Runtime (RTerm)
import DHCore.Dep.EraseThm.Step (eraseTerm)
import DHCore.Dep.Hilbert.BetaSyntax (BetaTree, Bit, CertTier, decodeBetaBits (..), encodeBetaBits (..))
import DHCore.Dep.Hilbert.Substructural (ClosedP, MixedBatch (..), VarsBelowP (..), lowerOnePointBitsRoundTrip)
import DHCore.Dep.Hilbert.SubstructuralSyntax (
    classifyPTier,
    countFreeP,
    lowerPTermToOnePoint (..),
    lowerPTermToOnePointBits (..),
    ltermToPTerm,
 )
import DHCore.Dep.Linear.LambdaBeta (LambdaChain (..), checkLambdaChain)
import DHCore.Dep.Linear.LambdaStep (LambdaChainResult (..), preserveLambdaChainStep)
import DHCore.Dep.Linear.Tier (LambdaProjection, LambdaUsage, checkLambdaPortOne)
import DHCore.Dep.Linear.TypedUsage (MultOfTy (..), TypedUsageOk (..), checkTypedUsageClosed)
import DHCore.Dep.Linear.Usage (SubCtx (SCNil))
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Step (Star (..), StepsTo)
import DHCore.Dep.Syntax (Expr (..), Ty (..))
import DHCore.Dep.Typing (Entry (..), HasType, WfSig)
import DHCoreHost.BLC (BLCTerm (..), bitsToString, blcToPTerm, checkClosedBLC, rtermToBLC, tierToCertTier)
import Data.Decision (Dec (..))
import Data.Kind (Type)
import Data.List (nub)
import Data.Logic.Hilbert.Dependent (PTerm (..), Tier, substP (..))
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Nat.Dependent.Properties (eqNatMaybe)
import Data.Nat.Order.Dependent (decLT)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..), inspect)
import GHC.List (List)
import GHC.Tuple (Tuple2, Tuple3, Unit)

{- | Closed bitstream, source parameter positions, and links to an earlier worker.
Each call records the caller and worker positions for its checked One arguments.
Positions start at one and count only ordinary runtime lambda binders.
-}
data TierGroup = TierGroup
    { groupPart :: Tuple3 CertTier String Int
    , groupArity :: Int
    , groupOneParameters :: List Int
    , groupConnection :: Maybe (Tuple2 Int (List (List (Tuple2 Int Int))))
    }
    deriving (Eq, Show)

-- | Groups in definition order with the root group last.
newtype TierBatch = TierBatch {batchGroups :: List TierGroup}
    deriving (Eq, Show)

-- | Split an opaque closure and check agreement with the verified entry after substitution.
checkOpaqueTierBatch :: foreach (sig :: Sig) (e :: Expr) -> RTerm -> Either String TierBatch
checkOpaqueTierBatch sig e expected = case checkClosed sig e of
    Nothing -> Left "the opaque closure does not typecheck"
    Just (Checked wf _ ht) -> case checkTypedUsageClosed sig e ht of
        Nothing -> Left "the closed entry does not satisfy graded usage"
        Just usage -> do
            (checked, reconstructed) <- checkOpaqueChain sig [] e usage []
            let groups = map checkedTierGroup checked
            batch <- case checkLambdaChain usage of
                Just batch -> Right batch
                Nothing -> Left "typed opaque replay requires ordinary One/Many lambda bodies and Many lets"
            case replayOpaquePrefix sig e wf ht batch groups of
                Right (OpaquePrefix entry _ _ _) -> do
                    unless (eraseTerm entry == expected) $
                        Left "the opaque wrapper does not match the verified entry"
                    original <- rtermToBLC sig (eraseTerm e)
                    unless (original == reconstructed) $
                        Left "the groups do not reconstruct the closed entry"
                    unless (reachableGroupCount groups (length groups) == length groups) $
                        Left "the emitted chain contains a group unreachable from its root"
                    case checkMixedEndpoint sig entry checked of
                        Right (MixedEndpoint _) -> Right (TierBatch groups)
                        Left reason -> Left reason
                Left reason -> Left reason

-- | Recheck emitted bytes and connections against the exact verified entry.
verifyOpaqueTierBatch :: foreach (sig :: Sig) (e :: Expr) -> RTerm -> TierBatch -> Either String Unit
verifyOpaqueTierBatch sig e expected claimed = do
    canonical <- checkOpaqueTierBatch sig e expected
    unless (claimed == canonical) (Left "tier batch bits or connection differ from the checked entry")

-- | The typed entry reached by the closed prefix, with its empty usage budget.
type OpaquePrefix :: Sig -> Expr -> Ty -> Type
data OpaquePrefix sig e a where
    OpaquePrefix ::
        foreach (entry :: Expr) ->
        HasType sig [] entry a ->
        LambdaUsage True [] entry a [] ->
        StepsTo sig [] e entry ->
        OpaquePrefix sig e a

-- | Replay one typed Many-let step for each worker group before the entry.
replayOpaquePrefix ::
    foreach (sig :: Sig) (e :: Expr) ->
    WfSig sig ->
    HasType sig [] e a ->
    LambdaChain [] e a [] ->
    List TierGroup ->
    Either String (OpaquePrefix sig e a)
replayOpaquePrefix _ e _ typed (LambdaEntry entry) [_] =
    Right (OpaquePrefix e typed entry StarRefl)
replayOpaquePrefix sig e wf typed (LambdaLet rhs body use) (_ : group : groups) =
    case stepPure sig e of
        Just (Stepped next step) ->
            case preserveLambdaChainStep sig [] e wf typed (LambdaLet rhs body use) step of
                LambdaChainResult typed' shape' SCNil ->
                    case replayOpaquePrefix sig next wf typed' shape' (group : groups) of
                        Right (OpaquePrefix entry result usage rest) ->
                            Right (OpaquePrefix entry result usage (StarStep step rest))
                        Left reason -> Left reason
        Nothing -> Left "typed opaque replay expected a Many let step"
replayOpaquePrefix _ _ _ _ _ _ = Left "typed opaque replay differs from the checked group count"

-- | One closed part with the exact tree read from its emitted bit list.
type DecodedPart :: PTerm -> Type
data DecodedPart source where
    DecodedPart ::
        foreach (tier :: Tier) (tree :: BetaTree) (bits :: List Bit) ->
        ClosedP source ->
        lowerPTermToOnePoint tier source :~: Just tree ->
        lowerPTermToOnePointBits tier source :~: Just bits ->
        DecodedPart source

-- | Scope evidence for the pure term passed to one-point lowering.
checkVarsBelow :: foreach (depth :: Nat) (source :: PTerm) -> Maybe (VarsBelowP depth source)
checkVarsBelow depth (PVar x) = case decLT x depth of
    Yes lt -> Just (VBPVar lt)
    No _ -> Nothing
checkVarsBelow depth (PLam body) = VBPLam <$> checkVarsBelow (Succ depth) body
checkVarsBelow depth (PApp f a) = VBPApp <$> checkVarsBelow depth f <*> checkVarsBelow depth a

-- | Lower once, then check the actual emitted bits with the kernel decoder.
lowerDecodedPart :: foreach (source :: PTerm) (tier :: Tier) -> ClosedP source -> Either String (DecodedPart source)
lowerDecodedPart source tier closed =
    case inspect (lowerPTermToOnePoint tier) source of
        Reveal Nothing _ -> Left "a checked opaque group cannot be lowered in its classified tier"
        Reveal (Just tree) Refl -> case inspect encodeBetaBits tree of
            Reveal bits Refl -> case inspect decodeBetaBits bits of
                Reveal Nothing _ -> Left "the emitted group does not decode as a one-point tree"
                Reveal (Just decoded) decodedAs ->
                    case lowerOnePointBitsRoundTrip tier source tree bits Refl Refl of
                        Refl -> case decodedAs of
                            Refl -> Right (DecodedPart tier decoded bits closed Refl Refl)

-- | A group keeps its source term and scoped body until assembly is checked.
data CheckedGroup where
    CheckedGroup ::
        foreach (source :: PTerm) ->
        DecodedPart source ->
        TierGroup ->
        BLCTerm ->
        CheckedGroup

-- | Recover the externally reported metadata from a checked group.
checkedTierGroup :: CheckedGroup -> TierGroup
checkedTierGroup (CheckedGroup _ _ group _) = group

-- | Emit the ASCII data from the same bit list used by the typed decoder.
emitGroup ::
    foreach (source :: BLCTerm) ->
    BLCTerm ->
    Int ->
    List Int ->
    Maybe (Tuple2 Int (List (List (Tuple2 Int Int)))) ->
    Either String (Tuple2 CheckedGroup BLCTerm)
emitGroup source open arity ports connection = do
    checkClosedBLC source
    case inspect blcToPTerm source of
        Reveal term _ -> case checkVarsBelow Zero term of
            Nothing -> Left "the emitted group has a free variable"
            Just closed -> case lowerDecodedPart term (classifyPTier term) closed of
                Left reason -> Left reason
                Right (DecodedPart tier tree bits scope lower lowers) ->
                    let text = bitsToString bits
                        group = TierGroup (tierToCertTier tier, text, length text) arity ports connection
                     in Right (CheckedGroup term (DecodedPart tier tree bits scope lower lowers) group open, open)

-- | Check exact equality of pure source terms, including their variable indices.
samePTerm :: foreach (a :: PTerm) (b :: PTerm) -> Maybe (a :~: b)
samePTerm (PVar a) (PVar b) = case eqNatMaybe a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
samePTerm (PLam a) (PLam b) = case samePTerm a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
samePTerm (PApp f a) (PApp g b) = case (samePTerm f g, samePTerm a b) of
    (Just Refl, Just Refl) -> Just Refl
    _ -> Nothing
samePTerm _ _ = Nothing

-- | The assembled decoded application and its substituted source.
data BuiltMixedBatch where
    BuiltMixedBatch :: foreach (source :: PTerm) -> MixedBatch source decoded -> BuiltMixedBatch

{- Note [Linking checked opaque groups]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The verified source runs a sequence of nested Many lets. A decoded
caller instead receives its decoded predecessor as a lazy argument.
Do not identify the two application terms. MixedLet relates the
substituted source to a decoded application.

Each accepted group after the first reaches the immediately previous
group. Check that edge explicitly. Require its abstracted worker slot
to be the original slot at index zero. These checks avoid a substitution
claim about arbitrary compaction. Finally compare the substituted source
with the actual entry obtained from the typed let replay.
-}

-- | Build canonical pairs in group order and check each actual predecessor.
linkMixedGroups :: Int -> BuiltMixedBatch -> List CheckedGroup -> Either String BuiltMixedBatch
linkMixedGroups _ batch [] = Right batch
linkMixedGroups previousIndex (BuiltMixedBatch previous predecessor)
    (CheckedGroup (PLam body) (DecodedPart tier tree bits closed lower lowers) group open : groups) =
        case groupConnection group of
            Just (owner, _) | owner == previousIndex ->
                case samePTerm body (blcToPTerm open) of
                    Just Refl ->
                        linkMixedGroups
                            (previousIndex + 1)
                            ( BuiltMixedBatch
                                (substP Zero previous body)
                                (MixedLet tier body tree bits previous closed lower lowers predecessor)
                            )
                            groups
                    Nothing -> Left "the emitted caller does not abstract the original predecessor slot"
            _ -> Left "the emitted caller does not link to its immediate predecessor"
linkMixedGroups _ _ _ = Left "the emitted caller has no predecessor binder"

-- | The checked mixed application has the exact typed entry as its source.
type MixedEndpoint :: PTerm -> Type
data MixedEndpoint source where
    MixedEndpoint :: MixedBatch source decoded -> MixedEndpoint source

-- | Check the mixed application at the exact projection of the typed let endpoint.
checkMixedEndpoint ::
    foreach (sig :: Sig) (entry :: Expr) ->
    List CheckedGroup ->
    Either String (MixedEndpoint (LambdaProjection sig entry))
checkMixedEndpoint sig entry (CheckedGroup worker (DecodedPart tier tree bits closed lower lowers) group _ : groups) =
    case groupConnection group of
        Nothing -> case linkMixedGroups 1 (BuiltMixedBatch worker (MixedPart tier worker tree bits closed lower lowers)) groups of
            Left reason -> Left reason
            Right (BuiltMixedBatch source pair) ->
                case samePTerm source (ltermToPTerm (rtermToLam sig (eraseTerm entry))) of
                    Just Refl -> Right (MixedEndpoint pair)
                    Nothing -> Left "the assembled groups do not produce the typed let endpoint"
        Just _ -> Left "the first group links to another worker"
checkMixedEndpoint _ _ [] = Left "no groups to link"

-- | Replay the ordinary BLC let structure from the original scoped parts.
checkOpaqueChain ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    TypedUsageOk sig g e t d ->
    List CheckedGroup ->
    Either String (Tuple2 (List CheckedGroup) BLCTerm)
checkOpaqueChain sig g (ELet TMultMany a rhs rest) (TUOLet _ MOMany du db _ _) groups = do
    (part, rhsCode) <- checkGroup sig g rhs du (map checkedTierGroup groups)
    (checked, restCode) <- checkOpaqueChain sig (ETerm a : g) rest db (part : groups)
    Right (checked, BLApp (BLLam restCode) rhsCode)
checkOpaqueChain _ _ _ _ [] = Left "expected an opaque worker and an ordinary One caller"
checkOpaqueChain sig g e d groups = do
    (root, rootCode) <- checkGroup sig g e d (map checkedTierGroup groups)
    Right (reverse (root : groups), rootCode)

-- | Check a closed leaf or a caller that transfers distinct One ports to a single captured worker.
checkGroup ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    TypedUsageOk sig g e t d ->
    List TierGroup ->
    Either String (Tuple2 CheckedGroup BLCTerm)
checkGroup sig g e d groups = do
    (arity, oneParams, body) <- checkParameters sig g e d 1
    when (null oneParams) $
        Left "expected an ordinary One caller of a previous opaque worker"
    open <- rtermToBLC sig (eraseTerm e)
    case groups of
        [] -> emitGroup open open arity oneParams Nothing
        _ -> do
            let bodyP = ltermToPTerm (rtermToLam sig (eraseTerm body))
            calls <- collectInvocations arity oneParams groups bodyP
            case calls of
                [] -> Left "the caller has no saturated call to an earlier worker slot"
                (workerIndex, workerVar, _) : _ -> do
                    let owner = length groups - workerIndex
                        callerPorts = [source | (_, _, links) <- calls, (source, _) <- links]
                    unless (all (\(index, _, _) -> index == workerIndex) calls) $
                        Left "the caller captures more than one earlier worker slot"
                    unless (length callerPorts == length (nub callerPorts)) $
                        Left "more than one invocation takes the same One port"
                    unless (natToInt (countFreeP workerVar bodyP) == length calls) $
                        Left "the caller has another worker reference"
                    compact <- renameSingleSlot workerIndex 0 open
                    restored <- renameSingleSlot 0 workerIndex compact
                    unless (restored == open) $
                        Left "closing the worker slot changes the scoped body"
                    let invocations = [links | (_, _, links) <- calls]
                    emitGroup (BLLam compact) restored arity oneParams (Just (owner, invocations))

{- | Check each leading ordinary lambda and count its runtime parameter.
Erasure and the lambda projection introduce one binder per 'ELam'. Check each
One binder with its original usage proof before traversing the next binder.
-}
checkParameters ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    TypedUsageOk sig g e t d ->
    Int ->
    Either String (Tuple3 Int (List Int) Expr)
checkParameters sig g (ELam _ TMultOne a b) (TUOLam _ MOOne db bound) index =
    case checkLambdaPortOne sig (ETerm a : g) Zero b db bound of
        Nothing -> Left "a caller One parameter has no exact occurrence proof"
        Just Refl -> do
            (arity, remaining, body) <- checkParameters sig (ETerm a : g) b db (index + 1)
            Right (arity, index : remaining, body)
checkParameters sig g (ELam _ TMultMany a b) (TUOLam _ MOMany db _) index =
    checkParameters sig (ETerm a : g) b db (index + 1)
checkParameters _ _ (ELam _ _ _ _) _ _ =
    Left "a leading lambda does not have a literal One or Many multiplicity"
checkParameters _ _ e _ index = Right (index - 1, [], e)

{- | Find every saturated call and verify its original One arguments.
A nested lambda can escape and run later. Reject captured worker references in
its body because this check only records calls in the current group.
-}
collectInvocations ::
    Int ->
    List Int ->
    List TierGroup ->
    PTerm ->
    Either String (List (Tuple3 Int Nat (List (Tuple2 Int Int))))
collectInvocations arity callerPorts groups = collect 0
  where
    collect depth (PLam body) = collect (depth + 1) body
    collect depth term = case application term [] of
        (PVar slot, args)
            | natToInt slot >= arity + depth -> do
                unless (depth == 0) $
                    Left "the caller has another worker reference under a lambda"
                let offset = natToInt slot - arity
                worker <- atPosition (offset + 1) groups
                unless (length args == groupArity worker) $
                    Left "the caller must pass its One port to the exact worker slot at saturation"
                links <- traverse (checkArgument args) (groupOneParameters worker)
                nested <- concat <$> traverse (collect depth) args
                Right ((offset, slot, links) : nested)
        (headTerm, args) -> do
            fromHead <- case headTerm of
                PLam body -> collect (depth + 1) body
                _ -> Right []
            fromArgs <- concat <$> traverse (collect depth) args
            Right (fromHead ++ fromArgs)

    application (PApp f a) args = application f (a : args)
    application f args = (f, args)

    checkArgument args position = do
        arg <- atPosition position args
        case arg of
            PVar slot
                | let source = arity - natToInt slot
                , source `elem` callerPorts ->
                    Right (source, position)
            _ -> Left "a worker One parameter does not receive an original caller One port"

    atPosition position values = case drop (position - 1) values of
        value : _ -> Right value
        [] -> Left "the caller's worker slot or argument is outside its scope"

-- | Compact a component's only global slot without moving any local binder.
renameSingleSlot :: Int -> Int -> BLCTerm -> Either String BLCTerm
renameSingleSlot source target = rename 0
  where
    rename depth (BLVar v)
        | 0 <= v && v < depth = Right (BLVar v)
        | v == depth + source = Right (BLVar (depth + target))
        | otherwise = Left "the caller contains a different free slot"
    rename depth (BLLam b) = BLLam <$> rename (depth + 1) b
    rename depth (BLApp f a) = BLApp <$> rename depth f <*> rename depth a

-- | Count only the groups reached by following emitted links from the chosen root.
reachableGroupCount :: List TierGroup -> Int -> Int
reachableGroupCount groups index = case drop (index - 1) groups of
    TierGroup _ _ _ Nothing : _ -> 1
    TierGroup _ _ _ (Just (worker, _)) : _
        | 0 < worker && worker < index -> 1 + reachableGroupCount groups worker
    _ -> 0

-- | Print the basis, bits, and verified connection of each closed group.
formatTierBatch :: TierBatch -> String
formatTierBatch (TierBatch [TierGroup worker _ _ Nothing, TierGroup caller _ _ (Just (1, [[(outer, inner)]]))]) =
    unlines
        [ groupPhase
        , "checked tier batch: apply caller to worker"
        , partLine "worker" worker
        , partLine "caller" caller
        , "  One port: caller parameter " ++ show outer ++ " -> worker parameter " ++ show inner
        ]
formatTierBatch (TierBatch groups) =
    unlines (groupPhase : ("checked tier batch: root group " ++ show (length groups)) : concatMap groupLines (zip [1 :: Int ..] groups))
  where
    groupLines (index, TierGroup part _ _ connection) =
        partLine ("group " ++ show index) part : case connection of
            Nothing -> []
            Just (worker, invocations) -> case invocations of
                [links] -> map (portLine index worker) links
                _ -> concatMap (invocationLines index worker) (zip [1 :: Int ..] invocations)

    invocationLines index worker (number, links) =
        ("  Invocation " ++ show number ++ ":") : map (portLine index worker) links

    portLine index worker (outer, inner) =
        "  One port: group "
            ++ show index
            ++ " parameter "
            ++ show outer
            ++ " -> group "
            ++ show worker
            ++ " parameter "
            ++ show inner

groupPhase :: String
groupPhase = "checked groups: before BLC optimization, with explicit worker parameters"

-- | Format a one-point group in the same bit representation as the explicit emitters.
partLine :: String -> Tuple3 CertTier String Int -> String
partLine role (tier, bits, size) = "  " ++ role ++ ": " ++ show tier ++ ", " ++ show size ++ " bits, " ++ bits
