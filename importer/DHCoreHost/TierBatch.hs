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
import DHCore.Dep.Hilbert.BetaSyntax (CertTier)
import DHCore.Dep.Hilbert.SubstructuralSyntax (countFreeP, ltermToPTerm)
import DHCore.Dep.Linear.LambdaBeta (LambdaChain (..), checkLambdaChain)
import DHCore.Dep.Linear.LambdaStep (LambdaChainResult (..), preserveLambdaChainStep)
import DHCore.Dep.Linear.Tier (LambdaUsage, checkLambdaPortOne)
import DHCore.Dep.Linear.TypedUsage (MultOfTy (..), TypedUsageOk (..), checkTypedUsageClosed)
import DHCore.Dep.Linear.Usage (SubCtx (SCNil))
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Step (Star (..), StepsTo)
import DHCore.Dep.Syntax (Expr (..), Ty (..))
import DHCore.Dep.Typing (Entry (..), HasType, WfSig)
import DHCoreHost.BLC (BLCTerm (..), lowerAutoBLCBits, rtermToBLC)
import Data.Kind (Type)
import Data.List (nub)
import Data.Logic.Hilbert.Dependent (PTerm (..))
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Type.Equality ((:~:) (Refl))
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
            (groups, reconstructed) <- checkOpaqueChain sig [] e usage []
            batch <- case checkLambdaChain usage of
                Just batch -> Right batch
                Nothing -> Left "typed opaque replay requires ordinary One/Many lambda bodies and Many lets"
            case replayOpaquePrefix sig e wf ht batch groups of
                Right (OpaquePrefix entry _ _ _) ->
                    unless (eraseTerm entry == expected) $
                        Left "the opaque wrapper does not match the verified entry"
                Left reason -> Left reason
            let wrapped = eraseTerm e
            original <- rtermToBLC sig wrapped
            unless (original == reconstructed) $
                Left "the groups do not reconstruct the closed entry"
            unless (reachableGroupCount groups (length groups) == length groups) $
                Left "the emitted chain contains a group unreachable from its root"
            Right (TierBatch groups)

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

-- | Replay the ordinary BLC let structure from the original scoped parts.
checkOpaqueChain ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    TypedUsageOk sig g e t d ->
    List TierGroup ->
    Either String (Tuple2 (List TierGroup) BLCTerm)
checkOpaqueChain sig g (ELet TMultMany a rhs rest) (TUOLet _ MOMany du db _ _) groups = do
    (part, rhsCode) <- checkGroup sig g rhs du groups
    (checked, restCode) <- checkOpaqueChain sig (ETerm a : g) rest db (part : groups)
    Right (checked, BLApp (BLLam restCode) rhsCode)
checkOpaqueChain _ _ _ _ [] = Left "expected an opaque worker and an ordinary One caller"
checkOpaqueChain sig g e d groups = do
    (root, rootCode) <- checkGroup sig g e d groups
    Right (reverse (root : groups), rootCode)

-- | Check a closed leaf or a caller that transfers distinct One ports to a single captured worker.
checkGroup ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    TypedUsageOk sig g e t d ->
    List TierGroup ->
    Either String (Tuple2 TierGroup BLCTerm)
checkGroup sig g e d groups = do
    (arity, oneParams, body) <- checkParameters sig g e d 1
    when (null oneParams) $
        Left "expected an ordinary One caller of a previous opaque worker"
    open <- rtermToBLC sig (eraseTerm e)
    case groups of
        [] -> do
            emitted <- lowerAutoBLCBits open
            Right (TierGroup emitted arity oneParams Nothing, open)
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
                    emitted <- lowerAutoBLCBits (BLLam compact)
                    let invocations = [links | (_, _, links) <- calls]
                    Right (TierGroup emitted arity oneParams (Just (owner, invocations)), restored)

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
