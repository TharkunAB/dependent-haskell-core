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

import Control.Monad (unless)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Comb.Lambda (rtermToLam)
import DHCore.Dep.EraseThm.Runtime (RTerm (..), substRTerm)
import DHCore.Dep.EraseThm.Step (eraseTerm)
import DHCore.Dep.Hilbert.BetaSyntax (CertTier)
import DHCore.Dep.Hilbert.SubstructuralSyntax (countFreeP, ltermToPTerm)
import DHCore.Dep.Linear.Tier (checkLambdaPortOne)
import DHCore.Dep.Linear.TypedUsage (MultOfTy (..), TypedUsageOk (..), checkTypedUsageClosed)
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Syntax (Expr (..), Ty (..))
import DHCore.Dep.Typing (Entry (..))
import DHCoreHost.BLC (BLCTerm (..), lowerAutoBLCBits, rtermToBLC)
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2, Tuple3, Unit)

{- | Closed bitstream, source arity, and the optional link to an earlier worker.
The link stores the worker's group, caller parameter, and worker parameter in that order.
-}
data TierGroup = TierGroup
    { groupPart :: Tuple3 CertTier String Int
    , groupArity :: Int
    , groupConnection :: Maybe (Tuple3 Int Int Int)
    }
    deriving (Eq, Show)

-- | Groups in definition order with the root group last.
newtype TierBatch = TierBatch {batchGroups :: List TierGroup}
    deriving (Eq, Show)

-- | Split an opaque closure and check agreement with the verified entry after substitution.
checkOpaqueTierBatch :: foreach (sig :: Sig) (e :: Expr) -> RTerm -> Either String TierBatch
checkOpaqueTierBatch sig e expected = case checkClosed sig e of
    Nothing -> Left "the opaque closure does not typecheck"
    Just (Checked _ _ ht) -> case checkTypedUsageClosed sig e ht of
        Nothing -> Left "the closed entry does not satisfy graded usage"
        Just usage -> do
            (groups, reconstructed) <- checkOpaqueChain sig [] e usage []
            let wrapped = eraseTerm e
            unless (applyOpaquePrefix groups wrapped == Just expected) $
                Left "the opaque wrapper does not match the verified entry"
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

-- | Compose the existing opaque-closure runtime substitutions in telescope order.
applyOpaquePrefix :: List TierGroup -> RTerm -> Maybe RTerm
applyOpaquePrefix [_] e = Just e
applyOpaquePrefix (_ : groups@(_ : _)) (RLet rhs rest) = applyOpaquePrefix groups (substRTerm Zero rhs rest)
applyOpaquePrefix _ _ = Nothing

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

-- | Check a closed leaf, or a saturated caller with one original One port.
checkGroup ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    TypedUsageOk sig g e t d ->
    List TierGroup ->
    Either String (Tuple2 TierGroup BLCTerm)
checkGroup sig [] e d [] = do
    arity <- workerPortArity sig [] e d
    code <- rtermToBLC sig (eraseTerm e)
    emitted <- lowerAutoBLCBits code
    Right (TierGroup emitted arity Nothing, code)
checkGroup sig g (ELam mode TMultOne portTy body) (TUOLam _ MOOne use bound) groups =
    case checkLambdaPortOne sig (ETerm portTy : g) Zero body use bound of
        Nothing -> Left "the caller's One port has no exact occurrence proof"
        Just Refl -> do
            let (headExpr, args) = appSpine body []
            slot <- workerSlot headExpr
            let index = natToInt slot
                owner = length groups - index
            arity <- case drop index groups of
                worker : _ -> Right (groupArity worker)
                [] -> Left "the caller's worker slot is outside the earlier groups"
            unless (length args == arity && lastArgument args == Just (EVar Zero)) $
                Left "the caller must pass its One port to the exact worker slot at saturation"
            let bodyP = ltermToPTerm (rtermToLam sig (eraseTerm body))
            unless (countFreeP (Succ slot) bodyP == Succ Zero) $
                Left "the caller has another worker reference"
            open <- rtermToBLC sig (eraseTerm (ELam mode TMultOne portTy body))
            compact <- renameSingleSlot index 0 open
            restored <- renameSingleSlot 0 index compact
            unless (restored == open) $
                Left "closing the worker slot changes the scoped body"
            emitted <- lowerAutoBLCBits (BLLam compact)
            Right (TierGroup emitted 1 (Just (owner, 1, arity)), restored)
checkGroup _ _ _ _ _ = Left "expected an ordinary One caller of a previous opaque worker"

-- | Require a global de Bruijn slot under the caller's single original parameter.
workerSlot :: Expr -> Either String Nat
workerSlot (EVar (Succ slot)) = Right slot
workerSlot _ = Left "the caller does not directly apply an earlier worker slot"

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
    TierGroup _ _ Nothing : _ -> 1
    TierGroup _ _ (Just (worker, _, _)) : _
        | 0 < worker && worker < index -> 1 + reachableGroupCount groups worker
    _ -> 0

-- | Print the basis, bits, and verified connection of each closed group.
formatTierBatch :: TierBatch -> String
formatTierBatch (TierBatch [TierGroup worker _ Nothing, TierGroup caller _ (Just (1, outer, inner))]) =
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
    groupLines (index, TierGroup part _ connection) =
        partLine ("group " ++ show index) part : case connection of
            Nothing -> []
            Just (worker, outer, inner) ->
                [ "  One port: group "
                    ++ show index
                    ++ " parameter "
                    ++ show outer
                    ++ " -> group "
                    ++ show worker
                    ++ " parameter "
                    ++ show inner
                ]

groupPhase :: String
groupPhase = "checked groups: before BLC optimization, with explicit worker parameters"

-- | Format a one-point group in the same bit representation as the explicit emitters.
partLine :: String -> Tuple3 CertTier String Int -> String
partLine role (tier, bits, size) = "  " ++ role ++ ": " ++ show tier ++ ", " ++ show size ++ " bits, " ++ bits

workerPortArity ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    TypedUsageOk sig g e t d ->
    Either String Int
workerPortArity sig g (ELam _ TMultMany a b) (TUOLam _ MOMany db _) =
    (1 +) <$> workerPortArity sig (ETerm a : g) b db
workerPortArity _ _ (ELam _ TMultOne _ (ELam _ _ _ _)) _ =
    Left "the worker's One parameter must be the final parameter"
workerPortArity sig g (ELam _ TMultOne a b) (TUOLam _ MOOne db bound) =
    case checkLambdaPortOne sig (ETerm a : g) Zero b db bound of
        Nothing -> Left "the worker's One port has no exact occurrence proof"
        Just Refl -> Right 1
workerPortArity _ _ _ _ = Left "the worker has no final ordinary One parameter"

appSpine :: Expr -> List Expr -> Tuple2 Expr (List Expr)
appSpine (EApp f a) args = appSpine f (a : args)
appSpine headExpr args = (headExpr, args)

lastArgument :: List Expr -> Maybe Expr
lastArgument [] = Nothing
lastArgument [a] = Just a
lastArgument (_ : args) = lastArgument args
