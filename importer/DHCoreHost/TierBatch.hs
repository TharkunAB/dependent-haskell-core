{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | One-point groups for an opaque worker and its checked direct caller.
module DHCoreHost.TierBatch (
    TierBatch (..),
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
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2, Tuple3, Unit)

-- | Closed worker and caller bitstreams with their argument positions, numbered from one.
data TierBatch = TierBatch
    { batchWorker :: Tuple3 CertTier String Int
    , batchCaller :: Tuple3 CertTier String Int
    , batchConnection :: Tuple2 Int Int
    }
    deriving (Eq, Show)

-- | Split one opaque closure and check agreement with the verified entry after substitution.
checkOpaqueTierBatch :: foreach (sig :: Sig) (e :: Expr) -> RTerm -> Either String TierBatch
checkOpaqueTierBatch sig e expected = case checkClosed sig e of
    Nothing -> Left "the opaque closure does not typecheck"
    Just (Checked _ _ ht) -> case checkTypedUsageClosed sig e ht of
        Nothing -> Left "the closed entry does not satisfy graded usage"
        Just usage -> checkBatch sig e usage expected

checkBatch ::
    foreach (sig :: Sig) (e :: Expr) ->
    TypedUsageOk sig [] e t [] ->
    RTerm ->
    Either String TierBatch
checkBatch
    sig
    (ELet TMultMany workerTy worker (ELam mode TMultOne portTy body))
    (TUOLet _ MOMany workerUsage (TUOLam _ MOOne callerUsage callerBound) _ _)
    expected = do
        arity <- workerPortArity sig [] worker workerUsage
        case checkLambdaPortOne sig [ETerm portTy, ETerm workerTy] Zero body callerUsage callerBound of
            Nothing -> Left "the caller's One port has no exact occurrence proof"
            Just Refl -> do
                let (headExpr, args) = appSpine body []
                unless (headExpr == EVar (Succ Zero) && length args == arity && lastArgument args == Just (EVar Zero)) $
                    Left "the caller must pass its One port to the exact worker slot at saturation"
                let bodyP = ltermToPTerm (rtermToLam sig (eraseTerm body))
                unless (countFreeP (Succ Zero) bodyP == Succ Zero) $
                    Left "the caller has another worker reference"
                let workerRT = eraseTerm worker
                    entryRT = eraseTerm (ELam mode TMultOne portTy body)
                unless (substRTerm Zero workerRT entryRT == expected) $
                    Left "the opaque wrapper does not match the verified entry"
                workerCode <- rtermToBLC sig workerRT
                callerCode <- BLLam <$> rtermToBLC sig entryRT
                originalCode <- rtermToBLC sig (RLet workerRT entryRT)
                unless (originalCode == BLApp callerCode workerCode) $
                    Left "the groups do not reconstruct the closed entry"
                workerPart <- lowerAutoBLCBits workerCode
                callerPart <- lowerAutoBLCBits callerCode
                Right (TierBatch workerPart callerPart (1, arity))
checkBatch _ _ _ _ = Left "expected one opaque worker and an ordinary One caller"

-- | Recheck emitted bytes and the connection against the exact verified entry.
verifyOpaqueTierBatch :: foreach (sig :: Sig) (e :: Expr) -> RTerm -> TierBatch -> Either String Unit
verifyOpaqueTierBatch sig e expected claimed = do
    canonical <- checkOpaqueTierBatch sig e expected
    unless (claimed == canonical) (Left "tier batch bits or connection differ from the checked entry")

-- | Print the basis and bitstream for each closed group and their checked connection.
formatTierBatch :: TierBatch -> String
formatTierBatch (TierBatch worker caller (outer, inner)) =
    unlines
        [ "checked tier batch: apply caller to worker"
        , partLine "worker" worker
        , partLine "caller" caller
        , "  One port: caller parameter " ++ show outer ++ " -> worker parameter " ++ show inner
        ]
  where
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
