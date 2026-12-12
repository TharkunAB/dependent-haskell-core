{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Recheck and execute a mixed-basis batch.
module TestTierBatch (testTierBatch) where

import Control.Monad (unless)
import DHCore.Dep.EraseThm.Runtime (RTerm (..), substRTerm)
import DHCore.Dep.EraseThm.Step (eraseTerm)
import DHCore.Dep.Hilbert.BetaSyntax (CertTier (..))
import DHCore.Dep.Syntax (Expr (..), TermMode (..), Ty (..), unmatchableTy)
import DHCoreHost.BLC (BLCTerm (..), fromKernelLTerm, readBLCBool, stringToBits)
import DHCoreHost.TierBatch (TierBatch (..), checkOpaqueTierBatch, verifyOpaqueTierBatch)
import Data.List (isInfixOf)
import Data.Logic.Hilbert.Dependent (ptermToLTerm)
import Data.Logic.Hilbert.OnePoint.Dependent (BasisKind (..), basisLeaf, decodeBetaBits, expandBetaTree)
import Data.Nat.Dependent (Nat (..))
import GHC.Tuple (Tuple3, Unit)

failOnLeft :: Either String a -> IO a
failOnLeft = either fail pure

partBLC :: Tuple3 CertTier String Int -> Either String BLCTerm
partBLC (tier, bits, n) = do
    unless (n == length bits) (Left "part size disagrees with bitstream")
    kind <- case tier of
        CTierBCI -> Right BasisZeta
        CTierBCK -> Right BasisKappa
        CTierBCIW -> Right BasisRho
        CTierSK -> Right BasisIota
        CTierSystemT -> Left "System T is outside the one-point encoding"
    payload <- stringToBits bits
    tree <- maybe (Left "invalid emitted tree") Right (decodeBetaBits payload)
    fromKernelLTerm (ptermToLTerm (expandBetaTree (basisLeaf kind) tree))

-- | Reject altered group bits or connections and execute the exact decoded batch.
testTierBatch :: IO Unit
testTierBatch = do
    let a = TMatchability
        t = TArr ModeP unmatchableTy TMultOne a a
        workerTy = TArr ModeP unmatchableTy TMultMany t (TArr ModeP unmatchableTy TMultMany t t)
        worker = ELam ModeP TMultMany t (ELam ModeP TMultMany t (ELam ModeP TMultOne a (EVar Zero)))
        identity = ELam ModeP TMultOne a (EVar Zero)
        appWorker w arg p = EApp (EApp (EApp (EVar w) arg) identity) p
        caller = ELam ModeP TMultOne a (appWorker (Succ Zero) identity (EVar Zero))
        hidden = ELam ModeP TMultOne a (appWorker (Succ (Succ Zero)) identity (EVar Zero))
        extraCaller = ELam ModeP TMultOne a (appWorker (Succ Zero) hidden (EVar Zero))
        wrap = ELet TMultMany workerTy worker
        expected forCaller = substRTerm Zero (eraseTerm worker) (eraseTerm forCaller)
        reject why = either (why `isInfixOf`) (const False)
        checkRole expectedP = verifyOpaqueTierBatch [] (wrap caller) (expected caller) expectedP
    parts <- failOnLeft (checkOpaqueTierBatch [] (wrap caller) (expected caller))
    failOnLeft (checkRole parts)
    let (wt, wb, wn) = batchWorker parts
        flipped = case wb of [] -> []; '0' : xs -> '1' : xs; _ : xs -> '0' : xs
        tampered =
            [ parts{batchWorker = batchCaller parts, batchCaller = batchWorker parts}
            , parts{batchWorker = (wt, flipped, wn)}
            , parts{batchConnection = (1, 2)}
            ]
    unless (batchConnection parts == (1, 3) && all (reject "differ" . checkRole) tampered) (fail "a mutated tier batch was accepted")
    unless (reject "another worker reference" (checkOpaqueTierBatch [] (wrap extraCaller) (expected extraCaller))) (fail "a hidden worker reference was accepted")
    unless (reject "does not match the verified entry" (checkOpaqueTierBatch [] (wrap caller) RAbsurd)) (fail "a different closed root was accepted")
    workerPart <- failOnLeft (partBLC (batchWorker parts))
    callerPart <- failOnLeft (partBLC (batchCaller parts))
    let falseBLC = BLLam (BLLam (BLVar 1))
        trueBLC = BLLam (BLLam (BLVar 0))
        linked = BLApp callerPart workerPart
        swapped = BLApp workerPart callerPart
        selfApply = BLLam (BLApp (BLVar 0) (BLVar 0))
        bottom = BLApp selfApply selfApply
        lazyWorker = BLApp (BLApp workerPart bottom) bottom
        result term value = fst <$> readBLCBool 10000 (BLApp term value)
    unless (result linked falseBLC == Right (Just False) && result linked trueBLC == Right (Just True)) (fail "decoded groups changed the result")
    unless (result lazyWorker trueBLC == Right (Just True)) (fail "the affine group forced an unused parameter")
    unless (result swapped falseBLC /= Right (Just False) || result swapped trueBLC /= Right (Just True)) (fail "the swap control did not distinguish the assembled groups")
    putStrLn "PASS same-entry replay, byte and connection tampering, hidden reference, and mixed-basis invocation"
