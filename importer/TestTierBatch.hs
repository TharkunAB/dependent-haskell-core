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
import DHCoreHost.TierBatch (TierBatch (..), TierGroup (..), checkOpaqueTierBatch, verifyOpaqueTierBatch)
import Data.List (isInfixOf)
import Data.Logic.Hilbert.Dependent (ptermToLTerm)
import Data.Logic.Hilbert.OnePoint.Dependent (BasisKind (..), basisLeaf, decodeBetaBits, expandBetaTree)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)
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

-- | Rebuild a reported chain by applying each decoded component to its earlier worker.
decodeChain :: List TierGroup -> List BLCTerm -> Either String BLCTerm
decodeChain [] codes = case reverse codes of
    root : _ -> Right root
    [] -> Left "empty tier batch"
decodeChain (group : rest) codes = do
    code <- partBLC (groupPart group)
    linked <- case groupConnection group of
        Nothing -> Right code
        Just (index, _) -> case drop (index - 1) codes of
            parent : _ -> Right (BLApp code parent)
            [] -> Left "the emitted group uses an unavailable worker"
    decodeChain rest (codes ++ [linked])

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
        relay = ELam ModeP TMultOne a (EApp (EVar (Succ Zero)) (EVar Zero))
        orphanRoot = ELam ModeP TMultOne a (appWorker (Succ (Succ Zero)) identity (EVar Zero))
        wrap = ELet TMultMany workerTy worker
        withCaller = ELet TMultMany t caller
        expected forCaller = substRTerm Zero (eraseTerm worker) (eraseTerm forCaller)
        expectedRelay forRelay = case expected (withCaller forRelay) of
            RLet callee root -> substRTerm Zero callee root
            _ -> RAbsurd
        reject why = either (why `isInfixOf`) (const False)
        checkRole expectedP = verifyOpaqueTierBatch [] (wrap caller) (expected caller) expectedP
    parts <- failOnLeft (checkOpaqueTierBatch [] (wrap caller) (expected caller))
    failOnLeft (checkRole parts)
    (workerGroup, callerGroup) <- case batchGroups parts of
        [w, c] -> pure (w, c)
        _ -> fail "the two-body input did not yield two groups"
    let (wt, wb, wn) = groupPart workerGroup
        flipped = case wb of [] -> []; '0' : xs -> '1' : xs; _ : xs -> '0' : xs
        tampered =
            [ TierBatch [callerGroup, workerGroup]
            , TierBatch [workerGroup{groupPart = (wt, flipped, wn)}, callerGroup]
            , TierBatch [workerGroup, callerGroup{groupConnection = Just (1, [[(1, 2)]])}]
            ]
    unless (groupConnection callerGroup == Just (1, [[(1, 3)]]) && all (reject "differ" . checkRole) tampered) (fail "a mutated tier batch was accepted")
    unless (reject "another worker reference" (checkOpaqueTierBatch [] (wrap extraCaller) (expected extraCaller))) (fail "a hidden worker reference was accepted")
    unless (reject "does not match the verified entry" (checkOpaqueTierBatch [] (wrap caller) RAbsurd)) (fail "a different closed root was accepted")
    unless (reject "unreachable from its root" (checkOpaqueTierBatch [] (wrap (withCaller orphanRoot)) (expectedRelay orphanRoot))) (fail "a dead group counted towards ownership")
    let symbolic = TMultMul TMultOne TMultOne
        symbolicTy = TArr ModeP unmatchableTy symbolic a a
        symbolicWorkerTy = TArr ModeP unmatchableTy TMultMany symbolicTy t
        symbolicWorker = ELam ModeP TMultMany symbolicTy identity
        symbolicArg = ELam ModeP symbolic a (EVar Zero)
        symbolicCaller = ELam ModeP TMultOne a (EApp (EApp (EVar (Succ Zero)) symbolicArg) (EVar Zero))
        symbolicWrapper = ELet TMultMany symbolicWorkerTy symbolicWorker symbolicCaller
        symbolicExpected = substRTerm Zero (eraseTerm symbolicWorker) (eraseTerm symbolicCaller)
    unless (reject "typed opaque replay requires ordinary One/Many" (checkOpaqueTierBatch [] symbolicWrapper symbolicExpected)) $
        fail "a symbolic multiplicity was admitted to typed opaque replay"
    chain <- failOnLeft (checkOpaqueTierBatch [] (wrap (withCaller relay)) (expectedRelay relay))
    unless (map groupConnection (batchGroups chain) == [Nothing, Just (1, [[(1, 3)]]), Just (2, [[(1, 1)]])]) (fail "the three-group chain has the wrong connections")
    let combineTy = TArr ModeP unmatchableTy TMultOne a t
        call p = EApp (EVar (Succ (Succ (Succ Zero)))) (EVar p)
        fork p q =
            ELam ModeP TMultOne a
                $ ELam ModeP TMultOne a
                $ ELam ModeP TMultOne combineTy
                $ EApp (EApp (EVar Zero) (call p)) (call q)
        p = Succ (Succ Zero)
        q = Succ Zero
        repeated = fork p q
        alias = fork p p
        dead = ELam ModeP TMultOne a (ELam ModeP TMultOne a (EApp (EVar (Succ (Succ Zero))) (EVar (Succ Zero))))
        productBinder = ELam ModeP TMultOne a (ELam ModeP (TMultMul TMultMany TMultOne) a (EVar (Succ Zero)))
        checkRepeated root = checkOpaqueTierBatch [] (wrap (withCaller root)) (expectedRelay root)
        changedInvocations group = group{groupConnection = Just (2, [[(2, 1)], [(1, 1)]])}
    repeatedBatch <- failOnLeft (checkRepeated repeated)
    altered <- case batchGroups repeatedBatch of
        [w, c, r]
            | groupConnection r == Just (2, [[(1, 1)], [(2, 1)]]) ->
                pure (TierBatch [w, c, changedInvocations r])
        _ -> fail "the repeated worker calls have incorrect One port links"
    unless (reject "differ" (verifyOpaqueTierBatch [] (wrap (withCaller repeated)) (expectedRelay repeated) altered)) (fail "swapped invocation links were accepted")
    unless (all (reject "does not satisfy graded usage" . checkRepeated) [alias, dead]) (fail "an aliased or dead caller port was accepted")
    unless (reject "does not have a literal One or Many" (checkRepeated productBinder)) (fail "a product binder truncated the runtime arity")
    workerPart <- failOnLeft (partBLC (groupPart workerGroup))
    callerPart <- failOnLeft (partBLC (groupPart callerGroup))
    linkedChain <- failOnLeft (decodeChain (batchGroups chain) [])
    linkedFork <- failOnLeft (decodeChain (batchGroups repeatedBatch) [])
    let falseBLC = BLLam (BLLam (BLVar 1))
        trueBLC = BLLam (BLLam (BLVar 0))
        linked = BLApp callerPart workerPart
        swapped = BLApp workerPart callerPart
        selfApply = BLLam (BLApp (BLVar 0) (BLVar 0))
        bottom = BLApp selfApply selfApply
        lazyWorker = BLApp (BLApp workerPart bottom) bottom
        result term value = fst <$> readBLCBool 10000 (BLApp term value)
        -- The erased consumer selects its second Bool only when the first is True.
        combine = BLLam (BLLam (BLApp (BLApp (BLVar 1) falseBLC) (BLVar 0)))
        resultFork pArg qArg = result (BLApp (BLApp linkedFork pArg) qArg) combine
    unless (result linked falseBLC == Right (Just False) && result linked trueBLC == Right (Just True)) (fail "decoded groups changed the result")
    unless (result linkedChain falseBLC == Right (Just False) && result linkedChain trueBLC == Right (Just True)) (fail "decoded chain changed the result")
    unless
        ( [resultFork falseBLC trueBLC, resultFork trueBLC falseBLC, resultFork trueBLC trueBLC]
            == map (Right . Just) [False, False, True]
        )
        (fail "decoded repeated calls changed the result")
    unless (result lazyWorker trueBLC == Right (Just True)) (fail "the affine group forced an unused parameter")
    unless (result swapped falseBLC /= Right (Just False) || result swapped trueBLC /= Right (Just True)) (fail "the swap control did not distinguish the assembled groups")
    putStrLn "PASS same-entry replay, byte and connection tampering, hidden reference, and distinct mixed-basis invocations"
