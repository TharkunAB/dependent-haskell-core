{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check lexical sharing, capture, and transparent group layout in local recursive source tables.
module RawLocalGroup (run) where

import Control.Monad (unless)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Sig, Slot (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    RArg (..),
    RetVis (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    reflect,
    shiftEN,
    shiftTy,
 )
import DHCore.DepImport
import DHCore.DepStep (stepExpr)
import Data.List (find, sort)
import Data.Maybe (isJust)
import Data.Nat.Dependent (Nat (..))
import GHC (CoreModule (..), compileToCoreSimplified, getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Builtin.WiredIn.Types (boolTy, falseDataCon, manyDataConTy, trueDataCon)
import qualified GHC.Core as C
import GHC.Core.DataCon (dataConWorkId)
import GHC.Core.TyCon (tyConDataCons)
import GHC.Core.Type (splitTyConApp_maybe)
import GHC.Data.FastString (fsLit)
import GHC.Driver.Session (DynFlags (..), GhcLink (NoLink))
import GHC.Types.Id (idType, mkSysLocal, sourceTableId_maybe)
import GHC.Types.Name (getOccString)
import GHC.Types.Unique.Supply (mkSplitUniqSupplyGrimily, uniqsFromSupply)

ix :: Int -> Nat
ix i = iterate Succ Zero !! i

-- | Close a body over one earlier row (2-slot transparent closure or 1-slot ELet).
wrapRow :: Expr -> (String, Ty, Expr, Bool) -> Expr
wrapRow body (_, ty, rhs, True) =
    ECoApp (EApp (ELamR ModeP Specified TMultMany ty (ECoLam (TVar Zero) (shiftTy Zero (reflect rhs)) body)) rhs) (CoRefl (reflect rhs))
wrapRow body (_, ty, rhs, False) =
    ELet TMultMany ty rhs body

-- | Shift a closed or variable argument by one binder.
shiftArg :: Expr -> Expr
shiftArg e = case e of
    EVar i -> EVar (Succ i)
    ECon d i ts ord xs kos es -> ECon d i ts ord xs kos (map shiftArg es)
    _ -> e

-- | Rewrite @h@ to @h'@ in a single-hole context using @co : h ~ h'@.
cong :: Ty -> (Expr -> Expr) -> (Expr -> Expr) -> Expr -> Expr -> Co -> [Co]
cong hTy inner outer h h' co =
    let w = ELamR ModeP Specified TMultMany hTy (inner (EVar Zero))
     in [CoSym (CoStep (EApp w h) (outer h)), CoCall w [co], CoStep (EApp w h') (outer h')]

-- | Take kernel steps until @stop@ holds (bounded to avoid non-termination).
stepsTo :: Int -> Sig -> (Expr -> Bool) -> Expr -> Maybe [Co]
stepsTo 0 _ _ _ = Nothing
stepsTo fuel sig stop e
    | stop e = Just []
    | otherwise = case stepExpr sig e of
        Just e' -> (CoStep e e' :) <$> stepsTo (fuel - 1) sig stop e'
        Nothing -> Nothing

-- | Join a non-empty list of coercions with 'CoTrans'.
chainCos :: [Co] -> Co
chainCos [] = error "RawLocalGroup.chainCos: empty coercion chain"
chainCos [c] = c
chainCos (c : cs) = CoTrans c (chainCos cs)

-- | Compare closed and open predecessors under the same consumer, verifying L1 transparent groups.
run :: FilePath -> FilePath -> FilePath -> IO ()
run lib out file = do
    pairs <- runGhc (Just lib) $ do
        flags <- getSessionDynFlags
        _ <- setSessionDynFlags flags{objectDir = Just out, hiDir = Just out, ghcLink = NoLink}
        cm <- compileToCoreSimplified file
        pure (C.flattenBinds (cm_binds cm))
    [(a, ar), (b, _), (p, _), (q, _)] <- mapM (\name -> maybe (fail name) pure (find ((== name) . getOccString . fst) pairs)) ["a", "b", "p", "q"]
    unless (all (isJust . sourceTableId_maybe) [a, b, p, q]) (fail "source-table IDs missing")
    (nTy, z, succN) <- case ar of
        C.Lam x _ | Just (tc, []) <- splitTyConApp_maybe (idType x), [z, succN] <- tyConDataCons tc -> pure (idType x, z, succN)
        _ -> fail "expected a constructor-indexed function"
    us <- uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'x'
    let fresh ty i name = mkSysLocal (fsLit name) (us !! i) manyDataConTy ty
        seed = fresh boolTy 0 "seed"
        outvar = fresh boolTy 1 "result"
        noise = fresh boolTy 2 "outer"
        bit b' = C.Var (dataConWorkId (if b' then trueDataCon else falseDataCon))
        zero = C.Var (dataConWorkId z)
        call f arg = C.App (C.Var f) arg
        fun i base rec =
            let x = fresh nTy i "x"; wild = fresh nTy (i + 1) "wild"; predN = fresh nTy (i + 2) "n"
             in C.Lam x (C.Case (C.Var x) wild boolTy [C.Alt (C.DataAlt z) [] base, C.Alt (C.DataAlt succN) [predN] (call rec (C.Var predN))])
        -- Build the calls explicitly. GHC can simplify the native call at Z
        -- before the test replaces its predecessor with a captured variable.
        core closed input =
            [ C.NonRec seed (bit input)
            , C.Rec [(a, fun 4 (if closed then bit True else C.Var seed) b), (b, fun 7 (bit False) a)]
            , C.Rec [(p, fun 10 (call a zero) q), (q, fun 13 (call b zero) p)]
            , C.NonRec outvar (C.Let (C.NonRec noise (bit False)) (call p zero))
            ]
        isGroupOf xs nm = sort (words (map (\c -> if c == '+' then ' ' else c) nm)) == sort xs
        rowWidth (_, _, _, tr) = if tr then 2 else 1
        test closed input = case importBinds (core closed input) of
            Left err -> fail err
            Right (Imported sig bindings) -> do
                terms <- mapM (\(Binding name ty expr tr) -> either fail pure ((,,,) name <$> ty <*> expr <*> pure tr)) bindings
                -- Under L1 transparent groups, both a+b and p+q and all four members
                -- are transparent rows; p+q references a and b via telescope slots
                -- instead of duplicating a+b inside an ELet.
                let groupNames = [n | (n, _, _, tr) <- terms, tr]
                unless
                    ( length groupNames == 6
                        && any (isGroupOf ["a", "b"]) groupNames
                        && any (isGroupOf ["p", "q"]) groupNames
                        && all (`elem` groupNames) ["a", "b", "p", "q"]
                    )
                    (fail ("unexpected transparent local group layout: " ++ show groupNames))
                let duplicated (ELet _ (TCon _) (EFix _ _) _) = True
                    duplicated _ = False
                    pqDup = [map duplicated fs | (n, _, EFix _ (ECon _ _ _ _ _ _ fs), True) <- terms, isGroupOf ["p", "q"] n]
                unless (pqDup == [[False, False]]) (fail ("p+q unexpectedly duplicated a+b instead of using transparent slots: " ++ show pqDup))
                case reverse terms of
                    (n, t, e, False) : earlierRev | n == "result" -> do
                        let complete = foldl wrapRow e earlierRev
                            step 0 _ = Nothing
                            step k x = maybe (Just x) (step (k - 1)) (stepExpr sig x)
                        case (checkClosed sig complete, step (300 :: Int) complete) of
                            (Just (Checked _ actual _), Just (ECon _ tag [] [] [] [] [])) | actual == t && tag == (if closed || input then 1 else 0) -> pure ()
                            _ -> fail ("scope or value changed for closed/input " ++ show (closed, input))
                        -- Verify true vs false reduction through the transparent group a+b.
                        let earlier = reverse earlierRev
                            totalW = sum (map rowWidth earlier)
                            valIx k = totalW - 1 - sum (map rowWidth (take k earlier))
                            findRow pRow = [(k, r) | (k, r) <- zip [0 :: Int ..] earlier, pRow r]
                        ((kg, (_, gTy, gBody, True)), (ka, (_, aTy, aBody, True))) <- case (findRow (\(nm, _, _, _) -> isGroupOf ["a", "b"] nm), findRow (\(nm, _, _, _) -> nm == "a")) of
                            ([rg], [ra]) -> pure (rg, ra)
                            _ -> fail "missing transparent a+b or a row"
                        (natD, boolD) <- case aTy of
                            TArr _ _ _ (TCon nd) (TCon bd) -> pure (nd, bd)
                            _ -> fail ("unexpected type of a: " ++ show aTy)
                        let gV = valIx kg
                            aV = valIx ka
                            fixAB = shiftEN (ix (gV + 1)) gBody
                        projA <- case shiftEN (ix (aV + 1)) aBody of
                            ECase mp (EVar gi) ty alts | gi == ix gV -> pure (\x -> ECase mp x ty alts)
                            other -> fail ("a is not a projection of a+b: " ++ show other)
                        let isTrueD = ix (length sig)
                            boolTyK = TCon boolD
                            trueTyK = TPro boolD (Succ Zero) [] []
                            sig' = sig ++ [MkDecl [KTy boolTyK] [MkCon [SEq (MkEqn (TVar Zero) trueTyK)]]]
                            zeroE = ECon natD Zero [] [] [] [] []
                            boolE tagI = ECon boolD tagI [] [] [] [] []
                            expectedBool = boolE (if closed || input then Succ Zero else Zero)
                        -- Build the unfolding chain from (a Z) through the transparent group a+b.
                        -- When closed = False, a Z steps to EVar seedIdx; close seed after or use closed=True/False:
                        -- For closed = True, a Z reduces directly to True; for closed = False, input = False,
                        -- a Z reduces to EVar seedIdx (which evaluates to False, NOT True).
                        let seedV = valIx 0
                            stopPred =
                                if closed
                                    then (== expectedBool)
                                    else (== EVar (ix seedV))
                            arg = zeroE
                        stepCos <-
                            maybe
                                (fail ("failed to step a Z for " ++ show (closed, input)))
                                pure
                                (stepsTo 40 sig' stopPred (EApp (projA fixAB) arg))
                        let chain =
                                chainCos $
                                    cong aTy (\x -> EApp x (shiftArg arg)) (`EApp` arg) (EVar (ix aV)) (projA (EVar (ix gV))) (CoVar (ix (aV - 1)))
                                        ++ cong gTy (\x -> EApp (projA x) (shiftArg arg)) (\x -> EApp (projA x) arg) (EVar (ix gV)) fixAB (CoVar (ix (gV - 1)))
                                        ++ stepCos
                            -- Claim IsTrue (a Z) using the reduction chain.
                            claim =
                                ECon
                                    isTrueD
                                    Zero
                                    [reflect (EApp (EVar (ix aV)) arg)]
                                    [TagCo]
                                    []
                                    [RANom chain]
                                    []
                            closedClaim = foldl wrapRow claim earlierRev
                        if closed
                            then case checkClosed sig' closedClaim of
                                Just (Checked _ _ _) -> pure ()
                                Nothing -> fail "kernel rejected valid IsTrue (a Z) reduction through transparent group a+b"
                            else case checkClosed sig' closedClaim of
                                Nothing -> pure ()
                                Just _ -> fail ("kernel accepted false IsTrue (a Z) reduction for closed=" ++ show closed ++ ", input=" ++ show input)
                        -- Also verify a false reduction for closed = True (claiming IsFalse (a Z) when a Z ~ True) is rejected!
                        let isFalseD = ix (length sig)
                            falseTyK = TPro boolD Zero [] []
                            sigFalse = sig ++ [MkDecl [KTy boolTyK] [MkCon [SEq (MkEqn (TVar Zero) falseTyK)]]]
                            claimFalse =
                                ECon
                                    isFalseD
                                    Zero
                                    [reflect (EApp (EVar (ix aV)) arg)]
                                    [TagCo]
                                    []
                                    [RANom chain]
                                    []
                            closedFalse = foldl wrapRow claimFalse earlierRev
                        case checkClosed sigFalse closedFalse of
                            Nothing -> pure ()
                            Just _ -> fail ("kernel accepted false IsFalse (a Z) reduction for closed=" ++ show closed ++ ", input=" ++ show input)
                    _ -> fail "missing result"
    mapM_ (uncurry test) [(True, False), (False, False), (False, True)]
    putStrLn "PASS raw local recursive tables: transparent L1 layout, 2-slot closure, open capture, and false-reduction rejection"
