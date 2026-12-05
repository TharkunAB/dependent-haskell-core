{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
{-# LANGUAGE GADTs #-}

-- | Check lexical sharing and capture in local recursive source tables.
module RawLocalGroup (run) where

import Control.Monad (unless)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Syntax (Expr (..), Ty (..))
import DHCore.DepImport
import DHCore.DepStep (stepExpr)
import Data.List (find)
import Data.Maybe (isJust)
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

-- | Compare closed and open predecessors under the same consumer.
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
        test closed input = case importBinds (core closed input) of
            Left err -> fail err
            Right (Imported sig bindings) -> do
                terms <- mapM (\(Binding name ty expr _) -> either fail pure ((,,) name <$> ty <*> expr)) bindings
                let shared (ELet (TCon _) (EFix _ _) _) = True
                    shared _ = False
                    method = [map shared fs | (n, _, EFix _ (ECon _ _ _ _ _ _ fs)) <- terms, n == "p+q" || n == "q+p"]
                unless (method == [[closed, closed]]) (fail ("unexpected closed-table sharing: " ++ show (closed, method)))
                case reverse terms of
                    (n, t, e) : earlier | n == "result" -> do
                        let complete = foldl (\body (_, ty, rhs) -> ELet ty rhs body) e earlier
                            step 0 _ = Nothing
                            step k x = maybe (Just x) (step (k - 1)) (stepExpr sig x)
                        case (checkClosed sig complete, step (300 :: Int) complete) of
                            (Just (Checked _ actual _), Just (ECon _ tag [] [] [] [] [])) | actual == t && tag == (if closed || input then 1 else 0) -> pure ()
                            _ -> fail ("scope or value changed for closed/input " ++ show (closed, input))
                    _ -> fail "missing result"
    mapM_ (uncurry test) [(True, False), (False, False), (False, True)]
    putStrLn "PASS raw local recursive tables: closed tables share; open tables follow both captured Bool values beneath a binder"
