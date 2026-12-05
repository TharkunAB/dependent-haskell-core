{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
{-# LANGUAGE GADTs #-}

-- | Verify the GHC joins that take the wired unboxed unit.
module RawUnitJoin (main) where

import Control.Monad.IO.Class (liftIO)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Syntax (Expr (..))
import DHCore.DepImport
import DHCore.DepStep (stepExpr)
import Data.List (isInfixOf)
import GHC (getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Builtin.WiredIn.Types (boolTy, falseDataCon, justDataCon, manyDataConTy, mkMaybeTy, nothingDataCon, trueDataCon, unboxedUnitDataCon, unboxedUnitTy)
import qualified GHC.Core as Core
import GHC.Core.DataCon (dataConWorkId)
import GHC.Core.Lint (lintExpr)
import GHC.Core.TyCo.Rep (Type (TermVarTy), mkVisFunTyManyU)
import GHC.Core.Utils (exprType)
import GHC.Data.FastString (fsLit)
import GHC.Driver.Config.Core.Lint (initLintConfig)
import GHC.Driver.Session (DynFlags)
import GHC.Types.Id (asJoinId, mkSysLocal)
import GHC.Types.Unique.Supply (mkSplitUniqSupplyGrimily, uniqsFromSupply)
import GHC.Utils.Outputable (showSDocUnsafe, vcat)
import System.Environment (getArgs)

-- | Exercise real GHC identifiers and Core terms without simplification.
main :: IO ()
main = do
    [libdir] <- getArgs
    runGhc (Just libdir) $ do
        flags <- getSessionDynFlags
        _ <- setSessionDynFlags flags
        liftIO (probe flags)

-- | Check jump arity, argument demand and branch refinement.
probe :: DynFlags -> IO ()
probe flags = do
    [outerU, joinU, tokenU, caseU, loopU, fakeU, topU, mU, m2U, b1U, b2U, x1U, x2U] <- take 13 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'j'
    let local name u = mkSysLocal (fsLit name) u manyDataConTy
        outer = local "outer" outerU boolTy
        token = local "token" tokenU unboxedUnitTy
        boolCase = local "scrut" caseU boolTy
        table = local "jump" joinU (mkVisFunTyManyU unboxedUnitTy boolTy)
        branch = asJoinId table 1
        unit = Core.Var (dataConWorkId unboxedUnitDataCon)
        bit b = Core.Var (dataConWorkId (if b then trueDataCon else falseDataCon))
        jump arg = Core.App (Core.Var branch) arg
        bind rhs body = Core.Let (Core.NonRec branch (Core.Lam token rhs)) body
        loop = local "loop" loopU boolTy
        diverge = Core.Let (Core.Rec [(loop, Core.Var loop)]) (Core.Var loop)
        forceToken = Core.Case diverge boolCase unboxedUnitTy [Core.Alt Core.DEFAULT [] unit]
        term e = Core.Lam outer e
        conditional =
            term
                ( bind
                    diverge
                    ( Core.Case
                        (Core.Var outer)
                        boolCase
                        boolTy
                        [Core.Alt (Core.DataAlt falseDataCon) [] (Core.Var outer), Core.Alt (Core.DataAlt trueDataCon) [] (jump unit)]
                    )
                )
        translate expr =
            case importBinds [Core.NonRec (local "client" topU (exprType expr)) expr] of
                Right (Imported sig [Binding _ ty out _]) -> pure (sig, ty, out)
                _ -> fail "expected one imported binding"
        checked expr = do
            (sig, ty, out) <- translate expr
            case (ty, out) of
                (Right expected, Right e) | Just (Checked _ actual _) <- checkClosed sig e, actual == expected -> pure (sig, e)
                _ -> fail ("kernel rejected the join: " ++ show (ty, out))
        reject reason e = do
            (_, _, out) <- translate e
            case out of
                Left err | reason `isInfixOf` err -> pure ()
                _ -> fail ("unsupported join: " ++ show out)
        reduce n sig e
            | n == (0 :: Int) = Left e
            | otherwise = maybe (Right e) (reduce (n - 1) sig) (stepExpr sig e)
    let lint expr = case lintExpr (initLintConfig flags []) expr of
            Nothing -> pure ()
            Just errs -> fail (showSDocUnsafe (vcat (foldr (:) [] errs)))
    lint conditional
    (_, scoped) <- checked (term (bind (Core.Var outer) (jump unit)))
    case scoped of
        ELam outerTy (ELet bound (EVar 0) (EVar 0)) | outerTy == bound -> pure ()
        _ -> fail ("bad join scope: " ++ show scoped)
    (sf, f) <- checked (Core.App conditional (bit False))
    (st, t) <- checked (Core.App conditional (bit True))
    case (reduce 40 sf f, reduce 40 st t) of
        (Right (ECon _ 0 [] [] [] [] []), Left _) -> pure ()
        result -> fail ("wrong join demand: " ++ show result)
    reject "literal unit" (term (bind (Core.Var outer) (jump forceToken)))
    reject "literal unit" (term (bind (Core.Var outer) (jump (Core.Var (local "other" fakeU unboxedUnitTy)))))
    reject "unsaturated" (term (bind (Core.Var outer) (Core.Var branch)))
    let used =
            Core.Case
                (Core.Var token)
                (local "tokenCase" caseU unboxedUnitTy)
                boolTy
                [Core.Alt (Core.DataAlt unboxedUnitDataCon) [] (Core.Var outer)]
    reject "lifted representation" (term (bind used (jump unit)))
    reject "lifted representation" (term (Core.Let (Core.NonRec table (Core.Lam token (Core.Var outer))) (Core.App (Core.Var table) unit)))
    let mty = mkMaybeTy boolTy
        m = local "tested" mU mty
        m' = local "otherScrutinee" m2U mty
        b1 = local "repeatedCase" b1U mty
        b2 = local "dominatingCase" b2U mty
        x1 = local "repeatedField" x1U boolTy
        x2 = local "dominatingField" x2U boolTy
        match v b field nothing just =
            Core.Case
                (Core.Var v)
                b
                boolTy
                [Core.Alt (Core.DataAlt nothingDataCon) [] nothing, Core.Alt (Core.DataAlt justDataCon) [field] just]
        val dc = Core.App (Core.Var (dataConWorkId dc)) (Core.Type boolTy)
        yes = Core.App (val justDataCon) (bit True)
        no = val nothingDataCon
        choose tested = bind (match m b1 x1 (bit False) (Core.Var x1)) (match tested b2 x2 (bit False) (jump unit))
        same = Core.Lam m (choose m)
        different = Core.Lam m (Core.Lam m' (choose m'))
    lint same
    lint different
    (sy, y) <- checked (Core.App same yes)
    (sn, n) <- checked (Core.App (Core.App different no) yes)
    case (reduce 64 sy y, reduce 64 sn n) of
        (Right (ECon _ 1 [] [] [] [] []), Right (ECon _ 0 [] [] [] [] [])) -> pure ()
        result -> fail ("incorrect repeated-case selection: " ++ show result)
    let nested arg =
            let alias = local "caseAlias" b1U boolTy
                repeated = local "caseAgain" b2U boolTy
                onTrue =
                    Core.Case
                        (Core.Var alias)
                        repeated
                        boolTy
                        [Core.Alt (Core.DataAlt falseDataCon) [] (jump arg), Core.Alt (Core.DataAlt trueDataCon) [] (bit True)]
             in term
                    ( bind
                        diverge
                        ( Core.Case
                            (Core.Var outer)
                            alias
                            boolTy
                            [Core.Alt (Core.DataAlt falseDataCon) [] (bit False), Core.Alt (Core.DataAlt trueDataCon) [] onTrue]
                        )
                    )
    lint (nested unit)
    (su, u) <- checked (Core.App (nested unit) (bit True))
    case reduce 64 su u of
        Right (ECon _ 1 [] [] [] [] []) -> pure ()
        other -> fail ("unreachable jump remained: " ++ show other)
    reject "literal unit" (nested forceToken)
    let inner = asJoinId (local "inner" b1U (mkVisFunTyManyU unboxedUnitTy boolTy)) 1
        innerToken = local "innerToken" b2U unboxedUnitTy
        nestedJoin nestedBinder innerRhs use = term (bind (bit True) (Core.Let (Core.NonRec nestedBinder (Core.Lam innerToken innerRhs)) use))
        innerJump = Core.App (Core.Var inner) unit
        genuine = nestedJoin inner (jump unit) innerJump
    lint genuine
    (sg, g) <- checked (Core.App genuine (bit False))
    case reduce 64 sg g of
        Right (ECon _ 1 [] [] [] [] []) -> pure ()
        other -> fail ("nested tail jump did not return its outer result: " ++ show other)
    reject "literal unit" (nestedJoin inner (jump forceToken) innerJump)
    reject "literal unit" (nestedJoin inner (jump unit) (Core.App (Core.Var inner) forceToken))
    reject "literal unit" (nestedJoin inner (jump unit) (Core.Var inner))
    let ordinaryFn = local "ordinary" b1U (mkVisFunTyManyU unboxedUnitTy boolTy)
    reject "literal unit" (nestedJoin ordinaryFn (jump unit) (Core.App (Core.Var ordinaryFn) unit))
    let y = local "resultArgument" x1U boolTy
        returnsFun = asJoinId (local "returnsFun" joinU (mkVisFunTyManyU unboxedUnitTy (mkVisFunTyManyU boolTy boolTy))) 1
        overapplied =
            Core.Let
                (Core.NonRec returnsFun (Core.Lam token (Core.Lam y (Core.Var y))))
                (Core.App (Core.App (Core.Var returnsFun) unit) (bit True))
        annotation = local "typeMentionsToken" caseU (TermVarTy token)
        typedUse = Core.Case (Core.Var outer) annotation boolTy [Core.Alt Core.DEFAULT [] (Core.Var outer)]
    reject "non-tail" (term (bind (Core.Var outer) (Core.Lam y (jump unit))))
    reject "literal unit" overapplied
    reject "lifted representation" (term (bind typedUse (jump unit)))
    putStrLn "PASS literal unit join, scope, demand, repeated and distinct scrutinees, dead jumps, nested tail joins, and thirteen rejection controls"
