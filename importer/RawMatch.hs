{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check both saved application projections and malformed nominal premises.
module RawMatch (main) where

import Control.Monad.IO.Class (liftIO)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RCo (..), Ty (..), matchableTy, reflect, unmatchableTy, unreflect)
import DHCore.DepImport (Binding (..), Imported (..), importBinds)
import Data.List (isPrefixOf)
import Data.Nat.Dependent (Nat (..))
import GHC (getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Builtin.WiredIn.Types (boolTy, liftedTypeKind, manyDataConTy, matchabilityTy, matchableDataCon, matchableDataConTy, trueDataCon, unmatchableDataCon, unmatchableDataConTy)
import qualified GHC.Core as Core
import GHC.Core.Coercion (matchableAppProjectionRule)
import GHC.Core.DataCon (dataConWorkId)
import GHC.Core.Lint (lintExpr)
import GHC.Core.Predicate (mkNomEqPred)
import qualified GHC.Core.TyCo.Rep as R
import GHC.Core.Type (mkAppTy)
import GHC.Core.Utils (exprType)
import GHC.Data.FastString (fsLit)
import GHC.Driver.Config.Core.Lint (initLintConfig)
import GHC.Driver.Session (DynFlags)
import GHC.Types.Basic (LeftOrRight (..))
import GHC.Types.Id (mkSysLocal)
import GHC.Types.Name (mkSysTvName, mkSystemVarName)
import GHC.Types.Unique.Supply (mkSplitUniqSupplyGrimily, uniqsFromSupply)
import qualified GHC.Types.Var as Var
import GHC.Utils.Outputable (showSDocUnsafe, vcat)
import System.Environment (getArgs)

main :: IO ()
main = do
    [libdir] <- getArgs
    runGhc (Just libdir) $ do
        flags <- getSessionDynFlags
        _ <- setSessionDynFlags flags
        liftIO (checkProjections flags)

-- | A projection transports an argument or a value of an applied type constructor.
checkProjections :: DynFlags -> IO ()
checkProjections flags = do
    [uf, ug, ua, ub, uco, ux, utop, um] <- take 8 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'p'
    let tv u s = Var.mkTyVar (mkSysTvName u (fsLit s))
        rhs m side saved =
            let k = R.mkVisFunTyMany m liftedTypeKind liftedTypeKind
                f = tv uf "f" k
                g = tv ug "g" k
                a = tv ua "a" liftedTypeKind
                b = tv ub "b" liftedTypeKind
                [tf, tg, ta, tb] = map R.TyVarTy [f, g, a, b]
                fa = mkAppTy tf ta
                cv = Var.mkCoVar (mkSystemVarName uco (fsLit "eq")) (mkNomEqPred fa (mkAppTy tg tb))
                project = R.AxiomCo (snd (matchableAppProjectionRule side)) (R.CoVarCo cv : saved tf ta tg tb)
                (argTy, proof) = case side of
                    CLeft -> (fa, R.AppCo project (R.Refl ta))
                    CRight -> (ta, project)
                x = mkSysLocal (fsLit "x") ux manyDataConTy argTy
             in foldr Core.Lam (Core.Cast (Core.Var x) (R.SubCo proof)) [f, g, a, b, cv, x]
        good f a g b = map R.Refl [f, a, g, b]
        wrongEnd f a g _ = map R.Refl [f, a, g, a]
        wrongRole f a g b = R.GRefl R.Representational f R.MRefl : map R.Refl [a, g, b]
        imported label declared e = case importBinds [Core.NonRec (mkSysLocal (fsLit label) utop manyDataConTy declared) e] of
            Right (Imported sig [Binding _ (Right ty) translated _]) -> pure (sig, ty, translated)
            _ -> fail (label ++ ": missing binding or declared type")
        contains side (ETLam _ e) = contains side e
        contains side (ECoLam _ _ e) = contains side e
        contains side (ELam _ e) = contains side e
        contains CLeft (ECastR _ (RCoSub (CoApp (CoAppL (CoVar _)) _))) = True
        contains CRight (ECastR _ (RCoSub (CoAppR (CoVar _)))) = True
        contains _ _ = False
        valid side = do
            let e = rhs matchableDataConTy side good
            case lintExpr (initLintConfig flags []) e of
                Just errors -> fail (showSDocUnsafe (vcat (foldr (:) [] errors)))
                Nothing -> pure ()
            (sig, ty, translated) <- imported "projection" (exprType e) e
            case translated of
                Right term | contains side term -> case checkClosed sig term of
                    Just (Checked _ actual _) | actual == ty -> pure ()
                    _ -> fail "the kernel rejected the projection"
                _ -> fail ("missing projection: " ++ show translated)
        invalid label m saved = do
            let e = rhs m CRight saved
                declared = exprType (rhs m CRight good)
            (_, _, translated) <- imported label declared e
            case translated of
                Left err | "matchable projection without matching nominal application evidence:" `isPrefixOf` err -> pure ()
                _ -> fail (label ++ ": expected the importer to reject the projection, got " ++ show translated)
    mapM_ valid [CLeft, CRight]
    invalid "wrongEnd" matchableDataConTy wrongEnd
    invalid "wrongRole" matchableDataConTy wrongRole
    invalid "unmatchable" unmatchableDataConTy good
    let m = tv um "m" matchabilityTy
        f = tv ug "f" (R.mkVisFunTyMany (R.TyVarTy m) liftedTypeKind liftedTypeKind)
        x = mkSysLocal (fsLit "x") ux manyDataConTy boolTy
        openFlag = foldr Core.Lam (Core.Var x) [m, f, x]
        top = mkSysLocal (fsLit "openFlag") utop manyDataConTy (exprType openFlag)
    case lintExpr (initLintConfig flags []) openFlag of
        Just errors -> fail (showSDocUnsafe (vcat (foldr (:) [] errors)))
        Nothing -> pure ()
    case importBinds [Core.NonRec top openFlag] of
        Right (Imported sig [Binding _ (Right t@(TAll _ (KTy TMatchability) (TAll _ (KFun (TVar Zero) KType KType) _))) (Right e) _]) ->
            case checkClosed sig e of
                Just (Checked _ actual _) | actual == t -> pure ()
                _ -> fail "the kernel rejected a scoped matchability operand"
        _ -> fail "the importer lost a scoped matchability operand"
    let opaque = Core.Lam m (rhs (R.TyVarTy m) CRight good)
    (_, _, projected) <- imported "abstractProjection" (exprType opaque) opaque
    case projected of
        Left err | "matchable projection without matching nominal application evidence:" `isPrefixOf` err -> pure ()
        _ -> fail "the importer projected through an abstract matchability operand"
    let keep label ty hasFlag = do
            let z = mkSysLocal (fsLit "z") ux manyDataConTy ty
                term = Core.Lam z (Core.Var z)
            case lintExpr (initLintConfig flags []) term of
                Just errors -> fail (showSDocUnsafe (vcat (foldr (:) [] errors)))
                Nothing -> pure ()
            (sig, t, translated) <- imported label (exprType term) term
            case (t, translated) of
                (TArr arrow dom cod, Right expr) | arrow == unmatchableTy && dom == cod && hasFlag dom ->
                    case checkClosed sig expr of
                        Just (Checked _ actual _) | actual == t -> pure ()
                        _ -> fail (label ++ ": kernel rejected the identity")
                _ -> fail (label ++ ": lost a type or lambda matchability flag")
        a = tv ua "a" liftedTypeKind
        underFlags (mTy, expected) = do
            let arrow = R.mkVisFunTyMany mTy boolTy boolTy
                quantified = R.ForAllTy mTy (Var.Bndr a Var.coreTyLamForAllTyFlag) (R.TyVarTy a)
            keep "arrowFlag" arrow (\t -> case t of TArr m' _ _ -> m' == expected; _ -> False)
            keep "forallFlag" quantified (\t -> case t of TAll m' KType _ -> m' == expected; _ -> False)
    mapM_ underFlags [(matchableDataConTy, matchableTy), (unmatchableDataConTy, unmatchableTy)]
    let literal (dc, flag) = do
            let term = Core.Var (dataConWorkId dc)
            (sig, t, translated) <- imported "literal" (exprType term) term
            case translated of
                Right e@(EMatch f') | f' == flag && t == TMatchability && reflect e == TTm e && unreflect (TTm e) == e ->
                    case checkClosed sig e of
                        Just (Checked _ TMatchability _) -> pure ()
                        _ -> fail "the kernel rejected a Matchability constructor"
                _ -> fail "the value and index translations of a Matchability constructor disagree"
    mapM_ literal [(matchableDataCon, Matchable), (unmatchableDataCon, Unmatchable)]
    let wrong = R.mkVisFunTyMany boolTy boolTy boolTy
        z = mkSysLocal (fsLit "z") ux manyDataConTy wrong
        illKinded = Core.Lam z (Core.Var z)
        badTop = mkSysLocal (fsLit "wrongKind") utop manyDataConTy (exprType illKinded)
    case importBinds [Core.NonRec badTop illKinded] of
        Right (Imported _ [Binding _ _ (Left err) _]) | "arrow metadata of the wrong kind:" `isPrefixOf` err -> pure ()
        _ -> fail "the importer accepted arrow metadata of the wrong kind"
    let input = mkSysLocal (fsLit "input") ux manyDataConTy matchabilityTy
        binder = mkSysLocal (fsLit "scrut") uco manyDataConTy matchabilityTy
        inner = mkSysLocal (fsLit "inner") ua manyDataConTy boolTy
        caseRhs t alts = Core.Lam input (Core.Case (Core.Var input) binder t alts)
        defaultArm = Core.Alt Core.DEFAULT []
        matchArm = Core.Alt (Core.DataAlt matchableDataCon) []
        litM = Core.Var (dataConWorkId matchableDataCon)
        lambda = Core.Lam inner (Core.Var binder)
        covered = caseRhs (exprType lambda) [defaultArm lambda, matchArm (Core.Lam inner litM)]
        defaultOnly = caseRhs matchabilityTy [defaultArm litM]
        checkedCase label e = do
            case lintExpr (initLintConfig flags []) e of
                Just errors -> fail (showSDocUnsafe (vcat (foldr (:) [] errors)))
                Nothing -> pure ()
            (sig, t, translated) <- imported label (exprType e) e
            case translated of
                Right term -> case checkClosed sig term of
                    Just (Checked _ actual _) | actual == t -> pure (sig, term)
                    _ -> fail (label ++ ": kernel rejected the case")
                Left err -> fail (label ++ ": " ++ err)
        rejectedCase label prefix alts = do
            let e = caseRhs matchabilityTy alts
            (_, _, translated) <- imported label (exprType e) e
            case translated of
                Left err | prefix `isPrefixOf` err -> pure ()
                _ -> fail (label ++ ": expected case rejection: " ++ show translated)
    (_, withDefault) <- checkedCase "covered" covered
    case withDefault of
        ELam TMatchability (ECaseMatch (EVar Zero) _ (ELam _ (EMatch Matchable)) (ELam _ (EMatch Unmatchable))) -> pure ()
        _ -> fail "the default arm lost its case binder under a lambda"
    (caseSig, strict) <- checkedCase "strictDefault" defaultOnly
    let loop = EApp strict (EFix TMatchability (EVar Zero))
    case checkClosed caseSig loop of
        Just (Checked ws _ d) -> case eval caseSig ws (iterate Succ Zero !! 6) loop d of
            OutOfFuel _ _ _ -> pure ()
            _ -> fail "a default-only Matchability case returned before the scrutinee"
        _ -> fail "the kernel rejected the strictness control"
    rejectedCase "missing" "no Matchability alternative" [matchArm litM]
    rejectedCase "duplicate" "duplicate Matchability alternative" [defaultArm litM, defaultArm litM]
    rejectedCase "foreignConstructor" "invalid Matchability constructor or alternative binders" [defaultArm litM, Core.Alt (Core.DataAlt trueDataCon) [] litM]
    rejectedCase "extraBinder" "invalid Matchability constructor or alternative binders" [Core.Alt (Core.DataAlt matchableDataCon) [inner] litM]
    putStrLn "PASS raw matchability operands, projections, enum cases and rejection controls"
