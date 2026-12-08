{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Compare the compiler's function-kind coherence with checked kernel terms.
module RawFunCoherence (main) where

import Control.Monad (unless)
import Control.Monad.IO.Class (liftIO)
import DHCore.Dep.Check (Checked (..), checkClosed)
import qualified DHCore.Dep.Syntax as D
import DHCore.DepImport (Binding (..), Imported (..), importBinds)
import Data.List (isPrefixOf)
import GHC (getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Builtin.WiredIn.Types (boolTy, liftedTypeKind, manyDataConTy, matchabilityTy, matchableDataConTy, promotedTrueDataCon, trueDataConId, unitTy, unmatchableDataConTy)
import qualified GHC.Core as Core
import GHC.Core.Coercion (coercionKind, coercionRole, mkReflCo, mkUnivCo)
import GHC.Core.Lint (lintExpr)
import GHC.Core.Predicate (mkNomEqPred, mkReprEqPred)
import GHC.Core.TyCo.Compare (eqType)
import qualified GHC.Core.TyCo.Rep as R
import GHC.Core.Type (mkAppTy, mkTyVarTy, typeKind)
import GHC.Core.Utils (exprType)
import GHC.Data.FastString (fsLit)
import GHC.Data.Pair (Pair (..))
import GHC.Driver.Config.Core.Lint (initLintConfig)
import GHC.Driver.Session (DynFlags)
import GHC.Types.Id (Id, mkSysLocal)
import GHC.Types.Name (mkSystemName, mkSystemVarName)
import GHC.Types.Name.Occurrence (mkTyVarOcc)
import GHC.Types.Unique.Supply (mkSplitUniqSupplyGrimily, uniqsFromSupply)
import GHC.Types.Var (VarBndr (Bndr), coreTyLamForAllTyFlag, isCoVar, mkCoVar, mkTyVar)
import GHC.Utils.Outputable (showSDocUnsafe, vcat)
import System.Environment (getArgs)

main :: IO ()
main = do
    [libdir] <- getArgs
    runGhc (Just libdir) $ do
        flags <- getSessionDynFlags
        _ <- setSessionDynFlags flags
        liftIO (checkCoherence flags >> checkNominalBinder flags)

-- | Exercise representational forall evidence and the nominal selector that it supplies.
checkCoherence :: DynFlags -> IO ()
checkCoherence flags = do
    [um, ue, uf, ug, ux, up, ut, uc, ur] <- take 9 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'g'
    let tv u n = mkTyVar (mkSystemName u (mkTyVarOcc n))
        m = tv um "m" matchabilityTy
        equality = mkCoVar (mkSystemVarName ue (fsLit "flag")) (mkNomEqPred matchableDataConTy (mkTyVarTy m))
        kind flag = R.FunTy R.FTF_T_T flag manyDataConTy liftedTypeKind liftedTypeKind
        f = tv uf "f" (kind matchableDataConTy)
        g = tv ug "g" (kind matchableDataConTy)
        x = mkSysLocal (fsLit "x") ux manyDataConTy (mkAppTy (mkTyVarTy f) boolTy)
        vis = coreTyLamForAllTyFlag
        kco = R.FunCo R.Nominal R.FTF_T_T R.FTF_T_T (R.CoVarCo equality) (R.Refl manyDataConTy) (R.Refl liftedTypeKind) (R.Refl liftedTypeKind)
        scoped = R.ForAllCo g vis vis (R.Refl unmatchableDataConTy) (R.MCo kco) (mkReflCo R.Representational matchabilityTy)
        selector = R.SelCo (R.SelForAll R.SelKind) scoped
        headCo = R.GRefl R.Nominal (mkTyVarTy f) (R.MCo selector)
        argCo = R.AppCo headCo (R.Refl boolTy)
        term = foldr Core.Lam (Core.Cast (Core.Var x) (R.SubCo argCo)) [m, equality, f, x]
        Pair left right = coercionKind headCo
        Pair appLeft appRight = coercionKind argCo
        Pair t1 _ = coercionKind scoped
        poly = mkSysLocal (fsLit "poly") up manyDataConTy t1
        constant = foldr Core.Lam (Core.Cast (Core.Var poly) scoped) [m, equality, poly]
        check label rhs = checked flags (mkSysLocal (fsLit label) ut manyDataConTy (exprType rhs)) rhs
        dependentScoped = R.ForAllCo g vis vis (R.Refl unmatchableDataConTy) (R.MCo kco) (mkReflCo R.Representational (mkAppTy (mkTyVarTy g) boolTy))
        Pair depSource _ = coercionKind dependentScoped
        depValue = mkSysLocal (fsLit "dependent") up manyDataConTy depSource
        dependent = foldr Core.Lam (Core.Cast (Core.Var depValue) dependentScoped) [m, equality, depValue]
        other = mkCoVar (mkSystemVarName uc (fsLit "other")) (mkNomEqPred boolTy unitTy)
        changing = R.ForAllCo g vis vis (R.Refl unmatchableDataConTy) (R.MCo kco) (R.AppCo (R.Refl (mkTyVarTy g)) (R.CoVarCo other))
        nominalTerm = foldr Core.Lam (Core.Cast (Core.Var depValue) (R.SubCo changing)) [m, equality, other, depValue]
        otherR = mkCoVar (mkSystemVarName ur (fsLit "otherR")) (mkReprEqPred boolTy unitTy)
        repBody =
            R.FunCo
                R.Representational
                R.FTF_T_T
                R.FTF_T_T
                (R.Refl unmatchableDataConTy)
                (R.Refl manyDataConTy)
                (mkReflCo R.Representational (mkAppTy (mkTyVarTy g) boolTy))
                (R.CoVarCo otherR)
        mkScoped kindC bco = R.ForAllCo g vis vis (R.Refl unmatchableDataConTy) (R.MCo kindC) bco
        termAt extras c0 =
            let Pair l _ = coercionKind c0
                arg = mkSysLocal (fsLit "value") up manyDataConTy l
             in foldr Core.Lam (Core.Cast (Core.Var arg) c0) (m : equality : extras ++ [arg])
        repTerm = termAt [otherR] (mkScoped kco repBody)
        arbitrary l r = mkUnivCo (R.PluginProv "unsupported body or kind") [] R.Nominal l r
        badK = arbitrary liftedTypeKind boolTy
        changeKind arg result = R.FunCo R.Nominal R.FTF_T_T R.FTF_T_T (R.CoVarCo equality) (R.Refl manyDataConTy) arg result
        constRep = mkReflCo R.Representational boolTy
        wrongRole = R.SubCo (mkScoped kco (R.SubCo (R.AppCo (R.Refl (mkTyVarTy g)) (R.CoVarCo other))))
        unavailable = R.SubCo (mkScoped kco (arbitrary (mkAppTy (mkTyVarTy g) boolTy) (mkAppTy (mkTyVarTy g) unitTy)))
        reject label reason term0 = case importBinds [Core.NonRec (mkSysLocal (fsLit label) ut manyDataConTy (exprType term0)) term0] of
            Right (Imported _ [Binding _ _ (Left err) _]) | reason `isPrefixOf` err -> pure ()
            otherResult ->
                fail
                    ( label ++ ": expected " ++ reason ++ ", " ++ case otherResult of
                        Right (Imported _ [Binding _ _ out _]) -> show out
                        _ -> "missing binding"
                    )
    d <- check "dependent" dependent
    nom <- check "nominalBody" nominalTerm
    rep <- check "representationalBody" repTerm
    let indexCo = changeKind (R.CoVarCo other) (R.Refl liftedTypeKind)
        indexBinder = tv ug "indexF" (R.FunTy R.FTF_T_T matchableDataConTy manyDataConTy boolTy liftedTypeKind)
        atIndex c0 = R.ForAllCo indexBinder vis vis (R.Refl unmatchableDataConTy) (R.MCo c0) constRep
        badIndexRole = changeKind (R.SubCo (R.CoVarCo other)) (R.Refl liftedTypeKind)
    index <- check "indexDomain" (termAt [other] (atIndex (R.FunCo R.Nominal R.FTF_T_T R.FTF_T_T (R.Refl matchableDataConTy) (R.Refl manyDataConTy) (R.CoVarCo other) (R.Refl liftedTypeKind))))
    indexAndFlag <- check "changedIndexDomainAndFlag" (termAt [other] (atIndex indexCo))
    reject "indexDomainWrongRole" "non-nominal component in function-kind coercion:" (termAt [other] (atIndex badIndexRole))
    reject "wrongRole" "wrong body role in nominal forall" (termAt [other] wrongRole)
    reject "unavailableBody" "unsupported nominal coercion:" (termAt [] unavailable)
    reject "changedDomain" "unsupported kind coercion:" (termAt [] (mkScoped (changeKind badK (R.Refl liftedTypeKind)) constRep))
    reject "changedCodomain" "unsupported kind coercion:" (termAt [] (mkScoped (changeKind (R.Refl liftedTypeKind) badK) constRep))
    c <- check "constant" constant
    fapp <- check "applied" term
    let scopedProof (D.RCoAllD _ _ (D.KCoFunK D.CoVar{} (D.KCoRefl D.KType) (D.KCoRefl D.KType)) _) = True
        scopedProof _ = False
        appliedProof (D.RCoSub (D.CoTrans c1 _)) = appliedProof (D.RCoSub c1)
        appliedProof (D.RCoSub (D.CoApp (D.CoGReflFun _ (D.KCoAllDom gamma)) D.CoRefl{})) = scopedProof gamma
        appliedProof _ = False
        hasCast p (D.ETLam _ _ rhs) = hasCast p rhs
        hasCast p (D.ECoLam _ _ rhs) = hasCast p rhs
        hasCast p (D.ECoLamR _ _ rhs) = hasCast p rhs
        hasCast p (D.ELam _ _ _ rhs) = hasCast p rhs
        hasCast p (D.ECastR _ evidence) = p evidence
        hasCast _ _ = False
        depProof (D.RCoTrans (D.RCoAllD _ _ (D.KCoFunK D.CoVar{} (D.KCoRefl D.KType) (D.KCoRefl D.KType)) _) _) = True
        depProof (D.RCoAllD _ _ (D.KCoFunK D.CoVar{} (D.KCoRefl D.KType) (D.KCoRefl D.KType)) _) = True
        depProof _ = False
        nominalProof (D.RCoSub (D.CoTrans (D.CoAllD _ _ (D.KCoFunK D.CoVar{} (D.KCoRefl D.KType) (D.KCoRefl D.KType)) _) _)) = True
        nominalProof (D.RCoSub (D.CoAllD _ _ (D.KCoFunK D.CoVar{} (D.KCoRefl D.KType) (D.KCoRefl D.KType)) _)) = True
        nominalProof _ = False
        representationalProof (D.RCoTrans (D.RCoAllD _ _ (D.KCoFunK D.CoVar{} (D.KCoRefl D.KType) (D.KCoRefl D.KType)) (D.RCoArr _ _ _ _ D.RCoVar{})) _) = True
        representationalProof (D.RCoAllD _ _ (D.KCoFunK D.CoVar{} (D.KCoRefl D.KType) (D.KCoRefl D.KType)) (D.RCoArr _ _ _ _ D.RCoVar{})) = True
        representationalProof _ = False
        indexProof (D.RCoAllD _ _ (D.KCoFunK (D.CoRefl _) (D.KCoTy D.CoVar{}) (D.KCoRefl D.KType)) _) = True
        indexProof _ = False
        indexAndFlagProof (D.RCoAllD _ _ (D.KCoFunK D.CoVar{} (D.KCoTy D.CoVar{}) (D.KCoRefl D.KType)) _) = True
        indexAndFlagProof _ = False
    unless (hasCast indexProof index && hasCast indexAndFlagProof indexAndFlag) (fail "the nominal index domain evidence was lost")
    unless (hasCast nominalProof nom && hasCast representationalProof rep) (fail "the imported composition lost its nominal or representational body")
    unless (hasCast depProof d && hasCast scopedProof c && hasCast appliedProof fapp) (fail "the imported witness lost its scoped forall or its application proof")
    unless (coercionRole scoped == R.Representational && coercionRole selector == R.Nominal && coercionRole headCo == R.Nominal) (fail "coercion roles")
    unless (eqType (typeKind left) (kind matchableDataConTy) && eqType (typeKind right) (kind (mkTyVarTy m))) (fail "witness kinds")
    unless (eqType appLeft (mkAppTy left boolTy) && eqType appRight (mkAppTy right boolTy)) (fail "applied endpoints")
    putStrLn "PASS forall binder-kind coherence, dependent bodies at both roles, and four malformed or unsupported evidence controls"

-- | Keep the nominal evidence in the type of the following binder.
checkNominalBinder :: DynFlags -> IO ()
checkNominalBinder flags = do
    [ua, ub, ux, uc, up, ut] <- take 6 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'h'
    let tv u n = mkTyVar (mkSystemName u (mkTyVarOcc n))
        a = tv ua "a" liftedTypeKind
        b = tv ub "b" liftedTypeKind
        x = tv ux "x" (mkTyVarTy a)
        eq = mkCoVar (mkSystemVarName uc (fsLit "ab")) (mkNomEqPred (mkTyVarTy a) (mkTyVarTy b))
        castX = R.CastTy (mkTyVarTy x) (R.CoVarCo eq)
        inner = mkCoVar (mkSystemVarName up (fsLit "inner")) (mkNomEqPred castX castX)
        witness = foldr Core.Lam (Core.Var trueDataConId) [a, b, x, eq, inner]
        headType = exprType witness
        usedForall (R.ForAllTy _ (Bndr v _) t) = isCoVar v || usedForall t
        usedForall _ = False
        hasBinder (D.ETLam _ _ body) = hasBinder body
        hasBinder (D.ECoLam _ _ (D.ECoLam (D.TTm (D.ECast _ (D.CoVar _))) _ _)) = True
        hasBinder _ = False
    unless (usedForall headType) (fail "expected a used nominal coercion forall")
    imported <- checked flags (mkSysLocal (fsLit "boundNominal") ut manyDataConTy headType) witness
    unless (hasBinder imported) (fail ("lost the dependency on nominal evidence: " ++ show imported))
    let index = R.TyConApp promotedTrueDataCon []
        applied = Core.mkApps witness [Core.Type boolTy, Core.Type boolTy, Core.Type index, Core.Coercion (R.Refl boolTy), Core.Coercion (R.Refl index)]
    _ <- checked flags (mkSysLocal (fsLit "appliedNominal") ut manyDataConTy (exprType applied)) applied
    putStrLn "PASS used nominal ForAllTy and its dependent evidence applications"

-- | Run native Core Lint, import the binding and compare its checked type.
checked :: DynFlags -> Id -> Core.CoreExpr -> IO D.Expr
checked flags top rhs = do
    case lintExpr (initLintConfig flags []) rhs of
        Just errs -> fail (showSDocUnsafe (vcat (foldr (:) [] errs)))
        Nothing -> pure ()
    case importBinds [Core.NonRec top rhs] of
        Right (Imported sig [Binding _ (Right ty) (Right e) _]) ->
            case checkClosed sig e of
                Just (Checked _ actual _) | actual == ty -> pure e
                _ -> fail ("kernel rejected " ++ show (ty, e))
        Right (Imported _ [Binding _ ty e _]) -> fail ("unsupported binding " ++ show (ty, e))
        _ -> fail "expected one native binding"
