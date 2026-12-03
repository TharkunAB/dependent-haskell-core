{-# LANGUAGE GADTs #-}

-- | Compare the compiler's function-kind coherence with checked kernel terms.
module RawFunCoherence (main) where

import Control.Monad (unless)
import Control.Monad.IO.Class (liftIO)
import DHCore.Dep.Check (Checked (..), checkClosed)
import qualified DHCore.Dep.Syntax as D
import DHCore.DepImport (Binding (..), Imported (..), importBinds)
import GHC (getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Builtin.WiredIn.Types (boolTy, liftedTypeKind, manyDataConTy, matchabilityTy, matchableDataConTy, unmatchableDataConTy)
import qualified GHC.Core as Core
import GHC.Core.Coercion (coercionKind, coercionRole, mkReflCo)
import GHC.Core.Lint (lintExpr)
import GHC.Core.Predicate (mkNomEqPred)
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
import GHC.Types.Var (coreTyLamForAllTyFlag, mkCoVar, mkTyVar)
import GHC.Utils.Outputable (showSDocUnsafe, vcat)
import System.Environment (getArgs)

main :: IO ()
main = do
    [libdir] <- getArgs
    runGhc (Just libdir) $ do
        flags <- getSessionDynFlags
        _ <- setSessionDynFlags flags
        liftIO (checkCoherence flags)

-- | Exercise representational forall evidence and the nominal selector that it supplies.
checkCoherence :: DynFlags -> IO ()
checkCoherence flags = do
    [um, ue, uf, ug, ux, up, ut] <- take 7 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'g'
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
    c <- check "constant" constant
    fapp <- check "applied" term
    let scopedProof (D.RCoSub D.CoAllFunFlag{}) = True
        scopedProof _ = False
        appliedProof (D.RCoSub (D.CoTrans c1 _)) = appliedProof (D.RCoSub c1)
        appliedProof (D.RCoSub (D.CoApp (D.CoGReflFun _ (D.RCoSym gamma)) D.CoRefl{})) = scopedProof gamma
        appliedProof _ = False
        hasCast p (D.ETLam _ rhs) = hasCast p rhs
        hasCast p (D.ECoLam _ _ rhs) = hasCast p rhs
        hasCast p (D.ELam _ rhs) = hasCast p rhs
        hasCast p (D.ECastR _ evidence) = p evidence
        hasCast _ _ = False
    unless (hasCast scopedProof c && hasCast appliedProof fapp) (fail "the imported witness lost its scoped forall or its application proof")
    unless (coercionRole scoped == R.Representational && coercionRole selector == R.Nominal && coercionRole headCo == R.Nominal) (fail "coercion roles")
    unless (eqType (typeKind left) (kind matchableDataConTy) && eqType (typeKind right) (kind (mkTyVarTy m))) (fail "witness kinds")
    unless (eqType appLeft (mkAppTy left boolTy) && eqType appRight (mkAppTy right boolTy)) (fail "applied endpoints")
    putStrLn "PASS constant-body ForAllCo, nominal binder-kind selection and applied witness coherence"

-- | Run native Core Lint, import the binding and compare its checked type.
checked :: DynFlags -> Id -> Core.CoreExpr -> IO D.Expr
checked flags top rhs = do
    case lintExpr (initLintConfig flags []) rhs of
        Just errs -> fail (showSDocUnsafe (vcat (foldr (:) [] errs)))
        Nothing -> pure ()
    case importBinds [Core.NonRec top rhs] of
        Right (Imported sig [Binding _ (Right ty) (Right e)]) ->
            case checkClosed sig e of
                Just (Checked _ actual _) | actual == ty -> pure e
                _ -> fail ("kernel rejected " ++ show (ty, e))
        Right (Imported _ [Binding _ ty e]) -> fail ("unsupported binding " ++ show (ty, e))
        _ -> fail "expected one native binding"
