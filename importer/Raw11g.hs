{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Raw Core accepting and rejecting controls for Slice 11g importer coverage:

  1. Computed-index @DEFAULT [cv]@ alias proofs ('isNativeIndexAliasAlt'):
     valid alias checks in the kernel; swapped endpoints, forged right-hand
     side, multi-binder @DEFAULT@, and escaping alias binder fail closed.
  2. Dead vs live trailing proof binders on non-vanilla GADT constructors:
     dead trailing proof checks in 'DepIndexAlias'; live trailing proof fails
     closed.
  3. Inlined transparent helper axiom reductions ('DepInlineHelperAxiom'):
     valid helper reductions check; forged reduction fails closed.
  4. 'trTransCo' / 'bridgeCastTy' cast-proof bridging:
     distinct 'TCast' proofs ('CoGReflFun') and casted 'TFam' arguments
     ('CoFamilyCong') bridge and check in the kernel; mismatched non-cast
     middles fail closed.
  5. Global 'R.TermVarTy' resolution:
     unbound global source-table 'Id' resolves and checks; unbound
     'WithheldBodyId' and unbound non-source-table 'Id' fail closed.
-}
module Raw11g (run) where

import Control.Monad (foldM, unless)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.DepImport (
    Binding (..),
    ExtEnv (..),
    Imported (..),
    importBinds,
    importBindsForFamilies,
 )
import DHCoreHost.CheckedEnv (CheckOutcome (..), CheckedEnv, checkAndExtendEnv, initCheckedEnv)
import DHCoreHost.GhcExport (CompiledCore (..), compileToDependentCore)
import DHCoreHost.OHS (OhsStatus (..))
import Data.List (isInfixOf)
import qualified Data.Map.Strict as Map
import GHC.Builtin.WiredIn.Types (
    boolTy,
    liftedTypeKind,
    manyDataConTy,
    matchabilityTy,
    matchableDataConTy,
    trueDataConId,
    unmatchableDataConTy,
 )
import qualified GHC.Core as C
import GHC.Core.Coercion (mkReflCo)
import GHC.Core.Coercion.Axiom (CoAxiomRule (..))
import GHC.Core.DataCon (DataCon, promoteDataCon)
import GHC.Core.Predicate (mkNomEqPred)
import qualified GHC.Core.TyCo.Rep as R
import GHC.Core.TyCon (TyCon, tyConDataCons)
import GHC.Core.Type (mkAppTy, mkTyConApp, mkTyVarTy, splitFunTys, splitTyConApp_maybe)
import GHC.Core.Unfold (defaultUnfoldingOpts)
import GHC.Core.Unfold.Make (mkSimpleUnfolding)
import GHC.Data.FastString (fsLit)
import GHC.Data.Pair (Pair (..))
import GHC.Types.Id (Id, idName, idType, mkGlobalId, mkSysLocal, setIdUnfolding, sourceTableId_maybe)
import GHC.Types.Id.Info (IdDetails (..), vanillaIdInfo)
import GHC.Types.Name (getOccString, mkExternalName, mkOccName, mkSystemName, mkSystemVarName, nameModule, varName)
import GHC.Types.Name.Occurrence (mkTyVarOcc)
import GHC.Types.SrcLoc (noSrcSpan)
import GHC.Types.Unique.Supply (mkSplitUniqSupplyGrimily, uniqsFromSupply)
import GHC.Types.Var (VarBndr (Bndr), coreTyLamForAllTyFlag, mkCoVar, mkTyVar, setIdDetails)
import System.Directory (createDirectoryIfMissing)
import System.FilePath ((</>))

-- | Build a nominal forged 'AxiomCo' claiming @l ~ r@ to test fail-closed rejection.
mkForgedEq :: R.Type -> R.Type -> R.Coercion
mkForgedEq l r =
    R.AxiomCo (BuiltInRule (fsLit "raw-11g-probe") R.Nominal [] (\_ -> Just (Pair l r))) []

-- | Peel leading 'ForAllTy', 'DepFunTy', and 'FunTy' binders to reach the result type.
peelResultTy :: R.Type -> R.Type
peelResultTy (R.ForAllTy _ _ body) = peelResultTy body
peelResultTy (R.DepFunTy _ _ body) = peelResultTy body
peelResultTy (R.FunTy _ _ _ _ body) = peelResultTy body
peelResultTy t = t

-- | Extract the first two constructors of a datatype, failing cleanly if absent.
twoDataCons :: String -> TyCon -> IO (DataCon, DataCon)
twoDataCons label tc = case tyConDataCons tc of
    c0 : c1 : _ -> pure (c0, c1)
    _ -> fail ("Raw11g: expected at least two constructors for " ++ label)

-- | Extract the first constructor of a datatype, failing cleanly if absent.
firstDataCon :: String -> TyCon -> IO DataCon
firstDataCon label tc = case tyConDataCons tc of
    c0 : _ -> pure c0
    [] -> fail ("Raw11g: expected at least one constructor for " ++ label)

-- | Find a top-level binder by occurrence name in a compiled Core program.
findTopId :: String -> [C.CoreBind] -> IO Id
findTopId occ binds = case [v | v <- concatMap C.bindersOf binds, getOccString v == occ] of
    v : _ -> pure v
    [] -> fail ("Raw11g: missing top-level binder " ++ occ)

{- | Check every binding in @binds@ through the kernel telescope ('CheckedEnv'),
expecting every listed @acceptNames@ binding to pass.
-}
checkAllPass :: String -> CompiledCore -> ExtEnv -> [C.CoreBind] -> [String] -> IO ()
checkAllPass label cc ext binds acceptNames =
    case importBindsForFamilies (ccPlatform cc) (ccFamilies cc) ext binds of
        Left err -> fail ("Raw11g (" ++ label ++ "): import failed: " ++ err)
        Right (Imported sig bs) -> do
            cenv0 <- either (fail . (("Raw11g (" ++ label ++ "): ") ++)) pure (initCheckedEnv False False False sig)
            checked <- foldM step (cenv0, []) bs
            let passed = snd checked
            mapM_
                ( \nm ->
                    unless (nm `elem` passed) $
                        fail ("Raw11g (" ++ label ++ "): expected binding did not pass: " ++ nm)
                )
                acceptNames
  where
    step :: (CheckedEnv, [String]) -> Binding -> IO (CheckedEnv, [String])
    step (cenv, acc) (Binding nm tyRes exprRes tr) = do
        ty <- either (fail . (("Raw11g (" ++ label ++ " " ++ nm ++ " ty): ") ++)) pure tyRes
        expr <- either (fail . (("Raw11g (" ++ label ++ " " ++ nm ++ " expr): ") ++)) pure exprRes
        let st = if tr then OhsTransparent else OhsVerified
        case checkAndExtendEnv cenv nm st ty expr of
            CheckPassed cenv' _ _ -> pure (cenv', nm : acc)
            CheckFailed _ msg -> fail ("Raw11g (" ++ label ++ " " ++ nm ++ "): kernel rejected: " ++ msg)
            CheckScopeError msg -> fail ("Raw11g (" ++ label ++ " " ++ nm ++ "): scope error: " ++ msg)

{- | Check prefix bindings through 'CheckedEnv' and require the final binding
@target@ to fail either translation (matching @needle@) or the kernel check.
-}
checkLastRejects :: String -> CompiledCore -> ExtEnv -> [C.CoreBind] -> String -> String -> IO ()
checkLastRejects label cc ext binds target needle =
    case importBindsForFamilies (ccPlatform cc) (ccFamilies cc) ext binds of
        Left err ->
            unless (null needle || needle `isInfixOf` err) $
                fail ("Raw11g (" ++ label ++ "): unexpected import error: " ++ err)
        Right (Imported sig bs) -> do
            cenv0 <- either (fail . (("Raw11g (" ++ label ++ "): ") ++)) pure (initCheckedEnv False False False sig)
            go cenv0 False bs
  where
    go _ True [] = pure ()
    go _ False [] = fail ("Raw11g (" ++ label ++ "): missing target binding " ++ target)
    go cenv seen (Binding nm tyRes exprRes tr : rest)
        | nm == target = case (tyRes, exprRes) of
            (Left err, _) -> checkNeedle err >> go cenv True rest
            (_, Left err) -> checkNeedle err >> go cenv True rest
            (Right ty, Right expr) -> do
                let st = if tr then OhsTransparent else OhsVerified
                case checkAndExtendEnv cenv nm st ty expr of
                    CheckPassed{} -> fail ("Raw11g (" ++ label ++ "): kernel unexpectedly accepted " ++ target)
                    CheckFailed _ _ -> go cenv True rest
                    CheckScopeError _ -> go cenv True rest
        | otherwise = do
            ty <- either (fail . (("Raw11g (" ++ label ++ " prefix " ++ nm ++ " ty): ") ++)) pure tyRes
            expr <- either (fail . (("Raw11g (" ++ label ++ " prefix " ++ nm ++ " expr): ") ++)) pure exprRes
            let st = if tr then OhsTransparent else OhsVerified
            case checkAndExtendEnv cenv nm st ty expr of
                CheckPassed cenv' _ _ -> go cenv' seen rest
                CheckFailed _ msg -> fail ("Raw11g (" ++ label ++ " prefix " ++ nm ++ "): kernel rejected: " ++ msg)
                CheckScopeError msg -> fail ("Raw11g (" ++ label ++ " prefix " ++ nm ++ "): scope error: " ++ msg)
    checkNeedle err =
        unless (null needle || needle `isInfixOf` err) $
            fail ("Raw11g (" ++ label ++ "): unexpected rejection for " ++ target ++ ": " ++ err)

-- | Run all Slice 11g raw Core controls.
run :: FilePath -> FilePath -> FilePath -> FilePath -> FilePath -> IO ()
run libdir outDir aliasFile helperFile globalFile = do
    let aliasOut = outDir </> "alias-o0"
        helperOut = outDir </> "helper-o0"
        globalOut = outDir </> "global-o0"
    createDirectoryIfMissing True aliasOut
    createDirectoryIfMissing True helperOut
    createDirectoryIfMissing True globalOut
    ccAlias <- compileToDependentCore [] libdir aliasOut 0 aliasFile
    ccHelper <- compileToDependentCore [] libdir helperOut 0 helperFile
    ccGlobal <- compileToDependentCore [] libdir globalOut 0 globalFile
    checkAliasControls ccAlias
    checkHelperControls ccHelper
    checkTransCastBridgeControls ccGlobal
    checkGlobalTermVarControls ccGlobal
    putStrLn "PASS Raw11g"

-- | Controls 1 and 2: DEFAULT [cv] alias proofs and dead vs live non-vanilla GADT proof binders.
checkAliasControls :: CompiledCore -> IO ()
checkAliasControls cc = do
    let binds = ccBinds cc
        ext = ccExtEnv cc
    cmpNatId <- findTopId "cmpNat" binds
    ordWId <- findTopId "cmpOrdW" binds
    mergeId <- findTopId "mergeGHeap" binds
    ordWTc <- case splitTyConApp_maybe (peelResultTy (idType ordWId)) of
        Just (tc, _) -> pure tc
        Nothing -> fail "Raw11g: cannot extract OrdW TyCon"
    ord3Tc <- case splitTyConApp_maybe (peelResultTy (idType cmpNatId)) of
        Just (tc, _) -> pure tc
        Nothing -> fail "Raw11g: cannot extract Ord3 TyCon"
    natTc <- case splitFunTys (idType cmpNatId) of
        (_, arg0 : _, _) -> case splitTyConApp_maybe (R.scaledThing arg0) of
            Just (tc, _) -> pure tc
            Nothing -> fail "Raw11g: cannot extract Nat TyCon"
        _ -> fail "Raw11g: cmpNat missing argument"
    (gheapTc, gEmptyDc) <- findGHeap (idType mergeId)
    (l3Dc, e3Dc) <- twoDataCons "Ord3" ord3Tc
    zDc <- firstDataCon "Nat" natTc
    let ord3Ty = mkTyConApp ord3Tc []
        natTy = mkTyConApp natTc []
        l3Ty = mkTyConApp (promoteDataCon l3Dc) []
        e3Ty = mkTyConApp (promoteDataCon e3Dc) []
        zTy = mkTyConApp (promoteDataCon zDc) []
        ordWConTy idx = mkTyConApp ordWTc [idx]
    [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19] <-
        take 19 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'a'
    let cmpTy = R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy natTy (R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy natTy ord3Ty)
        cmpVar = mkSysLocal (fsLit "cmp") u1 manyDataConTy cmpTy
        xVar = mkSysLocal (fsLit "x") u2 manyDataConTy natTy
        yVar = mkSysLocal (fsLit "y") u3 manyDataConTy natTy
        scrut = C.App (C.App (C.Var cmpVar) (C.Var xVar)) (C.Var yVar)
        idxTy = R.AppTy (R.TermAppTy cmpVar (R.TermVarTy xVar)) (R.TermVarTy yVar)
        bVar = mkSysLocal (fsLit "call_idx") u4 manyDataConTy ord3Ty
        cvOk = mkCoVar (mkSystemVarName u5 (fsLit "coOk")) (mkNomEqPred (R.TermVarTy bVar) idxTy)
        cvSwap = mkCoVar (mkSystemVarName u6 (fsLit "coSwap")) (mkNomEqPred idxTy (R.TermVarTy bVar))
        cvWrong = mkCoVar (mkSystemVarName u7 (fsLit "coWrong")) (mkNomEqPred (R.TermVarTy bVar) l3Ty)
        cvExtra = mkCoVar (mkSystemVarName u8 (fsLit "coExtra")) (mkNomEqPred e3Ty e3Ty)
        wVar = mkSysLocal (fsLit "w") u9 manyDataConTy (ordWConTy idxTy)
        bodyOk =
            C.Cast
                (C.Cast (C.Var wVar) (R.SubCo (R.TyConAppCo R.Nominal ordWTc [R.SymCo (R.CoVarCo cvOk)])))
                (R.SubCo (R.TyConAppCo R.Nominal ordWTc [R.CoVarCo cvOk]))
        mkAliasBind u nm alts caseResTy outerResTy =
            let rhs =
                    C.Lam cmpVar
                        $ C.Lam xVar
                        $ C.Lam yVar
                        $ C.Lam wVar
                        $ C.Case scrut bVar caseResTy alts
                ty =
                    R.DepFunTy R.DepFunVisible cmpVar
                        $ R.DepFunTy R.DepFunVisible xVar
                        $ R.DepFunTy R.DepFunVisible yVar
                        $ R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy (ordWConTy idxTy) outerResTy
             in C.NonRec (mkSysLocal (fsLit nm) u manyDataConTy ty) rhs
        resGood = ordWConTy idxTy
        bOk = mkAliasBind u10 "aliasOk" [C.Alt C.DEFAULT [cvOk] bodyOk] resGood resGood
        bSwap = mkAliasBind u11 "aliasSwapped" [C.Alt C.DEFAULT [cvSwap] (C.Var wVar)] resGood resGood
        bWrong = mkAliasBind u12 "aliasWrongRhs" [C.Alt C.DEFAULT [cvWrong] (C.Var wVar)] resGood resGood
        bMulti = mkAliasBind u13 "aliasMultiBndr" [C.Alt C.DEFAULT [cvOk, cvExtra] (C.Var wVar)] resGood resGood
        bEscape = mkAliasBind u14 "aliasEscape" [C.Alt C.DEFAULT [cvOk] (C.Var wVar)] (ordWConTy (R.TermVarTy bVar)) resGood
        hVar = mkSysLocal (fsLit "h") u15 manyDataConTy (mkTyConApp gheapTc [natTy, R.TermVarTy cmpVar, R.TermVarTy xVar, zTy])
        coEq = mkCoVar (mkSystemVarName u16 (fsLit "coEq")) (mkNomEqPred zTy zTy)
        coLive = mkCoVar (mkSystemVarName u17 (fsLit "coLive")) (mkNomEqPred (R.TermVarTy hVar) (R.TermVarTy hVar))
        wildH = mkSysLocal (fsLit "wildH") u18 manyDataConTy (idType hVar)
        liveBody = C.Cast (C.Var trueDataConId) (R.SubCo (R.CoVarCo coLive))
        gheapLiveRhs =
            C.Lam cmpVar
                $ C.Lam xVar
                $ C.Lam hVar
                $ C.Case (C.Var hVar) wildH boolTy [C.Alt (C.DataAlt gEmptyDc) [coEq, coLive] liveBody]
        gheapLiveTy =
            R.DepFunTy R.DepFunVisible cmpVar
                $ R.DepFunTy R.DepFunVisible xVar
                $ R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy (idType hVar) boolTy
        bLiveGadt = C.NonRec (mkSysLocal (fsLit "liveNonVanillaProof") u19 manyDataConTy gheapLiveTy) gheapLiveRhs
    checkAllPass "alias-accept" cc ext (binds ++ [bOk]) ["cmpOrdW", "transOrd", "mergeGHeap", "aliasOk"]
    checkLastRejects "alias-swapped" cc ext (binds ++ [bSwap]) "aliasSwapped" "left side must name the case binder"
    checkLastRejects "alias-wrong-rhs" cc ext (binds ++ [bWrong]) "aliasWrongRhs" "disagrees with scrutinee index"
    checkLastRejects "alias-multi-bndr" cc ext (binds ++ [bMulti]) "aliasMultiBndr" "invalid DEFAULT alternative binders"
    checkLastRejects "alias-escape" cc ext (binds ++ [bEscape]) "aliasEscape" "escapes result type"
    checkLastRejects "live-non-vanilla-proof" cc ext (binds ++ [bLiveGadt]) "liveNonVanillaProof" "retained match on non-vanilla constructor"
  where
    findGHeap = go
      where
        go t = case t of
            R.ForAllTy _ _ body -> go body
            R.DepFunTy _ _ body -> go body
            R.FunTy _ _ _ arg body -> case splitTyConApp_maybe arg of
                Just (tc, _) | getOccString tc == "GHeap" -> (\dc -> (tc, dc)) <$> firstDataCon "GHeap" tc
                _ -> go body
            _ -> fail "Raw11g: cannot locate GHeap TyCon"

-- | Control 3: transparent RHS helper unfolding accepts genuine equations and rejects forged ones.
checkHelperControls :: CompiledCore -> IO ()
checkHelperControls cc = do
    let binds = ccBinds cc
        ext = ccExtEnv cc
    thick2Id <- findTopId "thick2" binds
    thick2Tc <- case sourceTableId_maybe thick2Id of
        Just tc -> pure tc
        Nothing -> fail "Raw11g: thick2 missing SourceTableId"
    let (_, argTys, optRes) = splitFunTys (idType thick2Id)
    natTc <- case argTys of
        arg0 : _ -> case splitTyConApp_maybe (R.scaledThing arg0) of
            Just (tc, _) -> pure tc
            Nothing -> fail "Raw11g: cannot extract Nat TyCon from thick2"
        [] -> fail "Raw11g: thick2 missing argument"
    optTc <- case splitTyConApp_maybe optRes of
        Just (tc, _) -> pure tc
        Nothing -> fail "Raw11g: cannot extract Opt TyCon from thick2"
    thick2EqId <- findTopId "thick2Eq" binds
    eqTyCon <- case splitTyConApp_maybe (peelResultTy (idType thick2EqId)) of
        Just (tc, _) -> pure tc
        Nothing -> fail "Raw11g: cannot extract :~: TyCon"
    (_, sDc) <- twoDataCons "Nat" natTc
    noneDc <- firstDataCon "Opt" optTc
    let natTy = mkTyConApp natTc []
        noneTy = mkTyConApp (promoteDataCon noneDc) [natTy]
    [u1, u2, u3, u4] <- take 4 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'h'
    let cVar = mkSysLocal (fsLit "c") u1 manyDataConTy natTy
        nVar = mkSysLocal (fsLit "n") u2 manyDataConTy natTy
        lhsTy = mkTyConApp thick2Tc [mkTyConApp (promoteDataCon sDc) [R.TermVarTy cVar], mkTyConApp (promoteDataCon sDc) [R.TermVarTy nVar]]
        eqValTy a b = mkTyConApp eqTyCon [mkTyConApp optTc [natTy], a, b]
        wVar = mkSysLocal (fsLit "w") u3 manyDataConTy (eqValTy lhsTy lhsTy)
        forgedCo = mkForgedEq lhsTy noneTy
        badRhs =
            C.Lam cVar
                $ C.Lam nVar
                $ C.Lam wVar
                $ C.Cast (C.Var wVar) (R.SubCo (R.TyConAppCo R.Nominal eqTyCon [R.Refl (mkTyConApp optTc [natTy]), R.Refl lhsTy, forgedCo]))
        badTy =
            R.DepFunTy R.DepFunVisible cVar
                $ R.DepFunTy R.DepFunVisible nVar
                $ R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy (eqValTy lhsTy lhsTy) (eqValTy lhsTy noneTy)
        bForged = C.NonRec (mkSysLocal (fsLit "forgedHelperStep") u4 manyDataConTy badTy) badRhs
    checkAllPass "helper-accept" cc ext binds ["thick2Eq", "lookupWrapNone", "diffPairSelf"]
    checkLastRejects "helper-forged" cc ext (binds ++ [bForged]) "forgedHelperStep" "no reduction for the axiom"

-- | Control 4: trTransCo / bridgeCastTy bridges TCast-vs-TCast and TFam middles, and rejects mismatched middles.
checkTransCastBridgeControls :: CompiledCore -> IO ()
checkTransCastBridgeControls cc = do
    -- 4b: TransCo across two distinct higher-kinded TCast proofs (TCast f s1 vs TCast f s2).
    [um, ue, uf, ug, ux, ub] <- take 6 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'c'
    let tv u n = mkTyVar (mkSystemName u (mkTyVarOcc n))
        m = tv um "m" matchabilityTy
        eqFlag = mkCoVar (mkSystemVarName ue (fsLit "flag")) (mkNomEqPred matchableDataConTy (mkTyVarTy m))
        kind flag = R.FunTy R.FTF_T_T flag manyDataConTy liftedTypeKind liftedTypeKind
        f = tv uf "f" (kind matchableDataConTy)
        g = tv ug "g" (kind matchableDataConTy)
        x = mkSysLocal (fsLit "x") ux manyDataConTy (mkAppTy (mkTyVarTy f) boolTy)
        vis = coreTyLamForAllTyFlag
        kco1 = R.FunCo R.Nominal R.FTF_T_T R.FTF_T_T (R.CoVarCo eqFlag) (R.Refl manyDataConTy) (R.Refl liftedTypeKind) (R.Refl liftedTypeKind)
        kco2 = R.FunCo R.Nominal R.FTF_T_T R.FTF_T_T (R.TransCo (R.Refl matchableDataConTy) (R.CoVarCo eqFlag)) (R.Refl manyDataConTy) (R.Refl liftedTypeKind) (R.Refl liftedTypeKind)
        scoped1 = R.ForAllCo g vis vis (R.Refl unmatchableDataConTy) (R.MCo kco1) (mkReflCo R.Representational matchabilityTy)
        scoped2 = R.ForAllCo g vis vis (R.Refl unmatchableDataConTy) (R.MCo kco2) (mkReflCo R.Representational matchabilityTy)
        headCo1 = R.GRefl R.Nominal (mkTyVarTy f) (R.MCo (R.SelCo (R.SelForAll R.SelKind) scoped1))
        headCo2 = R.GRefl R.Nominal (mkTyVarTy f) (R.MCo (R.SelCo (R.SelForAll R.SelKind) scoped2))
        transTCastCo = R.TransCo (R.AppCo headCo1 (R.Refl boolTy)) (R.SymCo (R.AppCo headCo2 (R.Refl boolTy)))
        tcastRhs = foldr C.Lam (C.Cast (C.Var x) (R.SubCo transTCastCo)) [m, eqFlag, f, x]
        tcastTy =
            R.ForAllTy unmatchableDataConTy (Bndr m vis)
                $ R.ForAllTy unmatchableDataConTy (Bndr eqFlag vis)
                $ R.ForAllTy unmatchableDataConTy (Bndr f vis)
                $ R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy (mkAppTy (mkTyVarTy f) boolTy) (mkAppTy (mkTyVarTy f) boolTy)
    case importBinds [C.NonRec (mkSysLocal (fsLit "transTCastBridge") ub manyDataConTy tcastTy) tcastRhs] of
        Right (Imported sig [Binding _ (Right ty) (Right expr) _]) -> case checkClosed sig expr of
            Just (Checked _ actual _) | actual == ty -> pure ()
            _ -> fail "Raw11g: kernel rejected transTCastBridge"
        Right (Imported _ [Binding _ (Left err) _ _]) -> fail ("Raw11g: transTCastBridge type skip: " ++ err)
        Right (Imported _ [Binding _ _ (Left err) _]) -> fail ("Raw11g: transTCastBridge expr skip: " ++ err)
        Left err -> fail ("Raw11g: transTCastBridge import failed: " ++ err)
        Right _ -> fail "Raw11g: unexpected transTCastBridge binding list"

    -- 4a and 4c: TransCo across TFam with casted argument (accept) and mismatched middle (reject).
    let binds = ccBinds cc
        ext = ccExtEnv cc
    castFamId <- findTopId "castFamStep" binds
    (famTc, keepTc, tagTc, natTc) <- extractFamTyCons (idType castFamId)
    (zDc, sDc) <- twoDataCons "Nat" natTc
    let natTy = mkTyConApp natTc []
        zTy = mkTyConApp (promoteDataCon zDc) []
        sZTy = mkTyConApp (promoteDataCon sDc) [zTy]
    [u1, u2, u3, u4, u5, u6, u7, u8] <- take 8 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'd'
    let n1 = mkSysLocal (fsLit "n1") u1 manyDataConTy natTy
        n2 = mkSysLocal (fsLit "n2") u2 manyDataConTy natTy
        coEq = mkCoVar (mkSystemVarName u3 (fsLit "eqN")) (mkNomEqPred (R.TermVarTy n1) (R.TermVarTy n2))
        tagN1 = mkTyConApp tagTc [R.TermVarTy n1]
        tVar = mkSysLocal (fsLit "t") u4 manyDataConTy tagN1
        tagCo1 = R.TyConAppCo R.Nominal tagTc [R.CoVarCo coEq]
        tagCo2 = R.TyConAppCo R.Nominal tagTc [R.TransCo (R.Refl (R.TermVarTy n1)) (R.CoVarCo coEq)]
        c1 =
            R.TyConAppCo
                R.Nominal
                famTc
                [R.TyConAppCo R.Nominal keepTc [R.CoVarCo coEq, R.GRefl R.Nominal (R.TermVarTy tVar) (R.MCo tagCo1)]]
        c2 =
            R.SymCo
                ( R.TyConAppCo
                    R.Nominal
                    famTc
                    [R.TyConAppCo R.Nominal keepTc [R.CoVarCo coEq, R.GRefl R.Nominal (R.TermVarTy tVar) (R.MCo tagCo2)]]
                )
        famStart = mkTyConApp famTc [mkTyConApp keepTc [R.TermVarTy n1, R.TermVarTy tVar]]
        vVar = mkSysLocal (fsLit "v") u5 manyDataConTy famStart
        famBridgeRhs =
            C.Lam n1
                $ C.Lam n2
                $ C.Lam coEq
                $ C.Lam tVar
                $ C.Lam vVar
                $ C.Cast (C.Var vVar) (R.SubCo (R.TransCo c1 c2))
        famBridgeTy =
            R.DepFunTy R.DepFunVisible n1
                $ R.DepFunTy R.DepFunVisible n2
                $ R.ForAllTy unmatchableDataConTy (Bndr coEq vis)
                $ R.DepFunTy R.DepFunVisible tVar
                $ R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy famStart famStart
        bFamBridge = C.NonRec (mkSysLocal (fsLit "transFamCastBridge") u6 manyDataConTy famBridgeTy) famBridgeRhs
        famZ = mkTyConApp famTc [mkTyConApp tagTc [zTy]]
        famSZ = mkTyConApp famTc [mkTyConApp tagTc [sZTy]]
        badMidCo = R.TransCo (R.Refl famZ) (R.Refl famSZ)
        wZ = mkSysLocal (fsLit "wz") u7 manyDataConTy famZ
        bBadMid =
            C.NonRec
                (mkSysLocal (fsLit "transBadMiddle") u8 manyDataConTy (R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy famZ famSZ))
                (C.Lam wZ (C.Cast (C.Var wZ) (R.SubCo badMidCo)))
    checkAllPass "fam-cast-bridge" cc ext (binds ++ [bFamBridge]) ["castFamStep", "absurdCallApart", "transFamCastBridge"]
    checkLastRejects "bad-trans-middle" cc ext (binds ++ [bBadMid]) "transBadMiddle" ""
  where
    extractFamTyCons :: R.Type -> IO (TyCon, TyCon, TyCon, TyCon)
    extractFamTyCons ty = case ty of
        R.DepFunTy _ nBndr (R.FunTy _ _ _ arg _) -> case (splitTyConApp_maybe (idType nBndr), arg) of
            (Just (natTc, _), R.DepFunTy _ xBndr res) -> case (splitTyConApp_maybe (idType xBndr), splitTyConApp_maybe res) of
                (Just (tagTc, _), Just (famTc, [keepApp])) -> case splitTyConApp_maybe keepApp of
                    Just (keepTc, _) -> pure (famTc, keepTc, tagTc, natTc)
                    Nothing -> fail "Raw11g: cannot extract Keep TyCon"
                _ -> fail "Raw11g: cannot extract Tag/FamKeep TyCon"
            _ -> fail "Raw11g: unexpected castFamStep binder shape"
        _ -> fail "Raw11g: unexpected castFamStep type"

-- | Control 5: global TermVarTy accepts source-table globals and fails closed on withheld/non-source-table globals.
checkGlobalTermVarControls :: CompiledCore -> IO ()
checkGlobalTermVarControls cc = do
    let binds = ccBinds cc
        ext0 = ccExtEnv cc
    incId <- findTopId "globalInc" binds
    mkHigherId <- findTopId "mkHigherInc" binds
    higherTc <- case splitTyConApp_maybe (idType mkHigherId) of
        Just (tc, _) -> pure tc
        Nothing -> fail "Raw11g: cannot extract Higher TyCon"
    incRhs <- case [rhs | C.NonRec v rhs <- binds, v == incId] of
        rhs : _ -> pure rhs
        [] -> fail "Raw11g: missing globalInc RHS"
    [uWith, uPlain, uB1, uB2, uB3, uX1, uX2, uX3] <- take 8 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 't'
    let modl = nameModule (idName incId)
        incUnf = mkSimpleUnfolding defaultUnfoldingOpts incRhs
        incExtId = setIdUnfolding incId incUnf
        nmWith = mkExternalName uWith modl (mkOccName varName "withheldGlobalFn") noSrcSpan
        withId = setIdUnfolding (setIdDetails (mkGlobalId WithheldBodyId nmWith (idType incId) vanillaIdInfo) WithheldBodyId) incUnf
        nmPlain = mkExternalName uPlain modl (mkOccName varName "plainGlobalFn") noSrcSpan
        plainId = setIdUnfolding (mkGlobalId VanillaId nmPlain (idType incId) vanillaIdInfo) incUnf
        mkIdBind u nm targetId ux =
            let ty = mkTyConApp higherTc [R.TermVarTy targetId]
                x = mkSysLocal (fsLit "x") ux manyDataConTy ty
             in C.NonRec (mkSysLocal (fsLit nm) u manyDataConTy (R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy ty ty)) (C.Lam x (C.Var x))
        bGlobalOk = mkIdBind uB1 "globalTermVarOk" incExtId uX1
        bGlobalWith = mkIdBind uB2 "globalTermVarWithheld" withId uX2
        bGlobalPlain = mkIdBind uB3 "globalTermVarPlain" plainId uX3
        extAll =
            ext0
                { extIds =
                    Map.insert (idName incExtId) incExtId
                        $ Map.insert (idName withId) withId
                        $ Map.insert (idName plainId) plainId (extIds ext0)
                }
    checkAllPass "global-local" cc ext0 binds ["useBeforeVal", "mkGlobalTag", "mkHigherInc"]
    checkAllPass "global-ext-ok" cc extAll [bGlobalOk] ["globalTermVarOk"]
    checkLastRejects "global-withheld" cc extAll [bGlobalWith] "globalTermVarWithheld" "withheld or uninterpreted function in a type"
    checkLastRejects "global-plain" cc extAll [bGlobalPlain] "globalTermVarPlain" "function without a source table in a type"
