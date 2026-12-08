{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Raw Core controls for export withholding (11g) and -O2 CSE alias
unfolding:

  1. Without @--dep@ (with live interface unfoldings present), a function
     without a source-table axiom ('WithheldBodyId', @UninterpTableId _ _ True@,
     or unbound non-source-table 'VanillaId') never gets a type-level
     reduction, neither directly, nor after a value-level call that populates
     caches, nor indirectly through a source-table wrapper.
  2. With @--dep@ ('UpstreamEnv' from "DepWithheldUn"), withheld functions are
     opaque 'BVar' slots: they can occur stuck in types, and any type-level
     reduction is rejected.
  3. An uninterpreted lifted-kind family (@U:uninterpTy@) is an opaque 'TFam'
     whose identity checks and whose forged reduction is rejected.
  4. At -O2, GHC top-level CSE turns @plusV@ into an alias of @plusW@;
     'DepImport' unfolds @plusV@, 2-step chains (@plusV2 = plusV = plusW@),
     and mixed @plusV@/@plusW@ equations in the kernel, while failing closed
     when an alias targets a non-transparent binding or forms a cycle.
-}
module RawWithheld (run) where

import Control.Monad (foldM_, unless)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.DepImport (
    Binding (..),
    CheckImportResult (..),
    ExtEnv (..),
    Imported (..),
    UpstreamBinding (..),
    UpstreamEnv (..),
    importBindsForCheckNamed,
    importBindsForCheckWithUpstreamNamed,
    importBindsForFamilies,
 )
import DHCoreHost.CheckedEnv (CheckOutcome (..), checkAndExtendEnv, initCheckedEnv)
import DHCoreHost.GhcExport (CompiledCore (..), compileToDependentCore)
import DHCoreHost.OHS (OhsStatus (..))
import Data.List (find, isInfixOf)
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust, isNothing)
import GHC.Builtin.WiredIn.Types (manyDataConTy)
import qualified GHC.Core as C
import GHC.Core.Coercion.Axiom (ClosedTyFam (..), CoAxiomRule (..))
import GHC.Core.DataCon (promoteDataCon)
import qualified GHC.Core.TyCo.Rep as R
import GHC.Core.TyCon (
    FamTyConFlav (..),
    TyCon,
    mkFamilyTyCon,
    tyConBinders,
    tyConDataCons,
    tyConFamilyResVar_maybe,
    tyConInjectivityInfo,
    tyConKind,
    tyConName,
    tyConResKind,
 )
import GHC.Core.Type (mkTyConApp, splitFunTys, splitTyConApp_maybe)
import GHC.Core.Unfold (defaultUnfoldingOpts)
import GHC.Core.Unfold.Make (mkSimpleUnfolding)
import GHC.Data.FastString (fsLit)
import GHC.Data.Pair (Pair (..))
import GHC.Types.Basic (SourceTableOrigin (..))
import GHC.Types.Id (
    Id,
    idName,
    idType,
    isWithheldBodyId,
    mkGlobalId,
    mkSysLocal,
    realIdUnfolding,
    setIdUnfolding,
    sourceTableId_maybe,
    uninterpTableId_maybe,
 )
import GHC.Types.Id.Info (IdDetails (..), vanillaIdInfo)
import GHC.Types.Name (getOccString, mkExternalName, mkInternalName, mkOccName, nameModule, tcName, tvName, varName)
import GHC.Types.SrcLoc (noSrcSpan)
import GHC.Types.Unique (Unique)
import GHC.Types.Unique.Supply (mkSplitUniqSupplyGrimily, uniqsFromSupply)
import GHC.Types.Var (mkTyVar, setIdDetails)
import GHC.Unit.Module (Module)
import System.Directory (createDirectoryIfMissing)
import System.FilePath (takeDirectory, (</>))

-- | Build a nominal forged 'AxiomCo' claiming @l ~ r@ to probe fail-closed rejection.
mkForgedEq :: R.Type -> R.Type -> R.Coercion
mkForgedEq l r =
    R.AxiomCo (BuiltInRule (fsLit "raw-withheld-probe") R.Nominal [] (\_ -> Just (Pair l r))) []

-- | Clone a source-table family 'TyCon' with a fresh external 'Name' in @modl@.
cloneFamilyTyCon :: Module -> Unique -> String -> TyCon -> TyCon
cloneFamilyTyCon modl u occ tc =
    mkFamilyTyCon
        (mkExternalName u modl (mkOccName tcName occ) noSrcSpan)
        (tyConKind tc)
        (tyConBinders tc)
        0
        (tyConResKind tc)
        (tyConFamilyResVar_maybe tc)
        (ClosedTypeFamilyTyCon (CTF Nothing))
        Nothing
        (tyConInjectivityInfo tc)

-- | Build a global 'Id' carrying a genuine 'SourceTableId' for a cloned family.
mkSourceFunId :: Module -> Unique -> String -> R.Type -> TyCon -> Id
mkSourceFunId modl u occ ty tc =
    let nm = mkExternalName u modl (mkOccName varName occ) noSrcSpan
     in mkGlobalId (SourceTableId nm tc NominalSourceTable) nm ty vanillaIdInfo

-- | Run all raw Core controls for export withholding and -O2 CSE alias unfolding.
run :: FilePath -> FilePath -> FilePath -> FilePath -> FilePath -> IO ()
run libdir outDir upFile unFile unClientFile = do
    let unOut = outDir </> "un-o0"
        upOut = outDir </> "up-o2"
    createDirectoryIfMissing True unOut
    createDirectoryIfMissing True upOut
    ccUn <- compileToDependentCore [] libdir unOut 0 unFile
    ccUnClient <- compileToDependentCore [takeDirectory unFile] libdir unOut 0 unClientFile
    ccUp <- compileToDependentCore [] libdir upOut 2 upFile
    us <- uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'w'
    let fresh ty i nm = mkSysLocal (fsLit nm) (us !! i) manyDataConTy ty
        findExtId ext nm =
            maybe (fail ("missing external Id: " ++ nm)) pure $
                find ((== nm) . getOccString) (Map.elems (extIds ext))
        findBind binds nm =
            maybe (fail ("missing Core binding: " ++ nm)) pure $
                find ((== nm) . getOccString . fst) (C.flattenBinds binds)
        expectReject label needle res = case res of
            Left err ->
                unless (needle `isInfixOf` err) $
                    fail (label ++ ": unexpected error: " ++ err)
            Right (Imported _ bs) -> case reverse bs of
                Binding _ (Right _) (Right _) _ : _ ->
                    fail (label ++ ": unexpectedly accepted")
                Binding _ (Left err) _ _ : _ ->
                    unless (needle `isInfixOf` err) $
                        fail (label ++ ": unexpected type error: " ++ err)
                Binding _ _ (Left err) _ : _ ->
                    unless (needle `isInfixOf` err) $
                        fail (label ++ ": unexpected expr error: " ++ err)
                [] -> fail (label ++ ": no bindings")
        expectCheckReject label needle cir = case reverse (cirBindings cir) of
            Right (_, Binding _ (Right _) (Right _) _) : _ ->
                fail (label ++ ": unexpectedly accepted")
            Right (_, Binding _ (Left err) _ _) : _ ->
                unless (needle `isInfixOf` err) $
                    fail (label ++ ": unexpected type error: " ++ err)
            Right (_, Binding _ _ (Left err) _) : _ ->
                unless (needle `isInfixOf` err) $
                    fail (label ++ ": unexpected expr error: " ++ err)
            Left err : _ ->
                unless (needle `isInfixOf` err) $
                    fail (label ++ ": unexpected error: " ++ err)
            [] -> fail (label ++ ": no bindings")
        expectCheckAccept label cir = case reverse (cirBindings cir) of
            Right (_, Binding _ (Right _) (Right _) _) : _ -> pure ()
            other -> fail (label ++ ": expected acceptance, got " ++ show (map (either id (bindingName . snd)) other))

    -- =========================================================================
    -- Part 1: 11g Export withholding (without --dep and with --dep)
    -- =========================================================================
    halfW <- findExtId (ccExtEnv ccUnClient) "halfW"
    halfU <- findExtId (ccExtEnv ccUnClient) "halfU"
    halfV <- findExtId (ccExtEnv ccUnClient) "halfV"
    unless (isWithheldBodyId halfW) $
        fail "non-vacuity check failed: halfW does not have WithheldBodyId"
    unless (isJust (C.maybeUnfoldingTemplate (realIdUnfolding halfW))) $
        fail "non-vacuity check failed: halfW has no live .hi unfolding at -O0"
    unless (isNothing (sourceTableId_maybe halfV) && isJust (C.maybeUnfoldingTemplate (realIdUnfolding halfV))) $
        fail "non-vacuity check failed: halfV should be a non-source-table Id with a live unfolding"

    -- Recover Nat, Z, S, Tag, U:halfU, and U:uninterpTy from DepWithheldUn / client.
    (natTc, zDc, _) <- case splitFunTys (idType halfW) of
        (_, [arg], _)
            | Just (tc, []) <- splitTyConApp_maybe (R.scaledThing arg)
            , [z, s] <- tyConDataCons tc ->
                pure (tc, z, s)
        _ -> fail "could not recover Nat from halfW"
    let peelPi (R.ForAllTy _ _ body) = peelPi body
        peelPi (R.DepFunTy _ _ body) = peelPi body
        peelPi t = t
    (ownHalfUId, _) <- findBind (ccBinds ccUn) "ownHalfU"
    (tagTc, uHalfUTc) <- case splitFunTys (peelPi (idType ownHalfUId)) of
        (_, [arg], _)
            | Just (tTc, [R.TyConApp uTc _]) <- splitTyConApp_maybe (R.scaledThing arg) ->
                pure (tTc, uTc)
        _ -> fail "could not recover Tag and U:halfU from ownHalfU"
    (stuckUnId, _) <- findBind (ccBinds ccUnClient) "stuckUninterp"
    uUninterpTc <- case splitFunTys (idType stuckUnId) of
        (_, [arg], _)
            | Just (uTc, [_]) <- splitTyConApp_maybe (R.scaledThing arg) ->
                pure uTc
        _ -> fail "could not recover U:uninterpTy from stuckUninterp"

    let zTy = mkTyConApp (promoteDataCon zDc) []
        natTy = mkTyConApp natTc []
        tagOf idx = mkTyConApp tagTc [idx]
        halfUWithheld = setIdDetails halfU (UninterpTableId (idName halfU) uHalfUTc True)
    unless (isWithheldBodyId halfUWithheld && isJust (uninterpTableId_maybe halfUWithheld)) $
        fail "non-vacuity check failed: halfUWithheld must be UninterpTableId _ _ True"

    let mkBadReduction i nm lhsIdx rhsIdx =
            let argTy = tagOf lhsIdx
                resTy = tagOf rhsIdx
                tVar = fresh argTy (i + 1) "t"
                co = R.SubCo (R.TyConAppCo R.Nominal tagTc [mkForgedEq lhsIdx rhsIdx])
                fn = fresh (R.mkVisFunTyManyU argTy resTy) i nm
             in C.NonRec fn (C.Lam tVar (C.Cast (C.Var tVar) co))
        mkStuckId i nm idx =
            let argTy = tagOf idx
                tVar = fresh argTy (i + 1) "t"
                fn = fresh (R.mkVisFunTyManyU argTy argTy) i nm
             in C.NonRec fn (C.Lam tVar (C.Var tVar))
        runNoDep ext binds =
            importBindsForFamilies (ccPlatform ccUnClient) (ccFamilies ccUnClient) ext binds

    -- 1a. Direct WithheldBodyId reduction without --dep (live .hi unfolding): must reject.
    expectReject
        "no-dep WithheldBodyId reduction"
        "withheld or uninterpreted function in a type"
        (runNoDep (ccExtEnv ccUnClient) [mkBadReduction 10 "badHalfW" (R.TermAppTy halfW zTy) zTy])

    -- 1b. Direct UninterpTableId _ _ True reduction without --dep: must reject.
    let extWithUninterp =
            let ExtEnv ids srcs = ccExtEnv ccUnClient
             in ExtEnv (Map.insert (idName halfUWithheld) halfUWithheld ids) srcs
    expectReject
        "no-dep UninterpTableId True reduction"
        "withheld or uninterpreted function in a type"
        (runNoDep extWithUninterp [mkBadReduction 12 "badHalfU" (R.TermAppTy halfUWithheld zTy) zTy])

    -- 1c. Unbound non-source-table VanillaId (halfV) reduction without --dep: must reject.
    expectReject
        "no-dep non-source-table VanillaId reduction"
        "function without a source table in a type"
        (runNoDep (ccExtEnv ccUnClient) [mkBadReduction 14 "badHalfV" (R.TermAppTy halfV zTy) zTy])

    -- 1d. Opaque lifted-kind U:uninterpTy: identity checks, forged reduction rejects.
    let uAppZ = mkTyConApp uUninterpTc [zTy]
        xVar = fresh uAppZ 16 "x"
        okUninterpBind = C.NonRec (fresh (R.mkVisFunTyManyU uAppZ uAppZ) 17 "okUninterp") (C.Lam xVar (C.Var xVar))
        badUninterpBind =
            C.NonRec
                (fresh (R.mkVisFunTyManyU uAppZ natTy) 18 "badUninterp")
                (C.Lam xVar (C.Cast (C.Var xVar) (R.SubCo (mkForgedEq uAppZ natTy))))
    case runNoDep (ccExtEnv ccUnClient) [okUninterpBind] of
        Right (Imported sig [Binding _ (Right ty) (Right expr) _]) ->
            case checkClosed sig expr of
                Just (Checked _ actual _) | actual == ty -> pure ()
                _ -> fail "okUninterp failed kernel check"
        other -> fail ("okUninterp unexpectedly failed: " ++ show (either id (const "wrong bindings") other))
    expectReject
        "no-dep U:uninterpTy forged reduction"
        "no reduction for the axiom"
        (runNoDep (ccExtEnv ccUnClient) [badUninterpBind])

    -- 1e. Value-level cache isolation: value-level call to halfW checks and populates caches,
    --     then a subsequent type-level reduction of halfW (and of a source-table wrapper calling halfW)
    --     still rejects!
    let nArg = fresh natTy 19 "n"
        valUseBind = C.NonRec (fresh (R.mkVisFunTyManyU natTy natTy) 20 "valUseHalfW") (C.Lam nArg (C.App (C.Var halfW) (C.Var nArg)))
    case runNoDep (ccExtEnv ccUnClient) [valUseBind, mkBadReduction 21 "badAfterVal" (R.TermAppTy halfW zTy) zTy] of
        Right (Imported _ [Binding _ (Right _) (Right _) _, Binding _ (Left err) _ _])
            | "withheld or uninterpreted function in a type" `isInfixOf` err -> pure ()
        Right (Imported _ [Binding _ (Right _) (Right _) _, Binding _ _ (Left err) _])
            | "withheld or uninterpreted function in a type" `isInfixOf` err -> pure ()
        other -> fail ("cache-isolation control failed: " ++ show (either id (show . length . importedBindings) other))

    -- Indirect wrapper: a source-table function whose .hi unfolding calls halfW.
    (predNId, _) <- findBind (ccBinds ccUn) "predN"
    predNTc <- maybe (fail "predN missing source table") pure (sourceTableId_maybe predNId)
    let unMod = nameModule (idName predNId)
        wrapTc = cloneFamilyTyCon unMod (us !! 23) "T:wrapHalf" predNTc
        wrapUnf = mkSimpleUnfolding defaultUnfoldingOpts (C.Lam nArg (C.App (C.Var halfW) (C.Var nArg)))
        wrapId = setIdUnfolding (mkSourceFunId unMod (us !! 24) "wrapHalf" (R.mkVisFunTyManyU natTy natTy) wrapTc) wrapUnf
    unless (sourceTableId_maybe wrapId == Just wrapTc) $
        fail "non-vacuity check failed: wrapId must carry SourceTableId wrapTc"
    let extWithWrap =
            let ExtEnv ids srcs = ccExtEnv ccUnClient
             in ExtEnv (Map.insert (idName wrapId) wrapId ids) (Map.insert (tyConName wrapTc) wrapId srcs)
        valWrapBind = C.NonRec (fresh (R.mkVisFunTyManyU natTy natTy) 25 "valWrap") (C.Lam nArg (C.App (C.Var wrapId) (C.Var nArg)))
    case runNoDep extWithWrap [valWrapBind, mkBadReduction 26 "badWrapHalf" (mkTyConApp wrapTc [zTy]) zTy] of
        Right (Imported _ [Binding _ (Right _) (Right _) _, Binding _ (Left err) _ _])
            | "withheld or uninterpreted function in a type" `isInfixOf` err -> pure ()
        Right (Imported _ [Binding _ (Right _) (Right _) _, Binding _ _ (Left err) _])
            | "withheld or uninterpreted function in a type" `isInfixOf` err -> pure ()
        other -> fail ("indirect withheld wrapper control failed: " ++ show (either id (show . length . importedBindings) other))

    -- 1f. With --dep (UpstreamEnv from DepWithheldUn, unfoldings stripped):
    --     halfW and halfU are opaque verified rows; stuck type checks; reduction rejects!
    cirUn <-
        either fail pure $
            importBindsForCheckNamed
                (Just "DepWithheldUn")
                (ccPlatform ccUn)
                (ccFamilies ccUn)
                (ccExtEnv ccUn)
                (ccBinds ccUn)
    let upBindings =
            [ UpstreamBinding
                { ubModule = "DepWithheldUn"
                , ubName = bindingName b
                , ubKey = k
                , ubTransparent = bindingTransparent b
                , ubAssumed = False
                , ubType = ty
                , ubBody = either (const Nothing) Just (bindingExpr b)
                }
            | Right (k, b) <- cirBindings cirUn
            , Right ty <- [bindingType b]
            ]
        halfWUp = find ((== "halfW") . ubName) upBindings
        halfUUp = find ((== "halfU") . ubName) upBindings
    case (halfWUp, halfUUp) of
        (Just bw, Just bu) | not (ubTransparent bw) && not (ubTransparent bu) -> pure ()
        _ -> fail "non-vacuity check failed: halfW and halfU must be non-transparent upstream rows"
    let upEnv = UpstreamEnv (cirSig cirUn) (cirDeclKeys cirUn) upBindings
        stripId v = setIdUnfolding v C.noUnfolding
        halfWStripped = stripId halfW
        halfUStripped = stripId halfUWithheld
        strippedExt =
            let ExtEnv ids srcs = ccExtEnv ccUnClient
             in ExtEnv (Map.map stripId ids) (Map.map stripId srcs)
        runDep binds =
            either fail pure $
                importBindsForCheckWithUpstreamNamed
                    (Just "RawDepProbe")
                    (ccPlatform ccUnClient)
                    (ccFamilies ccUnClient)
                    strippedExt
                    upEnv
                    binds
    cirStuckDep <- runDep [mkStuckId 28 "stuckDep" (R.TermAppTy halfWStripped zTy)]
    expectCheckAccept "with-dep stuck halfW" cirStuckDep
    cirBadDepW <- runDep [mkBadReduction 30 "badDepW" (R.TermAppTy halfWStripped zTy) zTy]
    expectCheckReject "with-dep halfW reduction" "no reduction for the axiom" cirBadDepW
    cirBadDepU <- runDep [mkBadReduction 32 "badDepU" (R.TermAppTy halfUStripped zTy) zTy]
    expectCheckReject "with-dep halfU reduction" "no reduction for the axiom" cirBadDepU

    -- =========================================================================
    -- Part 2: -O2 CSE withholding barrier and alias unfolding (chain, mixed, opaque, cycle)
    -- =========================================================================
    (plusWId, plusWRhs) <- findBind (ccBinds ccUp) "plusW"
    (plusVId, plusVRhs) <- findBind (ccBinds ccUp) "plusV"
    -- GHC hiVersion 89 (GHC.Core.Opt.CSE.noCSE) keeps withheld bindings out of
    -- the CSE map so -O2 never aliases published plusV to withheld plusW.
    case plusVRhs of
        C.Var w | getOccString w == "plusW" -> fail "unexpected -O2 CSE alias: published plusV must not alias withheld plusW"
        _ -> pure ()
    tcPlusW <- maybe (fail "plusW missing source table") pure (sourceTableId_maybe plusWId)
    tcPlusV <- maybe (fail "plusV missing source table") pure (sourceTableId_maybe plusVId)
    (natUpTc, zUpDc, sUpDc) <- case splitFunTys (idType plusWId) of
        (_, [arg, _], _)
            | Just (tc, []) <- splitTyConApp_maybe (R.scaledThing arg)
            , [z, s] <- tyConDataCons tc ->
                pure (tc, z, s)
        _ -> fail "could not recover Nat from DepWithheldUp.plusW"
    (ownUseId, _) <- findBind (ccBinds ccUp) "ownUse"
    tagUpTc <- case splitFunTys (idType ownUseId) of
        (_, [arg], _)
            | Just (tTc, [_]) <- splitTyConApp_maybe (R.scaledThing arg) ->
                pure tTc
        _ -> fail "could not recover Tag from DepWithheldUp.ownUse"
    let zUpTy = mkTyConApp (promoteDataCon zUpDc) []
        sUpTy t = mkTyConApp (promoteDataCon sUpDc) [t]
        tagUpOf idx = mkTyConApp tagUpTc [idx]
        mkUpRed i nm lhsIdx rhsIdx =
            let argTy = tagUpOf lhsIdx
                resTy = tagUpOf rhsIdx
                tVar = fresh argTy (i + 1) "t"
                co = R.SubCo (R.TyConAppCo R.Nominal tagUpTc [mkForgedEq lhsIdx rhsIdx])
                fn = fresh (R.mkVisFunTyManyU argTy resTy) i nm
             in C.NonRec fn (C.Lam tVar (C.Cast (C.Var tVar) co))
        checkImportedClose label binds = case importBindsForFamilies (ccPlatform ccUp) (ccFamilies ccUp) (ccExtEnv ccUp) binds of
            Left err -> fail (label ++ ": " ++ err)
            Right (Imported sig bs) -> do
                cenv0 <- either (fail . ((label ++ ": ") ++)) pure (initCheckedEnv False False False sig)
                foldM_
                    ( \cenv (Binding nm tyRes exprRes tr) -> do
                        ty <- either (fail . ((label ++ " (" ++ nm ++ " ty): ") ++)) pure tyRes
                        expr <- either (fail . ((label ++ " (" ++ nm ++ " expr): ") ++)) pure exprRes
                        let st = if tr then OhsTransparent else OhsVerified
                        case checkAndExtendEnv cenv nm st ty expr of
                            CheckPassed cenv' _ _ -> pure cenv'
                            CheckFailed _ msg -> fail (label ++ " (" ++ nm ++ "): kernel rejected: " ++ msg)
                            CheckScopeError msg -> fail (label ++ " (" ++ nm ++ "): scope error: " ++ msg)
                    )
                    cenv0
                    bs

    -- 2a. Real -O2 DepWithheldUp (including ownUseV through plusV = plusW) checks in the kernel.
    checkImportedClose "DepWithheldUp -O2 ownUseV" (ccBinds ccUp)

    -- 2b. Accepting control: 2-step alias chain plusV2 = plusV = plusW AND mixed-side equation
    --     T:plusV (S Z) Z ~ S (T:plusW Z Z).
    let upMod = nameModule (idName plusVId)
        tcPlusV2 = cloneFamilyTyCon upMod (us !! 40) "T:plusV2" tcPlusV
        plusV2Id = mkSourceFunId upMod (us !! 41) "plusV2" (idType plusVId) tcPlusV2
    unless (sourceTableId_maybe plusV2Id == Just tcPlusV2) $
        fail "non-vacuity check failed: plusV2Id must carry SourceTableId tcPlusV2"
    let chainBinds =
            [ C.Rec [(plusWId, plusWRhs)]
            , C.NonRec plusVId (C.Var plusWId)
            , C.NonRec plusV2Id (C.Var plusVId)
            , mkUpRed 42 "chainStep" (mkTyConApp tcPlusV2 [sUpTy zUpTy, zUpTy]) (sUpTy (mkTyConApp tcPlusV2 [zUpTy, zUpTy]))
            ]
        mixedBinds =
            [ C.Rec [(plusWId, plusWRhs)]
            , C.NonRec plusVId (C.Var plusWId)
            , mkUpRed 44 "mixedStep" (mkTyConApp tcPlusV [sUpTy zUpTy, zUpTy]) (sUpTy (mkTyConApp tcPlusW [zUpTy, zUpTy]))
            ]
    checkImportedClose "2-step CSE alias chain plusV2 = plusV = plusW" chainBinds
    checkImportedClose "mixed-side CSE alias plusV ~ S (plusW ...)" mixedBinds

    -- 2c. Rejecting control: transparent alias targeting an opaque (non-transparent) binding fails closed.
    let opaquePlus = setIdDetails (fresh (idType plusWId) 46 "opaquePlus") VanillaId
        substPlusW e = case e of
            C.Var v | v == plusWId -> C.Var opaquePlus
            C.App f a -> C.App (substPlusW f) (substPlusW a)
            C.Lam b body -> C.Lam b (substPlusW body)
            C.Let (C.NonRec b r) body -> C.Let (C.NonRec b (substPlusW r)) (substPlusW body)
            C.Let (C.Rec ps) body -> C.Let (C.Rec [(b, substPlusW r) | (b, r) <- ps]) (substPlusW body)
            C.Case s b ty alts -> C.Case (substPlusW s) b ty [C.Alt c bs (substPlusW r) | C.Alt c bs r <- alts]
            C.Cast inner co -> C.Cast (substPlusW inner) co
            C.Tick tk inner -> C.Tick tk (substPlusW inner)
            _ -> e
        opaqueAliasBinds =
            [ C.Rec [(opaquePlus, substPlusW plusWRhs)]
            , C.NonRec plusVId (C.Var opaquePlus)
            , mkUpRed 48 "badOpaqueAlias" (mkTyConApp tcPlusV [sUpTy zUpTy, zUpTy]) (sUpTy (mkTyConApp tcPlusV [zUpTy, zUpTy]))
            ]
    expectReject
        "CSE alias targeting opaque non-transparent binding"
        "no reduction for the axiom"
        (importBindsForFamilies (ccPlatform ccUp) (ccFamilies ccUp) (ccExtEnv ccUp) opaqueAliasBinds)

    -- 2d. Rejecting control: cyclic alias plusV = plusV does not loop and fails closed.
    let cycleAliasBinds =
            [ C.Rec [(plusVId, C.Var plusVId)]
            , mkUpRed 50 "badCycleAlias" (mkTyConApp tcPlusV [sUpTy zUpTy, zUpTy]) (sUpTy (mkTyConApp tcPlusV [zUpTy, zUpTy]))
            ]
    expectReject
        "cyclic CSE alias plusV = plusV"
        "no reduction for the axiom"
        (importBindsForFamilies (ccPlatform ccUp) (ccFamilies ccUp) (ccExtEnv ccUp) cycleAliasBinds)

    -- 2e. Regression control: an unbound TyVar in a type-level call fails cleanly without panicking in idDetails.
    let freeTv = mkTyVar (mkInternalName (us !! 52) (mkOccName tvName "freeN") noSrcSpan) (mkTyConApp natUpTc [])
        freeTvBind = mkUpRed 53 "badFreeTv" (mkTyConApp tcPlusW [R.TyVarTy freeTv, zUpTy]) zUpTy
    expectReject
        "unbound TyVar in type-level call"
        "free type variable"
        (importBindsForFamilies (ccPlatform ccUp) (ccFamilies ccUp) (ccExtEnv ccUp) [C.Rec [(plusWId, plusWRhs)], freeTvBind])

    putStrLn "PASS RawWithheld: 11g withholding (no-dep, cache-isolation, indirect wrapper, with-dep, U:uninterpTy), unbound-TyVar guard, and -O2 CSE alias (chain, mixed, opaque & cycle rejected)"
