{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check raw family indices, telescopes and declaration identities on real compiler axioms.
module RawFamily (main) where

import Control.Monad (unless)
import Control.Monad.IO.Class (liftIO)
import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Family.Pattern (FamilyMode (..), FamilyPat (..))
import DHCore.Dep.Syntax (Ty (..))
import DHCore.Dep.Typing (Decl (..))
import DHCore.DepImport (Binding (..), CheckImportResult (..), importBindsForCheckWithUpstreamNamed)
import DHCore.DepImport.Family
import DHCoreHost.GhcExport (CompiledCore (..), GhcCompileOpts (..), compileToDependentCoreWithOpts, toUpstreamEnv)
import DHCoreHost.Link (linkUpstreamOhs)
import DHCoreHost.OHS (DeclKey (..), OhsBinding (..), OhsDeclEntry (..), OhsModule (..), readOhsFile, stampOhsAbiHashes, writeOhsFile)
import Data.List (elemIndex, find, isInfixOf)
import Data.Nat.Dependent (Nat (Zero))
import FamilyConformance (checkFamilyKernel)
import GHC (CoreModule (..), compileToCoreSimplified, getSession, getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Builtin.WiredIn.Types (boolTy, liftedTypeKind, maybeTyCon)
import qualified GHC.Core as Core
import GHC.Core.Coercion (coercionLKind, mkReflCo)
import GHC.Core.Coercion.Axiom
import GHC.Core.TyCo.Compare (eqType, eqTypes)
import qualified GHC.Core.TyCo.Rep as R
import GHC.Core.TyCon (FamTyConFlav (..), famTyConFlav_maybe, tyConName)
import GHC.Core.Type (mkTyConApp, mkTyConTy, mkTyVarTy, typeKind)
import GHC.Driver.DynFlags (DynFlags (..), GeneralFlag (..), GhcLink (..), gopt_set, gopt_unset)
import GHC.Driver.Session (updOptLevel)
import GHC.Types.Name (getOccString)
import GHC.Types.TypeEnv (typeEnvTyCons)
import GHC.Utils.Outputable (ppr, showSDocUnsafe)
import System.Environment (getArgs)
import System.FilePath ((</>))
import Text.Read (readMaybe)

main :: IO ()
main =
    getArgs >>= \case
        [libdir, source, out] -> ordinaryFamilyControls libdir source out
        ["--normalized-index", libdir, optText, db, package, out, source, artifact, wrongIndex]
            | Just opt <- readMaybe optText -> do
                normalizedIndexControls libdir opt db package out source
                writeWrongIndex artifact wrongIndex
        ["--closed-cover", libdir, optText, db, package, out, source, upstream]
            | Just opt <- readMaybe optText -> closedCoverControls libdir opt db package out source upstream
        _ -> fail "expected an ordinary or source-hidden family fixture"

-- | Check ordinary lifted-result family controls.
ordinaryFamilyControls :: FilePath -> FilePath -> FilePath -> IO ()
ordinaryFamilyControls libdir source out = do
    (cm, env) <- runGhc (Just libdir) $ do
        df <- getSessionDynFlags
        let config = foldl gopt_unset (foldl gopt_set (updOptLevel 0 df{ghcLink = NoLink, objectDir = Just out, hiDir = Just out}) [Opt_DoCoreLinting, Opt_ExposeAllUnfoldings, Opt_PrintExplicitCoercions, Opt_NoTypeableBinds]) [Opt_ZapCoercions, Opt_EraseTotalProofs, Opt_IgnoreInterfacePragmas, Opt_OmitInterfacePragmas]
        _ <- setSessionDynFlags config
        cm <- compileToCoreSimplified source
        hsc <- getSession
        env <- liftIO (getFamilyEnv hsc (cm_types cm))
        pure (cm, env)
    let named n = maybe (fail ("missing source declaration " ++ n)) pure (find ((== n) . getOccString . tyConName) (typeEnvTyCons (cm_types cm)))
        require label ok = unless ok (fail label)
        red rule args = decodeFamily env rule args
        reject label msg actual = case actual of
            Left why -> require (label ++ ": " ++ why) (why == msg)
            Right _ -> fail (label ++ ": accepted malformed family application")
        uses label = [(rule, args) | (v, rhs) <- Core.flattenBinds (cm_binds cm), getOccString v == label, (rule, args) <- exprAxioms rhs]
        diagnostics label = [(showSDocUnsafe (ppr rule), either id (const "accepted") (red rule args)) | (rule, args) <- uses label]
        good label f = case [use | (rule, args) <- uses label, Right use <- [red rule args]] of
            [use] -> require label (f use)
            _ -> fail (label ++ ": did not decode exactly one axiom " ++ show (diagnostics label))
        outside label why = case [res | (rule, args) <- uses label, let res = red rule args] of
            [res] -> reject label why res
            _ -> fail (label ++ ": expected one raw axiom")
    good "haskObject" (\u -> familyFlavour (useDecl u) == OpenFamily && length (useLhs u) == 3)
    good "oppObject" (\u -> familyFlavour (useDecl u) == OpenFamily && length (useArguments u) == 3)
    good "oppAtType" (\u -> familyFlavour (useDecl u) == OpenFamily && length (useArguments u) == 3)
    good "first" (\u -> useBranch u == 0 && null (useArguments u))
    good "later" (\u -> useBranch u == 1 && length (familyBranches (useDecl u)) == 2)
    good "compatible" (\u -> useBranch u == 1)
    good "compatibleBool" (\u -> useBranch u == 0)
    outside "openCompatible" "open family equations have no rigid mismatch"
    pick <- named "Pick"
    whole <- mkTyConTy <$> named "Whole"
    case uses "compatible" of
        [(BranchedAxiom ax 1, args)] -> case fromBranches (coAxiomBranches ax) of
            [specific, fallback] -> do
                let forged = ax{co_ax_branches = manyBranches [specific, fallback{cab_rhs = whole}]}
                reject "forged covering family RHS" "family endpoints disagree with the registered declaration" $
                    red (BranchedAxiom forged 1) args
            _ -> fail "expected two authentic closed equations for Agree"
        _ -> fail "expected the abstract Agree use to identify its fallback"
    otherConstraint <- (\tc -> mkTyConApp tc [boolTy]) <$> named "DifferentObject"
    case uses "haskObject" of
        [(UnbranchedAxiom ax, args)] -> do
            use <- either fail pure (red (UnbranchedAxiom ax) args)
            let decl = useDecl use
                mask k = [Just k, Nothing, Nothing]
                indices k = map fst (specializedBranches (mask k) decl)
                original = useBranch use
                b = coAxiomSingleBranch ax
                withRhs rhs = ax{co_ax_branches = unbranched b{cab_rhs = rhs}}
                forge rhs = red (UnbranchedAxiom (withRhs rhs)) args
            require "genuine axiom shifts after a rigid kind omission" (length (familyBranches decl) == 3 && length (indices liftedTypeKind) == 2 && maybe False (< original) (elemIndex original (indices liftedTypeKind)))
            require "family-headed mask cannot exclude an equation" (length (indices (mkTyConApp pick [boolTy])) == 3)
            case coAxBranchTyVars b of
                v : _ -> require "open mask cannot exclude an equation" (length (indices (mkTyVarTy v)) == 3)
                [] -> fail "expected an open branch variable"
            require "forged open RHS has a different constraint of the declared kind" $
                eqType (typeKind otherConstraint) (typeKind (useRhs use))
                    && not (eqType otherConstraint (useRhs use))
            reject "forged open RHS at the wrong kind" "family equation result kinds differ" (forge whole)
            reject "forged selected open RHS" "family endpoints disagree with the registered declaration" (forge otherConstraint)
        _ -> fail "expected one native open axiom for HaskObj"
    case famTyConFlav_maybe pick of
        Just (ClosedTypeFamilyTyCon (CTF (Just ax))) -> do
            decl <- either fail pure (lookupFamily env pick)
            require "closed family keeps its full branch order" (map fst (specializedBranches [Just liftedTypeKind] decl) == [0, 1])
            let rule = BranchedAxiom ax 1
                maybeBool = mkTyConApp maybeTyCon [boolTy]
                args = [mkReflCo Nominal maybeBool]
                [first, later] = fromBranches (coAxiomBranches ax)
                rewritten = ax{co_ax_branches = manyBranches [first, later{cab_rhs = whole}]}
                truncated = ax{co_ax_branches = manyBranches [later]}
            reject "forged fallback" "earlier closed family branch has no rigid mismatch" (red rule [mkReflCo Nominal boolTy])
            reject "negative index" "family branch index out of range" (red (BranchedAxiom ax (-1)) [])
            reject "oversized index" "family branch index out of range" (red (BranchedAxiom ax 2) [])
            reject "missing substitution" "family instantiation arity or role mismatch" (red rule [])
            reject "argument kind" "family argument kind mismatch" (red rule [mkReflCo Nominal (mkTyConTy maybeTyCon)])
            reject "argument role" "family instantiation needs reflexive nominal arguments" (red rule [mkReflCo Representational maybeBool])
            reject "forged declaration RHS" "family endpoints disagree with the registered declaration" (red (BranchedAxiom rewritten 1) args)
            reject "missing earlier equation" "family instantiation arity or role mismatch" (red (BranchedAxiom truncated 0) args)
        _ -> fail "expected a closed family declaration for Pick"
    checkFamilyKernel
    putStrLn "PASS 7 native family applications, 1 conservative boundary, 11 forged applications rejected, open kind mask and authentic branch remap"

-- | Check explicit nominal axioms from the real source-hidden client.
normalizedIndexControls :: FilePath -> Int -> FilePath -> String -> FilePath -> FilePath -> IO ()
normalizedIndexControls libdir opt db package out source = do
    compiled <- compileToDependentCoreWithOpts (GhcCompileOpts [db] [package]) [] libdir out opt source
    let families = ccFamilies compiled
        acquire binding family =
            case [ (axiom, args)
                 | (name, rhs) <- Core.flattenBinds (ccBinds compiled)
                 , getOccString name == binding
                 , (UnbranchedAxiom axiom, args) <- exprAxioms rhs
                 , getOccString (tyConName (coAxiomTyCon axiom)) == family
                 ] of
                use : _ -> pure use
                [] -> fail ("missing native axiom in " ++ binding)
        decode ax args = decodeFamily families (UnbranchedAxiom ax) args
        reject expected result = case result of
            Left actual -> unless (actual == expected) (fail actual)
            Right _ -> fail ("accepted forged indexed axiom: " ++ expected)
    (top, topArgs) <- acquire "checkTop" "Top"
    (other, otherArgs) <- acquire "checkOther" "Top"
    topUse <- either fail pure (decode top topArgs)
    otherUse <- either fail pure (decode other otherArgs)
    unless
        (useBranch topUse /= useBranch otherUse && not (eqType (useRhs topUse) (useRhs otherUse)))
        (fail "different Top discriminators did not select different branches and results")
    let topBranch = coAxiomSingleBranch top
        changed = top{co_ax_branches = unbranched topBranch{cab_rhs = coAxBranchRHS (coAxiomSingleBranch other)}}
    reject "family endpoints disagree with the registered declaration" (decode changed topArgs)
    reject "family axiom role or flavour mismatch" (decode top{co_ax_role = Representational} topArgs)
    (meet, meetArgs) <- acquire "checkMeet" "Meet"
    genuine <- either fail pure (decode meet meetArgs)
    case meetArgs of
        [x, y] -> do
            swapped <- either fail pure (decode meet [y, x])
            unless (not (eqTypes (useLhs genuine) (useLhs swapped)) && not (eqType (useRhs genuine) (useRhs swapped))) $
                fail "swapping open captures did not change both native endpoints"
            let family = familyTyCon (useDecl genuine)
            (selected, _, _) <- either fail pure (promotedFamilyUse families family (useLhs genuine))
            unless (useBranch genuine == useBranch selected && eqType (useRhs genuine) (useRhs selected)) $
                fail "normalization selected a result different from the native axiom"
            reject "family instantiation needs reflexive nominal arguments" (decode meet [mkReflCo Representational (coercionLKind x), y])
        _ -> fail "Meet should have two nominal open captures"
    putStrLn "PASS native indexed selection, exact capture order, altered RHS and role rejections"

-- | A source-hidden client also uses the exact declaration from the producer.
closedCoverControls :: FilePath -> Int -> FilePath -> String -> FilePath -> FilePath -> FilePath -> IO ()
closedCoverControls libdir opt db pkg out source upstream = do
    cc <- compileToDependentCoreWithOpts (GhcCompileOpts [db] [pkg]) [] libdir out opt source
    artifact <- readOhsFile upstream >>= either fail pure
    linked <- either fail pure (linkUpstreamOhs [artifact])
    let entries = ohsDecls artifact
        names tc (DeclDef (DKTyCon "FamilyWitnesses" name _) _ _) = name == tc
        names _ _ = False
    boolDecl <- case find (names "Pick") entries of
        Just (DeclDef _ (MkFamilyDecl _ ClosedEquations (MkFamilyRule [] [Constructor d []] _ : _)) _) -> pure d
        _ -> fail "the producer does not record Pick's rigid Bool pattern"
    let (prefix, suffix) = break (names "Agree") entries
    old <- case suffix of
        DeclDef key (MkFamilyDecl ks ClosedEquations [rule@(MkFamilyRule _ [Capture] (TVar Zero))]) hash : rest ->
            let specific = MkFamilyRule [] [Constructor boolDecl []] (TCon boolDecl)
                replaced = DeclDef key (MkFamilyDecl ks ClosedEquations [specific, rule]) hash
             in pure (prefix ++ (replaced : rest))
        _ -> fail "the producer does not record the single covering equation for Agree"
    staleProvider <- either fail pure (stampOhsAbiHashes artifact{ohsDecls = old})
    writeOhsFile (out </> "stale.ohs") staleProvider
    staleLinked <- either fail pure (linkUpstreamOhs [staleProvider])
    let replay upstreamEnv =
            either fail pure $
                importBindsForCheckWithUpstreamNamed
                    (Just (ccModuleName cc))
                    (ccPlatform cc)
                    (ccFamilies cc)
                    (ccExtEnv cc)
                    (toUpstreamEnv upstreamEnv)
                    (ccBinds cc)
        outcome binding report = [x | Right (_, x) <- cirBindings report, bindingName x == binding]
        refusal (Left reason) = "upstream .ohs closed family table disagrees with live GHC" `isInfixOf` reason
        refusal (Right _) = False
    exact <- replay linked
    stale <- replay staleLinked
    mapM_
        ( \binding -> case (outcome binding exact, outcome binding stale) of
            ([Binding _ (Right _) (Right _) _], [bad])
                | refusal (bindingType bad) || refusal (bindingExpr bad) -> pure ()
            _ -> fail (binding ++ ": the exact table must translate and the pre-projection table must refuse")
        )
        ["hiddenAbstract", "hiddenBool"]
    putStrLn "PASS native closed family remapping and stale seeded table rejection"

-- | Keep the checked Bot body and assign it the different normalized Top type.
writeWrongIndex :: FilePath -> FilePath -> IO ()
writeWrongIndex path out = do
    artifact <- readOhsFile path >>= either fail pure
    let rows = ohsBindings artifact
        lookupType name = case find ((== name) . ohbName) rows of
            Just row | Just ty <- ohbType row, Just _ <- ohbBody row -> pure ty
            _ -> fail ("missing checked normalized output for " ++ name)
    top <- lookupType "checkTop"
    bot <- lookupType "checkBot"
    unless (top /= bot) (fail "the normalized Top and Bot types have the same artifact syntax")
    let changed row
            | ohbName row == "checkBot" = row{ohbType = Just top}
            | otherwise = row
    forged <- either fail pure (stampOhsAbiHashes artifact{ohsBindings = map changed rows})
    writeOhsFile out forged

-- | These cast and application forms occur in the small source fixture.
exprAxioms :: Core.CoreExpr -> [(CoAxiomRule, [R.Coercion])]
exprAxioms (Core.Cast e co) = exprAxioms e ++ coAxioms co
exprAxioms (Core.App f a) = exprAxioms f ++ exprAxioms a
exprAxioms (Core.Lam _ b) = exprAxioms b
exprAxioms (Core.Let group b) = concatMap (exprAxioms . snd) (Core.flattenBinds [group]) ++ exprAxioms b
exprAxioms (Core.Case e _ _ alts) = exprAxioms e ++ concat [exprAxioms b | Core.Alt _ _ b <- alts]
exprAxioms (Core.Tick _ e) = exprAxioms e
exprAxioms (Core.Coercion co) = coAxioms co
exprAxioms _ = []

coAxioms :: R.Coercion -> [(CoAxiomRule, [R.Coercion])]
coAxioms (R.AxiomCo rule args) = (rule, args) : concatMap coAxioms args
coAxioms (R.TyConAppCo _ _ args) = concatMap coAxioms args
coAxioms (R.AppCo f a) = coAxioms f ++ coAxioms a
coAxioms R.ForAllCo{R.fco_ma = m, R.fco_kind = k, R.fco_body = b} = coAxioms m ++ opt k ++ coAxioms b
coAxioms R.FunCo{R.fco_ma = m, R.fco_mult = w, R.fco_arg = a, R.fco_res = b} = concatMap coAxioms [m, w, a, b]
coAxioms (R.SymCo c) = coAxioms c
coAxioms (R.SubCo c) = coAxioms c
coAxioms (R.TransCo a b) = coAxioms a ++ coAxioms b
coAxioms _ = []

opt :: R.MCoercion -> [(CoAxiomRule, [R.Coercion])]
opt R.MRefl = []
opt (R.MCo co) = coAxioms co
