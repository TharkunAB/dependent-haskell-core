{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check raw family indices, telescopes and declaration identities on real compiler axioms.
module RawFamily (main) where

import Control.Monad (unless)
import Control.Monad.IO.Class (liftIO)
import DHCore.DepImport.Family
import Data.List (elemIndex, find)
import FamilyConformance (checkFamilyKernel)
import GHC (CoreModule (..), compileToCoreSimplified, getSession, getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Builtin.WiredIn.Types (boolTy, liftedTypeKind, maybeTyCon)
import qualified GHC.Core as Core
import GHC.Core.Coercion (mkReflCo)
import GHC.Core.Coercion.Axiom
import qualified GHC.Core.TyCo.Rep as R
import GHC.Core.TyCon (FamTyConFlav (..), famTyConFlav_maybe, tyConName)
import GHC.Core.Type (mkTyConApp, mkTyConTy, mkTyVarTy)
import GHC.Driver.DynFlags (DynFlags (..), GeneralFlag (..), GhcLink (..), gopt_set, gopt_unset)
import GHC.Driver.Session (updOptLevel)
import GHC.Types.Name (getOccString)
import GHC.Types.TypeEnv (typeEnvTyCons)
import GHC.Utils.Outputable (ppr, showSDocUnsafe)
import System.Environment (getArgs)

main :: IO ()
main = do
    [libdir, source, out] <- getArgs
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
    outside "compatible" "earlier closed family branch has no rigid mismatch"
    outside "openCompatible" "open family equations have no rigid mismatch"
    pick <- named "Pick"
    whole <- mkTyConTy <$> named "Whole"
    case uses "haskObject" of
        [(UnbranchedAxiom ax, args)] -> do
            use <- either fail pure (red (UnbranchedAxiom ax) args)
            let decl = useDecl use
                mask k = [Just k, Nothing, Nothing]
                indices k = map fst (specializedBranches (mask k) decl)
                original = useBranch use
                b = coAxiomSingleBranch ax
                forged = ax{co_ax_branches = unbranched b{cab_rhs = whole}}
            require "genuine axiom shifts after a rigid kind omission" (length (familyBranches decl) == 3 && length (indices liftedTypeKind) == 2 && maybe False (< original) (elemIndex original (indices liftedTypeKind)))
            require "family-headed mask cannot exclude an equation" (length (indices (mkTyConApp pick [boolTy])) == 3)
            case coAxBranchTyVars b of
                v : _ -> require "open mask cannot exclude an equation" (length (indices (mkTyVarTy v)) == 3)
                [] -> fail "expected an open branch variable"
            reject "forged selected open RHS" "family endpoints disagree with the registered declaration" (red (UnbranchedAxiom forged) args)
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
    putStrLn "PASS 5 native family applications, 2 conservative boundaries, 9 forged applications rejected, open kind mask and authentic branch remap"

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
