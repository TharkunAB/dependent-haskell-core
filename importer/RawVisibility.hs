{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check raw retained coercions before the simplifier drops reflexivity evidence.
module RawVisibility (main) where

import Control.Monad.IO.Class (liftIO)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Syntax (Co (..), Expr (..), RCo (..), RetVis (..), Ty (..))
import DHCore.DepImport (Binding (..), Imported (..), importBinds)
import Data.List (isPrefixOf)
import Data.Nat.Dependent (Nat (..))
import GHC (getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Builtin.WiredIn.Types (boolTy, manyDataConTy, matchableDataConTy, oneDataConTy, trueDataCon, unitTy, unmatchableDataConTy)
import qualified GHC.Core as Core
import GHC.Core.Coercion (mkReflCo, mkUnivCo)
import GHC.Core.DataCon (dataConWorkId)
import GHC.Core.Lint (lintExpr)
import GHC.Core.Predicate (mkNomEqPred)
import qualified GHC.Core.TyCo.Rep as R
import GHC.Core.Utils (exprType)
import GHC.Data.FastString (fsLit)
import GHC.Driver.Config.Core.Lint (initLintConfig)
import GHC.Driver.Session (DynFlags)
import GHC.Types.Id (mkSysLocal)
import GHC.Types.Name (mkSystemVarName)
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
        liftIO (checkVisibility flags >> checkSubMultiplicity)

-- | Exercise distinct source flags, the domain role, and strict evaluation of a cast.
checkVisibility :: DynFlags -> IO ()
checkVisibility flags = do
    [x, b, top, loop, higher] <- take 5 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'p'
    let local key label t = mkSysLocal (fsLit label) key manyDataConTy t
        arg = local x "x" boolTy
        binder = local b "b" boolTy
        req = Var.DepFunVisible
        spec = Var.DepFunInvisibleSpec Var.SpecifiedSpec
        infer = Var.DepFunInvisibleSpec Var.InferredSpec
        piCo l r d = R.DepFunCo l r binder d
        rep = mkReflCo R.Representational boolTy
        hide f = Core.Cast f (piCo req spec R.MRefl rep)
        identity = Core.Lam arg (Core.Var arg)
        term = hide identity
        different = Core.Cast term (R.SubCo (piCo spec infer R.MRefl (R.Refl boolTy)))
        convert label ty e = case importBinds [Core.NonRec (local top label ty) e] of
            Right (Imported sig [Binding _ (Right t) r _]) -> pure (sig, t, r)
            _ -> fail (label ++ ": expected a translated binding type")
        checked label e = do
            case lintExpr (initLintConfig flags []) e of
                Just errors -> fail (label ++ ": " ++ showSDocUnsafe (vcat (foldr (:) [] errors)))
                Nothing -> pure ()
            (sig, t, r) <- convert label (exprType e) e
            case r of
                Right rhs | Just (Checked _ actual _) <- checkClosed sig rhs, actual == t -> pure (sig, t, rhs)
                _ -> fail (label ++ ": kernel rejected " ++ show (t, r))
        reject label reason e = do
            (_, _, r) <- convert label (exprType term) e
            case r of
                Left err | reason `isPrefixOf` err -> pure ()
                _ -> fail (label ++ ": unexpected translation " ++ show r)
    (_, ty, rhs) <- checked "hidden" term
    case (ty, rhs) of
        (TPi Specified _ _, ECastR (ELam _ (EVar Zero)) (RCoPi Required Specified _ _)) -> pure ()
        _ -> fail "hidden: the required-to-specified cast or its lambda was lost"
    (_, ty2, rhs2) <- checked "specificity" different
    case (ty2, rhs2) of
        (TPi Inferred _ _, ECastR _ (RCoSub (CoPi Specified Inferred _ _))) -> pure ()
        _ -> fail "specificity: the nominal endpoints were lost"
    -- GHC also accepts a binding at the other invisible specificity without an explicit cast.
    (implicitSig, expected, implicit) <- convert "implicitSpecificity" (exprType different) term
    case implicit of
        Right rhs'@(ECast _ (CoPi Specified Inferred _ _))
            | Just (Checked _ actual _) <- checkClosed implicitSig rhs', actual == expected -> pure ()
        _ -> fail "implicitSpecificity: missing nominal evidence for the declared binder"
    let vacuous = R.DepFunTy req binder boolTy
    case importBinds [Core.NonRec (local top "vacuous" vacuous) identity] of
        Right (Imported _ [Binding _ (Left "vacuous visible retained function type") _ _]) -> pure ()
        _ -> fail "vacuous: accepted a malformed direct retained type"
    let argTrue = Core.Var (dataConWorkId trueDataCon)
    let useFn = local higher "takeInferred" (exprType different)
        useArg = Core.App (Core.Lam useFn (Core.App (Core.Var useFn) argTrue)) term
    _ <- checked "implicitArgumentSpecificity" useArg
    (sig, _, call) <- checked "application" (Core.App term argTrue)
    case checkClosed sig call of
        Just (Checked ws _ d) -> case eval sig ws (iterate Succ Zero !! 20) call d of
            Evaluated (ECon _ (Succ Zero) _ _ _ _ _) _ _ _ -> pure ()
            _ -> fail "application: the visibility cast changed the argument"
        _ -> fail "application: the kernel rejected the call"
    let loopId = local loop "loop" (exprType identity)
        diverges = hide (Core.Let (Core.Rec [(loopId, Core.Var loopId)]) (Core.Var loopId))
    (loopSig, _, value) <- checked "diverging" diverges
    case checkClosed loopSig value of
        Just (Checked ws _ d) -> case eval loopSig ws (iterate Succ Zero !! 8) value d of
            OutOfFuel _ _ _ -> pure ()
            _ -> fail "diverging: a cast returned a function before it evaluated its operand"
        _ -> fail "diverging: the kernel rejected the cast"
    reject "wrongDomainRole" "retained function requires a nominal coercion from its domain:" (Core.Cast identity (piCo req spec (R.MCo rep) rep))
    reject "wrongNominalVisibility" "incompatible nominal retained function visibility or role:" (Core.Cast identity (R.SubCo (piCo req spec R.MRefl (R.Refl boolTy))))
    putStrLn "PASS retained visibility, specificity, application, divergence and malformed domain controls"

-- | The kernel drops arrow multiplicities. Check the compiler's exact relaxation evidence.
checkSubMultiplicity :: IO ()
checkSubMultiplicity = do
    [arg, top, dependency] <- take 3 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'p'
    let identity mult =
            let x = mkSysLocal (fsLit "x") arg mult boolTy
             in Core.Lam x (Core.Var x)
        one = identity oneDataConTy
        many = identity manyDataConTy
        changedArg = R.mkVisFunTyMany unmatchableDataConTy unitTy boolTy
        changedRes = R.mkVisFunTyMany unmatchableDataConTy boolTy unitTy
        changedFlag = R.mkVisFunTyMany matchableDataConTy boolTy boolTy
        submit label source target prov deps = do
            let evidence = mkUnivCo prov deps R.Nominal (exprType source) target
                rhs = Core.Cast source (R.SubCo evidence)
                b = mkSysLocal (fsLit label) top manyDataConTy target
            case importBinds [Core.NonRec b rhs] of
                Right (Imported sig [Binding _ (Right ty) e _]) -> pure (sig, ty, e)
                _ -> fail (label ++ ": missing binding")
        rejects label source target prov deps = do
            (_, _, e) <- submit label source target prov deps
            case e of
                Left err | "unsupported nominal coercion:" `isPrefixOf` err -> pure ()
                _ -> fail (label ++ ": unexpected nominal evidence " ++ show e)
    (sig, t, e) <- submit "relax" one (exprType many) R.SubMultProv []
    case e of
        Right rhs@(ECastR _ (RCoSub (CoRefl _)))
            | Just (Checked _ actual _) <- checkClosed sig rhs, actual == t -> pure ()
        _ -> fail "relax: the kernel rejected exact multiplicity erasure"
    rejects "wrongOrigin" one (exprType many) (R.PluginProv "role control") []
    rejects "reverse" many (exprType one) R.SubMultProv []
    rejects "changedArgument" one changedArg R.SubMultProv []
    rejects "changedResult" one changedRes R.SubMultProv []
    rejects "changedMatchability" one changedFlag R.SubMultProv []
    let cv = Var.mkCoVar (mkSystemVarName dependency (fsLit "evidence")) (mkNomEqPred boolTy boolTy)
    rejects "nonemptyDependencies" one (exprType many) R.SubMultProv [R.CoVarCo cv]
    putStrLn "PASS nominal sub-multiplicity relaxation and six rejection controls"
