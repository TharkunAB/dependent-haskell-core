-- | Submit lexical existential openings to the importer before simplification.
module RawDiscard (main) where

import Control.Monad (unless)
import Control.Monad.IO.Class (liftIO)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Force (derivSize)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Syntax (ExistsFlag (ExplicitExists), Expr (..), Kind (KType), Ty (..))
import DHCore.DepImport (Binding (..), Imported (..), importBinds)
import Data.List (isPrefixOf)
import Data.Nat.Dependent (Nat (..))
import GHC (getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Builtin.WiredIn.Types (boolTy, liftedTypeKind, manyDataConTy)
import qualified GHC.Core as Core
import GHC.Core.FVs (exprFreeVars)
import GHC.Core.Lint (lintExpr)
import qualified GHC.Core.TyCo.Rep as Rep
import GHC.Core.Utils (exprType)
import GHC.Data.FastString (fsLit)
import GHC.Driver.Config.Core.Lint (initLintConfig)
import GHC.Driver.Session (DynFlags)
import GHC.Types.Id (mkSysLocal)
import GHC.Types.Name (mkSysTvName)
import GHC.Types.Unique.Supply (mkSplitUniqSupplyGrimily, uniqsFromSupply)
import qualified GHC.Types.Var as Var
import GHC.Types.Var.Set (elemVarSet)
import GHC.Utils.Outputable (showSDocUnsafe, vcat)
import System.Environment (getArgs)

main :: IO ()
main = do
    [libdir] <- getArgs
    runGhc (Just libdir) $ do
        flags <- getSessionDynFlags
        _ <- setSessionDynFlags flags
        liftIO (checkOpenings flags)

-- | The three uses test separate free-variable paths. Every opening returns Bool.
checkOpenings :: DynFlags -> IO ()
checkOpenings flags = do
    [a, w, p, x, o, arg, local, fn, top] <- take 9 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'p'
    let tv u name = Var.mkTyVar (mkSysTvName u (fsLit name)) liftedTypeKind
        val u name = mkSysLocal (fsLit name) u manyDataConTy
        schema = Rep.ExistsTy Var.ExplicitExists (tv a "hidden") boolTy
        witness = tv w "witness"
        payload = val x "payload" boolTy
        pkg = val p "pkg" schema
        outer = val o "outer" boolTy
        annotated = Core.Lam (val local "local" (Rep.TyVarTy witness)) (Core.Var outer)
        bodyWithAnnotation = Core.Let (Core.NonRec (val fn "unused" (exprType annotated)) annotated) (Core.Var outer)
        bodyWithTypeArg = Core.App (Core.Lam (tv arg "arg") (Core.Var outer)) (Core.Type (Rep.TyVarTy witness))
        importRhs label rhs = do
            case lintExpr (initLintConfig flags []) rhs of
                Just errors -> fail (label ++ ": " ++ showSDocUnsafe (vcat (foldr (:) [] errors)))
                Nothing -> pure ()
            case importBinds [Core.NonRec (val top label (exprType rhs)) rhs] of
                Right (Imported sig [Binding _ (Right ty) translated]) -> pure (sig, ty, translated)
                Right _ -> fail (label ++ ": missing translated binding or type")
                Left err -> fail (label ++ ": " ++ err)
        importOpening label body = importRhs label (Core.Lam outer (Core.Lam pkg (Core.Unpack witness payload (Core.Var pkg) body)))
        reject label body = do
            (_, _, translated) <- importOpening label body
            case translated of
                Left err | "existential unpack:" `isPrefixOf` err -> pure ()
                _ -> fail (label ++ ": expected an unsupported opening, got " ++ show translated)
    unless (witness `elemVarSet` exprFreeVars (Core.Var (val local "local" (Rep.TyVarTy witness)))) $
        fail "exprFreeVars missed the witness in a local variable's own type"
    (packSig, packTy, packExpr) <- importRhs "pack" (Core.Lam outer (Core.Pack schema boolTy (Core.Var outer)))
    case (packTy, packExpr) of
        (TArr outerTy ex@(TExists ExplicitExists KType payloadTy), Right e)
            | outerTy == payloadTy && e == ELam outerTy (EPack ex outerTy (EVar Zero)) ->
                case checkClosed packSig e of
                    Just (Checked _ actual d) | actual == packTy && derivSize d > 0 -> pure ()
                    _ -> fail "pack: kernel rejected the annotated package"
        _ -> fail ("pack: unexpected translation " ++ show (packTy, packExpr))
    (sig, ty, translated) <- importOpening "discard" (Core.Var outer)
    case (ty, translated) of
        (TArr outerTy@(TCon bool) (TArr schemaTy@(TExists ExplicitExists KType payloadTy) resultTy), Right e) -> do
            let expected = ELam outerTy (ELam schemaTy (ELet schemaTy (EVar Zero) (EVar (Succ (Succ Zero)))))
            unless (payloadTy == outerTy && resultTy == outerTy && e == expected) $
                fail ("discard: unexpected translation " ++ show e)
            case checkClosed sig e of
                Just (Checked _ actual d) | actual == ty && derivSize d > 0 -> pure ()
                _ -> fail "discard: kernel rejected the checked lazy let"
            let result = ECon bool Zero [] [] [] [] []
                applied = EApp (EApp e result) (EFix schemaTy (EVar Zero))
            case checkClosed sig applied of
                Just (Checked ws _ d) -> case eval sig ws (iterate Succ Zero !! 4) applied d of
                    Evaluated v _ _ _ | v == result -> pure ()
                    _ -> fail "discard: opening forced the looping package"
                Nothing -> fail "discard: kernel rejected the closed application"
        _ -> fail ("discard: unexpected binding " ++ show (ty, translated))
    reject "usedPayload" (Core.Var payload)
    reject "usedWitness" bodyWithTypeArg
    reject "witnessInUnusedAnnotation" bodyWithAnnotation
    putStrLn "PASS raw existential pack, lazy discard and three binder-use controls"
