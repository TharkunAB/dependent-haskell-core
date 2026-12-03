{-# LANGUAGE GADTs #-}

-- | Verify the dictionary identity and stored metadata of a native selector index.
module RawScopedMethod (main) where

import Control.Monad (unless)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.DepImport (Binding (..), Imported (..), emptyExtEnv, importBindsFor)
import Data.List (find, isPrefixOf)
import GHC (CoreModule (..), compileToCoreSimplified, getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Builtin.WiredIn.Types (boolTy, manyDataConTy, unitTy)
import qualified GHC.Core as Core
import GHC.Core.Coercion (classAppCongRule)
import GHC.Core.Predicate (mkNomEqPred)
import qualified GHC.Core.TyCo.Rep as R
import GHC.Core.Type (coreFullView)
import GHC.Core.Utils (exprType)
import GHC.Data.FastString (fsLit)
import GHC.Driver.Session (DynFlags (..), GhcLink (NoLink))
import GHC.Types.Id (idType, mkSysLocal)
import GHC.Types.Name (getOccString, mkSystemVarName)
import GHC.Types.Unique.Supply (mkSplitUniqSupplyGrimily, uniqsFromSupply)
import GHC.Types.Var (binderVar, mkCoVar, setVarType)
import qualified GHC.Types.Var as Var
import System.Environment (getArgs)

-- | Use the compiler's own type for the positive selector shape.
main :: IO ()
main = do
    [libdir, out, file] <- getArgs
    (platform, pairs) <- runGhc (Just libdir) $ do
        flags <- getSessionDynFlags
        _ <- setSessionDynFlags flags{objectDir = Just out, hiDir = Just out, ghcLink = NoLink}
        cm <- compileToCoreSimplified file
        pure (targetPlatform flags, Core.flattenBinds (cm_binds cm))
    (v, rhs) <- maybe (fail "missing direct method binding") pure (find ((== "direct") . getOccString . fst) pairs)
    [new, free, localMethod, yKey, payloadKey, coKey, topKey] <- take 7 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 's'
    case coreFullView (idType v) of
        R.ForAllTy m tv (R.DepDictTy dict (R.DepFunTy vis x (R.TyConApp tc [R.ClassAppTy sel insts _ operand result]))) -> do
            let local u t = mkSysLocal (fsLit "evidence") u manyDataConTy t
                other = local new (idType dict)
                fresh = local free (idType dict)
                index method args d op k = R.ClassAppTy method args (R.TermVarTy d) op k
                full ix = R.ForAllTy m tv (R.DepDictTy dict (R.DepDictTy other (R.DepFunTy (Var.DepFunInvisibleSpec Var.SpecifiedSpec) x (R.TyConApp tc [ix]))))
                translate ix = case importBindsFor platform emptyExtEnv [Core.NonRec (setVarType v (full ix)) rhs] of
                    Right (Imported _ [Binding _ ty _]) -> ty
                    _ -> Left "malformed fixture"
                get ix = either fail pure (translate ix)
                reject msg ix = case translate ix of
                    Left err | msg `isPrefixOf` err -> pure ()
                    Left err -> fail ("expected " ++ msg ++ ", got " ++ err)
                    Right _ -> fail ("accepted candidate: " ++ msg)
                use d = index sel insts d operand result
            first <- get (use dict)
            second <- get (use other)
            unless (first /= second) $ fail "two lexical dictionaries produced the same type"
            reject "free scoped class dictionary" (use fresh)
            reject "expected a scoped class dictionary" (use (setVarType dict boolTy))
            reject "wrong scoped class operand or result kind" (index sel insts dict operand unitTy)
            reject "wrong scoped class operand or result kind" (index sel insts dict (R.TermVarTy dict) result)
            reject "invalid scoped class method" (index (local localMethod (idType sel)) insts dict operand result)
            reject "invalid scoped class method arguments" (index sel [] dict operand result)
            let y = local yKey (idType x)
                evidence = mkCoVar (mkSystemVarName coKey (fsLit "operand")) (mkNomEqPred operand (R.TermVarTy y))
                left = use dict
                payload = local payloadKey (R.TyConApp tc [left])
                operandProof = R.CoVarCo evidence
                congruence base arg = R.AxiomCo (snd classAppCongRule) [base, arg]
                makeTerm proof = foldr Core.Lam (Core.Cast (Core.Var payload) (R.TyConAppCo R.Nominal tc [proof])) [binderVar tv, dict, x, y, evidence, payload]
                soundTerm = makeTerm (congruence (R.Refl left) operandProof)
                top = local topKey (exprType soundTerm)
                translateProof proof = importBindsFor platform emptyExtEnv [Core.NonRec top (makeTerm proof)]
            case translateProof (congruence (R.Refl left) operandProof) of
                Right (Imported sg [Binding _ (Right wanted) (Right e)]) | Just (Checked _ inferred _) <- checkClosed sg e, inferred == wanted -> pure ()
                Right (Imported _ [Binding _ _ (Left err)]) -> fail ("valid ClassAppCong: " ++ err)
                _ -> fail "valid ClassAppCong did not typecheck"
            case translateProof (congruence (R.Refl left) (R.SubCo operandProof)) of
                Right (Imported _ [Binding _ _ (Left err)]) | "invalid scoped class operand congruence" `isPrefixOf` err -> pure ()
                _ -> fail "accepted role-weakened ClassAppCong"
            putStrLn "PASS scoped method dictionary identity, six malformed inputs and role-checked operand congruence"
        _ -> fail "native direct method lost its dictionary, operand or selector"
