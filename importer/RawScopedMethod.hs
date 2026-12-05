{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
{-# LANGUAGE GADTs #-}

-- | Verify the dictionary identity and stored metadata of a native selector index.
module RawScopedMethod (main, numeric) where

import Control.Monad (unless)
import DHCore.Dep.Check (Checked (..), check, checkClosed, checkedRolesOf, wfSig)
import DHCore.Dep.Typing (Entry (ETerm))
import DHCore.DepImport (Binding (..), Imported (..), emptyExtEnv, importBindsFor)
import Data.List (find, isPrefixOf)
import Data.Maybe (isJust)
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
import GHC.Platform (Platform)
import GHC.Types.Id (Id, idType, mkSysLocal)
import GHC.Types.Literal (LitNumType (LitNumInt), Literal (LitNumber))
import GHC.Types.Name (getOccString, mkSystemVarName)
import GHC.Types.Unique.Supply (mkSplitUniqSupplyGrimily, uniqsFromSupply)
import GHC.Types.Var (binderVar, mkCoVar, setVarType)
import qualified GHC.Types.Var as Var
import System.Environment (getArgs)

-- | Compile one native fixture and retain its target platform.
sourceBindings :: IO (Platform, [(Id, Core.CoreExpr)])
sourceBindings = do
    [libdir, out, file] <- getArgs
    runGhc (Just libdir) $ do
        flags <- getSessionDynFlags
        _ <- setSessionDynFlags flags{objectDir = Just out, hiDir = Just out, ghcLink = NoLink}
        cm <- compileToCoreSimplified file
        pure (targetPlatform flags, Core.flattenBinds (cm_binds cm))

-- | Validate the actual class evidence and signed operand of the numeric provider.
numeric :: IO ()
numeric = do
    (platform, numerals) <- sourceBindings
    (nv, ne) <- maybe (fail "missing scopedFromInteger") pure (find ((== "scopedFromInteger") . getOccString . fst) numerals)
    [otherKey, freeKey] <- take 2 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'n'
    case coreFullView (idType nv) of
        R.ForAllTy m tv (R.DepDictTy dict (R.DepFunTy vis operand (R.TyConApp proxy [kind, R.ClassAppTy fromIntegerId insts _ arg res]))) -> do
            let local u = mkSysLocal (fsLit "numEvidence") u manyDataConTy (idType dict)
                other = local otherKey
                free = local freeKey
                with d op =
                    let idx = R.ClassAppTy fromIntegerId insts (R.TermVarTy d) op res
                        ty = R.ForAllTy m tv (R.DepDictTy dict (R.DepDictTy other (R.DepFunTy vis operand (R.TyConApp proxy [kind, idx]))))
                     in case importBindsFor platform emptyExtEnv [Core.NonRec (setVarType nv ty) ne] of
                            Right (Imported _ [Binding _ result _ _]) -> result
                            _ -> Left "malformed numeric fixture"
            a <- either fail pure (with dict arg)
            b <- either fail pure (with other arg)
            unless (a /= b) $ fail "fromInteger lost its scoped dictionary identity"
            case (with free arg, with dict (R.TermVarTy (setVarType operand boolTy))) of
                (Left unbound, Left badArg) | "free scoped class dictionary" `isPrefixOf` unbound && "wrong scoped class operand or result kind" `isPrefixOf` badArg -> pure ()
                bad -> fail ("scoped numeric controls: " ++ show bad)
            putStrLn "PASS native fromInteger retains the local Num dictionary and rejects a free dictionary or wrong operand"
        _ -> fail "native fromInteger did not retain its dictionary and operand"
    (signed, original) <- maybe (fail "missing scopedNegative") pure (find ((== "scopedNegative") . getOccString . fst) numerals)
    changed <- maybe (fail "missing scoped signed operand") pure (changeSign original)
    let accepted e = case importBindsFor platform emptyExtEnv [Core.NonRec nv ne, Core.NonRec signed e] of
            Right (Imported sg [Binding _ (Right t0) (Right e0) _, Binding _ (Right t1) (Right e1) _]) -> case wfSig sg of
                Just ws ->
                    let cr = checkedRolesOf sg ws
                     in Just (isJust (check sg cr [] e0 t0) && isJust (check sg cr [ETerm t0] e1 t1))
                Nothing -> Nothing
            _ -> Nothing
    unless (accepted original == Just True && accepted changed == Just False) $
        fail "the declared negative index did not distinguish its actual sign"
    putStrLn "PASS scopedNegative accepts the real -3 argument and rejects +3 at the original index"

-- | Use the compiler's own type for the positive selector shape.
main :: IO ()
main = do
    (platform, pairs) <- sourceBindings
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
                    Right (Imported _ [Binding _ ty _ _]) -> ty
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
                Right (Imported sg [Binding _ (Right wanted) (Right e) _]) | Just (Checked _ inferred _) <- checkClosed sg e, inferred == wanted -> pure ()
                Right (Imported _ [Binding _ _ (Left err) _]) -> fail ("valid ClassAppCong: " ++ err)
                _ -> fail "valid ClassAppCong did not typecheck"
            case translateProof (congruence (R.Refl left) (R.SubCo operandProof)) of
                Right (Imported _ [Binding _ _ (Left err) _]) | "invalid scoped class operand congruence" `isPrefixOf` err -> pure ()
                _ -> fail "accepted role-weakened ClassAppCong"
            putStrLn "PASS scoped method dictionary identity, six malformed inputs and role-checked operand congruence"
        _ -> fail "native direct method lost its dictionary, operand or selector"

-- | Change only the literal under the original scoped class evidence.
changeSign :: Core.CoreExpr -> Maybe Core.CoreExpr
changeSign (Core.Lit (LitNumber LitNumInt (-3))) = Just (Core.Lit (LitNumber LitNumInt 3))
changeSign (Core.Lam b e) = Core.Lam b <$> changeSign e
changeSign (Core.App f a) = case changeSign a of
    Just b -> Just (Core.App f b)
    Nothing -> (\g -> Core.App g a) <$> changeSign f
changeSign _ = Nothing
