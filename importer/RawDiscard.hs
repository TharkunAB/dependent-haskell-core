{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Submit lexical existential openings to the importer before simplification.
module RawDiscard (main) where

import Control.Monad (unless)
import Control.Monad.IO.Class (liftIO)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.EraseThm (eraseTerm)
import DHCore.Dep.Force (derivSize)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Syntax (ExistsFlag (ExplicitExists), Expr (..), Kind (KType), MatchFlag (Unmatchable), TermMode (..), Ty (..), unmatchableTy)
import DHCore.DepImport (Binding (..), Imported (..), importBinds)
import Data.List (isPrefixOf)
import Data.Nat.Dependent (Nat (..))
import GHC (getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Builtin.WiredIn.Types (boolTy, liftedTypeKind, manyDataConTy, unitTy)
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

-- | Check raw Core openings before the simplifier can remove the package.
checkOpenings :: DynFlags -> IO ()
checkOpenings flags = do
    [a, w, p, x, o, arg, local, fn, top] <- take 9 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'p'
    let tv u name = Var.mkTyVar (mkSysTvName u (fsLit name)) liftedTypeKind
        val u name = mkSysLocal (fsLit name) u manyDataConTy
        hidden = tv a "hidden"
        schema = Rep.ExistsTy Var.ExplicitExists hidden boolTy
        witness = tv w "witness"
        payload = val x "payload" boolTy
        pkg = val p "pkg" schema
        outer = val o "outer" boolTy
        annotated = Core.Lam (val local "local" (Rep.TyVarTy witness)) (Core.Var outer)
        bodyWithAnnotation = Core.Let (Core.NonRec (val fn "unused" (exprType annotated)) annotated) (Core.Var outer)
        bodyWithTypeArg = Core.App (Core.Lam (tv arg "arg") (Core.Var outer)) (Core.Type (Rep.TyVarTy witness))
        translate label ty rhs =
            case importBinds [Core.NonRec (val top label ty) rhs] of
                Right (Imported sig [Binding _ (Right ty) translated _]) -> pure (sig, ty, translated)
                Right _ -> fail (label ++ ": missing translated binding or type")
                Left err -> fail (label ++ ": " ++ err)
        lint = lintExpr (initLintConfig flags [])
        importRhs label rhs = do
            case lint rhs of
                Just errors -> fail (label ++ ": " ++ showSDocUnsafe (vcat (foldr (:) [] errors)))
                Nothing -> pure ()
            translate label (exprType rhs) rhs
        importInvalid label rhs = case lint rhs of
            Nothing -> fail (label ++ ": Core Lint accepted the negative control")
            Just _ -> translate label (Rep.mkVisFunTyManyU boolTy boolTy) rhs
        importOpening label body = importRhs label (Core.Lam outer (Core.Lam pkg (Core.Unpack witness payload (Core.Var pkg) body)))
        observeOpening label usesField body = do
            (scope, ty, translated) <- importOpening label body
            case (ty, translated) of
                (TArr _ _ _ b@(TCon tag) (TArr _ _ _ ex@(TExists ExplicitExists KType _) result), Right e) | result == b -> do
                    let outerValue = ECon tag Zero [] [] [] [] []
                        fieldValue = ECon tag (Succ Zero) [] [] [] [] []
                        package = if usesField then EPack ex b fieldValue else EFix ex (EVar Zero)
                        applied = EApp (EApp e outerValue) package
                        expected = if usesField then fieldValue else outerValue
                    case checkClosed scope applied of
                        Just (Checked ws actual d) | actual == b -> case eval scope ws (iterate Succ Zero !! 24) applied d of
                            Evaluated v _ _ _ | eraseTerm v == eraseTerm expected -> pure ()
                            _ -> fail (label ++ ": wrong result or unexpected package demand")
                        _ -> fail (label ++ ": kernel rejected the applied lexical opening")
                _ -> fail (label ++ ": unexpected lexical translation " ++ show (ty, translated))
    unless (witness `elemVarSet` exprFreeVars (Core.Var (val local "local" (Rep.TyVarTy witness)))) $
        fail "exprFreeVars missed the witness in a local variable's own type"
    (packSig, packTy, packExpr) <- importRhs "pack" (Core.Lam outer (Core.Pack schema boolTy (Core.Var outer)))
    case (packTy, packExpr) of
        (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany outerTy ex@(TExists ExplicitExists KType payloadTy), Right e)
            | outerTy == payloadTy && e == ELam ModeP TMultMany outerTy (EPack ex outerTy (EVar Zero)) ->
                case checkClosed packSig e of
                    Just (Checked _ actual d) | actual == packTy && derivSize d > 0 -> pure ()
                    _ -> fail "pack: kernel rejected the annotated package"
        _ -> fail ("pack: unexpected translation " ++ show (packTy, packExpr))
    (sig, ty, translated) <- importOpening "discard" (Core.Var outer)
    case (ty, translated) of
        (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany outerTy@(TCon bool) (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany schemaTy@(TExists ExplicitExists KType payloadTy) resultTy), Right e) -> do
            let expected = ELam ModeP TMultMany outerTy (ELam ModeP TMultMany schemaTy (ELet TMultMany schemaTy (EVar Zero) (EVar (Succ (Succ Zero)))))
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
    observeOpening "usedPayload" True (Core.Var payload)
    observeOpening "usedWitness" False bodyWithTypeArg
    observeOpening "witnessInUnusedAnnotation" False bodyWithAnnotation
    let closureAt t = Rep.mkVisFunTyManyU (Rep.mkVisFunTyManyU t t) boolTy
        closureSchema = Rep.ExistsTy Var.ExplicitExists hidden (closureAt (Rep.TyVarTy hidden))
        closure = val x "closure" (closureAt (Rep.TyVarTy witness))
        f = val fn "f" (Rep.mkVisFunTyManyU boolTy boolTy)
        param = val local "param" (Rep.TyVarTy witness)
        packed = Core.Pack closureSchema boolTy (Core.Lam f (Core.App (Core.Var f) (Core.Var outer)))
        body = Core.App (Core.Var closure) (Core.Lam param (Core.Var param))
        open binder package inner = Core.Lam outer (Core.Unpack witness binder package inner)
    (closureSig, closureTy, translatedClosure) <- importRhs "visibleClosure" (open closure packed body)
    let alias = val p "alias" closureSchema
        aliased inner = Core.Lam outer (Core.Let (Core.NonRec alias packed) (Core.Unpack witness closure (Core.Var alias) inner))
    (aliasSig, aliasTy, translatedAlias) <- importRhs "aliasedClosure" (aliased body)
    unless (aliasSig == closureSig && aliasTy == closureTy && translatedAlias == translatedClosure) $
        fail "aliasedClosure: opening a named package differs from opening it directly"
    case (closureTy, translatedClosure) of
        (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany b@(TCon bool) resultTy, Right e) -> do
            let a0 = TVar Zero
                declared = TExists ExplicitExists KType (TArr ModeP unmatchableTy TMultMany (TArr ModeP unmatchableTy TMultMany a0 a0) b)
                payloadE = ELam ModeP TMultMany (TArr ModeP unmatchableTy TMultMany b b) (EApp (EVar Zero) (EVar (Succ Zero)))
                bodyE = EApp (EVar Zero) (ELam ModeP TMultMany (TVar (Succ Zero)) (EVar Zero))
            unless (b == resultTy && e == ELam ModeP TMultMany b (EUnpackPack TMultMany declared b payloadE bodyE)) $
                fail ("visibleClosure: unexpected translation " ++ show e)
            let applyTo tag = do
                    let result = ECon bool tag [] [] [] [] []
                        applied = EApp e result
                    case checkClosed closureSig applied of
                        Just (Checked ws actual d) | actual == b -> case eval closureSig ws (iterate Succ Zero !! 8) applied d of
                            Evaluated v _ _ _ | v == result -> pure ()
                            _ -> fail "visibleClosure: the closure did not return its captured argument"
                        _ -> fail "visibleClosure: kernel rejected the applied closure"
            mapM_ applyTo [Zero, Succ Zero]
        _ -> fail ("visibleClosure: unexpected binding " ++ show (closureTy, translatedClosure))
    let abstractPayload = val x "abstract" (Rep.TyVarTy witness)
        hiddenIdentity = Rep.ExistsTy Var.ExplicitExists hidden (Rep.TyVarTy hidden)
        escaping = open abstractPayload (Core.Pack hiddenIdentity boolTy (Core.Var outer)) (Core.Var abstractPayload)
        wrongPackage = Core.Pack schema boolTy (Core.Lam f (Core.Var f))
        badPayload = open payload wrongPackage (Core.Var outer)
        rejectInKernel (label, rhs) = do
            (s, _, translatedRhs) <- importInvalid label rhs
            case translatedRhs of
                Right e@(ELam _ _ _ (EUnpackPack _ _ _ _ _)) -> case checkClosed s e of
                    Nothing -> pure ()
                    Just _ -> fail (label ++ ": kernel accepted the negative control")
                _ -> fail (label ++ ": expected a translated visible opening, got " ++ show translatedRhs)
    mapM_ rejectInKernel [("escapingWitness", escaping), ("badPackedPayload", badPayload)]
    (_, _, wrongBinder) <- importInvalid "wrongBinder" (open payload packed (Core.Var outer))
    case wrongBinder of
        Left err | "existential unpack:" `isPrefixOf` err -> pure ()
        _ -> fail ("wrongBinder: expected a binder mismatch, got " ++ show wrongBinder)
    [wa, wb, pkgId, innerId, fieldId, caseId] <- take 6 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'p'
    let index v name = Var.mkTyVar (mkSysTvName v (fsLit name)) boolTy
        wa' = index wa "a"
        wb' = index wb "b"
        innerTy = Rep.ExistsTy Var.ExplicitExists wb' boolTy
        nestedTy = Rep.ExistsTy Var.ExplicitExists wa' innerTy
        root = val pkgId "root" nestedTy
        inner = val innerId "inner" innerTy
        field = val fieldId "field" boolTy
        nestedCase binderTy = Core.Lam outer (Core.Lam root (Core.Unpack wa' inner (Core.Var root) (Core.Unpack wb' field (Core.Var inner) (Core.Case (Core.Var field) (val caseId "caseBinder" binderTy) boolTy [Core.Alt Core.DEFAULT [] (Core.Var outer)]))))
    (nestedSig, _, positive) <- importRhs "typedNestedCase" (nestedCase boolTy)
    case positive of
        Right e | Just (Checked _ _ d) <- checkClosed nestedSig e, derivSize d > 0 -> pure ()
        _ -> fail ("typedNestedCase: expected a checked case, got " ++ show positive)
    (_, _, forged) <- importInvalid "wrongNestedCaseBinder" (nestedCase unitTy)
    case forged of
        Left "nested package case binder differs from its payload type" -> pure ()
        _ -> fail ("wrongNestedCaseBinder: expected the native binder mismatch, got " ++ show forged)
    putStrLn "PASS raw existential pack, lexical payload and witness use, lazy openings and rejection controls"
