{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check expression casts against their Core endpoints and runtime representations.
module RawPrimitiveCast (main) where

import Control.Monad (unless)
import Control.Monad.IO.Class (liftIO)
import DHCore.Dep.Check (Checked (..), CoSynth (..), checkClosed, checkedRolesOf, coSynth, rcoSynth, synth, wfSig)
import DHCore.Dep.Prim (PrimTy (..))
import DHCore.Dep.Syntax (Co (CoVar), Expr (..), RCo (..), SlotTag (TagPrim), TermMode (..), Ty (..))
import DHCore.Dep.Typing (Entry (ECoer, ECoerR), HasType (TyCastRPrim, TyLam, TyLit), RCoHas (RCRefl))
import DHCore.DepImport (Binding (..), Imported (..), importBinds)
import DHCoreHost.Prim (bigNatLit, doubleBits, floatBits, intLit, wordLit)
import Data.List (isPrefixOf)
import Data.Maybe (isJust, isNothing)
import Data.Nat.Dependent (Nat (Zero))
import GHC (getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Builtin.PrimOps (PrimOp (SizeofByteArrayOp))
import GHC.Builtin.PrimOps.Ids (primOpId)
import GHC.Builtin.WiredIn.Prim (byteArrayPrimTy, charPrimTy, doublePrimTy, floatPrimTy, intPrimTy)
import GHC.Builtin.WiredIn.Types (boolTy, intDataCon, manyDataConTy)
import qualified GHC.Core as Core
import GHC.Core.Coercion (mkReflCo, mkUnivCo)
import GHC.Core.DataCon (dataConWorkId)
import GHC.Core.Lint (lintExpr)
import GHC.Core.TyCo.Rep (Role (Representational), UnivCoProvenance (PluginProv))
import GHC.Core.Utils (exprType)
import GHC.Data.FastString (fsLit)
import GHC.Driver.Config.Core.Lint (initLintConfig)
import GHC.Driver.Session (DynFlags)
import GHC.Float (castDoubleToWord64, castFloatToWord32)
import GHC.Types.Id (mkSysLocal)
import GHC.Types.Literal (LitNumType (LitNumBigNat), Literal (LitNumber), mkLitDouble, mkLitFloat, mkLitIntUnchecked)
import GHC.Types.Unique.Supply (mkSplitUniqSupplyGrimily, uniqsFromSupply)
import GHC.Utils.Outputable (showSDocUnsafe, vcat)
import System.Environment (getArgs)

main :: IO ()
main = do
    [libdir] <- getArgs
    runGhc (Just libdir) $ do
        flags <- getSessionDynFlags
        _ <- setSessionDynFlags flags
        liftIO (checkCasts flags)

-- | Exercise the importer before simplification can discard a reflexive cast.
checkCasts :: DynFlags -> IO ()
checkCasts flags = do
    [arg, top, boxed] <- take 3 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'p'
    let outer = mkSysLocal (fsLit "outer") arg manyDataConTy boolTy
        rhs e = Core.Lam outer e
        int = Core.Lit (mkLitIntUnchecked (-7))
        intRefl = mkReflCo Representational intPrimTy
        cross = mkUnivCo (PluginProv "primitive cast test") [] Representational intPrimTy charPrimTy
        translate label e =
            let b = mkSysLocal (fsLit label) top manyDataConTy (exprType e)
             in case importBinds [Core.NonRec b e] of
                    Right (Imported sig [Binding _ ty out _]) -> pure (sig, ty, out)
                    Right _ -> fail (label ++ ": expected one imported binding")
                    Left err -> fail (label ++ ": " ++ err)
        reject label reason e = do
            (_, _, out) <- translate label e
            case out of
                Left err | reason `isPrefixOf` err -> pure ()
                _ -> fail (label ++ ": unexpected translation " ++ show out)
        reflRhs = rhs (Core.Cast int intRefl)
    case lintExpr (initLintConfig flags []) reflRhs of
        Just errs -> fail (showSDocUnsafe (vcat (foldr (:) [] errs)))
        Nothing -> pure ()
    (sig, ty, out) <- translate "sameRep" reflRhs
    case (ty, out) of
        (Right expected, Right e@(ELam _ _ _ (ECastR (ELit l) (RCoRefl (TPrim PInt))))) | l == intLit (-7) ->
            case checkClosed sig e of
                Just (Checked _ actual (TyLam _ _ (TyCastRPrim TyLit (RCRefl _)) _)) | actual == expected -> pure ()
                _ -> fail "sameRep: the kernel rejected the checked Int# cast"
        _ -> fail ("sameRep: unexpected translation " ++ show (ty, out))

    -- The boxed Int and the independent unboxed leaf both check.
    let boxedRhs = rhs (Core.App (Core.Var (dataConWorkId intDataCon)) int)
        boxedId = mkSysLocal (fsLit "boxed") boxed manyDataConTy (exprType boxedRhs)
        leafId = mkSysLocal (fsLit "leaf") top manyDataConTy (exprType reflRhs)
    case importBinds [Core.NonRec boxedId boxedRhs, Core.NonRec leafId reflRhs] of
        Right (Imported s [Binding _ (Right boxedTy) (Right box@(ELam _ _ _ (ECon _ _ _ [TagPrim] _ _ [ELit l]))) _, Binding _ (Right expected) (Right leaf) _])
            | l == intLit (-7)
            , Just (Checked _ actualBox _) <- checkClosed s box
            , actualBox == boxedTy
            , Just (Checked _ actual _) <- checkClosed s leaf
            , actual == expected ->
                pure ()
        _ -> fail "boxed: expected a checked strict Int field and a checked primitive leaf"

    let n = 2 ^ (129 :: Int) + 3
        magnitude = Core.Lit (LitNumber LitNumBigNat n)
        arrayBinder = mkSysLocal (fsLit "bytes") boxed manyDataConTy byteArrayPrimTy
        forceMagnitude = Core.Case magnitude arrayBinder byteArrayPrimTy [Core.Alt Core.DEFAULT [] (Core.Var arrayBinder)]
        literalCase = Core.Case magnitude arrayBinder byteArrayPrimTy [Core.Alt Core.DEFAULT [] (Core.Var arrayBinder), Core.Alt (Core.LitAlt (LitNumber LitNumBigNat n)) [] (Core.Var arrayBinder)]
        repChange = mkUnivCo (PluginProv "byte array cast test") [] Representational byteArrayPrimTy intPrimTy
    case lintExpr (initLintConfig flags []) (rhs forceMagnitude) of
        Just errs -> fail (showSDocUnsafe (vcat (foldr (:) [] errs)))
        Nothing -> pure ()
    (bsig, bty, expr) <- translate "forceMagnitude" (rhs forceMagnitude)
    case (bty, expr) of
        (Right ty0, Right ex@(ELam _ _ _ (ECaseLit (ELit l) (TPrim PByteArray) [] [] (EVar Zero))))
            | l == bigNatLit (fromInteger n), Just (Checked _ t _) <- checkClosed bsig ex, t == ty0 -> pure ()
        _ -> fail ("forceMagnitude: unexpected translation " ++ show (bty, expr))
    reject "negativeMagnitude" "negative BigNat# literal" (rhs (Core.Lit (LitNumber LitNumBigNat (-1))))
    reject "byteArrayAlternative" "literal case keys" (rhs literalCase)
    reject "byteArrayRepresentation" "cast endpoints require the same runtime representation:" (rhs (Core.Cast magnitude repChange))
    (_, _, unsupported) <- translate "byteArrayPrimop" (rhs (Core.App (Core.Var (primOpId SizeofByteArrayOp)) magnitude))
    case unsupported of
        Left _ -> pure ()
        Right _ -> fail "byteArrayPrimop: unchecked byte-array operation"
    putStrLn "PASS native BigNat# magnitude, default-only demand, invalid alternatives, negative payload, cast, and primop"

    -- Floating-point DEFAULT-only cases check, while LitAlt cases fail closed (#9238).
    let fLit = mkLitFloat (3 / 2)
        dLit = mkLitDouble (5 / 2)
        fBinder = mkSysLocal (fsLit "fb") boxed manyDataConTy floatPrimTy
        dBinder = mkSysLocal (fsLit "db") boxed manyDataConTy doublePrimTy
        fDefault = rhs (Core.Case (Core.Lit fLit) fBinder floatPrimTy [Core.Alt Core.DEFAULT [] (Core.Var fBinder)])
        dDefault = rhs (Core.Case (Core.Lit dLit) dBinder doublePrimTy [Core.Alt Core.DEFAULT [] (Core.Var dBinder)])
        fLitAlt =
            rhs
                ( Core.Case
                    (Core.Lit fLit)
                    fBinder
                    floatPrimTy
                    [Core.Alt Core.DEFAULT [] (Core.Var fBinder), Core.Alt (Core.LitAlt fLit) [] (Core.Var fBinder)]
                )
        dLitAlt =
            rhs
                ( Core.Case
                    (Core.Lit dLit)
                    dBinder
                    doublePrimTy
                    [Core.Alt Core.DEFAULT [] (Core.Var dBinder), Core.Alt (Core.LitAlt dLit) [] (Core.Var dBinder)]
                )
    case lintExpr (initLintConfig flags []) fDefault of
        Just errs -> fail ("floatDefault: " ++ showSDocUnsafe (vcat (foldr (:) [] errs)))
        Nothing -> pure ()
    case lintExpr (initLintConfig flags []) dDefault of
        Just errs -> fail ("doubleDefault: " ++ showSDocUnsafe (vcat (foldr (:) [] errs)))
        Nothing -> pure ()
    unless (isJust (lintExpr (initLintConfig flags []) fLitAlt) && isJust (lintExpr (initLintConfig flags []) dLitAlt)) $
        fail "floatingLitAlt: expected GHC Core Lint to reject floating-point literal alternatives"
    (fsig, fty, fexpr) <- translate "floatDefault" fDefault
    case (fty, fexpr) of
        (Right ty0, Right ex@(ELam _ _ _ (ECaseLit (ELit l) (TPrim PFloat) [] [] (EVar Zero))))
            | l == floatBits (castFloatToWord32 1.5), Just (Checked _ t _) <- checkClosed fsig ex, t == ty0 -> pure ()
        _ -> fail ("floatDefault: unexpected translation " ++ show (fty, fexpr))
    (dsig, dty, dexpr) <- translate "doubleDefault" dDefault
    case (dty, dexpr) of
        (Right ty0, Right ex@(ELam _ _ _ (ECaseLit (ELit l) (TPrim PDouble) [] [] (EVar Zero))))
            | l == doubleBits (castDoubleToWord64 2.5), Just (Checked _ t _) <- checkClosed dsig ex, t == ty0 -> pure ()
        _ -> fail ("doubleDefault: unexpected translation " ++ show (dty, dexpr))
    reject "floatLitAlt" "floating-point scrutinee with literal alternatives (GHC.Core.Lint, #9238)" fLitAlt
    reject "doubleLitAlt" "floating-point scrutinee with literal alternatives (GHC.Core.Lint, #9238)" dLitAlt
    putStrLn "PASS raw floating-point default-only cases and #9238 literal-alternative rejections"

    -- The evidence itself is valid. Its source disagrees with the operand.
    reject "wrongOperand" "cast operand differs from the coercion source:" (rhs (Core.Cast (Core.Var outer) intRefl))
    reject "wrongRep" "cast endpoints require the same runtime representation:" (rhs (Core.Cast int cross))

    let wrongPrim = ECastR (ELit (intLit (-7))) (RCoRefl (TPrim PChar))
    unless (case checkClosed [] wrongPrim of Nothing -> True; Just _ -> False) $
        fail "wrongPrim: the kernel accepted Int# with Char# evidence"
    -- Char# and Word# share a runtime representation. Int# has a different one.
    case wfSig [] of
        Just ws -> do
            let cr = checkedRolesOf [] ws
                good = [ECoer (TPrim PWord) (TPrim PChar)]
                badNom = [ECoer (TPrim PInt) (TPrim PChar)]
                badRep = [ECoerR (TPrim PInt) (TPrim PChar)]
                given = CoVar Zero
                givenRep = RCoVar Zero
                word = ELit (wordLit 7)
                intValue = ELit (intLit (-7))
            case coSynth [] cr good given of
                Just (CoSynth (TPrim PWord) (TPrim PChar) _) -> pure ()
                _ -> fail "assumedRep: the checker lost a well-kinded local coercion"
            unless (isJust (synth [] cr good (ECast word given)) && isJust (synth [] cr good (ECastR word (RCoSub given)))) $
                fail "assumedRep: the checker rejected a cast between equal representations"
            -- Heterogeneous nominal equality binders are well formed (Pico Prop_Equality),
            -- but term casts still require matching runtime representations.
            case coSynth [] cr badNom given of
                Just (CoSynth (TPrim PInt) (TPrim PChar) _) -> pure ()
                _ -> fail "assumedRep: the checker lost a heterogeneous nominal equality assumption"
            unless
                ( isNothing (synth [] cr badNom (ECast intValue given))
                    && isNothing (synth [] cr badNom (ECastR intValue (RCoSub given)))
                )
                $ fail "assumedRep: the checker accepted a cast across distinct runtime representations"
            -- Representational primitive assumptions still require matching runtime representations.
            unless
                ( isNothing (rcoSynth [] cr badRep givenRep)
                    && isNothing (synth [] cr badRep (ECastR intValue givenRep))
                )
                $ fail "assumedRep: the checker accepted an ill-kinded local representational coercion"
        Nothing -> fail "assumedRep: the empty signature is ill formed"
    putStrLn "PASS raw primitive cast, mismatched operand, and representation change"
