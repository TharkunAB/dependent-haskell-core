{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check exact primitive indices and the evidence for omitted GADT alternatives.
module RawPrimitiveIndex (main) where

import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Prim (PrimTy (..))
import DHCore.Dep.Syntax (Expr (..), Kind (..), TermMode (..), Ty (..))
import DHCore.DepImport (Binding (..), Imported (..), emptyExtEnv, importBindsFor)
import DHCoreHost.Prim (bigNatLit, charLit, doubleBits, floatBits, intLit, wordLit)
import Data.List (find, isPrefixOf)
import GHC (CoreModule (..), compileToCoreSimplified, getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Builtin.WiredIn.Prim (byteArrayPrimTy, charPrimTy, doublePrimTy, floatPrimTy, intPrimTy, wordPrimTy)
import GHC.Builtin.WiredIn.Types (boolTy, charPrimLitTyCon, manyDataConTy, trueDataCon)
import qualified GHC.Core as Core
import GHC.Core.DataCon (dataConWorkId)
import qualified GHC.Core.TyCo.Rep as R
import GHC.Core.Utils (exprType)
import GHC.Data.FastString (fsLit)
import GHC.Driver.Session (DynFlags (..), GhcLink (NoLink))
import GHC.Float (castWord32ToFloat, castWord64ToDouble)
import GHC.Platform (Platform (..), PlatformWordSize (..))
import GHC.Types.Id (mkSysLocal)
import GHC.Types.Literal (Literal (LitFloating))
import GHC.Types.Literal.Floating (LitFloatingType (..), doubleToLitFloating, floatToLitFloating)
import GHC.Types.Name (getOccString, mkSysTvName)
import GHC.Types.Unique.Supply (mkSplitUniqSupplyGrimily, uniqsFromSupply)
import GHC.Types.Var (mkTyVar)
import System.Environment (getArgs)

main :: IO ()
main = do
    [libdir, out, file] <- getArgs
    (platform, pairs) <- runGhc (Just libdir) $ do
        flags <- getSessionDynFlags
        _ <- setSessionDynFlags flags{ghcLink = NoLink, objectDir = Just out, hiDir = Just out}
        cm <- compileToCoreSimplified file
        pure (targetPlatform flags, Core.flattenBinds (cm_binds cm))
    checkIndices platform
    let translated label change = do
            (v, rhs) <- maybe (fail ("missing source binding: " ++ label)) pure (find ((== label) . getOccString . fst) pairs)
            case importBindsFor platform emptyExtEnv [Core.NonRec v (change rhs)] of
                Right (Imported s [Binding _ (Right t) e _]) -> pure (s, t, e)
                _ -> fail ("could not translate the type of " ++ label)
        accepted n name = do
            (s, t, e) <- translated name id
            case e of
                Right rhs
                    | Just (Checked _ actual _) <- checkClosed s rhs
                    , actual == t
                    , absurdArms rhs == n ->
                        pure ()
                _ -> fail (name ++ ": wrong omitted branch evidence " ++ show e)
        missing name ctor = do
            (_, _, e) <- translated name (dropAlternative ctor)
            case e of
                Left err | "omitted alternative without a contradictory equation:" `isPrefixOf` err -> pure ()
                _ -> fail (name ++ ": a reachable alternative was omitted " ++ show e)
    accepted 1 "negativeOnly"
    accepted 1 "otherChar"
    accepted 0 "atZero"
    accepted 0 "atLambda"
    missing "atZero" "ZeroTag"
    missing "atLambda" "LambdaTag"
    putStrLn "PASS native omitted literal-index arms, reachable equal indices and raw encoding controls"

-- | Instantiate a genuine erased type abstraction with a raw type literal.
checkIndices :: Platform -> IO ()
checkIndices platform = do
    [k, top] <- take 2 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'p'
    let lambda kind = Core.Lam (mkTyVar (mkSysTvName k (fsLit "i")) kind) (Core.Var (dataConWorkId trueDataCon))
        translate target kind lit =
            let e = Core.App (lambda kind) (Core.Type lit)
                v = mkSysLocal (fsLit "index") top manyDataConTy (exprType e)
             in case importBindsFor target emptyExtEnv [Core.NonRec v e] of
                    Right (Imported sig [Binding _ (Right ty) rhs _]) -> pure (sig, ty, rhs)
                    _ -> fail "index: missing binding type"
        accepts target kind lit p value = do
            (sig, ty, rhs) <- translate target kind lit
            case rhs of
                Right term@(ETApp (ETLam ModeP (KTy (TPrim p')) _) (TTm (ELit n)))
                    | p' == p, value == n, Just (Checked _ actual _) <- checkClosed sig term, ty == actual -> pure ()
                _ -> fail ("index: wrong typed literal " ++ show rhs)
        literal value expected = do
            let argument = mkSysLocal (fsLit "ignored") k manyDataConTy boolTy
                term = Core.Lam argument (Core.Lit value)
                v = mkSysLocal (fsLit "scalar") top manyDataConTy (exprType term)
            case importBindsFor platform emptyExtEnv [Core.NonRec v term] of
                Right (Imported sig [Binding _ (Right ty) (Right e@(ELam _ _ _ (ELit n))) _])
                    | expected == n, Just (Checked _ actual _) <- checkClosed sig e, actual == ty -> pure ()
                _ -> fail "floating literal did not preserve its bits"
        rejects target kind lit reason = do
            (_, _, rhs) <- translate target kind lit
            case rhs of
                Left err | reason `isPrefixOf` err -> pure ()
                _ -> fail ("index: invalid literal translated " ++ show rhs)
        int = R.LitTy . R.IntPrimTyLit
        bareChar = R.LitTy (R.CharTyLit 'λ')
        target32 = platform{platformWordSize = PW4}
        target64 = platform{platformWordSize = PW8}
    let magnitude = 2 ^ (129 :: Int) + 3
        big = R.LitTy . R.BigNatPrimTyLit
    accepts target32 byteArrayPrimTy (big magnitude) PByteArray (bigNatLit (fromInteger magnitude))
    accepts target64 byteArrayPrimTy (big magnitude) PByteArray (bigNatLit (fromInteger magnitude))
    rejects platform byteArrayPrimTy (big (-1)) "negative BigNat# literal"
    accepts platform intPrimTy (int (-7)) PInt (intLit (-7))
    accepts platform charPrimTy (R.TyConApp charPrimLitTyCon [bareChar]) PChar (charLit 'λ')
    accepts target32 intPrimTy (int (-2147483648)) PInt (intLit (-2147483648))
    accepts target64 intPrimTy (int 2147483648) PInt (intLit 2147483648)
    rejects target32 intPrimTy (int 2147483648) "Int# literal outside target range:"
    rejects target32 intPrimTy (int (-2147483649)) "Int# literal outside target range:"
    rejects platform charPrimTy bareChar "unsupported type:"
    let word = R.LitTy . R.WordPrimTyLit
    accepts target32 wordPrimTy (word 4294967295) PWord (wordLit 4294967295)
    accepts target64 wordPrimTy (word 18446744073709551615) PWord (wordLit 18446744073709551615)
    rejects target32 wordPrimTy (word 4294967296) "Word# literal outside target range:"
    rejects target64 wordPrimTy (word 18446744073709551616) "Word# literal outside target range:"
    rejects target64 wordPrimTy (word (-1)) "Word# literal outside target range:"

    mapM_
        ( \bits -> do
            accepts platform floatPrimTy (R.LitTy (R.FloatPrimTyLit bits)) PFloat (floatBits bits)
            literal (LitFloating LitFloat (floatToLitFloating (castWord32ToFloat bits))) (floatBits bits)
        )
        [0, 0x80000000, 0x3fc00000, 1, 0x7f800000, 0xff800000, 0x7fc00001, 0x7fc00002]
    mapM_
        ( \bits -> do
            accepts platform doublePrimTy (R.LitTy (R.DoublePrimTyLit bits)) PDouble (doubleBits bits)
            literal (LitFloating LitDouble (doubleToLitFloating (castWord64ToDouble bits))) (doubleBits bits)
        )
        [0, 0x8000000000000000, 0x3ff8000000000000, 1, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000001, 0x7ff8000000000002]

-- | Remove one constructor from the actual source case, preserving alternative types.
dropAlternative :: String -> Core.CoreExpr -> Core.CoreExpr
dropAlternative name (Core.Lam v rhs) = Core.Lam v (dropAlternative name rhs)
dropAlternative name (Core.Case e b t arms) = Core.Case e b t (filter keep arms)
  where
    keep (Core.Alt (Core.DataAlt dc) _ _) = getOccString dc /= name
    keep _ = True
dropAlternative _ e = e

-- | Count only the generated impossible branches in these unary functions.
absurdArms :: Expr -> Int
absurdArms (ELam _ _ _ e) = absurdArms e
absurdArms (ELet _ _ _ e) = absurdArms e
absurdArms (ECase _ _ _ arms) = sum (map absurdArms arms)
absurdArms (ECoLam _ _ e) = absurdArms e
absurdArms (EAbsurd _ _) = 1
absurdArms _ = 0
