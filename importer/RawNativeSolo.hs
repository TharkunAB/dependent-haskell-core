-- | Change one native Core binder or call annotation at a time.
module RawNativeSolo (main, run) where

import Control.Monad (unless)
import DHCore.DepImport
import DHCoreHost.GhcExport
import DHCoreHost.Link (linkUpstreamOhs)
import DHCoreHost.OHS (readOhsFile)
import Data.List (isInfixOf)
import Data.Maybe (fromMaybe)
import GHC.Builtin.WiredIn.Types (oneDataConTy, tupleDataCon)
import qualified GHC.Core as Core
import GHC.Types.Basic (Boxity (Unboxed), CbvMark (MarkedCbv))
import GHC.Types.Id (idArity, idCbvMarks_maybe, idName, setIdArity, setIdCbvMarks)
import GHC.Types.Name (getOccString)
import GHC.Types.Var (setIdMult)
import System.Environment (getArgs)

main :: IO ()
main = getArgs >>= run

-- | Replay the raw case mutations on the captured source-hidden client.
run :: [String] -> IO ()
run [libdir, opt, db, package, output, source, upstream] = do
    compiled <- compileToDependentCoreWithOpts (GhcCompileOpts [db] [package]) [] libdir output (read opt) source
    provider <- readOhsFile upstream >>= either fail pure
    linked <- either fail pure (linkUpstreamOhs [provider])
    let translate bind = do
            result <-
                either fail pure $
                    importBindsForCheckWithUpstreamNamed
                        (Just (ccModuleName compiled))
                        (ccPlatform compiled)
                        (ccFamilies compiled)
                        (ccExtEnv compiled)
                        (toUpstreamEnv linked)
                        [bind]
            case cirBindings result of
                [Right (_, imported)] -> pure (bindingExpr imported)
                other -> fail ("expected a translated row: " ++ show (length other))
        rejectWith expected = either (\err -> unless (expected `isInfixOf` err) (fail err)) (\_ -> fail ("accepted control: " ++ expected))
    (name, body) <- case [(b, e) | Core.NonRec b e <- ccBinds compiled, getOccString (idName b) == "readField"] of
        [(b, e)] -> pure (b, e)
        _ -> fail "expected the real source-hidden readField binding"
    translated <- translate (Core.NonRec name body)
    _ <- either fail pure translated
    changedMult <- maybe (fail "could not replace only the dead case binder multiplicity") pure (changeSoloCase Nothing body)
    translate (Core.NonRec name changedMult) >>= rejectWith "matching programmatic One or Many binders"
    unmarked <- maybe (fail "could not set arity on the exact external producer call") pure (changeSoloCase (Just []) body)
    _ <- translate (Core.NonRec name unmarked) >>= either fail pure
    changedMark <- maybe (fail "CBV mark did not survive on the exact external producer call") pure (changeSoloCase (Just [MarkedCbv]) body)
    translate (Core.NonRec name changedMark) >>= rejectWith "marked Solo# worker requires a saturated local call with checked entry demand"
    putStrLn "PASS unchanged real call and single-factor multiplicity and external CBV controls"
run _ = fail "expected LIBDIR OPT DB PACKAGE OUTPUT SOURCE UPSTREAM"

-- | Change the case multiplicity or set the marks on the same arity-annotated call.
changeSoloCase :: Maybe [CbvMark] -> Core.CoreExpr -> Maybe Core.CoreExpr
changeSoloCase change = go
  where
    go (Core.Lam b e) = Core.Lam b <$> go e
    go (Core.Case p b t arms@[Core.Alt (Core.DataAlt dc) [_] _])
        | dc == tupleDataCon Unboxed 1 =
            case change of
                Nothing -> Just (Core.Case p (setIdMult b oneDataConTy) t arms)
                Just marks -> case Core.collectArgs p of
                    (Core.Var f, args@[_, _])
                        | getOccString (idName f) == "produce"
                        , Nothing <- idCbvMarks_maybe f
                        , let f' = setIdCbvMarks (setIdArity f (max 1 (idArity f))) marks
                        , fromMaybe [] (idCbvMarks_maybe f') == marks ->
                            Just (Core.Case (Core.mkApps (Core.Var f') args) b t arms)
                    _ -> Nothing
    go _ = Nothing
