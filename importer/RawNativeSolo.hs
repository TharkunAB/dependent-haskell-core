-- | Change one native Core binder or call annotation at a time.
module RawNativeSolo (main, run) where

import Control.Monad (unless, when)
import DHCore.DepImport
import DHCoreHost.GhcExport
import DHCoreHost.Link (linkUpstreamOhs)
import DHCoreHost.OHS (readOhsFile)
import Data.List (isInfixOf)
import Data.Maybe (fromMaybe)
import GHC.Builtin.WiredIn.Types (oneDataConTy, tupleDataCon, unboxedUnitDataCon)
import qualified GHC.Core as Core
import GHC.Types.Basic (Boxity (Unboxed), CbvMark (MarkedCbv, NotMarkedCbv))
import GHC.Types.Id (Id, idArity, idCbvMarks_maybe, idName, setIdArity, setIdCbvMarks)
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
    let translate binds name = do
            result <-
                either fail pure $
                    importBindsForCheckWithUpstreamNamed
                        (Just (ccModuleName compiled))
                        (ccPlatform compiled)
                        (ccFamilies compiled)
                        (ccExtEnv compiled)
                        (toUpstreamEnv linked)
                        binds
            case [bindingExpr row | Right (_, row) <- cirBindings result, bindingName row == name] of
                [body] -> pure body
                _ -> fail ("expected one translated row for " ++ name)
        readField bind = translate [bind] "readField"
        captured name = case [(b, e) | Core.NonRec b e <- ccBinds compiled, getOccString (idName b) == name] of
            [(b, e)] -> pure (b, e)
            _ -> fail ("expected the real source-hidden " ++ name ++ " binding")
        rejectWith expected = either (\err -> unless (expected `isInfixOf` err) (fail err)) (\_ -> fail ("accepted control: " ++ expected))
    (name, body) <- captured "readField"
    translated <- readField (Core.NonRec name body)
    _ <- either fail pure translated
    changedMult <- maybe (fail "could not replace only the dead case binder multiplicity") pure (changeSoloCase Nothing body)
    readField (Core.NonRec name changedMult) >>= rejectWith "matching programmatic One or Many binders"
    unmarked <- maybe (fail "could not set arity on the exact external producer call") pure (changeSoloCase (Just []) body)
    _ <- readField (Core.NonRec name unmarked) >>= either fail pure
    changedMark <- maybe (fail "CBV mark did not survive on the exact external producer call") pure (changeSoloCase (Just [MarkedCbv]) body)
    readField (Core.NonRec name changedMark) >>= rejectWith "marked Solo# worker requires a saturated local call with checked entry demand"
    putStrLn "PASS unchanged real call and single-factor multiplicity and external CBV controls"
    when (opt == "2") $ do
        (worker, rhs) <- captured "$wdiscardCall"
        (discard, caller) <- captured "discardCall"
        let checkDiscard f e = translate [Core.NonRec worker f, Core.NonRec discard e] "discardCall"
            rejectDiscard = rejectWith "native unit worker calls require lifted arguments"
        _ <- checkDiscard rhs caller >>= either fail pure
        nonliteral <- maybe (fail "missing literal unit call in discardCall") pure (changeUnitArgument worker caller)
        checkDiscard rhs nonliteral >>= rejectDiscard
        case rhs of
            Core.Lam token _ -> checkDiscard (Core.Lam token (Core.Var token)) caller >>= rejectDiscard
            _ -> fail "expected the monomorphic literal unit worker"
        putStrLn "PASS literal unit wrapper and rejection of computed unit argument or result"
        (marked, markedBody) <- captured "$wignoreField"
        (ignore, ignoreBody) <- captured "ignoreField"
        let wrongMarks = [NotMarkedCbv, MarkedCbv]
            changedWorker = setIdCbvMarks marked wrongMarks
        unless (idCbvMarks_maybe changedWorker == Just wrongMarks) (fail "the incorrect mark position did not survive")
        changedCall <- maybe (fail "missing the marked unit call in ignoreField") pure (changeUnitWorker marked changedWorker ignoreBody)
        translate [Core.NonRec changedWorker markedBody, Core.NonRec ignore changedCall] "ignoreField"
            >>= rejectWith "marked unit worker requires a saturated call at its ordinary two-Bool ABI"
        putStrLn "PASS the strict unit call rejects a mark on the wrong parameter"
run _ = fail "expected LIBDIR OPT DB PACKAGE OUTPUT SOURCE UPSTREAM"

-- | Replace the literal argument with a second fully applied call of the same unit worker.
changeUnitArgument :: Id -> Core.CoreExpr -> Maybe Core.CoreExpr
changeUnitArgument worker = go
  where
    go (Core.Lam b e) = Core.Lam b <$> go e
    go (Core.Case scrut b t arms@[Core.Alt (Core.DataAlt dc) [] _])
        | dc == unboxedUnitDataCon
        , Core.App (Core.Var actual) _ <- scrut
        , actual == worker =
            Just (Core.Case (Core.App (Core.Var actual) scrut) b t arms)
    go _ = Nothing

-- | Replace the exact saturated unit call with the same worker carrying different marks.
changeUnitWorker :: Id -> Id -> Core.CoreExpr -> Maybe Core.CoreExpr
changeUnitWorker original changed = go
  where
    go (Core.Lam b e) = Core.Lam b <$> go e
    go (Core.Case scrut b t arms@[Core.Alt (Core.DataAlt dc) [] _])
        | dc == unboxedUnitDataCon
        , (Core.Var worker, args@[_, _]) <- Core.collectArgs scrut
        , worker == original =
            Just (Core.Case (Core.mkApps (Core.Var changed) args) b t arms)
    go _ = Nothing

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
