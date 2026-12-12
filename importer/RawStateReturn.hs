{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Replay the state-return judgment on typed native Core and scope controls.
module RawStateReturn (run, runEcho, runConcreteEcho, runStandaloneEcho) where

import Control.Exception (IOException, try)
import Control.Monad (forM_, unless, when)
import Control.Monad.IO.Class (liftIO)
import DHCore.Dep.Prim.SequentialIO
import DHCore.Dep.Prim.StateReturn
import DHCore.Dep.Syntax (Expr (ESolo, EVar))
import DHCore.Dep.Typing (Value (VSolo))
import DHCore.DepImport (ExtEnv (..))
import DHCore.DepImport.ConcreteEcho
import DHCore.DepImport.EchoWorker (nativeEchoWorker)
import DHCore.DepImport.StateReturn (nativeStateReturn)
import DHCoreHost.GhcExport (CompiledCore (..), compileToDependentCore)
import Data.IORef (newIORef)
import Data.Kind (Type)
import Data.List (isInfixOf)
import qualified Data.Map.Strict as Map
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC (getSession, getSessionDynFlags, runGhc, setSessionDynFlags)
import qualified GHC.Core as Core
import GHC.Core.TyCo.Compare (eqType)
import qualified GHC.Core.TyCo.Rep as Ty
import qualified GHC.Data.OsPath as OsPath
import GHC.Driver.DynFlags (GeneralFlag (Opt_IgnoreInterfacePragmas), gopt_unset, targetProfile)
import GHC.Driver.Env (HscEnv (hsc_NC, hsc_type_env_vars), lookupIfaceByModuleHsc)
import GHC.Driver.Env.KnotVars (knotVarsFromModuleEnv)
import GHC.Driver.Main.Hsc (iface_core_bindings, initModDetails)
import GHC.Iface.Binary (CheckHiWay (CheckHiWay), TraceBinIFace (QuietBinIFace), readBinIface)
import GHC.IfaceToCore (typecheckWholeCoreBindings)
import GHC.List (List)
import GHC.Tc.Utils.Monad (initIfaceCheck)
import GHC.Tuple (Tuple2, Tuple3, Unit)
import GHC.Types.Id (Id, idName, idType, realIdUnfolding, setIdUnfolding)
import GHC.Types.Name (Name, getOccString, nameModule_maybe, nameStableString)
import GHC.Unit.Module (moduleName, moduleNameString, moduleUnitId)
import GHC.Unit.Module.Deps (Usage (UsagePackageModule, usg_mod, usg_mod_hash))
import GHC.Unit.Module.Env (mkModuleEnv)
import GHC.Unit.Module.Location (ModLocation (OsPathModLocation))
import GHC.Unit.Module.ModDetails (md_types)
import GHC.Unit.Module.ModIface (ModIface, mi_mod_hash, mi_module, mi_usages)
import GHC.Unit.Types (mainUnitId)
import GHC.Utils.Outputable (ppr, showSDocUnsafe, text)
import System.FilePath (replaceExtension, takeDirectory)

-- | Check the actual return and reject different native token and result forms.
run :: List String -> IO Unit
run [libdir, opt, out, actual, controls] = do
    real <- compileToDependentCore [] libdir out (read opt) actual
    examples <- compileToDependentCore [takeDirectory actual] libdir out (read opt) controls
    body <- either fail pure (readWorker nativeStateReturn real "returnWorker")
    case checkStateReturn body of
        Just proof -> checkOpenPayload proof
        Nothing -> fail "native returnWorker did not return its two arguments in order"
    rejectNative examples "replaceState" "not a scoped argument"
    rejectNative examples "swappedResult" "expected the wired unboxed result"
    rejectNative examples "unitState" "expected a lifted type, a lifted argument and a State# RealWorld argument"
    rejectNative examples "forcePayload" "expected the wired unboxed result"
    rejectPair (ReturnPair (StateSlot (Succ Zero)) (LiftedSlot (Succ Zero)))
    rejectPair (ReturnPair (StateSlot Zero) (LiftedSlot Zero))
    rejectPair (ReturnPair (LiftedSlot (Succ Zero)) (StateSlot Zero))
    rejectPair (ReturnPair UnitField (LiftedSlot (Succ Zero)))
    putStrLn "PASS native state return, open substitution, and token/scope/demand controls"
run _ = fail "expected LIBDIR OPT OUTPUT SEQUENTIAL_IO CONTROL_SOURCE"

-- | Apply the lifted substitution to an open term while keeping the selected state.
checkOpenPayload :: forall pair. StateReturn pair -> IO Unit
checkOpenPayload checked =
    let step = ReturnStep checked :: StateReturnRun pair (Succ Zero) (EVar (Succ Zero)) (Succ Zero) (ESolo (EVar (Succ Zero)))
     in case stateReturnResult step of
            (Refl, Refl) -> case stateReturnPayloadValue step of
                VSolo -> pure ()

-- | Resolve a test binding by its label and inspect its Core.
readWorker :: (Id -> Core.CoreExpr -> Either String a) -> CompiledCore -> String -> Either String a
readWorker decode compiled label =
    case [(name, rhs) | (name, rhs) <- Core.flattenBinds (ccBinds compiled), getOccString name == label] of
        [(name, rhs)] -> decode name rhs
        _ -> Left ("expected one Core binding for " ++ label)

-- | Require a native control to fail at its own check.
rejectNative :: CompiledCore -> String -> String -> IO Unit
rejectNative compiled label reason = case readWorker nativeStateReturn compiled label of
    Left err -> unless (isInfixOf reason err) (fail (label ++ ": " ++ err))
    Right _ -> fail ("native checker accepted " ++ label)

-- | Test the kernel boundary independently of the Core decoder.
rejectPair :: foreach (body :: ReturnPair) -> IO Unit
rejectPair body = case checkStateReturn body of
    Nothing -> pure ()
    Just _ -> fail ("kernel accepted " ++ show body)

-- | Check the actual generic worker and reject a stale state or computed character.
runEcho :: List String -> IO Unit
runEcho [libdir, opt, out, actual, controls] = do
    real <- compileToDependentCore [] libdir out (read opt) actual
    examples <- compileToDependentCore [takeDirectory actual] libdir out (read opt) controls
    body <- either fail pure (readWorker nativeEchoWorker real "echoWorker")
    case checkEchoBody body of
        Just proof -> checkEchoExecution proof
        Nothing -> fail "native echoWorker did not use the read result"
    old <- either fail pure (readWorker nativeEchoWorker examples "echoWithOldState")
    case checkEchoBody old of
        Nothing -> pure ()
        Just _ -> fail "echo checker accepted the original state in the write"
    let badChar = if opt == "2" then "not a scoped argument" else "requires variable operands"
    case readWorker nativeEchoWorker examples "echoWithOtherChar" of
        Left err -> unless (isInfixOf badChar err) (fail err)
        Right _ -> fail "echo decoder accepted a different character"
    case readWorker nativeEchoWorker examples "echoWithoutRead" of
        Left err -> unless (isInfixOf "needs a strict read match" err) (fail err)
        Right _ -> fail "echo decoder accepted a worker without a read"
    putStrLn "PASS native echo threads the read state and character into the write"
runEcho _ = fail "expected LIBDIR OPT OUTPUT SEQUENTIAL_IO CONTROL_SOURCE"

-- | Check both standard IO contracts against the actual loaded native providers.
runConcreteEcho :: List String -> IO Unit
runConcreteEcho [libdir, opt, out, actual, controls] = do
    real <- compileToDependentCore [] libdir out (read opt) actual
    when (opt == "0") (auditWrappedWorker real)
    examples <- compileToDependentCore [takeDirectory actual] libdir out (read opt) controls
    checked <- either fail pure (readWorker (decode real (ccExtEnv real)) real "echo")
    checkConcreteTrace checked
    same <- either fail pure (readWorker (decode examples (ccExtEnv examples)) examples "sameEcho")
    checkConcreteTrace same
    let external = ccExtEnv real
        withoutReader = external{extIds = Map.delete (readIssuer checked) (extIds external)}
    rejectConcrete "missing standard read issuer" (readWorker (decode real withoutReader) real "echo")
    let reversed binding (Core.Cast e co) = decode real external binding (Core.Cast e (Ty.SymCo co))
        reversed _ _ = Left "expected a native IO wrapper"
    rejectConcrete "reverse IO axiom" (readWorker reversed real "echo")
    rejectConcrete "different output handle" (readWorker (decode examples (ccExtEnv examples)) examples "echoToStderr")
    rejectConcrete "extra read" (readWorker (decode examples (ccExtEnv examples)) examples "echoReadsTwice")
    putStrLn ("READ CONTRACT " ++ nameStableString (readIssuer checked) ++ " " ++ showSDocUnsafe (ppr (readPrefix checked)))
    putStrLn ("WRITE CONTRACT " ++ nameStableString (writeIssuer checked) ++ " " ++ showSDocUnsafe (ppr (writePrefix checked)))
    putStrLn "PASS native standard echo and explicit read/write assumptions"
  where
    decode compiled external
        | opt == "0" || opt == "2" = nativeWrappedEcho external (Core.flattenBinds (ccBinds compiled))
        | otherwise = \_ _ -> Left "concrete echo requires a verified native optimization profile"
runConcreteEcho _ = fail "expected LIBDIR OPT OUTPUT SEQUENTIAL_IO CONTROL_SOURCE"

-- | Check the standalone O0 action and the typed native rejection controls.
runStandaloneEcho :: List String -> IO Unit
runStandaloneEcho [libdir, saved, plain, controlPath] = do
    (env, iface, defs) <- readSavedEcho libdir "SequentialIO" saved
    (binding, rhs) <- either fail pure (savedBinding iface defs "echo")
    (origins, checked) <- either fail pure (nativeIOBindEcho binding rhs)
    forM_ origins (checkUsage env iface)
    checkConcreteTrace checked
    putStrLn ("READ CONTRACT " ++ nameStableString (readIssuer checked))
    putStrLn ("WRITE CONTRACT " ++ nameStableString (writeIssuer checked))
    missing <- try (readSavedEcho libdir "SequentialIO" plain)
    case missing :: Either IOException (Tuple3 HscEnv ModIface (List Core.CoreBind)) of
        Left err
            | "interface has no stored Core" `isInfixOf` show err ->
                putStrLn "REJECT interface has no stored Core"
        _ -> fail "expected an interface without stored Core"
    (controlEnv, controlIface, controls) <- readSavedEcho libdir "ConcreteEchoControls" controlPath
    let withControl label = do
            (control, body) <- savedBinding controlIface controls label
            nativeIOBindEcho control body
    (sameOrigins, same) <- either fail pure (withControl "sameEcho")
    forM_ sameOrigins (checkUsage controlEnv controlIface)
    checkConcreteTrace same
    rejectConcrete "different selector" (snd <$> withControl "differentBindEcho")
    rejectConcrete "different output handle" (snd <$> withControl "echoToStderr")
    rejectConcrete "extra read" (snd <$> withControl "echoReadsTwice")
    let decode = fmap snd . nativeIOBindEcho binding
        alter change = either fail pure (changeBindField (const . change) rhs)
    otherField <- either fail pure (changeBindField (\_ next -> Right next) rhs)
    case decode otherField of
        Left err
            | err == "IO bind field disagrees with the selector type" ->
                putStrLn ("REJECT different dictionary field " ++ err)
        _ -> fail "expected a type mismatch for the adjacent native dictionary field"
    noWorker <- alter removeWorkerBody
    rejectConcrete "missing method body" (decode noWorker)
    reversed <- alter reverseBindCast
    rejectConcrete "reverse method IO axiom" (decode reversed)
    wrongField <- alter oldStateField
    ConcreteEcho wrongBody _ _ _ _ <- either fail pure (decode wrongField)
    case checkEchoBody wrongBody of
        Nothing -> putStrLn "REJECT use of original token at the same native type"
        Just _ -> fail "concrete echo checker accepted the original state in its write"
    putStrLn "PASS native standalone echo and explicit read/write assumptions"
runStandaloneEcho _ = fail "expected LIBDIR SAVED_HI PLAIN_HI CONTROL_HI"

-- | Hydrate the stored Core and its package Ids in the same name cache.
readSavedEcho :: FilePath -> String -> FilePath -> IO (Tuple3 HscEnv ModIface (List Core.CoreBind))
readSavedEcho libdir expected path = runGhc (Just libdir) $ do
    original <- getSessionDynFlags
    let flags = gopt_unset original Opt_IgnoreInterfacePragmas
    _ <- setSessionDynFlags flags
    env <- getSession
    liftIO $ do
        iface <- readBinIface (targetProfile flags) (hsc_NC env) CheckHiWay QuietBinIFace path
        let this = mi_module iface
        unless (moduleNameString (moduleName this) == expected && moduleUnitId this == mainUnitId) $
            fail "unexpected standalone module identity"
        let at ext = OsPath.unsafeEncodeUtf (replaceExtension path ext)
            location = OsPathModLocation Nothing (at "hi") (at "dyn_hi") (at "o") (at "dyn_o") (at "hie") (at "gbc")
        saved <- maybe (fail "interface has no stored Core") pure (iface_core_bindings iface location)
        details <- initModDetails env iface
        types <- newIORef (md_types details)
        let hydrate = env{hsc_type_env_vars = knotVarsFromModuleEnv (mkModuleEnv [(this, types)])}
        binds <- initIfaceCheck (text "standalone echo") hydrate (typecheckWholeCoreBindings types saved)
        pure (env, iface, binds)

-- | Locate the exact defining binder in the hydrated native module.
savedBinding :: ModIface -> List Core.CoreBind -> String -> Either String (Tuple2 Id Core.CoreExpr)
savedBinding iface binds label =
    case [row | row@(v, _) <- Core.flattenBinds binds, getOccString v == label, nameModule_maybe (idName v) == Just (mi_module iface)] of
        [row] -> Right row
        _ -> Left ("expected one Core binding for " ++ label)

-- | Require the saved client's package ABI to match the loaded declaration.
checkUsage :: HscEnv -> ModIface -> Name -> IO Unit
checkUsage env client name = do
    mdl <- maybe (fail "unqualified native echo declaration") pure (nameModule_maybe name)
    loaded <- lookupIfaceByModuleHsc env mdl >>= maybe (fail "missing live package interface for echo") pure
    unless ([abi | UsagePackageModule{usg_mod = m, usg_mod_hash = abi} <- maybe [] id (mi_usages client), m == mdl] == [mi_mod_hash loaded]) $
        fail ("stale echo package use: " ++ nameStableString name)

-- | Change only the selected field in the pinned native test dictionary.
changeBindField :: (Core.CoreExpr -> Core.CoreExpr -> Either String Core.CoreExpr) -> Core.CoreExpr -> Either String Core.CoreExpr
changeBindField change rhs = case Core.collectArgs rhs of
    (headExpr, io : Core.Var dictionary : args)
        | Core.DFunUnfolding binders con (t : superclass : method : next : rest) <- realIdUnfolding dictionary -> do
            field <- change method next
            let changed = setIdUnfolding dictionary (Core.DFunUnfolding binders con (t : superclass : field : next : rest))
            pure (Core.mkApps headExpr (io : Core.Var changed : args))
    _ -> Left "expected the pinned IO dictionary in the native mutation"

-- | Keep the actual method Id and its type but exclude its executable syntax.
removeWorkerBody :: Core.CoreExpr -> Either String Core.CoreExpr
removeWorkerBody (Core.Cast (Core.Var worker) co) =
    Right (Core.Cast (Core.Var (setIdUnfolding worker Core.noUnfolding)) co)
removeWorkerBody _ = Left "expected the method IO cast in the native mutation"

-- | Invert only the selected method's wrapper coercion.
reverseBindCast :: Core.CoreExpr -> Either String Core.CoreExpr
reverseBindCast (Core.Cast worker co) = Right (Core.Cast worker (Ty.SymCo co))
reverseBindCast _ = Left "expected the method IO cast in the native mutation"

-- | Pass the worker's original token to the write at the same type.
oldStateField :: Core.CoreExpr -> Either String Core.CoreExpr
oldStateField (Core.Cast (Core.Var worker) co)
    | unfolding@Core.CoreUnfolding{Core.uf_tmpl = template} <- realIdUnfolding worker
    , (binders@[_, _, _, _, input], Core.Case readCall b result [Core.Alt dc fields (Core.App continuation (Core.Var next))]) <-
        Core.collectBinders template
    , input /= next
    , eqType (idType input) (idType next) =
        let body = Core.mkLams binders (Core.Case readCall b result [Core.Alt dc fields (Core.App continuation (Core.Var input))])
            changed = setIdUnfolding worker unfolding{Core.uf_tmpl = body}
         in Right (Core.Cast (Core.Var changed) co)
oldStateField _ = Left "expected the native bind worker's matched output token"

-- | Record the actual O0 API wrapper and its worker.
auditWrappedWorker :: CompiledCore -> IO Unit
auditWrappedWorker compiled = case readWorker (\_ rhs -> Right rhs) compiled "echo" of
    Right rhs@(Core.Cast (Core.Var worker) _) -> do
        putStrLn ("CORE API O0 echo " ++ showSDocUnsafe (ppr rhs))
        case lookup worker (Core.flattenBinds (ccBinds compiled)) of
            Just body -> putStrLn ("CORE API O0 worker " ++ showSDocUnsafe (ppr body))
            Nothing -> putStrLn "CORE API O0 worker binding missing"
    Right rhs -> putStrLn ("CORE API O0 echo " ++ showSDocUnsafe (ppr rhs))
    Left err -> putStrLn ("CORE audit: " ++ err)

-- | Check the field at its own retained index.
checkConcreteTrace :: ConcreteEcho -> IO Unit
checkConcreteTrace (ConcreteEcho body _ _ _ _) = case checkEchoBody body of
    Just proof -> checkEchoExecution proof
    Nothing -> fail "the native echo does not thread the read character and token"

-- | Check that a different native action or issuer cannot use these contracts.
rejectConcrete :: String -> Either String ConcreteEcho -> IO Unit
rejectConcrete label outcome = case outcome of
    Left err
        | not ("expected one Core binding" `isInfixOf` err) ->
            putStrLn ("REJECT " ++ label ++ " " ++ err)
        | otherwise -> fail (label ++ ": " ++ err)
    Right _ -> fail ("concrete echo checker accepted " ++ label)

-- | A sample read contract for complete and failed requests.
type ExampleRead :: Nat -> ReadReply -> Type
data ExampleRead input reply where
    ReadSucceeded :: ExampleRead Zero (ReadCharacter (Succ Zero) 'x')
    ReadFailed :: ExampleRead Zero (ReadStopped Failed)

-- | A sample write contract at the read's output state.
type ExampleWrite :: Char -> Nat -> WriteReply -> Type
data ExampleWrite char input reply where
    WriteSucceeded :: ExampleWrite 'x' (Succ Zero) (WroteCharacter (Succ (Succ Zero)))
    WriteBlocked :: ExampleWrite 'x' (Succ Zero) (WriteStopped Blocked)

-- | Exercise all result cases. The proof accepts any character with matching evidence.
checkEchoExecution :: forall body. CheckedEcho body -> IO Unit
checkEchoExecution checked = do
    let done = CompleteEcho checked ReadSucceeded WriteSucceeded
        failed :: EchoExecution body ExampleRead ExampleWrite Zero (EchoStopped ReadRequest Failed) []
        failed = StopRead checked ReadFailed
        blocked :: EchoExecution body ExampleRead ExampleWrite Zero (EchoStopped WriteRequest Blocked) ['Input 'x']
        blocked = StopWrite checked ReadSucceeded WriteBlocked
    completedEchoTrace done `seq` case (failed, blocked) of
        (StopRead _ _, StopWrite _ _ _) -> pure ()
