{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Replay the state-return judgment on typed native Core and scope controls.
module RawStateReturn (run, runEcho, runConcreteEcho) where

import Control.Monad (unless, when)
import DHCore.Dep.Prim.SequentialIO
import DHCore.Dep.Prim.StateReturn
import DHCore.Dep.Syntax (Expr (ESolo, EVar))
import DHCore.Dep.Typing (Value (VSolo))
import DHCore.DepImport (ExtEnv (..))
import DHCore.DepImport.ConcreteEcho
import DHCore.DepImport.EchoWorker (nativeEchoWorker)
import DHCore.DepImport.StateReturn (nativeStateReturn)
import DHCoreHost.GhcExport (CompiledCore (..), compileToDependentCore)
import Data.Kind (Type)
import Data.List (isInfixOf)
import qualified Data.Map.Strict as Map
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import qualified GHC.Core as Core
import qualified GHC.Core.TyCo.Rep as Ty
import GHC.List (List)
import GHC.Tuple (Unit)
import GHC.Types.Id (Id)
import GHC.Types.Name (getOccString, nameStableString)
import GHC.Utils.Outputable (ppr, showSDocUnsafe)
import System.FilePath (takeDirectory)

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
