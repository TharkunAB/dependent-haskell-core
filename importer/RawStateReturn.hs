{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Replay the state-return judgment on typed native Core and scope controls.
module RawStateReturn (run, runEcho) where

import Control.Monad (unless)
import DHCore.Dep.Prim.SequentialIO
import DHCore.Dep.Prim.StateReturn
import DHCore.Dep.Syntax (Expr (ESolo, EVar))
import DHCore.Dep.Typing (Value (VSolo))
import DHCore.DepImport.EchoWorker (nativeEchoWorker)
import DHCore.DepImport.StateReturn (nativeStateReturn)
import DHCoreHost.GhcExport (CompiledCore (..), compileToDependentCore)
import Data.Kind (Type)
import Data.List (isInfixOf)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import qualified GHC.Core as Core
import GHC.List (List)
import GHC.Tuple (Unit)
import GHC.Types.Id (Id)
import GHC.Types.Name (getOccString)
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
