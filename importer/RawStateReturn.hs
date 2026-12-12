{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Replay the state-return judgment on typed native Core and scope controls.
module RawStateReturn (run) where

import Control.Monad (unless)
import DHCore.Dep.Prim.StateReturn
import DHCore.Dep.Syntax (Expr (ESolo, EVar))
import DHCore.Dep.Typing (Value (VSolo))
import DHCore.DepImport.StateReturn (nativeStateReturn)
import DHCoreHost.GhcExport (CompiledCore (..), compileToDependentCore)
import Data.List (isInfixOf)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import qualified GHC.Core as Core
import GHC.Types.Name (getOccString)
import System.FilePath (takeDirectory)

-- | Check the actual return and reject different native token and result forms.
run :: [String] -> IO ()
run [libdir, opt, out, actual, controls] = do
    real <- compileToDependentCore [] libdir out (read opt) actual
    examples <- compileToDependentCore [takeDirectory actual] libdir out (read opt) controls
    body <- either fail pure (readWorker real "returnWorker")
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
checkOpenPayload :: forall pair. StateReturn pair -> IO ()
checkOpenPayload checked =
    let step = ReturnStep checked :: StateReturnRun pair (Succ Zero) (EVar (Succ Zero)) (Succ Zero) (ESolo (EVar (Succ Zero)))
     in case stateReturnResult step of
            (Refl, Refl) -> case stateReturnPayloadValue step of
                VSolo -> pure ()

-- | Resolve a test binding by its label and inspect its Core.
readWorker :: CompiledCore -> String -> Either String ReturnPair
readWorker compiled label =
    case [(name, rhs) | (name, rhs) <- Core.flattenBinds (ccBinds compiled), getOccString name == label] of
        [(name, rhs)] -> nativeStateReturn name rhs
        _ -> Left ("expected one Core binding for " ++ label)

-- | Require a native control to fail at its own check.
rejectNative :: CompiledCore -> String -> String -> IO ()
rejectNative compiled label reason = case readWorker compiled label of
    Left err -> unless (isInfixOf reason err) (fail (label ++ ": " ++ err))
    Right _ -> fail ("native checker accepted " ++ label)

-- | Test the kernel boundary independently of the Core decoder.
rejectPair :: foreach (body :: ReturnPair) -> IO ()
rejectPair body = case checkStateReturn body of
    Nothing -> pure ()
    Just _ -> fail ("kernel accepted " ++ show body)
