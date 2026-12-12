-- | Decode the exact strict read-and-write shape of the native echo worker.
module DHCore.DepImport.EchoWorker (
    nativeEchoWorker,
    nativeClosedEchoWorker,
    stateWorkerType,
) where

import Control.Monad (unless)
import DHCore.Dep.Prim.SequentialIO (EchoBody (..))
import Data.List (nub)
import Data.Nat.Dependent (Nat (..))
import GHC.Builtin.WiredIn.Prim (realWorldStatePrimTy)
import GHC.Builtin.WiredIn.Types (charTy, liftedRepTy, tupleDataCon, tupleTyCon, unitTy, unmatchableDataConTy, zeroBitRepTy)
import qualified GHC.Core as Core
import GHC.Core.TyCo.Compare (eqType)
import qualified GHC.Core.TyCo.Rep as Ty
import GHC.Core.Type (coreFullView, isManyTy, mkTyConApp)
import GHC.Core.Utils (exprType)
import GHC.Types.Basic (Boxity (Unboxed), isMarkedCbv)
import GHC.Types.Id (Id, idCbvMarks_maybe, idType, isJoinId)
import qualified GHC.Types.Var as Var

-- | Verify callback types, the strict match, and the scoped operands.
nativeEchoWorker :: Id -> Core.CoreExpr -> Either String EchoBody
nativeEchoWorker binding rhs = do
    (reader, writer, input, body) <- case Core.collectBinders rhs of
        (vars@[reader, writer, input], body)
            | all localValue vars
            , all (isManyTy . Var.idMult) vars
            , length (nub vars) == length vars
            , eqType (idType input) realWorldStatePrimTy
            , ordinaryArrow realWorldStatePrimTy readResult (idType reader)
            , Just afterChar <- arrowResult charTy (idType writer)
            , ordinaryArrow realWorldStatePrimTy writeResult afterChar ->
                Right (reader, writer, input, body)
        _ -> Left "echo worker needs the exact read, write and state arguments"
    decodeEchoCase binding (idType binding) rhs [input, writer, reader] slot slot body

-- | Treat two authenticated closed callback expressions as the worker's callback slots.
nativeClosedEchoWorker ::
    (Core.CoreExpr -> Bool) ->
    (Core.CoreExpr -> Bool) ->
    Id ->
    Ty.Type ->
    Core.CoreExpr ->
    Either String EchoBody
nativeClosedEchoWorker matchesRead matchesWrite binding expectedType rhs = case Core.collectBinders rhs of
    ([input], body)
        | localValue input
        , isManyTy (Var.idMult input)
        , eqType (idType input) realWorldStatePrimTy ->
            decodeEchoCase
                binding
                expectedType
                rhs
                [input]
                (closedSlot "read" matchesRead (Succ (Succ Zero)))
                (closedSlot "write" matchesWrite (Succ (Succ (Succ (Succ Zero)))))
                body
    _ -> Left "closed echo worker needs the exact state argument"
  where
    closedSlot label matches index _ actual
        | matches actual = Right index
        | otherwise = Left ("closed echo " ++ label ++ " callback does not match its contract")

-- | Decode one strict native match under the given callback resolution.
decodeEchoCase ::
    Id ->
    Ty.Type ->
    Core.CoreExpr ->
    [Var.Var] ->
    ([Var.Var] -> Core.CoreExpr -> Either String Nat) ->
    ([Var.Var] -> Core.CoreExpr -> Either String Nat) ->
    Core.CoreExpr ->
    Either String EchoBody
decodeEchoCase binding expectedType rhs outer readerSlot writerSlot body = case body of
    Core.Case
        (Core.App readCall readArg)
        whole
        resultTy
        [Core.Alt (Core.DataAlt pair) [next, char] (Core.App (Core.App writeCall writeArg) writeState)]
            | pair == tupleDataCon Unboxed 2
            , let fields = [whole, next, char]
            , all localValue fields
            , all (isManyTy . Var.idMult) fields
            , let allBinders = fields ++ outer
            , length (nub allBinders) == length allBinders
            , eqType (idType whole) readResult
            , eqType (idType next) realWorldStatePrimTy
            , eqType (idType char) charTy
            , eqType resultTy writeResult -> do
                let inner = char : next : whole : outer
                readFrom <- readerSlot outer readCall
                inputAt <- slot outer readArg
                writeTo <- writerSlot inner writeCall
                charAt <- slot inner writeArg
                nextAt <- slot inner writeState
                unless (eqType (exprType rhs) expectedType) $
                    Left "echo worker body disagrees with its signature"
                unless (maybe True (all (not . isMarkedCbv)) (idCbvMarks_maybe binding)) $
                    Left "echo worker has an entry demand annotation"
                pure (ReadThenWrite readFrom inputAt writeTo charAt nextAt)
    _ -> Left "echo worker needs a strict read match and a direct two-argument write"

readResult, writeResult :: Ty.Type
readResult = stateTuple charTy
writeResult = stateTuple unitTy

-- | A native unboxed pair with the state token and one lifted component.
stateTuple :: Ty.Type -> Ty.Type
stateTuple payload =
    mkTyConApp (tupleTyCon Unboxed 2) [zeroBitRepTy, liftedRepTy, realWorldStatePrimTy, payload]

-- | The concrete worker representation of an IO action.
stateWorkerType :: Ty.Type -> Ty.Type
stateWorkerType payload = Ty.mkVisFunTyManyU realWorldStatePrimTy (stateTuple payload)

-- | Identify the ordinary local term binders of the checked worker.
localValue :: Var.Var -> Bool
localValue v =
    Var.isLocalId v
        && Var.isNonCoVarId v
        && not (isJoinId v)
        && Var.varTermMode v == Var.ProgrammaticMode

-- | Return the result of an ordinary programmatic arrow with the stated domain.
arrowResult :: Ty.Type -> Ty.Type -> Maybe Ty.Type
arrowResult domain ty = case coreFullView ty of
    Ty.FunTy Ty.FTF_T_T match mult actual result
        | eqType match unmatchableDataConTy && isManyTy mult && eqType domain actual -> Just result
    _ -> Nothing

-- | Check both ends of an ordinary arrow.
ordinaryArrow :: Ty.Type -> Ty.Type -> Ty.Type -> Bool
ordinaryArrow domain result ty = maybe False (eqType result) (arrowResult domain ty)

-- | Locate a typed operand in the actual native scope.
slot :: [Var.Var] -> Core.CoreExpr -> Either String Nat
slot scope e = case e of
    Core.Var var -> scoped Zero scope
      where
        scoped index (binder : more)
            | binder == var && eqType (idType binder) (idType var) = Right index
            | otherwise = scoped (Succ index) more
        scoped _ [] = Left "echo operand is not a scoped argument with its original type"
    _ -> Left "echo worker requires variable operands"
