-- | Decode the exact strict read-and-write shape of the native echo worker.
module DHCore.DepImport.EchoWorker (nativeEchoWorker) where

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
    case body of
        Core.Case
            (Core.App readCall readArg)
            whole
            resultTy
            [Core.Alt (Core.DataAlt pair) [next, char] (Core.App (Core.App writeCall writeArg) writeState)]
                | pair == tupleDataCon Unboxed 2
                , let fields = [whole, next, char]
                , all localValue fields
                , all (isManyTy . Var.idMult) fields
                , length (nub (fields ++ [reader, writer, input])) == 6
                , eqType (idType whole) readResult
                , eqType (idType next) realWorldStatePrimTy
                , eqType (idType char) charTy
                , eqType resultTy writeResult -> do
                    let outer = [input, writer, reader]
                        inner = char : next : whole : outer
                    readFrom <- slot outer readCall
                    inputAt <- slot outer readArg
                    writeTo <- slot inner writeCall
                    charAt <- slot inner writeArg
                    nextAt <- slot inner writeState
                    unless (eqType (exprType rhs) (idType binding)) $
                        Left "echo worker body disagrees with its signature"
                    unless (maybe True (all (not . isMarkedCbv)) (idCbvMarks_maybe binding)) $
                        Left "echo worker has an entry demand annotation"
                    pure (ReadThenWrite readFrom inputAt writeTo charAt nextAt)
        _ -> Left "echo worker needs a strict read match and a direct two-argument write"
  where
    readResult = stateTuple charTy
    writeResult = stateTuple unitTy
    stateTuple payload =
        mkTyConApp (tupleTyCon Unboxed 2) [zeroBitRepTy, liftedRepTy, realWorldStatePrimTy, payload]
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
