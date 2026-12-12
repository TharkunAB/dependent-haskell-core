-- | Lower the exact typed Core of a state-return worker to its ordered lanes.
module DHCore.DepImport.StateReturn (nativeStateReturn) where

import Control.Monad (unless)
import DHCore.Dep.Prim.StateReturn (ReturnLane (..), ReturnPair (..))
import Data.Nat.Dependent (Nat (..))
import GHC.Builtin.WiredIn.Prim (realWorldStatePrimTy)
import GHC.Builtin.WiredIn.Types (liftedRepTy, tupleDataCon, tupleTyCon, zeroBitRepTy)
import qualified GHC.Core as Core
import GHC.Core.DataCon (dataConWorkId)
import GHC.Core.TyCo.Compare (eqType)
import qualified GHC.Core.TyCo.Rep as Ty
import GHC.Core.Type (isManyTy, mkTyConApp, tcIsLiftedTypeKind)
import GHC.Core.Utils (exprType)
import GHC.Types.Basic (Boxity (Unboxed), isMarkedCbv)
import GHC.Types.Id (Id, idCbvMarks_maybe, idType, isJoinId)
import qualified GHC.Types.Var as Var

-- | Require the wired two-lane result and resolve its arguments in the lambda scope.
nativeStateReturn :: Id -> Core.CoreExpr -> Either String ReturnPair
nativeStateReturn binding rhs = do
    (a, payload, state, body) <- case Core.collectBinders rhs of
        ([a, payload, state], body)
            | Var.isTyVar a && Var.varTermMode a == Var.ProgrammaticMode
            , tcIsLiftedTypeKind (Var.tyVarKind a)
            , valueBinder payload && valueBinder state && payload /= state
            , eqType (idType payload) (Ty.TyVarTy a)
            , eqType (idType state) realWorldStatePrimTy ->
                Right (a, payload, state, body)
        _ -> Left "expected a lifted type, a lifted argument and a State# RealWorld argument"
    let payloadTy = Ty.TyVarTy a
        resultTy = mkTyConApp (tupleTyCon Unboxed 2) [zeroBitRepTy, liftedRepTy, realWorldStatePrimTy, payloadTy]
    (first, second) <- case Core.collectArgs body of
        (Core.Var worker, [Core.Type r, Core.Type s, Core.Type t, Core.Type u, first, second])
            | worker == dataConWorkId (tupleDataCon Unboxed 2)
            , eqType r zeroBitRepTy && eqType s liftedRepTy
            , eqType t realWorldStatePrimTy && eqType u payloadTy ->
                Right (first, second)
        _ -> Left "expected the wired unboxed result with a state token and one lifted field"
    tokenLane <- lane state payload first
    liftedLane <- lane state payload second
    unless (eqType (exprType body) resultTy && eqType (exprType rhs) (idType binding)) $
        Left "state-return body disagrees with the worker signature"
    unless (maybe True (all (not . isMarkedCbv)) (idCbvMarks_maybe binding)) $
        Left "state-return worker has an entry demand annotation"
    pure (ReturnPair tokenLane liftedLane)
  where
    valueBinder v =
        Var.isLocalId v
            && Var.isNonCoVarId v
            && not (isJoinId v)
            && Var.varTermMode v == Var.ProgrammaticMode
            && isManyTy (Var.idMult v)
    lane state payload e = case e of
        Core.Var v
            | v == state, eqType (idType v) (idType state) -> Right (StateSlot Zero)
            | v == payload, eqType (idType v) (idType payload) -> Right (LiftedSlot (Succ Zero))
            | otherwise -> Left "state-return tuple field is not a scoped argument with its original type"
        _ -> Left "state-return requires variable fields"
