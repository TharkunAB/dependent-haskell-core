-- | Correspondence for the pinned native forms of the echo action.
module DHCore.DepImport.ConcreteEcho (
    ConcreteEcho (..),
    nativeWrappedEcho,
) where

import DHCore.Dep.Prim.SequentialIO (EchoBody)
import DHCore.DepImport (ExtEnv (..))
import DHCore.DepImport.EchoWorker (nativeClosedEchoWorker, stateWorkerType)
import qualified Data.Map.Strict as Map
import GHC.Builtin.KnownKeys (ioTyConKey)
import GHC.Builtin.WiredIn.Types (charTy, unitTy, unmatchableDataConTy)
import qualified GHC.Core as Core
import GHC.Core.Coercion (coercionKind, coercionLKind, coercionRole, eqCoercion, isReflCo)
import GHC.Core.Coercion.Axiom (CoAxiomRule (UnbranchedAxiom), coAxiomName, coAxiomRole, coAxiomTyCon)
import GHC.Core.FVs (exprFreeVars)
import GHC.Core.TyCo.Compare (eqType)
import qualified GHC.Core.TyCo.Rep as Ty
import GHC.Core.TyCon (newTyConCo_maybe)
import GHC.Core.Type (isManyTy, splitTyConApp_maybe)
import GHC.Core.Utils (exprType)
import GHC.Data.Pair (Pair (..))
import GHC.Types.Id (Id, idName, idType, realIdUnfolding)
import GHC.Types.Name (Name, getOccString, nameModule_maybe)
import GHC.Types.Unique (hasKey)
import GHC.Types.Var.Set (isEmptyVarSet)
import GHC.Unit.Module (moduleName, moduleNameString)
import GHC.Unit.Types (moduleUnitId, unitIdString)

-- | The checked syntax and the two external callback contract subjects.
data ConcreteEcho = ConcreteEcho
    { concreteBody :: EchoBody
    , readIssuer :: Name
    , writeIssuer :: Name
    , readPrefix :: Core.CoreExpr
    , writePrefix :: Core.CoreExpr
    }

-- | Use the actual IO wrapper and both pinned System.IO callback expansions.
nativeWrappedEcho ::
    ExtEnv ->
    [(Id, Core.CoreExpr)] ->
    Id ->
    Core.CoreExpr ->
    Either String ConcreteEcho
nativeWrappedEcho external definitions action rhs = do
    (worker, body) <- case rhs of
        Core.Cast (Core.Var worker) co
            | ioWrapper unitTy co
            , eqType (exprType rhs) (idType action)
            , eqType (idType worker) (stateWorkerType unitTy)
            , Just body <- lookup worker definitions ->
                Right (worker, body)
        _ -> Left "echo does not wrap its local worker with the wired IO () axiom"
    (reader, writer, readFrom, writeTo) <- standardCallbacks external
    shape <- nativeClosedEchoWorker (samePrefix readFrom) (samePrefix writeTo) worker body
    pure (ConcreteEcho shape (idName reader) (idName writer) readFrom writeTo)

-- | Obtain the two closed callbacks from the pinned standard provider.
standardCallbacks :: ExtEnv -> Either String (Id, Id, Core.CoreExpr, Core.CoreExpr)
standardCallbacks external = do
    reader <- pinnedId external "base-4.23.0.0-inplace" "System.IO" "getChar"
    writer <- pinnedId external "base-4.23.0.0-inplace" "System.IO" "putChar"
    readWorker <- wrappedId external (ioWrapper charTy) reader
    writeWorker <- wrappedId external (ioFunctionWrapper unitTy) writer
    readFrom <- callbackPrefix readWorker (stateWorkerType charTy)
    writeTo <- callbackPrefix writeWorker (Ty.mkVisFunTyManyU charTy (stateWorkerType unitTy))
    pure (reader, writer, readFrom, writeTo)

-- | Read one actual external Id from the pinned standard provider.
pinnedId :: ExtEnv -> String -> String -> String -> Either String Id
pinnedId external unit moduleLabel occurrence = case filter (isPinnedId unit moduleLabel occurrence) (Map.elems (extIds external)) of
    [v] -> Right v
    _ -> Left ("pinned IO declaration missing or ambiguous: " ++ occurrence)

-- | Check the complete native name of the loaded provider subject.
isPinnedId :: String -> String -> String -> Id -> Bool
isPinnedId unit moduleLabel occurrence v = case nameModule_maybe (idName v) of
    Just moduleId ->
        unitIdString (moduleUnitId moduleId) == unit
            && moduleNameString (moduleName moduleId) == moduleLabel
            && getOccString v == occurrence
    Nothing -> False

-- | Verify the provider's IO cast and recover the same imported worker Id.
wrappedId :: ExtEnv -> (Ty.Coercion -> Bool) -> Id -> Either String Id
wrappedId external wrapper owner =
    case Core.maybeUnfoldingTemplate (realIdUnfolding owner) of
        Just e
            | eqType (exprType e) (idType owner) -> wrappedExprId external wrapper e
        _ -> Left ("provider wrapper has no loaded body: " ++ getOccString owner)

-- | Keep the loaded worker after checking the actual cast.
wrappedExprId :: ExtEnv -> (Ty.Coercion -> Bool) -> Core.CoreExpr -> Either String Id
wrappedExprId external wrapper expression = do
    worker <- wrappedWorker wrapper expression
    case Map.lookup (idName worker) (extIds external) of
        Just loaded | eqType (idType loaded) (idType worker) -> Right loaded
        _ -> Left "provider wrapper has no matching loaded IO worker"

-- | Extract the Id from an actual wrapper with the expected coercion.
wrappedWorker :: (Ty.Coercion -> Bool) -> Core.CoreExpr -> Either String Id
wrappedWorker wrapper (Core.Cast (Core.Var worker) co) | wrapper co = Right worker
wrappedWorker _ _ = Left "provider wrapper has no matching IO worker cast"

-- | Remove one eta argument at its bound position and check the closed prefix.
callbackPrefix :: Id -> Ty.Type -> Either String Core.CoreExpr
callbackPrefix worker expected = do
    template <-
        maybe (Left "callback worker has no loaded unfolding") Right $
            Core.maybeUnfoldingTemplate (realIdUnfolding worker)
    case template of
        Core.Lam binder (Core.App prefix (Core.Var argument))
            | binder == argument
            , eqType (idType binder) (idType argument)
            , eqType (exprType template) (idType worker)
            , eqType (exprType prefix) expected
            , isEmptyVarSet (exprFreeVars prefix) ->
                Right prefix
        _ -> Left ("callback worker does not have the pinned closed prefix: " ++ getOccString worker)

-- | Compare the allowed prefix forms, retaining the actual newtype proof.
samePrefix :: Core.CoreExpr -> Core.CoreExpr -> Bool
samePrefix (Core.Var v) (Core.Var w) = v == w && eqType (idType v) (idType w)
samePrefix (Core.Type t) (Core.Type u) = eqType t u
samePrefix (Core.App f e) (Core.App g a) = samePrefix f g && samePrefix e a
samePrefix (Core.Cast e co) (Core.Cast a other) =
    samePrefix e a && ioFunctionWrapper charTy co && ioFunctionWrapper charTy other && eqCoercion co other
samePrefix _ _ = False

-- | Recognize the wired newtype axiom in the direction from the state worker to IO.
ioWrapper :: Ty.Type -> Ty.Coercion -> Bool
ioWrapper payload (Ty.SymCo co) = ioUnwrapper payload co
ioWrapper _ _ = False

-- | Require only the canonical representational IO axiom.
ioUnwrapper :: Ty.Type -> Ty.Coercion -> Bool
ioUnwrapper payload co = case co of
    Ty.AxiomCo (UnbranchedAxiom axiom) [arg]
        | let Pair source target = coercionKind co
        , Just (io, [result]) <- splitTyConApp_maybe source
        , io `hasKey` ioTyConKey
        , Just declared <- newTyConCo_maybe io ->
            coAxiomName axiom == coAxiomName declared
                && coAxiomTyCon axiom == io
                && coAxiomRole axiom == Ty.Representational
                && coercionRole co == Ty.Representational
                && isReflCo arg
                && coercionRole arg == Ty.Representational
                && eqType (coercionLKind arg) payload
                && eqType result payload
                && eqType target (stateWorkerType payload)
    _ -> False

-- | Lift the checked IO wrapper through one ordinary reflexive argument.
ioFunctionWrapper :: Ty.Type -> Ty.Coercion -> Bool
ioFunctionWrapper payload co = maybe False (ioWrapper payload) (underOrdinaryArrow co)

-- | Inspect a cast with fixed mode, matchability, multiplicity and argument.
underOrdinaryArrow :: Ty.Coercion -> Maybe Ty.Coercion
underOrdinaryArrow (Ty.FunCo Ty.Representational Ty.FTF_T_T Ty.FTF_T_T match mult arg res)
    | isReflCo match && eqType (coercionLKind match) unmatchableDataConTy
    , isReflCo mult && isManyTy (coercionLKind mult)
    , isReflCo arg =
        Just res
underOrdinaryArrow _ = Nothing
