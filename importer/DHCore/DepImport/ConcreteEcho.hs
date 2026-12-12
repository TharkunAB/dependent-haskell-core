-- | Correspondence for the pinned native forms of the echo action.
module DHCore.DepImport.ConcreteEcho (
    ConcreteEcho (..),
    nativeWrappedEcho,
    nativeIOBindEcho,
) where

import Control.Monad (unless)
import DHCore.Dep.Prim.SequentialIO (EchoBody)
import DHCore.DepImport (ExtEnv (..))
import DHCore.DepImport.EchoWorker (nativeClosedEchoWorker, stateWorkerType)
import Data.List (elemIndex)
import qualified Data.Map.Strict as Map
import GHC.Builtin.KnownKeys (bindMClassOpOcc, ioTyConKey, monadClassKey)
import GHC.Builtin.Modules (gHC_INTERNAL_BASE)
import GHC.Builtin.WiredIn.Types (charTy, unitTy, unmatchableDataConTy)
import qualified GHC.Core as Core
import GHC.Core.Class (classAllSelIds, classTyCon)
import GHC.Core.Coercion (coercionKind, coercionLKind, coercionRole, eqCoercion, isReflCo)
import GHC.Core.Coercion.Axiom (CoAxiomRule (UnbranchedAxiom), coAxiomName, coAxiomRole, coAxiomTyCon)
import GHC.Core.DataCon (dataConTyCon)
import GHC.Core.FVs (exprFreeVars)
import qualified GHC.Core.Subst as CoreSubst
import GHC.Core.TyCo.Compare (eqType)
import qualified GHC.Core.TyCo.Rep as Ty
import GHC.Core.TyCon (newTyConCo_maybe, tyConClass_maybe, tyConName, tyConSingleDataCon_maybe)
import GHC.Core.Type (isManyTy, mkTyConApp, splitTyConApp_maybe, tcIsLiftedTypeKind)
import GHC.Core.Utils (exprType)
import GHC.Data.Pair (Pair (..))
import GHC.Types.Id (Id, idName, idType, isClassOpId_maybe, realIdUnfolding)
import GHC.Types.Name (Name, getOccString, nameModule_maybe, nameOccName)
import GHC.Types.Unique (hasKey)
import qualified GHC.Types.Var as Var
import GHC.Types.Var.Env (mkInScopeSet)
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
    shape <- nativeClosedEchoWorker (samePrefix readFrom) (samePrefix writeTo) worker (idType worker) body
    pure (ConcreteEcho shape (idName reader) (idName writer) readFrom writeTo)

{- Note [One-shot echo correspondence]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
At -O0 the one-shot driver can keep the actual Monad selector. Read its
dictionary field from the loaded DFun. The selector has no worker body.
The field wraps a polymorphic state worker. Check its actual directed
coercion before replacing the two IO callbacks by their closed prefixes.
Keep the state operand and both case fields from the worker body. The
ordinary worker check and the trace proof still check their use.

The native callers check the package usages of these Ids. The callback
bodies identify the two requests. Their behavior is an explicit premise.
-}

{- | Check the selected IO bind body and return the native names used.
See Note [One-shot echo correspondence].
-}
nativeIOBindEcho :: Id -> Core.CoreExpr -> Either String ([Name], ConcreteEcho)
nativeIOBindEcho action rhs = do
    (selector, dictionary, io, ioName, reader, writer) <- case Core.collectArgs rhs of
        (Core.Var selector, [Core.Type io, Core.Var dictionary, Core.Type a, Core.Type b, Core.Var reader, Core.Var writer])
            | nameModule_maybe (idName selector) == Just gHC_INTERNAL_BASE
            , nameModule_maybe (idName dictionary) == Just gHC_INTERNAL_BASE
            , getOccString dictionary == "$fMonadIO"
            , Just (ioTc, []) <- splitTyConApp_maybe io
            , ioTc `hasKey` ioTyConKey
            , isPinnedId "base-4.23.0.0-inplace" "System.IO" "getChar" reader
            , isPinnedId "base-4.23.0.0-inplace" "System.IO" "putChar" writer
            , eqType a charTy && eqType b unitTy
            , eqType (exprType rhs) (idType action) ->
                Right (selector, dictionary, io, tyConName ioTc, reader, writer)
        _ -> Left "echo does not use this selector, dictionary and pair of IO callbacks"
    method <- bindMethod selector dictionary io
    let selectedType = exprType (Core.mkApps (Core.Var selector) [Core.Type io, Core.Var dictionary])
    unless (eqType (exprType method) selectedType) $
        Left "IO bind field disagrees with the selector type"
    worker <- wrappedWorker bindWrapper method
    template <- case realIdUnfolding worker of
        Core.CoreUnfolding{Core.uf_tmpl = body}
            | eqType (exprType body) (idType worker) -> Right body
        _ -> Left "IO bind worker has no matching loaded Core unfolding"
    (readFrom, writeTo) <- callbackExpansions wrappedIdTemplate reader writer
    body <- specializeBind readFrom writeTo template
    shape <- nativeClosedEchoWorker (samePrefix readFrom) (samePrefix writeTo) worker (stateWorkerType unitTy) body
    pure
        ( ioName : map idName [selector, dictionary, worker, reader, writer]
        , ConcreteEcho shape (idName reader) (idName writer) readFrom writeTo
        )

-- | Locate the actual bind selector in the wired Monad dictionary.
bindMethod :: Id -> Id -> Ty.Type -> Either String Core.CoreExpr
bindMethod selector dictionary io = case (isClassOpId_maybe selector, realIdUnfolding dictionary) of
    (Just selectorClass, Core.DFunUnfolding [] constructor (Core.Type instanceTy : fields))
        | Just dictionaryClass <- tyConClass_maybe (dataConTyCon constructor)
        , dictionaryClass `hasKey` monadClassKey
        , classTyCon selectorClass == classTyCon dictionaryClass
        , tyConSingleDataCon_maybe (classTyCon dictionaryClass) == Just constructor
        , eqType (idType dictionary) (mkTyConApp (classTyCon dictionaryClass) [io])
        , eqType instanceTy io
        , let selectors = classAllSelIds dictionaryClass
        , length selectors == length fields
        , [canonicalBind] <- filter ((== bindMClassOpOcc) . nameOccName . idName) selectors
        , canonicalBind == selector
        , eqType (idType canonicalBind) (idType selector)
        , Just index <- elemIndex canonicalBind selectors
        , selected : _ <- drop index fields ->
            Right selected
    _ -> Left "IO bind selector does not match the wired Monad dictionary field"

-- | Instantiate the native worker and replace only its checked IO callback casts.
specializeBind :: Core.CoreExpr -> Core.CoreExpr -> Core.CoreExpr -> Either String Core.CoreExpr
specializeBind readFrom writeTo template = do
    instantiated <- case Core.collectBinders template of
        ([a, b, readAction, writeAction, input], body)
            | all Var.isTyVar [a, b]
            , all (tcIsLiftedTypeKind . Var.varType) [a, b] ->
                let subst =
                        CoreSubst.mkOpenSubst
                            (mkInScopeSet (exprFreeVars template))
                            [(a, Core.Type charTy), (b, Core.Type unitTy)]
                 in Right (CoreSubst.substExpr subst (Core.mkLams [readAction, writeAction, input] body))
        _ -> Left "IO bind unfolding has a different native telescope"
    case Core.collectBinders instantiated of
        ( [readAction, writeAction, input]
            , Core.Case
                (Core.App (Core.Cast (Core.Var readOwner) readCo) state)
                whole
                result
                [Core.Alt alt fields (Core.App (Core.Cast (Core.App (Core.Var writeOwner) char) writeCo) next)]
            )
                | readOwner == readAction
                , eqType (idType readOwner) (idType readAction)
                , writeOwner == writeAction
                , eqType (idType writeOwner) (idType writeAction)
                , ioUnwrapper charTy readCo
                , ioUnwrapper unitTy writeCo ->
                    Right
                        ( Core.Lam
                            input
                            ( Core.Case
                                (Core.App readFrom state)
                                whole
                                result
                                [Core.Alt alt fields (Core.App (Core.App writeTo char) next)]
                            )
                        )
        _ -> Left "IO bind unfolding does not use the checked read and write casts"

-- | Obtain the two closed callbacks from the pinned standard provider.
standardCallbacks :: ExtEnv -> Either String (Id, Id, Core.CoreExpr, Core.CoreExpr)
standardCallbacks external = do
    reader <- pinnedId external "base-4.23.0.0-inplace" "System.IO" "getChar"
    writer <- pinnedId external "base-4.23.0.0-inplace" "System.IO" "putChar"
    (readFrom, writeTo) <- callbackExpansions (wrappedId external) reader writer
    pure (reader, writer, readFrom, writeTo)

-- | Verify the provider wrappers and recover the two checked closed prefixes.
callbackExpansions ::
    ((Ty.Coercion -> Bool) -> Id -> Either String Id) ->
    Id ->
    Id ->
    Either String (Core.CoreExpr, Core.CoreExpr)
callbackExpansions unwrap reader writer = do
    readWorker <- unwrap (ioWrapper charTy) reader
    writeWorker <- unwrap (ioFunctionWrapper unitTy) writer
    readFrom <- callbackPrefix readWorker (stateWorkerType charTy)
    writeTo <- callbackPrefix writeWorker (Ty.mkVisFunTyManyU charTy (stateWorkerType unitTy))
    pure (readFrom, writeTo)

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
wrappedId external wrapper owner = do
    worker <- wrappedIdTemplate wrapper owner
    case Map.lookup (idName worker) (extIds external) of
        Just loaded | eqType (idType loaded) (idType worker) -> Right loaded
        _ -> Left "provider wrapper has no matching loaded IO worker"

-- | Extract the worker from the typed provider body.
wrappedIdTemplate :: (Ty.Coercion -> Bool) -> Id -> Either String Id
wrappedIdTemplate wrapper owner =
    case Core.maybeUnfoldingTemplate (realIdUnfolding owner) of
        Just e
            | eqType (exprType e) (idType owner) -> wrappedWorker wrapper e
        _ -> Left ("provider wrapper has no loaded body: " ++ getOccString owner)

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

-- | The dictionary method adds two type binders and two reflexive arguments.
bindWrapper :: Ty.Coercion -> Bool
bindWrapper co = case ordinaryTypeBinder co >>= ordinaryTypeBinder . snd of
    Just (result, body) ->
        maybe False (ioWrapper (Ty.TyVarTy result)) (underOrdinaryArrow body >>= underOrdinaryArrow)
    Nothing -> False

-- | Require equal programmatic, erased type binders of kind Type.
ordinaryTypeBinder :: Ty.Coercion -> Maybe (Var.Var, Ty.Coercion)
ordinaryTypeBinder
    Ty.ForAllCo
        { Ty.fco_tcv = binder
        , Ty.fco_visL = left
        , Ty.fco_visR = right
        , Ty.fco_ma = match
        , Ty.fco_kind = Ty.MRefl
        , Ty.fco_body = body
        }
        | Var.isTyVar binder
        , tcIsLiftedTypeKind (Var.varType binder)
        , Var.isInvisibleForAllTyFlag left
        , Var.forAllTermMode left == Var.ProgrammaticMode
        , Var.cmpForAllTyFlagExactly left right == EQ
        , isReflCo match =
            Just (binder, body)
ordinaryTypeBinder _ = Nothing

-- | Inspect a cast with fixed mode, matchability, multiplicity and argument.
underOrdinaryArrow :: Ty.Coercion -> Maybe Ty.Coercion
underOrdinaryArrow (Ty.FunCo Ty.Representational Ty.FTF_T_T Ty.FTF_T_T match mult arg res)
    | isReflCo match && eqType (coercionLKind match) unmatchableDataConTy
    , isReflCo mult && isManyTy (coercionLKind mult)
    , isReflCo arg =
        Just res
underOrdinaryArrow _ = Nothing
