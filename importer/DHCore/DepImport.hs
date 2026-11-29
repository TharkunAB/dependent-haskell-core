{- | Translate the Core of a @-XDependentTypes@ module into the syntax of the
second kernel.

See Note [The dependent Core subset of the importer].
-}
module DHCore.DepImport (
    Imported (..),
    Binding (..),
    importBinds,
) where

import Control.Monad (forM, unless, when)
import DHCore.Dep.Sig (galtTy)
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), Ty (..), reflect, shiftCo, shiftE, shiftTy)
import DHCore.Dep.Typing (Con (..), Decl (..), Eqn (..), Sig)
import Data.List (find, findIndex, stripPrefix)
import qualified Data.Map.Strict as Map
import Data.Nat.Dependent (Nat)
import qualified GHC.Core as Core
import GHC.Core.Coercion (coVarTypes)
import GHC.Core.DataCon (DataCon, dataConFullSig, dataConInstOrigArgTys, dataConName, dataConOrigArgTys, dataConTag, dataConTyCon, dataConUnivTyVars, dataConUserTyVars, eqSpecTyVar, eqSpecType, isVanillaDataCon)
import GHC.Core.FVs (exprsFreeVars)
import GHC.Core.TyCo.FVs (tyCoVarsOfType)
import qualified GHC.Core.TyCo.Rep as R
import qualified GHC.Core.TyCo.Subst as TySubst
import GHC.Core.TyCon (TyCon, isAlgTyCon, isClassTyCon, isNewTyCon, isPromotedDataCon_maybe, tyConDataCons, tyConName, tyConTyVars)
import GHC.Core.Type (coreView, isLiftedTypeKind, splitTyConApp_maybe)
import GHC.Core.Utils (exprType)
import GHC.Data.Pair (Pair (..))
import GHC.Types.Id (Id, idType, isDataConWorkId_maybe, isDataConWrapId_maybe)
import GHC.Types.Name (Name, getOccString)
import GHC.Types.Var (Var, VarBndr (..), isCoVar, isTyVar, tyVarKind, varType)
import GHC.Types.Var.Set (elemVarSet)
import GHC.Utils.Outputable (Outputable, ppr, showSDocUnsafe)

{- Note [The dependent Core subset of the importer]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The importer reads the Core of a @-XDependentTypes@ module and translates
each top-level binding into the syntax of the second kernel. It is not part
of the trusted base: the kernel checks its output, and the driver compares
the kernel type of each binding with the type that GHC gives the binder.

Supported:
  * types: type variables of kind 'Type' or of an index datatype, function
    arrows, @forall@ over such variables, 'R.DepFunTy' (retained
    functions over an index datatype, visible or invisible; the kernel does
    not distinguish the two), 'R.TermVarTy', applications of algebraic
    datatypes, and promoted constructors;
  * coercions: reflexivity, symmetry, transitivity, 'R.SubCo' (roles are
    not checked), coercion variables, and congruence through a datatype or
    a promoted constructor;
  * expressions: the forms of the first importer, casts, coercion
    lambdas and applications, and retained matches. A retained match is a
    @case@ whose alternatives bind a trailing coercion variable
    @scrut ~# C fields@ (Note [Branch-Local Refinement Coercions] in
    docs/dependent-haskell/CORE.md of the fork).

A lambda binder is retained ('ELamR') when GHC gives the lambda a
'R.DepFunTy' type, so the kernel type of a binding is the GHC type, without
a canonicalisation. As in Pico (slice 1b of PLAN.md), any expression of an
index datatype can occur in a type: an ordinary binder can occur in the
types of its body (the kernel checks that the type of the body does not
mention it), the argument of a retained function and the scrutinee of a
retained match can be any expression, and the call of a function @f@ of the
module in a type (the source-table family @T:f@, or 'R.TermAppTy') becomes
'TTm' of the call. A retained match gets the type form of its scrutinee
('reflect') as its index, and the reflexive coercion. Retained values of
types that are not index datatypes, the cast 'R.DepFunCo' between the two
visibilities of a retained function, other type families, GADTs and
newtypes are outside the subset.
-}

-- | The state of the importer, as in "DHCore.Import".
data St = St
    { stIndex :: Map.Map Name Int
    , stDecls :: Map.Map Int (Decl, [String])
    , stNext :: Int
    }

-- | The importer monad: state and failure with a message.
newtype M a = M (St -> Either String (a, St))

instance Functor M where
    fmap f (M m) = M (\s -> fmap (\(a, s') -> (f a, s')) (m s))

instance Applicative M where
    pure a = M (\s -> Right (a, s))
    M mf <*> M ma =
        M
            ( \s -> case mf s of
                Left err -> Left err
                Right (f, s') -> fmap (\(a, s'') -> (f a, s'')) (ma s')
            )

instance Monad M where
    M m >>= k =
        M
            ( \s -> case m s of
                Left err -> Left err
                Right (a, s') -> let M m' = k a in m' s'
            )

failM :: String -> M a
failM err = M (\_ -> Left err)

-- | Run an action; on failure, keep the old state and return the message.
tryM :: M a -> M (Either String a)
tryM (M m) =
    M
        ( \s -> case m s of
            Left err -> Right (Left err, s)
            Right (a, s') -> Right (Right a, s')
        )

pp :: (Outputable a) => a -> String
pp = showSDocUnsafe . ppr

nat :: Int -> Nat
nat = fromIntegral

{- | The binders in scope, most recent first: one de Bruijn namespace, as in
the second kernel. 'BRet' is a retained binder ('ELamR' or a field of a
retained match). 'BAnon' is a binder that the source cannot mention (a
field of an expanded @DEFAULT@ alternative).
-}
data Bnd = BVar Var | BRet Id | BAnon

-- | The de Bruijn index of a binder.
indexOf :: Var -> [Bnd] -> Maybe Int
indexOf v = findIndex is
  where
    is (BVar w) = w == v
    is (BRet w) = w == v
    is BAnon = False

{- | Whether a datatype is an index datatype: without parameters, and with
vanilla constructors whose fields are index datatypes. The kernel checks
the same ('DHCore.Dep.Typing.IdxDecl'); the importer checks it to report a
retained value of another type as outside the subset.
-}
isIndexTyCon :: TyCon -> Bool
isIndexTyCon = go []
  where
    go seen tc
        | tyConName tc `elem` seen = True
        | otherwise =
            isAlgTyCon tc
                && not (isClassTyCon tc)
                && not (isNewTyCon tc)
                && null (tyConTyVars tc)
                && all isVanillaDataCon (tyConDataCons tc)
                && all (field (tyConName tc : seen)) (concatMap (map R.scaledThing . dataConOrigArgTys) (tyConDataCons tc))
    field seen t = case splitTyConApp_maybe t of
        Just (tc, []) -> go seen tc
        _ -> False

-- | The signature index of an index datatype type @TCon d []@.
indexTyCon :: R.Type -> M Int
indexTyCon t = case splitTyConApp_maybe t of
    Just (tc, [])
        | isIndexTyCon tc -> tyConIndex tc
    _ -> failM ("retained value of a type that is not an index datatype: " ++ pp t)

-- | The signature index of a datatype, as in "DHCore.Import".
tyConIndex :: TyCon -> M Int
tyConIndex tc = do
    known <- M (\s -> Right (Map.lookup (tyConName tc) (stIndex s), s))
    case known of
        Just i -> pure i
        Nothing -> do
            i <- M $ \s ->
                let i = stNext s
                 in Right (i, s{stIndex = Map.insert (tyConName tc) i (stIndex s), stNext = i + 1})
            decl <- trDecl tc
            let names = map (getOccString . dataConName) (tyConDataCons tc)
            M (\s -> Right ((), s{stDecls = Map.insert i (decl, names) (stDecls s)}))
            pure i

-- | Check that a datatype is in the subset.
supportedTyCon :: TyCon -> M ()
supportedTyCon tc = do
    unless (isAlgTyCon tc) $ failM ("not an algebraic datatype: " ++ pp tc)
    when (isClassTyCon tc) $ failM ("type class: " ++ pp tc)
    when (isNewTyCon tc) $ failM ("newtype: " ++ pp tc)

-- | Translate the kind of a type variable: 'Type' or an index datatype.
trKind :: R.Type -> M Kind
trKind k
    | isLiftedTypeKind k = pure KType
    | otherwise = case splitTyConApp_maybe k of
        Just (tc, [])
            | Nothing <- isPromotedDataCon_maybe tc
            , isIndexTyCon tc ->
                KIdx . nat <$> tyConIndex tc
        _ -> failM ("kind other than Type or an index datatype: " ++ pp k)

-- | Translate a type.
trTy :: [Bnd] -> R.Type -> M Ty
trTy env t
    | Just t' <- coreView t = trTy env t'
trTy env t = case t of
    R.TyVarTy v -> var v
    R.TermVarTy x -> var x
    R.FunTy af _ _ a r -> do
        unless (af == R.FTF_T_T) $ failM ("constraint arrow: " ++ pp t)
        TArr <$> trTy env a <*> trTy env r
    R.DepFunTy _ b body -> do
        _ <- indexTyCon (idType b)
        TPi <$> trTy env (idType b) <*> trTy (BRet b : env) body
    R.ForAllTy _ (Bndr v _) body -> do
        when (isCoVar v) $ failM ("forall over a coercion: " ++ pp t)
        k <- trKind (tyVarKind v)
        TAll k <$> trTy (BVar v : env) body
    R.TyConApp tc _
        | Just _ <- sourceFun env tc -> callTy env t
    R.TyConApp tc args
        | Just dc <- isPromotedDataCon_maybe tc -> do
            let dtc = dataConTyCon dc
            supportedTyCon dtc
            d <- tyConIndex dtc
            TPro (nat d) (nat (dataConTag dc - 1)) <$> mapM (trTy env) args
        | otherwise -> do
            supportedTyCon tc
            d <- tyConIndex tc
            TCon (nat d) <$> mapM (trTy env) args
    R.TermAppTy _ _ -> callTy env t
    R.AppTy f _
        | isTermApp f -> callTy env t
    _ -> failM ("unsupported type: " ++ pp t)
  where
    var v = case indexOf v env of
        Just i -> pure (TVar (nat i))
        Nothing -> failM ("free variable in a type: " ++ pp v)

{- | The name of the function of a source-table family @T:f@, when @f@ is a
top-level binder in scope. The top-level binders are the last entries of the
scope, so the last binder with the name is the function, also when a local
binder has the same name.
-}
sourceFun :: [Bnd] -> TyCon -> Maybe Var
sourceFun env tc = do
    name <- stripPrefix "T:" (getOccString (tyConName tc))
    let named (BVar v) | getOccString v == name = Just v
        named _ = Nothing
    case reverse [v | Just v <- map named env] of
        v : _ -> Just v
        [] -> Nothing

-- | Whether a type is a call 'R.TermAppTy', with more arguments by 'R.AppTy'.
isTermApp :: R.Type -> Bool
isTermApp R.TermAppTy{} = True
isTermApp (R.AppTy f _) = isTermApp f
isTermApp _ = False

{- | A call in a type: 'TTm' of the call. A call without arguments is the
variable itself, the canonical form of 'reflect'.
-}
callTy :: [Bnd] -> R.Type -> M Ty
callTy env t = do
    e <- tyExpr env t
    pure $ case e of
        EVar x -> TVar x
        _ -> TTm e

-- | A term in a type, as an expression: a variable, a call or a constructor tree.
tyExpr :: [Bnd] -> R.Type -> M Expr
tyExpr env t
    | Just t' <- coreView t = tyExpr env t'
tyExpr env t = case t of
    R.TermVarTy x -> var x
    R.TyVarTy v -> var v
    R.TermAppTy f a -> EApp <$> var f <*> tyExpr env a
    R.AppTy f a
        | isTermApp f -> EApp <$> tyExpr env f <*> tyExpr env a
    R.TyConApp tc args
        | Just f <- sourceFun env tc -> do
            f' <- var f
            foldl EApp f' <$> mapM (tyExpr env) args
        | Just dc <- isPromotedDataCon_maybe tc
        , null (dataConUnivTyVars dc) -> do
            d <- tyConIndex (dataConTyCon dc)
            ECon (nat d) (nat (dataConTag dc - 1)) [] [] [] <$> mapM (tyExpr env) args
    _ -> failM ("unsupported term in a type: " ++ pp t)
  where
    var v = case indexOf v env of
        Just i -> pure (EVar (nat i))
        Nothing -> failM ("free variable in a type: " ++ pp v)

-- | Translate the declaration of a datatype. Parameter @j@ is @TVar j@.
trDecl :: TyCon -> M Decl
trDecl tc = do
    supportedTyCon tc
    ks <- mapM (trKind . tyVarKind) (tyConTyVars tc)
    cons <- forM (tyConDataCons tc) trCon
    pure (MkDecl ks cons)

{- | Translate a constructor: the kinds of its existential types, its
equations and its fields, over the parameters and then the existentials
(Note [Constructor telescopes] in "DHCore.Dep.Sig").
-}
trCon :: DataCon -> M Con
trCon dc = do
    let (univ, exs, eqSpec, theta, args, _) = dataConFullSig dc
        env = map BVar (univ ++ exs)
    unless (null theta) $ failM ("constructor with a constraint: " ++ pp dc)
    when (any isCoVar exs) $ failM ("constructor with a coercion field: " ++ pp dc)
    xks <- mapM (trKind . tyVarKind) exs
    eqs <- forM eqSpec $ \eq -> do
        k <- trKind (tyVarKind (eqSpecTyVar eq))
        when (k == KType) $ failM ("equation at kind Type in a constructor: " ++ pp dc)
        MkEqn <$> trTy env (R.TyVarTy (eqSpecTyVar eq)) <*> trTy env (eqSpecType eq)
    fs <- mapM (trTy env . R.scaledThing) args
    pure (MkCon xks eqs fs)

-- | Translate a coercion. Roles are not checked.
trCo :: [Bnd] -> R.Coercion -> M Co
trCo env co = case co of
    R.Refl t -> CoRefl <$> trTy env t
    R.GRefl _ t R.MRefl -> CoRefl <$> trTy env t
    R.SymCo c -> CoSym <$> trCo env c
    R.TransCo c1 c2 -> CoTrans <$> trCo env c1 <*> trCo env c2
    R.SubCo c -> trCo env c
    R.SelCo (R.SelTyCon k _) c -> CoNth (nat k) <$> trCo env c
    R.CoVarCo cv -> case indexOf cv env of
        Just i -> pure (CoVar (nat i))
        Nothing -> failM ("free coercion variable: " ++ pp cv)
    R.TyConAppCo _ tc cos
        | Just dc <- isPromotedDataCon_maybe tc -> do
            d <- tyConIndex (dataConTyCon dc)
            CoPro (nat d) (nat (dataConTag dc - 1)) <$> mapM (trCo env) cos
        | otherwise -> do
            supportedTyCon tc
            d <- tyConIndex tc
            CoCon (nat d) <$> mapM (trCo env) cos
    _ -> failM ("unsupported coercion: " ++ pp co)

{- | Whether a lambda binder is retained: GHC gives the lambda a
'R.DepFunTy' type exactly when the binder occurs in the type of the body
('GHC.Core.Utils.mkLamType'). See Note [The dependent Core subset of the
importer].
-}
isRetained :: Id -> Core.CoreExpr -> Bool
isRetained b body = b `elemVarSet` tyCoVarsOfType (exprType body)

-- | Translate an expression.
trExpr :: [Bnd] -> Core.CoreExpr -> M Expr
trExpr env expr = case expr of
    Core.Var v
        | Just i <- indexOf v env -> pure (EVar (nat i))
        | Just dc <- isDataConWorkId_maybe v -> workerApp env dc [] [] []
        | Just dc <- isDataConWrapId_maybe v -> wrapperApp env dc [] []
        | otherwise -> failM ("free or imported variable: " ++ pp v)
    Core.App{} -> trApp env expr
    Core.Lam b body
        | isTyVar b -> do
            k <- trKind (tyVarKind b)
            ETLam k <$> trExpr (BVar b : env) body
        | isCoVar b -> do
            let Pair t1 t2 = coVarTypes b
            ECoLam <$> trTy env t1 <*> trTy env t2 <*> trExpr (BVar b : env) body
        | isRetained b body -> do
            _ <- indexTyCon (idType b)
            ELamR <$> trTy env (idType b) <*> trExpr (BRet b : env) body
        | otherwise -> ELam <$> trTy env (idType b) <*> trExpr (BVar b : env) body
    Core.Let (Core.NonRec b rhs) body ->
        ELet <$> trTy env (idType b) <*> trExpr env rhs <*> trExpr (BVar b : env) body
    Core.Let (Core.Rec [(b, rhs)]) body -> do
        a <- trTy env (idType b)
        rhs' <- trExpr (BVar b : env) rhs
        ELet a (EFix a rhs') <$> trExpr (BVar b : env) body
    Core.Let (Core.Rec _) _ -> failM "mutually recursive let"
    Core.Case scrut b resTy alts
        | any retainedAlt alts -> trCaseR env scrut b resTy alts
        | otherwise -> trCase env scrut b resTy alts
    Core.Tick _ e -> trExpr env e
    Core.Cast e co -> ECast <$> trExpr env e <*> trCo env co
    Core.Lit l -> failM ("literal: " ++ pp l)
    Core.Type t -> failM ("type in expression position: " ++ pp t)
    Core.Coercion co -> failM ("coercion in expression position: " ++ pp co)
  where
    -- A retained match binds one coercion after the binders of the
    -- constructor (its existentials, equation coercions and fields).
    retainedAlt (Core.Alt (Core.DataAlt dc) bs _) =
        let (_, exs, eqSpec, _, args, _) = dataConFullSig dc
         in case reverse bs of
                co : _ -> isCoVar co && length bs == length exs + length eqSpec + length args + 1
                [] -> False
    retainedAlt _ = False

-- | Translate an application spine.
trApp :: [Bnd] -> Core.CoreExpr -> M Expr
trApp env expr = case Core.collectArgs expr of
    (Core.Var v, args)
        | Nothing <- indexOf v env
        , Just dc <- isDataConWorkId_maybe v -> do
            let (tyArgs, rest) = span isTypeArg args
                (coArgs, valArgs) = span isCoArg rest
            ts <- mapM typeArg tyArgs
            kos <- mapM coArg coArgs
            es <- mapM (trExpr env) valArgs
            workerApp env dc ts kos es
        | Nothing <- indexOf v env
        , Just dc <- isDataConWrapId_maybe v -> do
            let (tyArgs, valArgs) = span isTypeArg args
            ts <- mapM typeArg tyArgs
            es <- mapM (trExpr env) valArgs
            wrapperApp env dc ts es
    (f, args) -> do
        f' <- trExpr env f
        go f' f args
  where
    isTypeArg (Core.Type _) = True
    isTypeArg _ = False
    typeArg (Core.Type t) = pure t
    typeArg _ = failM "expected a type argument"
    isCoArg (Core.Coercion _) = True
    isCoArg _ = False
    coArg (Core.Coercion co) = pure co
    coArg _ = failM "expected a coercion argument"
    go acc _ [] = pure acc
    go acc core (a : rest) = do
        acc' <- case a of
            Core.Type t -> ETApp acc <$> trTy env t
            Core.Coercion co -> ECoApp acc <$> trCo env co
            _ -> EApp acc <$> trExpr env a
        go acc' (Core.App core a) rest

{- | Translate an application of a constructor worker: the parameter types
and the existential types, a coercion for each equation, and the fields.
-}
workerApp :: [Bnd] -> DataCon -> [R.Type] -> [R.Coercion] -> [Expr] -> M Expr
workerApp env dc tyArgs cos es = do
    let (univ, exs, eqSpec, _, _, _) = dataConFullSig dc
    unless (length tyArgs == length univ + length exs) $
        failM ("constructor without all type arguments: " ++ pp dc)
    unless (length cos == length eqSpec) $
        failM ("constructor without all equation coercions: " ++ pp dc)
    kos <- mapM (trCo env) cos
    trConApp env dc tyArgs kos es

{- | Translate an application of a constructor wrapper (@$WVCons@). It takes
the type variables of the source signature. The worker gets the parameter
types from the equation spec, and a reflexive coercion for each equation.
-}
wrapperApp :: [Bnd] -> DataCon -> [R.Type] -> [Expr] -> M Expr
wrapperApp env dc tyArgs es = do
    let (univ, exs, eqSpec, _, _, _) = dataConFullSig dc
        user = dataConUserTyVars dc
    unless (length tyArgs == length user) $
        failM ("constructor wrapper without all type arguments: " ++ pp dc)
    let subst = TySubst.zipTvSubst user tyArgs
        param tv = case find ((== tv) . eqSpecTyVar) eqSpec of
            Just eq -> TySubst.substTy subst (eqSpecType eq)
            Nothing -> TySubst.substTy subst (R.TyVarTy tv)
        workerTys = map param univ ++ map (TySubst.substTy subst . R.TyVarTy) exs
    kos <- mapM (fmap CoRefl . trTy env . TySubst.substTy subst . eqSpecType) eqSpec
    trConApp env dc workerTys kos es

{- | Translate a constructor application, with the parameter types and the
existential types. A partial application becomes a lambda for each missing
field.
-}
trConApp :: [Bnd] -> DataCon -> [R.Type] -> [Co] -> [Expr] -> M Expr
trConApp env dc tyArgs kos es = do
    let tc = dataConTyCon dc
        nParams = length (dataConUnivTyVars dc)
    supportedTyCon tc
    d <- tyConIndex tc
    let fieldTys = map R.scaledThing (dataConInstOrigArgTys dc tyArgs)
    when (length es > length fieldTys) $ failM ("constructor with too many arguments: " ++ pp dc)
    let missing = drop (length es) fieldTys
        m = length missing
        shifted :: (Int -> a -> a) -> a -> a
        shifted f x = iterate (f 0) x !! m
    tys <- mapM (trTy env) tyArgs
    let (ts, xs) = splitAt nParams tys
        con =
            ECon
                (nat d)
                (nat (dataConTag dc - 1))
                (map (shifted (shiftTy . nat)) ts)
                (map (shifted (shiftTy . nat)) xs)
                (map (shifted (shiftCo . nat)) kos)
                (map (shifted (shiftE . nat)) es ++ [EVar (nat j) | j <- reverse [0 .. m - 1]])
    lams env missing (const (pure con))

{- | Lambdas over binders with the given GHC types, one binder at a time:
each type is translated in the scope of the binders before it.
-}
lams :: [Bnd] -> [R.Type] -> ([Bnd] -> M Expr) -> M Expr
lams env [] k = k env
lams env (t : ts) k = ELam <$> trTy env t <*> lams (BAnon : env) ts k

-- | The datatype and its arguments of a case binder.
caseTyCon :: Id -> M (TyCon, [R.Type])
caseTyCon b = case splitTyConApp_maybe (idType b) of
    Just r -> pure r
    Nothing -> failM ("case on a non-datatype: " ++ pp (idType b))

{- | Translate an ordinary case expression. The case binder becomes a
@let@, as in "DHCore.Import", and each alternative becomes a function of
the existential types, the equations and the fields of its constructor. A
@DEFAULT@ alternative is expanded to each missing constructor. An
alternative that GHC omits becomes 'EAbsurd' when one of its equations
relates two promoted constructors with different indices; otherwise the
binding is outside the subset. See Note [Omitted alternatives] in
"DHCore.Dep.Typing".
-}
trCase :: [Bnd] -> Core.CoreExpr -> Id -> R.Type -> [Core.CoreAlt] -> M Expr
trCase env scrut b resTy alts = do
    (tc, tyArgs) <- caseTyCon b
    supportedTyCon tc
    d <- tyConIndex tc
    bTy <- trTy env (idType b)
    scrut' <- trExpr env scrut
    let inner = BVar b : env
    r <- trTy inner resTy
    ts <- mapM (trTy inner) tyArgs
    decl <- M (\s -> Right (fmap fst (Map.lookup d (stDecls s)), s))
    cons <- case decl of
        Just (MkDecl _ cs) -> pure cs
        Nothing -> failM ("declaration in progress: " ++ pp tc)
    alts' <- forM (zip (tyConDataCons tc) cons) $ \(dc, MkCon xks eqs fs) -> case findAlt dc alts of
        Just (Core.Alt _ bs rhs) -> altLams inner bs (\env' -> trExpr env' rhs)
        Nothing ->
            let ty = galtTy xks eqs fs ts r
             in case [rhs | Core.Alt Core.DEFAULT _ rhs <- alts] of
                    [rhs] -> defaultAlt inner (length xks) (length eqs) (length fs) ty (\env' -> trExpr env' rhs)
                    _ -> absurdAlt dc (length xks) (length eqs) ty
    pure (ELet bTy scrut' (ECase (EVar 0) r alts'))

{- | Lambdas over the binders of an alternative: existential type variables,
coercion variables and fields.
-}
altLams :: [Bnd] -> [Var] -> ([Bnd] -> M Expr) -> M Expr
altLams env [] k = k env
altLams env (x : xs) k
    | isTyVar x = ETLam <$> trKind (tyVarKind x) <*> altLams (BVar x : env) xs k
    | isCoVar x =
        let Pair t1 t2 = coVarTypes x
         in ECoLam <$> trTy env t1 <*> trTy env t2 <*> altLams (BVar x : env) xs k
    | otherwise = ELam <$> trTy env (varType x) <*> altLams (BVar x : env) xs k

{- | The expansion of a @DEFAULT@ alternative for a constructor with @nx@
existentials, @ne@ equations and @nf@ fields: binders that follow the
type @ty@ of the alternative ('galtTy').
-}
defaultAlt :: [Bnd] -> Int -> Int -> Int -> Ty -> ([Bnd] -> M Expr) -> M Expr
defaultAlt env 0 0 0 _ k = k env
defaultAlt env nx ne nf ty k = case (nx, ne, ty) of
    (_, _, TAll kd b) | nx > 0 -> ETLam kd <$> defaultAlt (BAnon : env) (nx - 1) ne nf b k
    (0, _, TCoArr t1 t2 b) | ne > 0 -> ECoLam t1 t2 <$> defaultAlt (BAnon : env) 0 (ne - 1) nf b k
    (0, 0, TArr a b) | nf > 0 -> ELam a <$> defaultAlt (BAnon : env) 0 0 (nf - 1) b k
    _ -> failM "importer bug: an alternative type does not match its constructor"

{- | An omitted alternative: binders for the existentials and the equations,
then 'EAbsurd'. Its coercion comes from the coercion variable of the first
equation whose sides contain promoted constructors with different indices
at the same position, by decomposition ('CoNth').
-}
absurdAlt :: DataCon -> Int -> Int -> Ty -> M Expr
absurdAlt dc nx ne ty = go nx [] ty
  where
    go n sides t = case t of
        TAll kd b | n > 0 -> ETLam kd <$> go (n - 1) sides b
        TCoArr t1 t2 b | n == 0, length sides < ne -> ECoLam t1 t2 <$> go 0 (sides ++ [(t1, t2)]) b
        _
            | n == 0
            , length sides == ne -> case [(m, f) | (m, (t1, t2)) <- zip [0 ..] sides, Just f <- [apartCo t1 t2]] of
                (m, f) : _ -> pure (EAbsurd t (f (CoVar (nat (ne - 1 - m)))))
                [] -> failM ("omitted alternative without a contradictory equation: " ++ pp dc)
        _ -> failM "importer bug: an alternative type does not match its constructor"

{- | A decomposition of a coercion between two types to a coercion between
promoted constructors with different indices, if there is one.
-}
apartCo :: Ty -> Ty -> Maybe (Co -> Co)
apartCo (TPro _ i ts) (TPro _ j us)
    | i /= j = Just id
    | otherwise = case [f . CoNth (nat k) | (k, (t, u)) <- zip [0 :: Int ..] (zip ts us), Just f <- [apartCo t u]] of
        f : _ -> Just f
        [] -> Nothing
apartCo _ _ = Nothing

-- | The alternative of a constructor.
findAlt :: DataCon -> [Core.CoreAlt] -> Maybe Core.CoreAlt
findAlt dc = find is
  where
    is (Core.Alt (Core.DataAlt dc') _ _) = dc == dc'
    is _ = False

{- | Translate a retained match. Each alternative is a retained function of
its fields and then a function of the coercion @scrut ~# C fields@. See
Note [Retained matches] in "DHCore.Dep.Typing". A @DEFAULT@ alternative is
expanded to each missing constructor, with the coercion that GHC does not
bind.
-}
trCaseR :: [Bnd] -> Core.CoreExpr -> Id -> R.Type -> [Core.CoreAlt] -> M Expr
trCaseR env scrut b resTy alts = do
    _ <- indexTyCon (idType b)
    when (b `elemVarSet` exprsFreeVars [rhs | Core.Alt _ _ rhs <- alts]) $
        failM ("used case binder of a retained match: " ++ pp b)
    (tc, _) <- caseTyCon b
    supportedTyCon tc
    d <- tyConIndex tc
    scrut' <- trExpr env scrut
    r <- trTy env resTy
    alts' <- forM (tyConDataCons tc) $ \dc -> case findAlt dc alts of
        Just (Core.Alt _ bs rhs) -> case reverse bs of
            co : rfields | isCoVar co -> retainedLams env (reverse rfields) $ \env' -> do
                let Pair t1 t2 = coVarTypes co
                ECoLam <$> trTy env' t1 <*> trTy env' t2 <*> trExpr (BVar co : env') rhs
            _ -> failM ("alternative of a retained match without a coercion: " ++ pp dc)
        Nothing -> case [rhs | Core.Alt Core.DEFAULT _ rhs <- alts] of
            [rhs] -> do
                let fieldTys = map R.scaledThing (dataConOrigArgTys dc)
                    k = length fieldTys
                fs <- mapM (trTy []) fieldTys
                let anon = replicate k BAnon
                    fieldsFrom j = [TVar (nat i) | i <- reverse [j .. j + k - 1]]
                    lhs = iterate (shiftTy 0) (reflect scrut') !! k
                body <- trExpr (BAnon : anon ++ env) rhs
                pure (foldr ELamR (ECoLam lhs (TPro (nat d) (nat (dataConTag dc - 1)) (fieldsFrom 0)) body) fs)
            _ -> failM ("no alternative for " ++ pp dc)
    pure (ECaseR (reflect scrut') scrut' (CoRefl (reflect scrut')) r alts')

-- | Retained lambdas over the fields of an alternative of a retained match.
retainedLams :: [Bnd] -> [Var] -> ([Bnd] -> M Expr) -> M Expr
retainedLams env [] k = k env
retainedLams env (x : xs) k = ELamR <$> trTy env (varType x) <*> retainedLams (BRet x : env) xs k

{- | One translated top-level binding: its name, its kernel type (from the
GHC type of the binder), and its kernel expression. Each part is either a
reason why it is outside the subset, or the translation.
-}
data Binding = Binding
    { bindingName :: String
    , bindingType :: Either String Ty
    , bindingExpr :: Either String Expr
    }

{- | The result of the importer: the signature, the constructor names of each
datatype (for printing), and the bindings in order.
-}
data Imported = Imported
    { importedSig :: Sig
    , importedConNames :: [[String]]
    , importedBindings :: [Binding]
    }

{- | Translate the top-level bindings of a module. Each binding can mention
the binders before it whose types are in the subset. A recursive group with
one binding becomes a fixed point; larger groups are outside the subset.
-}
importBinds :: [Core.CoreBind] -> Either String Imported
importBinds binds = case m (St Map.empty Map.empty 0) of
    Left err -> Left err
    Right ((bs, (sig, names)), _) -> Right (Imported sig names bs)
  where
    M m = do
        bs <- go [] binds
        sn <- M (\s -> Right (unzip (Map.elems (stDecls s)), s))
        pure (bs, sn)
    go _ [] = pure []
    go env (Core.NonRec v rhs : rest) = do
        ty <- tryM (trTy [] (idType v))
        e <- tryM (trExpr env rhs)
        (Binding (getOccString v) ty e :) <$> go (push v ty env) rest
    go env (Core.Rec [(v, rhs)] : rest) = do
        ty <- tryM (trTy [] (idType v))
        let env' = push v ty env
        e <- case ty of
            Left err -> pure (Left err)
            Right a -> tryM (EFix a <$> trExpr env' rhs)
        (Binding (getOccString v) ty e :) <$> go env' rest
    go env (Core.Rec pairs : rest) = do
        let here = [Binding (getOccString v) (Left "mutually recursive group") (Left "mutually recursive group") | (v, _) <- pairs]
        (here ++) <$> go env rest
    -- A binder enters the scope of later bindings only when its type is in
    -- the subset, so that the kernel context has a type for each entry.
    push v (Right _) env = BVar v : env
    push _ (Left _) env = env
