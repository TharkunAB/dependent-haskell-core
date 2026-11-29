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
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), Ty (..), reflect, shiftE, shiftTy)
import DHCore.Dep.Typing (Decl (..), Sig)
import Data.List (find, findIndex)
import qualified Data.Map.Strict as Map
import Data.Nat.Dependent (Nat)
import qualified GHC.Core as Core
import GHC.Core.Coercion (coVarTypes)
import GHC.Core.DataCon (DataCon, dataConInstOrigArgTys, dataConName, dataConOrigArgTys, dataConTag, dataConTyCon, dataConUnivTyVars, isVanillaDataCon)
import GHC.Core.FVs (exprsFreeVars)
import GHC.Core.TyCo.FVs (tyCoVarsOfCo, tyCoVarsOfType)
import qualified GHC.Core.TyCo.Rep as R
import GHC.Core.TyCon (TyCon, isAlgTyCon, isClassTyCon, isNewTyCon, isPromotedDataCon_maybe, tyConDataCons, tyConName, tyConTyVars)
import GHC.Core.Type (coreView, isLiftedTypeKind, splitTyConApp_maybe)
import GHC.Core.Utils (exprType)
import GHC.Data.Pair (Pair (..))
import GHC.Types.Id (Id, idType, isDataConWorkId_maybe)
import GHC.Types.Name (Name, getOccString)
import GHC.Types.Var (Var, VarBndr (..), isCoVar, isTyVar, tyVarKind, varType)
import GHC.Types.Var.Set (VarSet, elemVarSet, emptyVarSet, unionVarSet, unionVarSets)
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
a canonicalisation. A binder that occurs in a type of the body under an
ordinary arrow (a retained match in @isZero :: foreach (n :: Nat) -> Bool@)
is outside the subset: the kernel needs it retained, and a caller can give
a computed argument. An argument of a function with a 'R.DepFunTy' type
must be an index term (a variable or a constructor tree of index terms).
Other arguments, retained matches on other scrutinees, retained values of
types that are not index datatypes, 'R.TermAppTy', the cast 'R.DepFunCo'
between the two visibilities of a retained function, type families, GADTs
and newtypes are outside the subset. Slice 1b of PLAN.md removes the
limits on computed arguments and on binders in types.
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

-- | Whether a variable is a retained binder.
isRetainedVar :: Var -> [Bnd] -> Bool
isRetainedVar v = any is
  where
    is (BRet w) = w == v
    is _ = False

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
    unless (all isVanillaDataCon (tyConDataCons tc)) $
        failM ("GADT or existential constructor: " ++ pp tc)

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
    R.TermAppTy _ _ -> failM ("call in a type (TermAppTy): " ++ pp t)
    _ -> failM ("unsupported type: " ++ pp t)
  where
    var v = case indexOf v env of
        Just i -> pure (TVar (nat i))
        Nothing -> failM ("free variable in a type: " ++ pp v)

-- | Translate the declaration of a datatype. Parameter @j@ is @TVar j@.
trDecl :: TyCon -> M Decl
trDecl tc = do
    supportedTyCon tc
    ks <- mapM (trKind . tyVarKind) (tyConTyVars tc)
    cons <- forM (tyConDataCons tc) $ \dc ->
        mapM (trTy (map BVar (dataConUnivTyVars dc)) . R.scaledThing) (dataConOrigArgTys dc)
    pure (MkDecl ks cons)

-- | Translate a coercion. Roles are not checked.
trCo :: [Bnd] -> R.Coercion -> M Co
trCo env co = case co of
    R.Refl t -> CoRefl <$> trTy env t
    R.GRefl _ t R.MRefl -> CoRefl <$> trTy env t
    R.SymCo c -> CoSym <$> trCo env c
    R.TransCo c1 c2 -> CoTrans <$> trCo env c1 <*> trCo env c2
    R.SubCo c -> trCo env c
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

{- | The variables that occur in the types of an expression: binder types,
type and coercion arguments, case result types and casts.
-}
typeOccs :: Core.CoreExpr -> VarSet
typeOccs expr = case expr of
    Core.Var _ -> emptyVarSet
    Core.Lit _ -> emptyVarSet
    Core.App f a -> typeOccs f `unionVarSet` typeOccs a
    Core.Lam b body -> tyCoVarsOfType (varType b) `unionVarSet` typeOccs body
    Core.Let (Core.NonRec b rhs) body ->
        unionVarSets [tyCoVarsOfType (varType b), typeOccs rhs, typeOccs body]
    Core.Let (Core.Rec prs) body ->
        unionVarSets (typeOccs body : [tyCoVarsOfType (varType b) `unionVarSet` typeOccs rhs | (b, rhs) <- prs])
    Core.Case s b ty alts ->
        unionVarSets
            ( typeOccs s
                : tyCoVarsOfType (varType b)
                : tyCoVarsOfType ty
                : [unionVarSets (typeOccs rhs : map (tyCoVarsOfType . varType) bs) | Core.Alt _ bs rhs <- alts]
            )
    Core.Cast e co -> typeOccs e `unionVarSet` tyCoVarsOfCo co
    Core.Tick _ e -> typeOccs e
    Core.Type ty -> tyCoVarsOfType ty
    Core.Coercion co -> tyCoVarsOfCo co

{- | Whether a lambda binder is retained: GHC gives the lambda a
'R.DepFunTy' type exactly when the binder occurs in the type of the body
('GHC.Core.Utils.mkLamType'). See Note [The dependent Core subset of the
importer].
-}
isRetained :: Id -> Core.CoreExpr -> Bool
isRetained b body = b `elemVarSet` tyCoVarsOfType (exprType body)

-- | Whether a binder occurs in a type inside an expression.
inTypes :: Id -> Core.CoreExpr -> Bool
inTypes b body = b `elemVarSet` typeOccs body

{- | Whether an expression is an index term: a retained variable or a
constructor tree of index terms.
-}
isIndexTerm :: [Bnd] -> Core.CoreExpr -> Bool
isIndexTerm env e = case Core.collectArgs e of
    (Core.Var v, args)
        | Nothing <- indexOf v env
        , Just _ <- isDataConWorkId_maybe v ->
            all (isIndexTerm env) args
        | null args -> isRetainedVar v env
    _ -> False

-- | Translate an expression.
trExpr :: [Bnd] -> Core.CoreExpr -> M Expr
trExpr env expr = case expr of
    Core.Var v
        | Just i <- indexOf v env -> pure (EVar (nat i))
        | Just dc <- isDataConWorkId_maybe v -> trConApp env dc [] []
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
        | inTypes b body -> failM ("binder in a type of the body, with an ordinary arrow type: " ++ pp b)
        | otherwise -> ELam <$> trTy env (idType b) <*> trExpr (BVar b : env) body
    Core.Let (Core.NonRec b rhs) body -> do
        when (isRetained b body || inTypes b body) $ failM ("let binder in a type: " ++ pp b)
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
    retainedAlt (Core.Alt (Core.DataAlt _) bs _) = case reverse bs of
        co : _ -> isCoVar co
        [] -> False
    retainedAlt _ = False

{- | Translate an application spine. An argument of a function with a
'R.DepFunTy' type must be an index term.
-}
trApp :: [Bnd] -> Core.CoreExpr -> M Expr
trApp env expr = case Core.collectArgs expr of
    (Core.Var v, args)
        | Nothing <- indexOf v env
        , Just dc <- isDataConWorkId_maybe v -> do
            let (tyArgs, valArgs) = span isTypeArg args
            ts <- mapM typeArg tyArgs
            es <- mapM (trExpr env) valArgs
            trConApp env dc ts es
    (f, args) -> do
        f' <- trExpr env f
        go f' f args
  where
    isTypeArg (Core.Type _) = True
    isTypeArg _ = False
    typeArg (Core.Type t) = pure t
    typeArg _ = failM "expected a type argument"
    go acc _ [] = pure acc
    go acc core (a : rest) = do
        acc' <- case a of
            Core.Type t -> ETApp acc <$> trTy env t
            Core.Coercion co -> ECoApp acc <$> trCo env co
            _ -> do
                when (isDepFun (exprType core) && not (isIndexTerm env a)) $
                    failM ("computed argument of a retained function: " ++ pp a)
                EApp acc <$> trExpr env a
        go acc' (Core.App core a) rest
    isDepFun ty
        | Just ty' <- coreView ty = isDepFun ty'
    isDepFun R.DepFunTy{} = True
    isDepFun _ = False

{- | Translate a constructor application. A partial application becomes a
lambda for each missing field.
-}
trConApp :: [Bnd] -> DataCon -> [R.Type] -> [Expr] -> M Expr
trConApp env dc tyArgs es = do
    let tc = dataConTyCon dc
    supportedTyCon tc
    d <- tyConIndex tc
    unless (length tyArgs == length (dataConUnivTyVars dc)) $
        failM ("constructor without all type arguments: " ++ pp dc)
    let fieldTys = map R.scaledThing (dataConInstOrigArgTys dc tyArgs)
    when (length es > length fieldTys) $ failM ("constructor with too many arguments: " ++ pp dc)
    let missing = drop (length es) fieldTys
        m = length missing
    ts <- mapM (trTy env) tyArgs
    let con =
            ECon
                (nat d)
                (nat (dataConTag dc - 1))
                (map (\t -> iterate (shiftTy 0) t !! m) ts)
                (map (\e -> iterate (shiftE 0) e !! m) es ++ [EVar (nat j) | j <- reverse [0 .. m - 1]])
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
its fields. A @DEFAULT@ alternative is expanded to each missing
constructor.
-}
trCase :: [Bnd] -> Core.CoreExpr -> Id -> R.Type -> [Core.CoreAlt] -> M Expr
trCase env scrut b resTy alts = do
    (tc, tyArgs) <- caseTyCon b
    supportedTyCon tc
    bTy <- trTy env (idType b)
    scrut' <- trExpr env scrut
    let inner = BVar b : env
    r <- trTy inner resTy
    alts' <- forM (tyConDataCons tc) $ \dc -> case findAlt dc alts of
        Just (Core.Alt _ bs rhs) -> do
            when (any isTyVar bs || any isCoVar bs) $ failM ("type or coercion binder in an alternative: " ++ pp dc)
            fieldLams inner bs (\env' -> trExpr env' rhs)
        Nothing -> case [rhs | Core.Alt Core.DEFAULT _ rhs <- alts] of
            [rhs] -> lams inner (map R.scaledThing (dataConInstOrigArgTys dc tyArgs)) (\env' -> trExpr env' rhs)
            _ -> failM ("no alternative for " ++ pp dc)
    pure (ELet bTy scrut' (ECase (EVar 0) r alts'))

-- | Lambdas over the field binders of an alternative.
fieldLams :: [Bnd] -> [Var] -> ([Bnd] -> M Expr) -> M Expr
fieldLams env [] k = k env
fieldLams env (x : xs) k = ELam <$> trTy env (varType x) <*> fieldLams (BVar x : env) xs k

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
    unless (isIndexTerm env scrut) $ failM ("retained match on a computed scrutinee: " ++ pp scrut)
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
    pure (ECaseR scrut' r alts')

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
