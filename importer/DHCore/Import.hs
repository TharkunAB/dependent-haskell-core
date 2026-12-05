{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Translate a small subset of GHC Core into the kernel language.

See Note [The Core subset of the importer].
-}
module DHCore.Import (
    Imported (..),
    Binding (..),
    importBinds,
) where

import Control.Monad (forM, unless, when)
import DHCore.Expr (Expr (..))
import DHCore.Subst (shiftE)
import DHCore.Type (Ty (..))
import DHCore.Typing (Decl (..), Sig)
import Data.List (elemIndex, find, intercalate)
import qualified Data.Map.Strict as Map
import Data.Nat.Dependent (Nat)
import qualified GHC.Core as Core
import GHC.Core.DataCon (DataCon, dataConInstOrigArgTys, dataConName, dataConOrigArgTys, dataConRepArgBinders, dataConTag, dataConTyCon, dataConUnivTyVars, isVanillaDataCon)
import GHC.Core.TyCo.Rep (scaledThing)
import qualified GHC.Core.TyCo.Rep as GHC (Type)
import GHC.Core.TyCon (TyCon, isAlgTyCon, isClassTyCon, isNewTyCon, tyConDataCons, tyConName, tyConTyVars)
import GHC.Core.Type (getTyVar_maybe, isLiftedTypeKind, splitForAllTyVar_maybe, splitFunTy_maybe, splitTyConApp_maybe)
import GHC.Types.Id (Id, idType, isDataConWorkId_maybe)
import GHC.Types.Name (Name, getOccString)
import GHC.Types.Var (FunTyFlag (..), TyVar, isTyVar, tyVarKind)
import GHC.Utils.Outputable (Outputable, ppr, showSDocUnsafe)

{- Note [The Core subset of the importer]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The importer reads the simplified Core of a module and translates each
top-level binding into a kernel expression. It is not part of the trusted
base: the kernel checks its output, and the driver compares the kernel type
of each binding with the type that GHC gives the binder.

Supported:
  * types: type variables of kind 'Type', ordinary function arrows, @forall@
    over a variable of kind 'Type', and applications of algebraic datatypes
    whose parameters have kind 'Type' (not classes and not newtypes);
  * expressions: variables, applications, type applications, lambdas, type
    lambdas, non-recursive @let@, recursive @let@ with one binding, saturated
    or partial applications of vanilla data constructors, and @case@ on a
    datatype with constructor and @DEFAULT@ alternatives. Ticks are ignored;
  * top-level bindings, also in mutually recursive groups (Note [Mutually
    recursive groups]).

The importer translates a @case@ with case binder @b@ to
@let b = scrut in case b of alts@, and expands a @DEFAULT@ alternative to one
alternative for each missing constructor (see Note [Case alternatives as
functions] in "DHCore.Expr"). Each datatype gets the next free index of the
signature when the importer first meets it.

Not supported: literals and primitive types, casts and coercions, type
classes, newtypes, GADTs and existential constructors, and mutually
recursive groups in a @let@.
-}

{- Note [Mutually recursive groups]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The kernel has a fixed point for one binding only ('EFix'). A top-level group
@rec { f1 = e1; ..; fk = ek }@ becomes a fixed point of a tuple: the importer
adds a datatype with one constructor whose fields have the types of
@f1 .. fk@, and emits the binding

  > f1+..+fk = fix (p :: Group). Group e1' .. ek'

where @ei'@ is @ei@ with each @fj@ replaced by a projection of @p@
('groupProj'). Then it emits one binding @fj = proj_j (f1+..+fk)@ for each
member, so that later bindings refer to @fj@ as an ordinary variable, and the
driver compares the kernel type of each projection with the GHC type of
@fj@.
-}

{- | The state of the importer: the index of each datatype met so far, and
the declaration and constructor names at each index.
-}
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

-- | Fail with a message.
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

-- | Pretty-print a GHC value for a message.
pp :: (Outputable a) => a -> String
pp = showSDocUnsafe . ppr

-- | A kernel natural number.
nat :: Int -> Nat
nat = fromIntegral

{- | The signature index of a datatype. A new datatype gets the next index,
and its declaration is translated at once. When the declaration is outside
the subset, the caller fails, and 'tryM' removes the new index again.
-}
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
    unless (all (isLiftedTypeKind . tyVarKind) (tyConTyVars tc)) $
        failM ("parameter of a kind other than Type: " ++ pp tc)
    unless (all (\dc -> isVanillaDataCon dc && null (dataConRepArgBinders dc)) (tyConDataCons tc)) $
        failM ("GADT, existential, or retained constructor: " ++ pp tc)

{- | Translate a type. The list holds the type variables in scope; index 0 is
the most recent one.
-}
trTy :: [TyVar] -> GHC.Type -> M Ty
trTy env t
    | Just v <- getTyVar_maybe t = case elemIndex v env of
        Just i -> pure (TVar (nat i))
        Nothing -> failM ("free type variable: " ++ pp v)
    | Just (af, _, _, a, r) <- splitFunTy_maybe t = do
        unless (af == FTF_T_T) $ failM ("constraint arrow: " ++ pp t)
        TArr <$> trTy env a <*> trTy env r
    | Just (_, v, body) <- splitForAllTyVar_maybe t = do
        unless (isLiftedTypeKind (tyVarKind v)) $ failM ("forall over a kind other than Type: " ++ pp t)
        TAll <$> trTy (v : env) body
    | Just (tc, args) <- splitTyConApp_maybe t = do
        supportedTyCon tc
        d <- tyConIndex tc
        TCon (nat d) <$> mapM (trTy env) args
    | otherwise = failM ("unsupported type: " ++ pp t)

-- | Translate the declaration of a datatype. Parameter @j@ is @TVar j@.
trDecl :: TyCon -> M Decl
trDecl tc = do
    cons <- forM (tyConDataCons tc) $ \dc ->
        mapM (trTy (dataConUnivTyVars dc) . scaledThing) (dataConOrigArgTys dc)
    pure (MkDecl (nat (length (tyConTyVars tc))) cons)

-- | Add a declaration that does not come from a GHC datatype.
newDecl :: Decl -> [String] -> M Int
newDecl decl names = M $ \s ->
    let i = stNext s
     in Right (i, s{stDecls = Map.insert i (decl, names) (stDecls s), stNext = i + 1})

-- | The signature and the constructor names, in index order.
trSig :: M (Sig, [[String]])
trSig = M (\s -> Right (unzip (Map.elems (stDecls s)), s))

{- | The term variables in scope. 'Nothing' is a variable that the source
cannot mention (a field of an expanded @DEFAULT@ alternative).
-}
type TermEnv = [Entry]

{- | An entry of the term environment: a variable ('Nothing' for one that the
source cannot mention), or the fixed-point variable of a mutually recursive
group with the binders and types of its members, and the index of its
datatype. See Note [Mutually recursive groups].
-}
data Entry
    = EntVar (Maybe Id)
    | EntGroup [(Id, Ty)]

-- | The translation of a variable: an index, or a projection from a group.
lookupVar :: Id -> TermEnv -> Maybe Expr
lookupVar v = go 0
  where
    go _ [] = Nothing
    go i (EntVar (Just w) : rest)
        | w == v = Just (EVar (nat i))
        | otherwise = go (i + 1) rest
    go i (EntVar Nothing : rest) = go (i + 1) rest
    go i (EntGroup members : rest) = case elemIndex v (map fst members) of
        Just j -> Just (groupProj i (map snd members) j)
        Nothing -> go (i + 1) rest

{- | Member @j@ of the group value at index @i@: a case with one alternative
that returns field @j@.
-}
groupProj :: Int -> [Ty] -> Int -> Expr
groupProj i tys j =
    ECase (EVar (nat i)) (tys !! j) [foldr ELam (EVar (nat (length tys - 1 - j))) tys]

-- | Translate an expression.
trExpr :: [TyVar] -> TermEnv -> Core.CoreExpr -> M Expr
trExpr tys tms expr = case expr of
    Core.Var v
        | Just e <- lookupVar v tms -> pure e
        | Just dc <- isDataConWorkId_maybe v -> trConApp tys dc [] []
        | otherwise -> failM ("free or imported variable: " ++ pp v)
    Core.App{} -> trApp tys tms expr
    Core.Lam b body
        | isTyVar b -> do
            unless (isLiftedTypeKind (tyVarKind b)) $ failM ("type lambda over a kind other than Type: " ++ pp b)
            ETLam <$> trExpr (b : tys) tms body
        | otherwise -> ELam <$> trTy tys (idType b) <*> trExpr tys (EntVar (Just b) : tms) body
    Core.Let (Core.NonRec b rhs) body ->
        ELet <$> trTy tys (idType b) <*> trExpr tys tms rhs <*> trExpr tys (EntVar (Just b) : tms) body
    Core.Let (Core.Rec [(b, rhs)]) body -> do
        a <- trTy tys (idType b)
        rhs' <- trExpr tys (EntVar (Just b) : tms) rhs
        ELet a (EFix a rhs') <$> trExpr tys (EntVar (Just b) : tms) body
    Core.Let (Core.Rec _) _ -> failM "mutually recursive let"
    Core.Case scrut b resTy alts -> trCase tys tms scrut b resTy alts
    Core.Tick _ e -> trExpr tys tms e
    Core.Lit l -> failM ("literal: " ++ pp l)
    Core.Cast _ co -> failM ("cast: " ++ pp co)
    Core.Type t -> failM ("type in expression position: " ++ pp t)
    Core.Coercion co -> failM ("coercion: " ++ pp co)
    Core.Pack{} -> failM ("existential pack: " ++ pp expr)
    Core.Unpack{} -> failM ("existential unpack: " ++ pp expr)

-- | Translate an application spine.
trApp :: [TyVar] -> TermEnv -> Core.CoreExpr -> M Expr
trApp tys tms expr = case Core.collectArgs expr of
    (Core.Var v, args)
        | Nothing <- lookupVar v tms
        , Just dc <- isDataConWorkId_maybe v -> do
            let (tyArgs, valArgs) = span isTypeArg args
            ts <- mapM typeArg tyArgs
            es <- mapM (trExpr tys tms) valArgs
            trConApp tys dc ts es
    (f, args) -> do
        f' <- trExpr tys tms f
        foldlM' f' args
  where
    isTypeArg (Core.Type _) = True
    isTypeArg _ = False
    typeArg (Core.Type t) = pure t
    typeArg _ = failM "expected a type argument"
    foldlM' acc [] = pure acc
    foldlM' acc (Core.Type t : rest) = do
        t' <- trTy tys t
        foldlM' (ETApp acc t') rest
    foldlM' acc (a : rest) = do
        a' <- trExpr tys tms a
        foldlM' (EApp acc a') rest

{- | Translate a constructor application. A partial application becomes a
lambda for each missing field.
-}
trConApp :: [TyVar] -> DataCon -> [GHC.Type] -> [Expr] -> M Expr
trConApp tys dc tyArgs es = do
    let tc = dataConTyCon dc
    supportedTyCon tc
    d <- tyConIndex tc
    unless (length tyArgs == length (dataConUnivTyVars dc)) $
        failM ("constructor without all type arguments: " ++ pp dc)
    ts <- mapM (trTy tys) tyArgs
    fields <- mapM (trTy tys . scaledThing) (dataConInstOrigArgTys dc tyArgs)
    let missing = drop (length es) fields
        m = length missing
        shifted = map (\e -> iterate (shiftE 0) e !! m) es
        vars = [EVar (nat j) | j <- reverse [0 .. m - 1]]
        con = ECon (nat d) (nat (dataConTag dc - 1)) ts (shifted ++ vars)
    when (length es > length fields) $ failM ("constructor with too many arguments: " ++ pp dc)
    pure (foldr ELam con missing)

-- | Translate a case expression. See Note [The Core subset of the importer].
trCase :: [TyVar] -> TermEnv -> Core.CoreExpr -> Id -> GHC.Type -> [Core.CoreAlt] -> M Expr
trCase tys tms scrut b resTy alts = do
    (tc, tyArgs) <- case splitTyConApp_maybe (idType b) of
        Just r -> pure r
        Nothing -> failM ("case on a non-datatype: " ++ pp (idType b))
    supportedTyCon tc
    bTy <- trTy tys (idType b)
    scrut' <- trExpr tys tms scrut
    r <- trTy tys resTy
    let inner = EntVar (Just b) : tms
        dflt = [rhs | Core.Alt Core.DEFAULT _ rhs <- alts]
    alts' <- forM (tyConDataCons tc) $ \dc -> do
        fieldTys <- mapM (trTy tys . scaledThing) (dataConInstOrigArgTys dc tyArgs)
        case find (isAltFor dc) alts of
            Just (Core.Alt _ bs rhs) -> do
                when (any isTyVar bs) $ failM ("type binder in an alternative: " ++ pp dc)
                body <- trExpr tys (reverse (map (EntVar . Just) bs) ++ inner) rhs
                pure (foldr ELam body fieldTys)
            Nothing -> case dflt of
                [rhs] -> do
                    body <- trExpr tys (replicate (length fieldTys) (EntVar Nothing) ++ inner) rhs
                    pure (foldr ELam body fieldTys)
                _ -> failM ("no alternative for " ++ pp dc)
    pure (ELet bTy scrut' (ECase (EVar 0) r alts'))
  where
    isAltFor dc (Core.Alt (Core.DataAlt dc') _ _) = dc == dc'
    isAltFor _ _ = False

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
the binders before it whose types are in the subset. A recursive group
with one binding becomes a fixed point.
-}
importBinds :: [Core.CoreBind] -> Either String Imported
importBinds binds = case m (St Map.empty Map.empty 0) of
    Left err -> Left err
    Right ((bs, (sig, names)), _) -> Right (Imported sig names bs)
  where
    M m = do
        bs <- go [] binds
        sn <- trSig
        pure (bs, sn)
    go _ [] = pure []
    go env (Core.NonRec v rhs : rest) = do
        ty <- tryM (trTy [] (idType v))
        e <- tryM (trExpr [] env rhs)
        (Binding (getOccString v) ty e :) <$> go (push v ty env) rest
    go env (Core.Rec [(v, rhs)] : rest) = do
        ty <- tryM (trTy [] (idType v))
        let env' = push v ty env
        e <- case ty of
            Left err -> pure (Left err)
            Right a -> tryM (EFix a <$> trExpr [] env' rhs)
        (Binding (getOccString v) ty e :) <$> go env' rest
    go env (Core.Rec pairs : rest) = do
        let vs = map fst pairs
        tys <- mapM (tryM . trTy [] . idType) vs
        case sequence tys of
            Left err -> do
                let here = [Binding (getOccString v) ty (Left err) | (v, ty) <- zip vs tys]
                    env' = foldl (\acc (v, ty) -> push v ty acc) env (zip vs tys)
                (here ++) <$> go env' rest
            Right tys' -> do
                let members = zip vs tys'
                    groupName = intercalate "+" (map getOccString vs)
                groupRes <- tryM $ do
                    d <- newDecl (MkDecl 0 [tys']) ["group"]
                    let groupTy = TCon (nat d) []
                    rhss <- mapM (trExpr [] (EntGroup members : env) . snd) pairs
                    pure (groupTy, EFix groupTy (ECon (nat d) 0 [] rhss))
                case groupRes of
                    Left err -> do
                        let here = [Binding (getOccString v) (Right ty) (Left ("member of the group " ++ groupName)) | (v, ty) <- members]
                            env' = foldl (\acc v -> EntVar (Just v) : acc) env vs
                        ((Binding groupName (Left err) (Left err) : here) ++) <$> go env' rest
                    Right (groupTy, groupE) -> do
                        let projs =
                                [ Binding (getOccString v) (Right ty) (Right (groupProj j tys' j))
                                | (j, (v, ty)) <- zip [0 ..] members
                                ]
                            env' = foldl (\acc v -> EntVar (Just v) : acc) (EntVar Nothing : env) vs
                        ((Binding groupName (Right groupTy) (Right groupE) : projs) ++) <$> go env' rest
    -- A binder enters the scope of later bindings only when its type is in
    -- the subset, so that the kernel context has a type for each entry.
    push v (Right _) env = EntVar (Just v) : env
    push _ (Left _) env = env
