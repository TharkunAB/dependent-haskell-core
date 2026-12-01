{- | Translate the Core of a @-XDependentTypes@ module into the syntax of the
second kernel.

See Note [The dependent Core subset of the importer].
-}
module DHCore.DepImport (
    Imported (..),
    Binding (..),
    importBinds,
) where

import Control.Monad (forM, unless, when, zipWithM)
import DHCore.Dep.Sig (envTysFrom, galtTy, slotOrder)
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), RArg (..), RCo (..), SlotTag (..), Ty (..), reflect, shiftCo, shiftE, shiftTy)
import DHCore.Dep.Typing (Con (..), Decl (..), Eqn (..), Sig, Slot (..))
import DHCore.DepStep (stepExpr)
import Data.List (find, findIndex, stripPrefix)
import qualified Data.Map.Strict as Map
import Data.Nat.Dependent (Nat)
import qualified GHC.Core as Core
import GHC.Core.Coercion (coVarTypes, coercionKind, coercionRole, isReflCo, isReflMCo)
import GHC.Core.Coercion.Axiom (CoAxiom (co_ax_tc), CoAxiomRule (UnbranchedAxiom))
import GHC.Core.DataCon (ConTeleBndr (..), DataCon, EqSpec, dataConFullSig, dataConInstOrigArgTys_maybe, dataConName, dataConOrigArgTys, dataConRepArgBinders, dataConTag, dataConTeleBndrs, dataConTyCon, dataConUnivTyVars, dataConUserTyVars, eqSpecTyVar, eqSpecType, isVanillaDataCon)
import GHC.Core.FVs (exprsFreeVars)
import GHC.Core.Predicate (getEqPredTys_maybe)
import GHC.Core.TyCo.FVs (tyCoVarsOfType)
import qualified GHC.Core.TyCo.Rep as R
import qualified GHC.Core.TyCo.Subst as TySubst
import GHC.Core.TyCon (TyCon, isAlgTyCon, isClassTyCon, isNewTyCon, isPromotedDataCon_maybe, tyConDataCons, tyConName, tyConRoles, tyConTyVars)
import GHC.Core.Type (coreView, isLiftedTypeKind, newTyConInstRhs, splitTyConApp_maybe, typeKind)
import GHC.Core.Utils (exprType)
import GHC.Data.Pair (Pair (..))
import GHC.Types.Id (Id, idType, isDataConWorkId_maybe, isDataConWrapId_maybe, sourceTableId_maybe)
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
    functions over a type of kind 'Type', visible or invisible; the kernel
    does not distinguish the two), 'R.TermVarTy', applications of algebraic
    datatypes and newtypes, and promoted constructors;
  * coercions: nominal coercions (reflexivity, symmetry, transitivity,
    coercion variables, 'R.SelCo' at nominal role, congruence through a
    datatype, newtype, promoted constructor, or a call of a function with a
    source table or a retained function variable, and source-table axioms
    with reflexive arguments) and representational coercions (reflexivity,
    symmetry, transitivity, 'R.SubCo', newtype axioms including eta-reduced
    axioms under 'R.AppCo', congruence under arrows, @forall@, 'R.DepFunCo'
    with reflexive domain, and type constructors at their GHC roles,
    including phantom 'R.UnivCo' at phantom parameters, plus arrow and
    universal decomposition);
  * expressions: the forms of the first importer, nominal casts ('ECast')
    and representational casts ('ECastR'), newtype constructors, coercion
    lambdas and applications, and retained matches. A retained match is a
    @case@ whose alternatives bind a trailing coercion variable
    @scrut ~# C fields@ (Note [Branch-Local Refinement Coercions] in
    docs/dependent-haskell/CORE.md of the fork).

A lambda binder is retained ('ELamR') when GHC gives the lambda a
'R.DepFunTy' type, so the kernel type of a binding is the GHC type, without
a canonicalisation. As in Pico, a retained function binds a term of any
type of kind 'Type', and any expression of an index datatype can occur in
a type. An ordinary binder can occur in the types of its body (the kernel
checks that the type of the body does not mention it). The scrutinee of a
retained match can be any expression of an index datatype. The call of a
function @f@ of the module in a type (the source-table family @T:f@, or
'R.TermAppTy') becomes the type form ('reflect') of the call. A retained
match gets the type form of its scrutinee as its index, and the reflexive
coercion. A retained variable used directly as an index still needs an
index datatype: the kernel rejects any other use ('KTm', 'KVarR'). A
'R.DepFunCo' with a non-reflexive domain coercion, other type families,
type classes, a type variable of kind 'Type' in a call, and non-phantom
'R.UnivCo' coercions are outside the subset. An erased type variable can
occur in an expression in a type: the kernel checks such an expression in
@Rel(Γ)@ (Note [Relevance in types] in "DHCore.Dep.Typing").
-}

{- Note [Functions with source tables]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The fork gives a top-level function @f@ that it certifies a source-table
family @T:f@ with an axiom @D:T:f@ ('sourceTableId_maybe'). Eisenberg's
thesis, section 8.1.2, supports type families "via compilation into those
more primitive forms" (lambda and case), and Pico has no axioms (section
8.1.3). So the importer does not use the family or its equations. Each
reference to @f@, in an expression or as @T:f@ in a type, becomes the
definition of @f@: its right-hand side, under 'EFix' when @f@ is recursive,
translated in the scope of the reference ('inlineDef'). The binder of @f@
is 'BDef' in the scope, so that the de Bruijn indices of the kernel context
stay the same.

The term and the type references of @f@ translate the same way, so the type
form of a call in an expression is the translation of the family
application in its GHC type. A recursive reference inside the definition is
the 'EFix' binder, and the fix step replaces it with the same 'EFix', so the
reduct of a call has the same calls as the right-hand side of an equation
(Note [Axioms as reductions]).

A group of mutually recursive functions is outside the subset.
-}

{- Note [Axioms as reductions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An instance @D:T:f[i] <ts>@ of an axiom relates two types of the kernel,
the translations of the two sides of its kind. The importer finds a common
reduct of the two types ('joinTys'): it steps the expressions of 'TTm' at
the positions of the congruences ('stepTy', with the step of the kernel
'stepExpr'), at most 'fuel' steps from each side. The coercion is the chain
of 'CoStep' coercions from one side, then the symmetric chain from the
other side. The kernel checks each step, so the importer and the fork are
not trusted: the kernel derives each equation that the program uses from
the definition of the function. When no common reduct is found within the
fuel, or an argument of the axiom is not reflexive, the binding is outside
the subset.

The step needs the signature only for the datatypes that occur in the
expression. The importer registers a datatype before it translates an
expression that mentions it, so the signature so far ('currentSig') is
enough.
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
data Bnd = BVar Var | BRet Id | BAnon | BDef Id Core.CoreExpr Bool

-- | The de Bruijn index of a binder.
indexOf :: Var -> [Bnd] -> Maybe Int
indexOf v = findIndex is
  where
    is (BVar w) = w == v
    is (BRet w) = w == v
    is (BDef w _ _) = w == v
    is BAnon = False

{- | The binder of a variable, the first in scope. See Note [Functions with
source tables].
-}
bndOf :: Var -> [Bnd] -> Maybe (Int, Bnd)
bndOf v env = do
    i <- indexOf v env
    pure (i, env !! i)

{- | A reference to a variable: its de Bruijn index, or the definition of a
function with a source table. See Note [Functions with source tables].
-}
varRef :: [Bnd] -> Var -> M Expr
varRef env v = case bndOf v env of
    Just (_, BDef f rhs isRec) -> inlineDef env f rhs isRec
    Just (i, _) -> pure (EVar (nat i))
    Nothing -> failM ("free or imported variable: " ++ pp v)

-- | The definition of a function with a source table, in the scope of its use.
inlineDef :: [Bnd] -> Id -> Core.CoreExpr -> Bool -> M Expr
inlineDef env f rhs isRec
    | isRec = do
        a <- trTy env (idType f)
        EFix a <$> trExpr (BVar f : env) rhs
    | otherwise = trExpr env rhs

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

-- | Check that a datatype or newtype is in the subset.
supportedTyCon :: TyCon -> M ()
supportedTyCon tc = do
    unless (isAlgTyCon tc) $ failM ("not an algebraic datatype: " ++ pp tc)
    when (isClassTyCon tc) $ failM ("type class: " ++ pp tc)

-- | Check that a type constructor is an algebraic datatype (not a newtype).
supportedAlgTyCon :: TyCon -> M ()
supportedAlgTyCon tc = do
    supportedTyCon tc
    when (isNewTyCon tc) $ failM ("newtype where an algebraic datatype is required: " ++ pp tc)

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
    R.FunTy af _ _ a r
        | af == R.FTF_T_T -> TArr <$> trTy env a <*> trTy env r
        | af == R.FTF_C_T
        , Just (l, rt) <- eqSides a ->
            TCoArr <$> trTy env l <*> trTy env rt <*> trTy (BAnon : env) r
        | otherwise -> failM ("constraint arrow: " ++ pp t)
    R.DepFunTy _ b body ->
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
            supportedAlgTyCon dtc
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

{- | The sides of a nominal equality predicate: the primitive equality
('getEqPredTys_maybe'), or a boxed equality @(~)@ or @(~~)@, whose last
two arguments are its sides.
-}
eqSides :: R.Type -> Maybe (R.Type, R.Type)
eqSides t = case getEqPredTys_maybe t of
    Just (R.Nominal, l, r) -> Just (l, r)
    _ -> case splitTyConApp_maybe t of
        Just (tc, args)
            | getOccString (tyConName tc) == "~" || getOccString (tyConName tc) == "~~"
            , l : r : [] <- drop (length args - 2) args ->
                Just (l, r)
        _ -> Nothing

sourceFun :: [Bnd] -> TyCon -> Maybe Var
sourceFun env tc = do
    name <- stripPrefix "T:" (getOccString (tyConName tc))
    let named (BVar v) | getOccString v == name = Just v
        named (BDef v _ _) | getOccString v == name = Just v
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
callTy env t = reflect <$> tyExpr env t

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
            f' <- varRef env f
            foldl EApp f' <$> mapM (tyExpr env) args
        | Just dc <- isPromotedDataCon_maybe tc
        , null (dataConUnivTyVars dc)
        , isVanillaDataCon dc -> do
            d <- tyConIndex (dataConTyCon dc)
            ECon (nat d) (nat (dataConTag dc - 1)) [] (map (const TagTm) args) [] [] <$> mapM (tyExpr env) args
    _ -> failM ("unsupported term in a type: " ++ pp t)
  where
    var v
        | isTyVar v = do
            k <- trKind (tyVarKind v)
            when (k == KType) $ failM ("a type variable of kind Type in a call: " ++ pp v)
            varRef env v
        | otherwise = varRef env v

-- | Translate the declaration of a datatype or newtype. Parameter @j@ is @TVar j@.
trDecl :: TyCon -> M Decl
trDecl tc = do
    supportedTyCon tc
    let tvs = tyConTyVars tc
    ks <- mapM (trKind . tyVarKind) tvs
    if isNewTyCon tc
        then do
            let repTy = newTyConInstRhs tc (map R.TyVarTy tvs)
            rep <- trTy (map BVar tvs) repTy
            when (hasTmTy rep) $ failM ("newtype representation contains a type-level expression: " ++ pp tc)
            pure (MkNewDecl ks rep)
        else do
            cons <- forM (tyConDataCons tc) trCon
            pure (MkDecl ks cons)

-- | Whether a kernel type contains a 'TTm' node.
hasTmTy :: Ty -> Bool
hasTmTy t = case t of
    TVar _ -> False
    TArr a b -> hasTmTy a || hasTmTy b
    TAll _ b -> hasTmTy b
    TPi a b -> hasTmTy a || hasTmTy b
    TCoArr t1 t2 b -> hasTmTy t1 || hasTmTy t2 || hasTmTy b
    TCon _ ts -> any hasTmTy ts
    TPro _ _ ts -> any hasTmTy ts
    TTm _ -> True

{- | Translate a constructor to its telescope (Note [Constructor
telescopes] in "DHCore.Dep.Sig"). An ordinary constructor gives the
grouped slots of 'dataConFullSig': existentials, equations, fields. A
retained constructor (flip 6/7: retained field binders in
'dataConRepArgBinders', telescope binders in 'dataConTeleBndrs') gives
any leading existentials, then its fields and telescope binders
(existential type variables and nominal equalities) in source order,
with the result equations last; a retained field is an 'SRField' slot,
and the existentials and retained fields before a slot are in the scope
of its type.
-}
trCon :: DataCon -> M Con
trCon dc = MkCon <$> trSlots dc

-- | The telescope slots of a constructor. See 'trCon'.
trSlots :: DataCon -> M [Slot]
trSlots dc = do
    let (univ, exs, eqSpec, theta, args, _) = dataConFullSig dc
    unless (null theta) $ failM ("constructor with a constraint: " ++ pp dc)
    when (any isCoVar exs) $ failM ("constructor with a coercion field: " ++ pp dc)
    if retainedTele dc
        then trTeleSlots dc univ exs eqSpec args
        else do
            let env = map BVar (univ ++ exs)
            xks <- mapM (trKind . tyVarKind) exs
            eqs <- mapM (trEqSpec dc env) eqSpec
            fs <- mapM (trTy env . R.scaledThing) args
            pure (map SEx xks ++ map SEq eqs ++ map SField fs)

-- | Whether a constructor has retained fields or telescope binders.
retainedTele :: DataCon -> Bool
retainedTele dc = not (null (dataConTeleBndrs dc)) || any (/= Nothing) (dataConRepArgBinders dc)

-- | One result equation of a constructor, at an index kind.
trEqSpec :: DataCon -> [Bnd] -> EqSpec -> M Eqn
trEqSpec dc env eq = do
    k <- trKind (tyVarKind (eqSpecTyVar eq))
    when (k == KType) $ failM ("equation at kind Type in a constructor: " ++ pp dc)
    MkEqn <$> trTy env (R.TyVarTy (eqSpecTyVar eq)) <*> trTy env (eqSpecType eq)

{- | The slots of a retained constructor: any leading existentials, then
its fields in order (a retained field as 'SRField'), with each telescope
binder (an existential type variable or a nominal equality) after the
fields before it, and the result equations last. The scope of a slot
type is the parameters, the existentials and the retained fields before
it.
-}
trTeleSlots :: DataCon -> [Var] -> [Var] -> [EqSpec] -> [R.Scaled R.Type] -> M [Slot]
trTeleSlots dc univ exs eqSpec args = do
    let rbs = dataConRepArgBinders dc
    unless (length rbs == length args) $ failM ("retained field binders do not match the fields: " ++ pp dc)
    leadEx <- mapM (trKind . tyVarKind) exs
    rest <- go (map BVar (univ ++ exs)) 0 (zip rbs args) (dataConTeleBndrs dc)
    pure (map SEx leadEx ++ rest)
  where
    go env i fields tele = do
        (eslots, env1, tele') <- teleAt env i tele
        case fields of
            [] -> (eslots ++) <$> mapM (fmap SEq . trEqSpec dc env1) eqSpec
            (mb, a) : rest -> do
                f <- trTy env1 (R.scaledThing a)
                (slot, env2) <- case mb of
                    Nothing -> pure (SField f, env1)
                    Just b -> case f of
                        TCon _ [] -> pure (SRField f, env1 ++ [BRet b])
                        _ -> failM ("retained field of a type that is not an index datatype: " ++ pp dc)
                slots <- go env2 (i + 1) rest tele'
                pure (eslots ++ slot : slots)
    teleAt env i (b : bs)
        | ctb_after b <= i = do
            (s, env') <- teleSlot env b
            (ss, env'', bs') <- teleAt env' i bs
            pure (s : ss, env'', bs')
        | otherwise = pure ([], env, b : bs)
    teleAt env _ [] = pure ([], env, [])
    teleSlot env b
        | isTyVar (ctb_var b) = do
            k <- trKind (tyVarKind (ctb_var b))
            pure (SEx k, env ++ [BVar (ctb_var b)])
        | otherwise = case getEqPredTys_maybe (varType (ctb_var b)) of
            Just (R.Nominal, l, r) -> do
                k <- trKind (typeKind l)
                when (k == KType) $ failM ("equation at kind Type in a constructor: " ++ pp dc)
                eq <- MkEqn <$> trTy env l <*> trTy env r
                pure (SEq eq, env)
            _ -> failM ("telescope binder that is not a type variable or a nominal equality: " ++ pp dc)

-- | Translate a nominal coercion.
trCo :: [Bnd] -> R.Coercion -> M Co
trCo env co = case co of
    R.Refl t -> CoRefl <$> trTy env t
    R.GRefl R.Nominal t R.MRefl -> CoRefl <$> trTy env t
    R.SymCo c -> CoSym <$> trCo env c
    R.TransCo c1 c2 -> CoTrans <$> trCo env c1 <*> trCo env c2
    R.SelCo (R.SelTyCon k R.Nominal) c -> CoNth (nat k) <$> trCo env c
    R.CoVarCo cv -> case indexOf cv env of
        Just i -> pure (CoVar (nat i))
        Nothing -> failM ("free coercion variable: " ++ pp cv)
    -- The kernel has one retained function type, without a visibility.
    -- A DepFunCo whose two ends translate to the same kernel type (a
    -- change of visibility, with no change under the binder) is the
    -- reflexive coercion; any other nominal DepFunCo is outside the subset.
    R.DepFunCo{} -> do
        let Pair l r = coercionKind co
        u1 <- trTy env l
        u2 <- trTy env r
        if u1 == u2
            then pure (CoRefl u1)
            else failM ("a nominal DepFunCo with a change under its binder: " ++ pp co)
    R.AxiomCo _ cos
        | all isReflCo cos -> do
            let Pair l r = coercionKind co
            t1 <- trTy env l
            t2 <- trTy env r
            sig <- currentSig
            case joinTys sig t1 t2 of
                Just c -> pure c
                Nothing -> failM ("no reduction for the axiom: " ++ pp co)
        | otherwise -> failM ("an axiom with a non-reflexive argument: " ++ pp co)
    R.TyConAppCo R.Nominal tc cos
        | Just f <- sourceFun env tc ->
            if isReflCo co
                then CoRefl <$> trTy env (let Pair l _ = coercionKind co in l)
                else
                    if any isReflTypeArg cos
                        then failM ("a reflexive Type-kinded argument of a function coercion: " ++ pp co)
                        else CoCall <$> varRef env f <*> mapM (trCo env) cos
    R.TermAppCo f c ->
        if isReflCo co
            then CoRefl <$> trTy env (let Pair l _ = coercionKind co in l)
            else trTermAppCo env co (Left f) [c]
    R.AppCo c1 c2
        | Just (hd, args) <- collectTermAppCo c1 [c2] ->
            if isReflCo co
                then CoRefl <$> trTy env (let Pair l _ = coercionKind co in l)
                else trTermAppCo env co hd args
    R.TyConAppCo R.Nominal tc cos
        | Just dc <- isPromotedDataCon_maybe tc -> do
            let dtc = dataConTyCon dc
            supportedAlgTyCon dtc
            d <- tyConIndex dtc
            CoPro (nat d) (nat (dataConTag dc - 1)) <$> mapM (trCo env) cos
        | otherwise -> do
            supportedTyCon tc
            d <- tyConIndex tc
            CoCon (nat d) <$> mapM (trCo env) cos
    _ -> failM ("unsupported nominal coercion: " ++ pp co)

-- | Translate a representational coercion (or lift a nominal coercion via 'RCoSub').
trRCo :: [Bnd] -> R.Coercion -> M RCo
trRCo env co
    | coercionRole co == R.Nominal = RCoSub <$> trCo env co
trRCo env co = case co of
    R.Refl t -> RCoRefl <$> trTy env t
    R.GRefl R.Representational t R.MRefl -> RCoRefl <$> trTy env t
    R.SubCo c -> RCoSub <$> trCo env c
    R.SymCo c -> RCoSym <$> trRCo env c
    R.TransCo c1 c2 -> RCoTrans <$> trRCo env c1 <*> trRCo env c2
    R.FunCo R.Representational R.FTF_T_T R.FTF_T_T ma mult cArg cRes
        | isReflCo ma && isReflCo mult -> RCoArr <$> trRCo env cArg <*> trRCo env cRes
    R.ForAllCo tv _ _ ma kindCo bodyCo
        | not (isCoVar tv) && isReflCo ma && isReflMCo kindCo -> do
            k <- trKind (tyVarKind tv)
            RCoAll k <$> trRCo (BVar tv : env) bodyCo
    R.DepFunCo _ _ b domMCo bodyCo -> do
        let Pair l r = coercionKind co
        u1 <- trTy env l
        u2 <- trTy env r
        if u1 == u2
            then pure (RCoRefl u1)
            else
                if isReflMCo domMCo
                    then RCoPi <$> trTy env (idType b) <*> trRCo (BRet b : env) bodyCo
                    else failM ("a DepFunCo with a non-reflexive domain coercion: " ++ pp co)
    R.TyConAppCo R.Representational tc cos
        | Nothing <- isPromotedDataCon_maybe tc -> do
            supportedTyCon tc
            d <- tyConIndex tc
            let roles = tyConRoles tc
            unless (length roles == length cos) $ failM ("tycon role arity mismatch: " ++ pp co)
            RCoCon (nat d) <$> zipWithM (trRArg env) roles cos
    R.AxiomCo (UnbranchedAxiom ax) cos
        | let tc = co_ax_tc ax
        , isNewTyCon tc ->
            trNewAx env co False tc cos
    R.AppCo c1 c2 -> case c1 of
        R.TransCo a b -> do
            let Pair l _ = coercionKind c2
            trRCo env (R.TransCo (R.AppCo a (R.Refl l)) (R.AppCo b c2))
        R.SymCo c -> RCoSym <$> trRCo env (R.AppCo c (R.SymCo c2))
        _ -> case collectNewAx co of
            Just (isSym, tc, args) -> trNewAx env co isSym tc args
            Nothing
                | isReflCo co -> RCoRefl <$> trTy env (let Pair l _ = coercionKind co in l)
                | otherwise -> failM ("unsupported representational coercion: " ++ pp co)
    R.InstCo c argCo
        | isReflCo argCo -> do
            let Pair l _ = coercionKind argCo
            RCoInst <$> trRCo env c <*> trTy env l
    R.SelCo (R.SelFun R.SelArg) c -> RCoDom <$> trRCo env c
    R.SelCo (R.SelFun R.SelRes) c -> RCoCod <$> trRCo env c
    R.SelCo (R.SelTyCon k R.Nominal) c
        | coercionRole c == R.Nominal -> RCoSub . CoNth (nat k) <$> trCo env c
    _ -> failM ("unsupported representational coercion: " ++ pp co)

-- | Translate one argument coercion of a representational 'TyConAppCo' or newtype axiom at its GHC role.
trRArg :: [Bnd] -> R.Role -> R.Coercion -> M RArg
trRArg env role c = case role of
    R.Nominal -> RANom <$> trCo env c
    R.Representational -> RARep <$> trRCo env c
    R.Phantom -> do
        let Pair l r = coercionKind c
        RAPhant <$> trTy env l <*> trTy env r

-- | Collect an eta-reduced newtype axiom applied through 'R.AppCo' and 'R.SymCo'.
collectNewAx :: R.Coercion -> Maybe (Bool, TyCon, [R.Coercion])
collectNewAx = go False []
  where
    go sym acc (R.SymCo c) = go (not sym) (map R.SymCo acc) c
    go sym acc (R.AppCo c arg) = go sym (arg : acc) c
    go sym acc (R.AxiomCo (UnbranchedAxiom ax) cos)
        | let tc = co_ax_tc ax
        , isNewTyCon tc =
            Just (sym, tc, cos ++ acc)
    go _ _ _ = Nothing

-- | Translate a saturated newtype axiom application (possibly with non-reflexive arguments).
trNewAx :: [Bnd] -> R.Coercion -> Bool -> TyCon -> [R.Coercion] -> M RCo
trNewAx env whole isSym tc args = do
    supportedTyCon tc
    let roles = tyConRoles tc
    unless (length args == length (tyConTyVars tc) && length roles == length args) $
        failM ("unsaturated newtype axiom: " ++ pp whole)
    d <- tyConIndex tc
    rco <-
        if all isReflCo args
            then do
                ls <- mapM (trTy env . (\(Pair l _) -> l) . coercionKind) args
                pure (RCoNew (nat d) ls)
            else do
                rargs <- zipWithM (trRArg env) roles args
                rs <- mapM (trTy env . (\(Pair _ r) -> r) . coercionKind) args
                pure (RCoTrans (RCoCon (nat d) rargs) (RCoNew (nat d) rs))
    pure (if isSym then RCoSym rco else rco)

-- | Split a curried coercion over a 'R.TermAppCo' or a reflexive 'R.TermAppTy'.
collectTermAppCo :: R.Coercion -> [R.Coercion] -> Maybe (Either Id R.Type, [R.Coercion])
collectTermAppCo c acc = case c of
    R.TermAppCo f arg -> Just (Left f, arg : acc)
    R.AppCo c1 c2 -> collectTermAppCo c1 (c2 : acc)
    R.Refl t | isTermApp t -> Just (Right t, acc)
    R.GRefl _ t R.MRefl | isTermApp t -> Just (Right t, acc)
    _ -> Nothing

-- | Translate a 'R.TermAppCo' or curried 'R.AppCo' into 'CoCall'.
trTermAppCo :: [Bnd] -> R.Coercion -> Either Id R.Type -> [R.Coercion] -> M Co
trTermAppCo env whole hd args
    | any isReflTypeArg args = failM ("a reflexive Type-kinded argument of a function coercion: " ++ pp whole)
    | otherwise = do
        f <- either (varRef env) (tyExpr env) hd
        CoCall f <$> mapM (trCo env) args

-- | A reflexive coercion at kind @Type@: no kernel coercion argument form.
isReflTypeArg :: R.Coercion -> Bool
isReflTypeArg c = isReflCo c && isLiftedTypeKind (typeKind (let Pair l _ = coercionKind c in l))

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
        | Just _ <- indexOf v env -> varRef env v
        | Just dc <- isDataConWorkId_maybe v -> workerApp env dc [] []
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
        | isRetained b body ->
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
    Core.Cast e co -> case coercionRole co of
        R.Nominal -> ECast <$> trExpr env e <*> trCo env co
        R.Representational -> ECastR <$> trExpr env e <*> trRCo env co
        R.Phantom -> failM ("phantom cast on expression: " ++ pp co)
    Core.Lit l -> failM ("literal: " ++ pp l)
    Core.Type t -> failM ("type in expression position: " ++ pp t)
    Core.Coercion co -> failM ("coercion in expression position: " ++ pp co)
  where
    -- A retained match binds one coercion after the binders of the
    -- constructor (its existentials, equation coercions and fields).
    retainedAlt (Core.Alt (Core.DataAlt dc) bs _) =
        let (_, exs, eqSpec, _, args, _) = dataConFullSig dc
         in case reverse bs of
                co : _ -> isCoVar co && length bs == length exs + length eqSpec + length (dataConTeleBndrs dc) + length args + 1
                [] -> False
    retainedAlt _ = False

-- | Translate an application spine.
trApp :: [Bnd] -> Core.CoreExpr -> M Expr
trApp env expr = case Core.collectArgs expr of
    (Core.Var v, args)
        | Nothing <- indexOf v env
        , Just dc <- isDataConWorkId_maybe v -> do
            let (univ, exs, _, _, _, _) = dataConFullSig dc
                (tyArgs, rest) = splitAt (length univ + length exs) args
            ts <- mapM typeArg tyArgs
            workerApp env dc ts rest
        | Nothing <- indexOf v env
        , Just dc <- isDataConWrapId_maybe v -> do
            let (tyArgs, rest) = splitAt (length (dataConUserTyVars dc)) args
            ts <- mapM typeArg tyArgs
            wrapperApp env dc ts rest
    (f, args) -> do
        f' <- trExpr env f
        go f' f args
  where
    typeArg (Core.Type t) = pure t
    typeArg _ = failM "expected a type argument"
    go acc _ [] = pure acc
    go acc core (a : rest) = do
        acc' <- case a of
            Core.Type t -> ETApp acc <$> trTy env t
            Core.Coercion co -> ECoApp acc <$> trCo env co
            _ -> EApp acc <$> trExpr env a
        go acc' (Core.App core a) rest

{- | Translate an application of a constructor worker: the parameter types
and any leading existential types, then the arguments of the telescope in
its order (a type at an interleaved existential slot, a coercion at an
equation slot, a value at a field slot).
-}
workerApp :: [Bnd] -> DataCon -> [R.Type] -> [Core.CoreExpr] -> M Expr
workerApp env dc tyArgs args
    | isNewTyCon (dataConTyCon dc) = newtypeConApp env dc tyArgs args
    | otherwise = do
        let (univ, exs, _, _, _, _) = dataConFullSig dc
        unless (length tyArgs == length univ + length exs) $
            failM ("constructor without all type arguments: " ++ pp dc)
        slots <- trSlots dc
        (xsTele, kos, es) <- takeSlotArgs dc env slots (length exs) [] args
        unless (retainedTele dc || length kos == length [() | SEq _ <- slots]) $
            failM ("constructor without all equation coercions: " ++ pp dc)
        trConApp env dc tyArgs xsTele kos es

-- | Translate a newtype constructor application (saturated or partial) into 'ECastR' with 'RCoSym' 'RCoNew'.
newtypeConApp :: [Bnd] -> DataCon -> [R.Type] -> [Core.CoreExpr] -> M Expr
newtypeConApp env dc tyArgs args = do
    let tc = dataConTyCon dc
        tvs = tyConTyVars tc
    supportedTyCon tc
    d <- tyConIndex tc
    when (length tyArgs > length tvs) $ failM ("newtype constructor with too many type arguments: " ++ pp dc)
    let missingTvs = drop (length tyArgs) tvs
        nMissing = length missingTvs
        tyEnv = foldl (\e tv -> BVar tv : e) env missingTvs
    unless (null missingTvs || null args) $ failM ("newtype constructor with missing type arguments: " ++ pp dc)
    tsGiven <- mapM (trTy env) tyArgs
    let shifted :: Int -> Ty -> Ty
        shifted k x = iterate (shiftTy 0) x !! k
        tsShifted = map (shifted nMissing) tsGiven ++ [TVar (nat i) | i <- reverse [0 .. nMissing - 1]]
        allGhcTys = tyArgs ++ map R.TyVarTy missingTvs
    body <- case args of
        [a] -> do
            e <- trExpr env a
            pure (ECastR e (RCoSym (RCoNew (nat d) tsGiven)))
        [] -> do
            repTy <- trTy tyEnv (newTyConInstRhs tc allGhcTys)
            pure (ELam repTy (ECastR (EVar 0) (RCoSym (RCoNew (nat d) (map (shiftTy 0) tsShifted)))))
        _ -> failM ("newtype constructor with too many arguments: " ++ pp dc)
    foldr (\tv acc -> ETLam <$> trKind (tyVarKind tv) <*> acc) (pure body) missingTvs

{- | Consume the arguments of a constructor application in telescope
order. The integer argument is the number of leading existential slots
already supplied in @tyArgs@. The coercion list holds the coercions that
the caller supplies from the signature (the result equations of a
wrapper); they fill the last equation slots. Consumption stops when no
arguments remain, for a partial application.
-}
takeSlotArgs :: DataCon -> [Bnd] -> [Slot] -> Int -> [Co] -> [Core.CoreExpr] -> M ([Ty], [Co], [Expr])
takeSlotArgs dc env slots nLeadEx synth = go 0 0 slots
  where
    totalEq = length [() | SEq _ <- slots]
    synthFrom = totalEq - length synth
    go _ _ [] [] = pure ([], [], [])
    go _ _ [] _ = failM ("constructor with too many arguments: " ++ pp dc)
    go ix ie (SEx _ : ss) as
        | ix < nLeadEx = go (ix + 1) ie ss as
        | otherwise = case as of
            Core.Type t : as' -> do
                x <- trTy env t
                (xs, kos, es) <- go (ix + 1) ie ss as'
                pure (x : xs, kos, es)
            [] -> pure ([], [], [])
            _ -> failM ("expected a type argument in constructor telescope: " ++ pp dc)
    go ix ie (SEq _ : ss) as
        | ie >= synthFrom = do
            (xs, kos, es) <- go ix (ie + 1) ss as
            pure (xs, synth !! (ie - synthFrom) : kos, es)
        | otherwise = case as of
            Core.Coercion co : as' -> do
                ko <- trCo env co
                (xs, kos, es) <- go ix (ie + 1) ss as'
                pure (xs, ko : kos, es)
            [] -> pure ([], [], [])
            _ -> failM ("expected a coercion argument in constructor telescope: " ++ pp dc)
    go ix ie (_ : ss) as = case as of
        [] -> pure ([], [], [])
        Core.Type _ : _ -> failM ("unexpected type argument in constructor telescope: " ++ pp dc)
        Core.Coercion _ : _ -> failM ("unexpected coercion argument in constructor telescope: " ++ pp dc)
        a : as' -> do
            e <- trExpr env a
            (xs, kos, es) <- go ix ie ss as'
            pure (xs, kos, e : es)

{- | Translate an application of a constructor wrapper (@$WVCons@). It takes
the type variables of the source signature. The worker gets the parameter
types from the equation spec, and a reflexive coercion for each equation.
-}
wrapperApp :: [Bnd] -> DataCon -> [R.Type] -> [Core.CoreExpr] -> M Expr
wrapperApp env dc tyArgs args
    | isNewTyCon (dataConTyCon dc) = newtypeConApp env dc tyArgs args
    | otherwise = do
        let (univ, exs, eqSpec, _, _, _) = dataConFullSig dc
            user = dataConUserTyVars dc
        unless (length tyArgs == length user) $
            failM ("constructor wrapper without all type arguments: " ++ pp dc)
        let subst = TySubst.zipTvSubst user tyArgs
            param tv = case find ((== tv) . eqSpecTyVar) eqSpec of
                Just eq -> TySubst.substTy subst (eqSpecType eq)
                Nothing -> TySubst.substTy subst (R.TyVarTy tv)
            workerTys = map param univ ++ map (TySubst.substTy subst . R.TyVarTy) exs
        eqKos <- mapM (fmap CoRefl . trTy env . TySubst.substTy subst . eqSpecType) eqSpec
        slots <- trSlots dc
        (xsTele, kos, es) <- takeSlotArgs dc env slots (length exs) eqKos args
        unless (retainedTele dc || length kos == length [() | SEq _ <- slots]) $
            failM ("constructor wrapper without all arguments: " ++ pp dc)
        trConApp env dc workerTys xsTele kos es

{- | Translate a constructor application, with the parameter types and the
existential types. A partial application of an ordinary constructor
becomes a lambda for each missing field, at its flat instantiated field
types ('dataConInstOrigArgTys_maybe'). An application of a retained
constructor becomes a telescope of lambdas over its remaining slots
('teleLams'), for a partial application too: its later field types
mention the retained fields, so it has no flat field types in general.
A partial application as a binding still needs the dictionary form of
its equation arguments, which is outside the subset.
-}
trConApp :: [Bnd] -> DataCon -> [R.Type] -> [Ty] -> [Co] -> [Expr] -> M Expr
trConApp env dc tyArgs xsTele kos es
    | retainedTele dc = trConAppTele env dc tyArgs xsTele kos es
    | otherwise = do
        let tc = dataConTyCon dc
            nParams = length (dataConUnivTyVars dc)
        supportedTyCon tc
        d <- tyConIndex tc
        slots <- trSlots dc
        fieldTys <- case map R.scaledThing <$> dataConInstOrigArgTys_maybe dc tyArgs of
            Just tys -> pure tys
            Nothing -> failM ("constructor without flat field types: " ++ pp dc)
        when (length es > length fieldTys) $ failM ("constructor with too many arguments: " ++ pp dc)
        let missing = drop (length es) fieldTys
            m = length missing
            shifted :: (Int -> a -> a) -> a -> a
            shifted f x = iterate (f 0) x !! m
        tys <- mapM (trTy env) tyArgs
        let (ts, xs) = splitAt nParams tys
            ord = slotOrder slots
            con =
                ECon
                    (nat d)
                    (nat (dataConTag dc - 1))
                    (map (shifted (shiftTy . nat)) ts)
                    ord
                    (map (shifted (shiftTy . nat)) xs)
                    (map (shifted (shiftCo . nat)) kos)
                    (map (shifted (shiftE . nat)) es ++ [EVar (nat j) | j <- reverse [0 .. m - 1]])
        lams env missing (const (pure con))

{- | A constructor application of a retained constructor, possibly
partial: the construction at the given arguments, under a lambda for
each remaining slot. The types of the lambdas are the telescope types
at the given arguments ('galtTy' at the environment so far), and the
missing types, coercions and fields of the construction are the
variables of those lambdas.
-}
trConAppTele :: [Bnd] -> DataCon -> [R.Type] -> [Ty] -> [Co] -> [Expr] -> M Expr
trConAppTele env dc tyArgs xsTele kos es = do
    let tc = dataConTyCon dc
        nParams = length (dataConUnivTyVars dc)
    supportedTyCon tc
    d <- tyConIndex tc
    slots <- trSlots dc
    tys <- mapM (trTy env) tyArgs
    let (ts, xsLead) = splitAt nParams tys
        xs = xsLead ++ xsTele
        (pfx, remSlots) = splitSlots slots (length xs) (length kos) (length es)
        m = length remSlots
        shifted :: (Int -> a -> a) -> a -> a
        shifted f x = iterate (f 0) x !! m
        fullEnv = envTysFrom ts pfx xs es
        gty = galtTy remSlots fullEnv (TCon (nat d) ts)
        posOf i = nat (m - 1 - i)
        fillXs = [TVar (posOf i) | (i, SEx _) <- zip [0 ..] remSlots]
        fillKos = [CoVar (posOf i) | (i, SEq _) <- zip [0 ..] remSlots]
        fillEs = [EVar (posOf i) | (i, s) <- zip [0 ..] remSlots, isField s]
        isField (SField _) = True
        isField (SRField _) = True
        isField _ = False
        con =
            ECon
                (nat d)
                (nat (dataConTag dc - 1))
                (map (shifted (shiftTy . nat)) ts)
                (slotOrder slots)
                (map (shifted (shiftTy . nat)) xs ++ fillXs)
                (map (shifted (shiftCo . nat)) kos ++ fillKos)
                (map (shifted (shiftE . nat)) es ++ fillEs)
    teleLams dc remSlots gty con

-- | The prefix of a telescope consumed by the given types, coercions and fields.
splitSlots :: [Slot] -> Int -> Int -> Int -> ([Slot], [Slot])
splitSlots [] _ _ _ = ([], [])
splitSlots slots@(s@(SEx _) : ss) nx nk ne
    | nx > 0 = let (a, b) = splitSlots ss (nx - 1) nk ne in (s : a, b)
    | otherwise = ([], slots)
splitSlots slots@(s@(SEq _) : ss) nx nk ne
    | nk > 0 = let (a, b) = splitSlots ss nx (nk - 1) ne in (s : a, b)
    | otherwise = ([], slots)
splitSlots slots@(s : ss) nx nk ne
    | ne > 0 = let (a, b) = splitSlots ss nx nk (ne - 1) in (s : a, b)
    | otherwise = ([], slots)

{- | Lambdas over the remaining slots of a partial retained application.
'TArr' does not bind a variable in 'Ty', while 'ELam' binds index 0 in
'Expr', so an 'SField' slot shifts the remaining type @b@ under the
binder.
-}
teleLams :: DataCon -> [Slot] -> Ty -> Expr -> M Expr
teleLams _ [] _ e = pure e
teleLams dc (SEx _ : ss) (TAll kd b) e = ETLam kd <$> teleLams dc ss b e
teleLams dc (SEq _ : ss) (TCoArr t1 t2 b) e = ECoLam t1 t2 <$> teleLams dc ss b e
teleLams dc (SField _ : ss) (TArr a b) e = ELam a <$> teleLams dc ss (shiftTy 0 b) e
teleLams dc (SRField _ : ss) (TPi a b) e = ELamR a <$> teleLams dc ss b e
teleLams dc _ _ _ = failM ("importer bug: a partial application does not match its telescope: " ++ pp dc)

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
    case decl of
        Just (MkNewDecl _ _) -> case alts of
            [Core.Alt Core.DEFAULT [] rhs] -> ELet bTy scrut' <$> trExpr inner rhs
            _ -> failM ("case on newtype: " ++ pp tc)
        Just (MkDecl _ cons) -> do
            alts' <- forM (zip (tyConDataCons tc) cons) $ \(dc, MkCon slots) -> case findAlt dc alts of
                Just (Core.Alt _ bs rhs) -> altLams inner dc slots bs (\env' -> trExpr env' rhs)
                Nothing ->
                    let ty = galtTy slots ts r
                     in case [rhs | Core.Alt Core.DEFAULT _ rhs <- alts] of
                            [rhs] -> defaultAlt inner dc slots ty (\env' -> trExpr env' rhs)
                            _ -> absurdAlt dc slots ty
            pure (ELet bTy scrut' (ECase (EVar 0) r alts'))
        Nothing -> failM ("declaration in progress: " ++ pp tc)

{- | Lambdas over the binders of an alternative, in telescope order: a
type lambda at an existential slot, a coercion lambda at an equation
slot, an ordinary lambda at a field slot, and a retained lambda at a
retained field slot.
-}
altLams :: [Bnd] -> DataCon -> [Slot] -> [Var] -> ([Bnd] -> M Expr) -> M Expr
altLams env _ [] [] k = k env
altLams env dc (SEx _ : slots) (x : xs) k
    | isTyVar x = ETLam <$> trKind (tyVarKind x) <*> altLams (BVar x : env) dc slots xs k
altLams env dc (SEq _ : slots) (x : xs) k
    | isCoVar x =
        let Pair t1 t2 = coVarTypes x
         in ECoLam <$> trTy env t1 <*> trTy env t2 <*> altLams (BVar x : env) dc slots xs k
altLams env dc (SRField _ : slots) (x : xs) k
    | not (isTyVar x) && not (isCoVar x) = ELamR <$> trTy env (varType x) <*> altLams (BRet x : env) dc slots xs k
altLams env dc (SField _ : slots) (x : xs) k
    | not (isTyVar x) && not (isCoVar x) = ELam <$> trTy env (varType x) <*> altLams (BVar x : env) dc slots xs k
altLams _ dc _ _ _ = failM ("alternative binders do not match their constructor: " ++ pp dc)

{- | The expansion of a @DEFAULT@ alternative: binders that follow the
slots of the constructor and the type @ty@ of the alternative
('galtTy'). An 'SField' slot shifts @b@ under 'ELam', because 'TArr'
does not bind a variable in 'Ty'.
-}
defaultAlt :: [Bnd] -> DataCon -> [Slot] -> Ty -> ([Bnd] -> M Expr) -> M Expr
defaultAlt env _ [] _ k = k env
defaultAlt env dc (SEx _ : slots) (TAll kd b) k = ETLam kd <$> defaultAlt (BAnon : env) dc slots b k
defaultAlt env dc (SEq _ : slots) (TCoArr t1 t2 b) k = ECoLam t1 t2 <$> defaultAlt (BAnon : env) dc slots b k
defaultAlt env dc (SField _ : slots) (TArr a b) k = ELam a <$> defaultAlt (BAnon : env) dc slots (shiftTy 0 b) k
defaultAlt env dc (SRField _ : slots) (TPi a b) k = ELamR a <$> defaultAlt (BAnon : env) dc slots b k
defaultAlt _ dc _ _ _ = failM ("importer bug: an alternative type does not match its constructor: " ++ pp dc)

{- | An omitted alternative: binders along the telescope, up to the first
equation whose sides contain promoted constructors with different
indices at the same position, then 'EAbsurd' at the coercion variable of
that equation (by decomposition, 'CoNth'). The remaining type of the
alternative is the type of the 'EAbsurd'. An 'SField' slot shifts @b@
under 'ELam', because 'TArr' does not bind a variable in 'Ty'.
-}
absurdAlt :: DataCon -> [Slot] -> Ty -> M Expr
absurdAlt dc slots ty = go slots ty
  where
    go (SEx _ : ss) (TAll kd b) = ETLam kd <$> go ss b
    go (SEq _ : ss) (TCoArr t1 t2 b) = case apartCo t1 t2 of
        Just f -> pure (ECoLam t1 t2 (EAbsurd b (f (CoVar (nat 0)))))
        Nothing -> ECoLam t1 t2 <$> go ss b
    go (SField _ : ss) (TArr a b) = ELam a <$> go ss (shiftTy 0 b)
    go (SRField _ : ss) (TPi a b) = ELamR a <$> go ss b
    go [] _ = failM ("omitted alternative without a contradictory equation: " ++ pp dc)
    go _ _ = failM "importer bug: an alternative type does not match its constructor"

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
        ty <- tryM (trTy env (idType v))
        e <- tryM (trExpr env rhs)
        (Binding (getOccString v) ty e :) <$> go (push v rhs False ty env) rest
    go env (Core.Rec [(v, rhs)] : rest) = do
        ty <- tryM (trTy env (idType v))
        let env' = push v rhs True ty env
        e <- case ty of
            Left err -> pure (Left err)
            Right a -> tryM (EFix a <$> trExpr (BVar v : env) rhs)
        (Binding (getOccString v) ty e :) <$> go env' rest
    go env (Core.Rec pairs : rest) = do
        let here = [Binding (getOccString v) (Left "mutually recursive group") (Left "mutually recursive group") | (v, _) <- pairs]
        (here ++) <$> go env rest
    -- A binder enters the scope of later bindings only when its type is in
    -- the subset, so that the kernel context has a type for each entry.
    push v rhs isRec (Right _) env
        | Just _ <- sourceTableId_maybe v = BDef v rhs isRec : env
        | otherwise = BVar v : env
    push _ _ _ (Left _) env = env

-- | The signature so far. See Note [Axioms as reductions].
currentSig :: M Sig
currentSig = M (\s -> Right (map fst (Map.elems (stDecls s)), s))

-- | The most steps that 'joinTys' takes from each side.
fuel :: Int
fuel = 1000

{- | One step of a type at the first position that steps: the expression of
a 'TTm', under the congruences of datatypes and promoted constructors.
-}
stepTy :: Sig -> Ty -> Maybe (Co, Ty)
stepTy sig t = case t of
    TTm e -> do
        e' <- stepExpr sig e
        pure (CoStep e e', reflect e')
    TCon d ts -> do
        (cos, ts') <- stepArgs ts
        pure (CoCon d cos, TCon d ts')
    TPro d i ts -> do
        (cos, ts') <- stepArgs ts
        pure (CoPro d i cos, TPro d i ts')
    _ -> Nothing
  where
    stepArgs [] = Nothing
    stepArgs (u : us) = case stepTy sig u of
        Just (c, u') -> Just (c : map CoRefl us, u' : us)
        Nothing -> do
            (cs, us') <- stepArgs us
            pure (CoRefl u : cs, u : us')

-- | The types that a type reaches, with a coercion from it to each.
reducts :: Sig -> Ty -> [(Ty, Co)]
reducts sig t0 = (t0, CoRefl t0) : go fuel t0 Nothing
  where
    go n t c = case stepTy sig t of
        Just (c1, t1)
            | n > 0 ->
                let c' = maybe c1 (`CoTrans` c1) c
                 in (t1, c') : go (n - 1 :: Int) t1 (Just c')
        _ -> []

{- | A coercion between two types from a common reduct. See Note [Axioms as
reductions].
-}
joinTys :: Sig -> Ty -> Ty -> Maybe Co
joinTys sig t1 t2 =
    let rs2 = reducts sig t2
     in case [(c1, c2) | (u, c1) <- reducts sig t1, Just c2 <- [lookup u rs2]] of
            (c1, c2) : _
                | c2 == CoRefl t2 -> Just c1
                | otherwise -> Just (CoTrans c1 (CoSym c2))
            [] -> Nothing
