{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Strict positivity and guardedness checks for signatures of the standalone
Slice 10a logical fragment.

See Note [Strict positivity and guarded newtypes in Slice 10a] and
Note [Telescopic declaration bounds and positivity].
-}
module DHCore.Dep.Logical.Positivity (
    -- * Parameter environment for datatype telescopes
    ParamEnv,
    paramEnvAcc (..),
    paramEnv (..),
    countTypeParams (..),

    -- * Declaration-bounded types and kinds
    noTopETy (..),
    checkNoTopETy (..),
    noTopETyShift (..),
    DeclBoundTy (..),
    DeclBoundTys (..),
    DeclBoundKind (..),
    LogicalParamKinds (..),
    checkDeclBoundTy (..),
    checkDeclBoundTys (..),
    checkDeclBoundKind (..),
    checkLogicalParamKinds (..),

    -- * Strict positivity for algebraic datatypes
    UniformSelfArgs (..),
    StrictPosTy (..),
    StrictPosSlots (..),
    StrictPosCon (..),
    StrictPosCons (..),
    StrictPosDecl (..),
    StrictPosDecls (..),
    StrictPosSig,
    LogicalSig,
    checkUniformSelfArgs (..),
    checkStrictPosTy (..),
    checkStrictPosSlots (..),
    checkStrictPosCon (..),
    checkStrictPosCons (..),
    checkStrictPosDecl (..),
    checkStrictPosDecls (..),
    checkLogicalSig (..),

    -- * Lookup and monotonicity lemmas
    strictPosDeclAt (..),
    declBoundWeakenTy (..),
    declBoundWeakenTys (..),
    declBoundWeakenKind (..),
    logicalParamKindsAt (..),
    AllJustLt (..),
    lookupParamEnvJust (..),
) where

import DHCore.Arith (LE (..), LTNat, Tri (..), leSuccR, leToLtSucc, ltLeTrans, tri)
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Lookup (..), Sig, Slot (..))
import DHCore.Dep.Syntax (
    ConSpine (..),
    Expr (..),
    Kind (..),
    Ty (..),
    shiftE (..),
    tConSpine (..),
 )
import DHCore.Type (decEqNat)
import Data.Decision (Dec (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (leRefl)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Strict positivity and guarded newtypes in Slice 10a]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In unconstrained Dependent Core ('DHCore.Dep.Typing.HasType'), non-termination
arises from three independent sources even before adding @Type :: Type@:

  1. General recursion ('EFix').
  2. Non-strictly-positive algebraic datatypes such as
     @data Bad = MkBad (Bad -> Void)@, which inhabit @Void@ without 'EFix'.
  3. Unguarded recursive newtypes such as
     @newtype Bad = MkBad (Bad -> Void)@, which inhabit @Void@ through
     'RCoNew' casts without 'EFix'.

A fourth source is impredicative type-level existential slots ('SEx KType' or
'SEx (KFun ...)') paired with GADT equalities, such as
@data S = forall b. MkS (b :~: S) (b -> Void)@, which hide a negative
occurrence of @S@ behind the existential @b@. Type families ('MkFamilyDecl')
can also hide negative recursion or diverge.

This module enforces four rules on a signature 'Sig' for standalone Slice 10a
(no @system-de@ Core modality and no @-XSizedTypes@ Core primitives yet):

  * Every declaration at index @d@ uses only parameters of kind 'KType' or
    @KTy a@ where @a@ mentions only earlier declarations @d' < d@.
  * Every algebraic datatype ('MkDecl') at index @d@ mentions only earlier
    declarations @d' < d@ in existential index kinds and GADT equations, and
    mentions @d@ itself only in strictly positive positions of 'SField' types
    with uniform 'KType' parameters. Existential slots must
    have index kind @KTy a@ (as in @Vec@), never 'KType' or 'KFun'.
  * Every newtype ('MkNewDecl') at index @d@ is strictly acyclic: its
    representation type mentions only earlier declarations @d' < d@.
  * Type families ('MkFamilyDecl') are rejected in Slice 10a-1.

Slice 10a-2 extends this foundation with standalone AVW17 sized inductive and
coinductive fixpoints in "DHCore.Dep.Sized" (an orthogonal sibling of
"DHCore.Dep.Logical"). Connecting GHC Core
@%L@/@%P@ modalities and @GHC.Size@ stays in Slice 10b.
-}

{- Note [Telescopic declaration bounds and positivity]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A signature @sig = [decl_0, decl_1, ..., decl_{n-1}]@ is checked in index order
starting at @bound = Zero@. Declaration @d@ receives @bound = d@:

  * 'DeclBoundTy bound t' witnesses that @t@ contains no 'TFam', 'TExists',
    'THidden', 'TCast', 'TCApp', 'TAll _ KType _', 'TAll _ (KFun _ _ _) _',
    or 'TAll _ (KCoFun _ _ _) _',
    and that every 'TCon d'' and 'TPro d'' in @t@ satisfies @d' < bound@.
  * 'TTm e' always has kind @KTy a@ (never 'KType'), so 'DBTm' cannot
    introduce a negative type-level recursion; expression-level termination
    is enforced by 'DHCore.Dep.Logical.Typing.LogicalHasType'.
  * 'StrictPosTy d ks penv t' allows @d@ itself in strictly positive positions
    ('SPSelf', right of 'TArr'/'TPi'/'TAll (KTy _)'/'TCoArr'/'TCoArrR') with
    uniform 'KType' parameters tracked in 'ParamEnv', while keeping every
    negative or domain position under 'DeclBoundTy d'.

Telescopic ordering gives a well-founded lexicographic measure @(d, skel)@ for
newtype unfolding in "DHCore.Dep.Logical.Skeleton" and for cast invariance in
"DHCore.Dep.Logical.NbE", so GHC certifies every proof 100% total.
-}

{- | De Bruijn map from declaration telescope variables to 'KType' parameter
positions. @Just k@ marks the @k@-th 'KType' parameter of the declaration;
@Nothing@ marks an index, coercion, or retained-field binder.
-}
type ParamEnv = List (Maybe Nat)

-- | Build 'ParamEnv' in de Bruijn telescope order alongside a 'KType' counter.
paramEnvAcc :: ParamEnv -> Nat -> List Kind -> ParamEnv
paramEnvAcc acc _ [] = acc
paramEnvAcc acc k (KType : ks) = paramEnvAcc (Just k : acc) (Succ k) ks
paramEnvAcc acc k (_ : ks) = paramEnvAcc (Nothing : acc) k ks

-- | The de Bruijn 'ParamEnv' of a declaration's parameter kinds.
paramEnv :: List Kind -> ParamEnv
paramEnv ks = paramEnvAcc [] Zero ks

-- | Count the 'KType' parameters of a declaration.
countTypeParams :: List Kind -> Nat
countTypeParams [] = Zero
countTypeParams (KType : ks) = Succ (countTypeParams ks)
countTypeParams (_ : ks) = countTypeParams ks

{- | Reject synthetic 'ETy' heads (including under 'ECast'/'ECastR') inside
@TTm e@ terms of declaration signatures. 'ETy' has no typing rule in
'DHCore.Dep.Typing.HasType', so every well-typed term satisfies 'noTopETy'.
-}
noTopETy :: Expr -> Bool
noTopETy (ETy _) = False
noTopETy (ECast e _) = noTopETy e
noTopETy (ECastR e _) = noTopETy e
noTopETy (ESubMult e _) = noTopETy e
noTopETy (ECoerceSize e _) = noTopETy e
noTopETy ESize0 = True
noTopETy (ESizeUp _) = True
noTopETy (ESizeMax _ _) = True
noTopETy (ESizeFin _) = True
noTopETy ESizeInfty = True
noTopETy (ESizeOrdLam _ _) = True
noTopETy (ESizeSubLam _ _ _) = True
noTopETy (ESizeOrdApp _ _) = True
noTopETy (ESizeSubApp _ _) = True
noTopETy (EDelay _ _ _ g) = noTopETy g
noTopETy (EForce _ _ _) = True
noTopETy (EVar _) = True
noTopETy (EMatch _) = True
noTopETy EMultOne = True
noTopETy EMultMany = True
noTopETy (EMultMul _ _) = True
noTopETy (ELam _ _ _ _) = True
noTopETy (ELamR _ _ _ _ _) = True
noTopETy (EIntAdd _ _ _) = True
noTopETy (EApp _ _) = True
noTopETy (ETLam _ _ _) = True
noTopETy (ETApp _ _) = True
noTopETy (ECoLam _ _ _) = True
noTopETy (ECoLamR _ _ _) = True
noTopETy (EPack _ _ _) = True
noTopETy (EUnpackPack _ _ _ _ _) = True
noTopETy (EUnpackCase _ _ _ _) = True
noTopETy (EUnpackNested _ _ _ _) = True
noTopETy (EUnpack _ _ _ _ _) = True
noTopETy (EPrivateField _ _ _) = True
noTopETy (EObservedCase _ _ _ _ _) = True
noTopETy (EObservedField _ _ _) = True
noTopETy (ECoApp _ _) = True
noTopETy (ECoAppR _ _) = True
noTopETy (ECon _ _ _ _ _ _ _) = True
noTopETy (ESolo _) = True
noTopETy (ECaseSolo _ _) = True
noTopETy (ECase _ _ _ _) = True
noTopETy (ECaseMatch _ _ _ _) = True
noTopETy (ECaseLit _ _ _ _ _) = True
noTopETy (ECaseR _ _ _ _ _ _) = True
noTopETy (ELet _ _ _ _) = True
noTopETy (EFix _ _) = True
noTopETy (ELit _) = True
noTopETy (EAbsurd _ _) = True

-- | Decide @noTopETy e :~: True@.
checkNoTopETy :: foreach (e :: Expr) -> Maybe (noTopETy e :~: True)
checkNoTopETy (ETy _) = Nothing
checkNoTopETy (ECast e _) = checkNoTopETy e
checkNoTopETy (ECastR e _) = checkNoTopETy e
checkNoTopETy (ESubMult e _) = checkNoTopETy e
checkNoTopETy (ECoerceSize e _) = checkNoTopETy e
checkNoTopETy ESize0 = Just Refl
checkNoTopETy (ESizeUp _) = Just Refl
checkNoTopETy (ESizeMax _ _) = Just Refl
checkNoTopETy (ESizeFin _) = Just Refl
checkNoTopETy ESizeInfty = Just Refl
checkNoTopETy (ESizeOrdLam _ _) = Just Refl
checkNoTopETy (ESizeSubLam _ _ _) = Just Refl
checkNoTopETy (ESizeOrdApp _ _) = Just Refl
checkNoTopETy (ESizeSubApp _ _) = Just Refl
checkNoTopETy (EDelay _ _ _ g) = checkNoTopETy g
checkNoTopETy (EForce _ _ _) = Just Refl
checkNoTopETy (EVar _) = Just Refl
checkNoTopETy (EMatch _) = Just Refl
checkNoTopETy EMultOne = Just Refl
checkNoTopETy EMultMany = Just Refl
checkNoTopETy (EMultMul _ _) = Just Refl
checkNoTopETy (ELam _ _ _ _) = Just Refl
checkNoTopETy (ELamR _ _ _ _ _) = Just Refl
checkNoTopETy (EIntAdd _ _ _) = Just Refl
checkNoTopETy (EApp _ _) = Just Refl
checkNoTopETy (ETLam _ _ _) = Just Refl
checkNoTopETy (ETApp _ _) = Just Refl
checkNoTopETy (ECoLam _ _ _) = Just Refl
checkNoTopETy (ECoLamR _ _ _) = Just Refl
checkNoTopETy (EPack _ _ _) = Just Refl
checkNoTopETy (EUnpackPack _ _ _ _ _) = Just Refl
checkNoTopETy (EUnpackCase _ _ _ _) = Just Refl
checkNoTopETy (EUnpackNested _ _ _ _) = Just Refl
checkNoTopETy (EUnpack _ _ _ _ _) = Just Refl
checkNoTopETy (EPrivateField _ _ _) = Just Refl
checkNoTopETy (EObservedCase _ _ _ _ _) = Just Refl
checkNoTopETy (EObservedField _ _ _) = Just Refl
checkNoTopETy (ECoApp _ _) = Just Refl
checkNoTopETy (ECoAppR _ _) = Just Refl
checkNoTopETy (ECon _ _ _ _ _ _ _) = Just Refl
checkNoTopETy (ESolo _) = Just Refl
checkNoTopETy (ECaseSolo _ _) = Just Refl
checkNoTopETy (ECase _ _ _ _) = Just Refl
checkNoTopETy (ECaseMatch _ _ _ _) = Just Refl
checkNoTopETy (ECaseLit _ _ _ _ _) = Just Refl
checkNoTopETy (ECaseR _ _ _ _ _ _) = Just Refl
checkNoTopETy (ELet _ _ _ _) = Just Refl
checkNoTopETy (EFix _ _) = Just Refl
checkNoTopETy (ELit _) = Just Refl
checkNoTopETy (EAbsurd _ _) = Just Refl

-- | Shifting preserves 'noTopETy'.
noTopETyShift :: foreach (c :: Nat) (e :: Expr) -> noTopETy e :~: True -> noTopETy (shiftE c e) :~: True
noTopETyShift _ (ETy _) eq = case eq of {}
noTopETyShift c (ECast e _) eq = noTopETyShift c e eq
noTopETyShift c (ECastR e _) eq = noTopETyShift c e eq
noTopETyShift c (ESubMult e _) eq = noTopETyShift c e eq
noTopETyShift c (ECoerceSize e _) eq = noTopETyShift c e eq
noTopETyShift _ ESize0 _ = Refl
noTopETyShift _ (ESizeUp _) _ = Refl
noTopETyShift _ (ESizeMax _ _) _ = Refl
noTopETyShift _ (ESizeFin _) _ = Refl
noTopETyShift _ ESizeInfty _ = Refl
noTopETyShift _ (ESizeOrdLam _ _) _ = Refl
noTopETyShift _ (ESizeSubLam _ _ _) _ = Refl
noTopETyShift _ (ESizeOrdApp _ _) _ = Refl
noTopETyShift _ (ESizeSubApp _ _) _ = Refl
noTopETyShift c (EDelay _ _ _ g) eq = noTopETyShift c g eq
noTopETyShift _ (EForce _ _ _) _ = Refl
noTopETyShift _ (EVar _) _ = Refl
noTopETyShift _ (EMatch _) _ = Refl
noTopETyShift _ EMultOne _ = Refl
noTopETyShift _ EMultMany _ = Refl
noTopETyShift _ (EMultMul _ _) _ = Refl
noTopETyShift _ (ELam _ _ _ _) _ = Refl
noTopETyShift _ (ELamR _ _ _ _ _) _ = Refl
noTopETyShift _ (EIntAdd _ _ _) _ = Refl
noTopETyShift _ (EApp _ _) _ = Refl
noTopETyShift _ (ETLam _ _ _) _ = Refl
noTopETyShift _ (ETApp _ _) _ = Refl
noTopETyShift _ (ECoLam _ _ _) _ = Refl
noTopETyShift _ (ECoLamR _ _ _) _ = Refl
noTopETyShift _ (EPack _ _ _) _ = Refl
noTopETyShift _ (EUnpackPack _ _ _ _ _) _ = Refl
noTopETyShift _ (EUnpackCase _ _ _ _) _ = Refl
noTopETyShift _ (EUnpackNested _ _ _ _) _ = Refl
noTopETyShift _ (EUnpack _ _ _ _ _) _ = Refl
noTopETyShift _ (EPrivateField _ _ _) _ = Refl
noTopETyShift _ (EObservedCase _ _ _ _ _) _ = Refl
noTopETyShift _ (EObservedField _ _ _) _ = Refl
noTopETyShift _ (ECoApp _ _) _ = Refl
noTopETyShift _ (ECoAppR _ _) _ = Refl
noTopETyShift _ (ECon _ _ _ _ _ _ _) _ = Refl
noTopETyShift _ (ESolo _) _ = Refl
noTopETyShift _ (ECaseSolo _ _) _ = Refl
noTopETyShift _ (ECase _ _ _ _) _ = Refl
noTopETyShift _ (ECaseMatch _ _ _ _) _ = Refl
noTopETyShift _ (ECaseLit _ _ _ _ _) _ = Refl
noTopETyShift _ (ECaseR _ _ _ _ _ _) _ = Refl
noTopETyShift _ (ELet _ _ _ _) _ = Refl
noTopETyShift _ (EFix _ _) _ = Refl
noTopETyShift _ (ELit _) _ = Refl
noTopETyShift _ (EAbsurd _ _) _ = Refl

{- | Witness that every type constructor in @t@ has index strictly below
@bound@, and that @t@ stays inside the Level-0 Slice 10a-1 type grammar.
-}
type DeclBoundTy :: Nat -> Ty -> Type
data DeclBoundTy bound t where
    DBVar :: DeclBoundTy bound (TVar x)
    DBMatch :: DeclBoundTy bound TMatchability
    DBMultiplicity :: DeclBoundTy bound TMultiplicity
    DBMultOne :: DeclBoundTy bound TMultOne
    DBMultMany :: DeclBoundTy bound TMultMany
    DBMultMul ::
        DeclBoundTy bound p ->
        DeclBoundTy bound q ->
        DeclBoundTy bound (TMultMul p q)
    DBPrim :: DeclBoundTy bound (TPrim p)
    DBArr ::
        DeclBoundTy bound mf ->
        DeclBoundTy bound mp ->
        DeclBoundTy bound a ->
        DeclBoundTy bound b ->
        DeclBoundTy bound (TArr tm mf mp a b)
    DBPi ::
        DeclBoundTy bound mp ->
        DeclBoundTy bound a ->
        DeclBoundTy bound b ->
        DeclBoundTy bound (TPi tm vis mp a b)
    DBAllIdx ::
        DeclBoundTy bound mf ->
        DeclBoundTy bound a ->
        DeclBoundTy bound b ->
        DeclBoundTy bound (TAll tm mf (KTy a) b)
    DBCoArr ::
        DeclBoundTy bound t1 ->
        DeclBoundTy bound t2 ->
        DeclBoundTy bound b ->
        DeclBoundTy bound (TCoArr t1 t2 b)
    DBCoArrR ::
        DeclBoundTy bound t1 ->
        DeclBoundTy bound t2 ->
        DeclBoundTy bound b ->
        DeclBoundTy bound (TCoArrR t1 t2 b)
    DBCon ::
        LTNat d bound ->
        DeclBoundTy bound (TCon d)
    DBApp ::
        DeclBoundTy bound f ->
        DeclBoundTy bound a ->
        DeclBoundTy bound (TApp f a)
    DBPro ::
        LTNat d bound ->
        DeclBoundTys bound ts ->
        DeclBoundTys bound fs ->
        DeclBoundTy bound (TPro d i ts fs)
    DBTm :: noTopETy e :~: True -> DeclBoundTy bound (TTm e)

-- | 'DeclBoundTy' on every type in a list.
type DeclBoundTys :: Nat -> List Ty -> Type
data DeclBoundTys bound ts where
    DBTysNil :: DeclBoundTys bound []
    DBTysCons ::
        DeclBoundTy bound t ->
        DeclBoundTys bound ts ->
        DeclBoundTys bound (t : ts)

-- | Witness that a kind belongs to the Slice 10a-1 declaration grammar below @bound@.
type DeclBoundKind :: Nat -> Kind -> Type
data DeclBoundKind bound k where
    DBKType :: DeclBoundKind bound KType
    DBKTy :: DeclBoundTy bound a -> DeclBoundKind bound (KTy a)

-- | Every parameter kind of a declaration satisfies 'DeclBoundKind' below @bound@.
type LogicalParamKinds :: Nat -> List Kind -> Type
data LogicalParamKinds bound ks where
    LPKNil :: LogicalParamKinds bound []
    LPKCons ::
        DeclBoundKind bound k ->
        LogicalParamKinds bound ks ->
        LogicalParamKinds bound (k : ks)

-- | Decide @LTNat d bound@.
checkLT :: foreach (d :: Nat) (bound :: Nat) -> Maybe (LTNat d bound)
checkLT d bound = case tri d bound of
    TriLt lt -> Just lt
    TriEq _ -> Nothing
    TriGt _ _ _ -> Nothing

-- | Decide 'DeclBoundTy'.
checkDeclBoundTy :: foreach (bound :: Nat) (t :: Ty) -> Maybe (DeclBoundTy bound t)
checkDeclBoundTy _ (TVar _) = Just DBVar
checkDeclBoundTy _ TMatchability = Just DBMatch
checkDeclBoundTy _ TMultiplicity = Just DBMultiplicity
checkDeclBoundTy _ TMultOne = Just DBMultOne
checkDeclBoundTy _ TMultMany = Just DBMultMany
checkDeclBoundTy bound (TMultMul p q) = case checkDeclBoundTy bound p of
    Nothing -> Nothing
    Just dp -> case checkDeclBoundTy bound q of
        Nothing -> Nothing
        Just dq -> Just (DBMultMul dp dq)
checkDeclBoundTy _ (TPrim _) = Just DBPrim
checkDeclBoundTy _ (TSolo _) = Nothing
checkDeclBoundTy bound (TArr _ mf mp a b) = case checkDeclBoundTy bound mf of
    Nothing -> Nothing
    Just dmf -> case checkDeclBoundTy bound mp of
        Nothing -> Nothing
        Just dmp -> case checkDeclBoundTy bound a of
            Nothing -> Nothing
            Just da -> case checkDeclBoundTy bound b of
                Nothing -> Nothing
                Just db -> Just (DBArr dmf dmp da db)
checkDeclBoundTy bound (TPi _ _ mp a b) = case checkDeclBoundTy bound mp of
    Nothing -> Nothing
    Just dmp -> case checkDeclBoundTy bound a of
        Nothing -> Nothing
        Just da -> case checkDeclBoundTy bound b of
            Nothing -> Nothing
            Just db -> Just (DBPi dmp da db)
checkDeclBoundTy bound (TAll _ mf (KTy a) b) = case checkDeclBoundTy bound mf of
    Nothing -> Nothing
    Just dmf -> case checkDeclBoundTy bound a of
        Nothing -> Nothing
        Just da -> case checkDeclBoundTy bound b of
            Nothing -> Nothing
            Just db -> Just (DBAllIdx dmf da db)
checkDeclBoundTy _ (TAll _ _ KType _) = Nothing
checkDeclBoundTy _ (TAll _ _ (KUnboxed _) _) = Nothing
checkDeclBoundTy _ (TAll _ _ (KFun _ _ _) _) = Nothing
checkDeclBoundTy _ (TAll _ _ (KCoFun _ _ _) _) = Nothing
checkDeclBoundTy bound (TCoArr t1 t2 b) = case checkDeclBoundTy bound t1 of
    Nothing -> Nothing
    Just d1 -> case checkDeclBoundTy bound t2 of
        Nothing -> Nothing
        Just d2 -> case checkDeclBoundTy bound b of
            Nothing -> Nothing
            Just db -> Just (DBCoArr d1 d2 db)
checkDeclBoundTy bound (TCoArrR t1 t2 b) = case checkDeclBoundTy bound t1 of
    Nothing -> Nothing
    Just d1 -> case checkDeclBoundTy bound t2 of
        Nothing -> Nothing
        Just d2 -> case checkDeclBoundTy bound b of
            Nothing -> Nothing
            Just db -> Just (DBCoArrR d1 d2 db)
checkDeclBoundTy bound (TCon d) = case checkLT d bound of
    Nothing -> Nothing
    Just lt -> Just (DBCon lt)
checkDeclBoundTy bound (TApp f a) = case checkDeclBoundTy bound f of
    Nothing -> Nothing
    Just df -> case checkDeclBoundTy bound a of
        Nothing -> Nothing
        Just da -> Just (DBApp df da)
checkDeclBoundTy bound (TPro d _ ts fs) = case checkLT d bound of
    Nothing -> Nothing
    Just lt -> case checkDeclBoundTys bound ts of
        Nothing -> Nothing
        Just dts -> case checkDeclBoundTys bound fs of
            Nothing -> Nothing
            Just dfs -> Just (DBPro lt dts dfs)
checkDeclBoundTy _ (TTm e) = case checkNoTopETy e of
    Nothing -> Nothing
    Just nt -> Just (DBTm nt)
checkDeclBoundTy _ (TFam _ _) = Nothing
checkDeclBoundTy _ (TExists _ _ _) = Nothing
checkDeclBoundTy _ (THidden _) = Nothing
checkDeclBoundTy _ (TCast _ _) = Nothing
checkDeclBoundTy _ (TCApp _ _) = Nothing
checkDeclBoundTy _ TSize = Nothing
checkDeclBoundTy _ TExtSize = Nothing
checkDeclBoundTy _ TSize0 = Nothing
checkDeclBoundTy _ (TSizeUp _) = Nothing
checkDeclBoundTy _ (TSizeMax _ _) = Nothing
checkDeclBoundTy _ (TSizeFin _) = Nothing
checkDeclBoundTy _ TSizeInfty = Nothing
checkDeclBoundTy _ (TSizeLt _ _ _) = Nothing
checkDeclBoundTy _ (TSizeLe _ _ _) = Nothing
checkDeclBoundTy _ (TSizeSub _ _) = Nothing
checkDeclBoundTy _ (TDelayed _ _ _) = Nothing
checkDeclBoundTy _ (TSizeArr _ _) = Nothing

-- | Decide 'DeclBoundTys'.
checkDeclBoundTys :: foreach (bound :: Nat) (ts :: List Ty) -> Maybe (DeclBoundTys bound ts)
checkDeclBoundTys _ [] = Just DBTysNil
checkDeclBoundTys bound (t : ts) = case checkDeclBoundTy bound t of
    Nothing -> Nothing
    Just dt -> case checkDeclBoundTys bound ts of
        Nothing -> Nothing
        Just dts -> Just (DBTysCons dt dts)

-- | Decide 'DeclBoundKind'.
checkDeclBoundKind :: foreach (bound :: Nat) (k :: Kind) -> Maybe (DeclBoundKind bound k)
checkDeclBoundKind _ KType = Just DBKType
checkDeclBoundKind bound (KTy a) = case checkDeclBoundTy bound a of
    Nothing -> Nothing
    Just da -> Just (DBKTy da)
checkDeclBoundKind _ (KUnboxed _) = Nothing
checkDeclBoundKind _ (KFun _ _ _) = Nothing
checkDeclBoundKind _ (KCoFun _ _ _) = Nothing

-- | Decide 'LogicalParamKinds'.
checkLogicalParamKinds :: foreach (bound :: Nat) (ks :: List Kind) -> Maybe (LogicalParamKinds bound ks)
checkLogicalParamKinds _ [] = Just LPKNil
checkLogicalParamKinds bound (k : ks) = case checkDeclBoundKind bound k of
    Nothing -> Nothing
    Just dk -> case checkLogicalParamKinds bound ks of
        Nothing -> Nothing
        Just dks -> Just (LPKCons dk dks)

{- | Witness that the arguments @ts@ of a recursive occurrence @tConApp d ts@
pass each 'KType' parameter uniformly (matching @Just k@ in @penv@) and keep
every index parameter strictly bounded below @d@.
-}
type UniformSelfArgs :: Nat -> ParamEnv -> List Kind -> Nat -> List Ty -> Type
data UniformSelfArgs d penv ks k ts where
    USANil :: UniformSelfArgs d penv [] k []
    USAType ::
        Lookup penv x (Just k) ->
        UniformSelfArgs d penv ks (Succ k) ts ->
        UniformSelfArgs d penv (KType : ks) k (TVar x : ts)
    USAIdx ::
        DeclBoundTy d arg ->
        UniformSelfArgs d penv ks k ts ->
        UniformSelfArgs d penv (KTy a : ks) k (arg : ts)

-- | Witness that datatype @d@ occurs only strictly positively in field type @t@.
type StrictPosTy :: Nat -> List Kind -> ParamEnv -> Ty -> Type
data StrictPosTy d ks penv t where
    SPBase ::
        DeclBoundTy d t ->
        StrictPosTy d ks penv t
    SPSelf ::
        tConSpine t :~: IsConSpine d ts ->
        UniformSelfArgs d penv ks Zero ts ->
        StrictPosTy d ks penv t
    SPArr ::
        DeclBoundTy d mf ->
        DeclBoundTy d mp ->
        DeclBoundTy d a ->
        StrictPosTy d ks penv b ->
        StrictPosTy d ks penv (TArr tm mf mp a b)
    SPPi ::
        DeclBoundTy d mp ->
        DeclBoundTy d a ->
        StrictPosTy d ks (Nothing : penv) b ->
        StrictPosTy d ks penv (TPi tm vis mp a b)
    SPAllIdx ::
        DeclBoundTy d mf ->
        DeclBoundTy d a ->
        StrictPosTy d ks (Nothing : penv) b ->
        StrictPosTy d ks penv (TAll tm mf (KTy a) b)
    SPCoArr ::
        DeclBoundTy d t1 ->
        DeclBoundTy d t2 ->
        StrictPosTy d ks (Nothing : penv) b ->
        StrictPosTy d ks penv (TCoArr t1 t2 b)
    SPCoArrR ::
        DeclBoundTy d t1 ->
        DeclBoundTy d t2 ->
        StrictPosTy d ks (Nothing : penv) b ->
        StrictPosTy d ks penv (TCoArrR t1 t2 b)

{- | Strict positivity of a constructor telescope at declaration @d@.
Existential slots must have index kind @KTy a@ with @a@ bounded below @d@;
equation sides must be bounded below @d@; 'SField' types must satisfy
'StrictPosTy' and bind index 0 in the scope of later slots.
-}
type StrictPosSlots :: Nat -> List Kind -> ParamEnv -> List Slot -> Type
data StrictPosSlots d ks penv slots where
    SPSNil :: StrictPosSlots d ks penv []
    SPSExIdx ::
        DeclBoundTy d a ->
        StrictPosSlots d ks (Nothing : penv) slots ->
        StrictPosSlots d ks penv (SEx (KTy a) : slots)
    SPSEq ::
        DeclBoundTy d l ->
        DeclBoundTy d r ->
        StrictPosSlots d ks (Nothing : penv) slots ->
        StrictPosSlots d ks penv (SEq (MkEqn l r) : slots)
    SPSEqR ::
        DeclBoundTy d l ->
        DeclBoundTy d r ->
        StrictPosSlots d ks penv slots ->
        StrictPosSlots d ks penv (SEqR (MkEqn l r) : slots)
    SPSPrim ::
        StrictPosSlots d ks penv slots ->
        StrictPosSlots d ks penv (SPrimField p : slots)
    SPSField ::
        DeclBoundTy d mp ->
        StrictPosTy d ks penv f ->
        StrictPosSlots d ks (Nothing : penv) slots ->
        StrictPosSlots d ks penv (SField mp f : slots)

-- | Strict positivity of one constructor of declaration @d@.
type StrictPosCon :: Nat -> List Kind -> Con -> Type
data StrictPosCon d ks con where
    StrictPosCon ::
        StrictPosSlots d ks (paramEnv ks) slots ->
        StrictPosCon d ks (MkCon slots)

-- | Strict positivity of every constructor of declaration @d@.
type StrictPosCons :: Nat -> List Kind -> List Con -> Type
data StrictPosCons d ks cs where
    SPConsNil :: StrictPosCons d ks []
    SPConsCons ::
        StrictPosCon d ks con ->
        StrictPosCons d ks cs ->
        StrictPosCons d ks (con : cs)

{- | Strict positivity and guardedness of one declaration at index @d@.
Algebraic datatypes ('MkDecl') allow strictly positive self-recursion at @d@.
Newtypes ('MkNewDecl') must be strictly acyclic (mentioning only @< d@).
Type families ('MkFamilyDecl') have no constructor here.
-}
type StrictPosDecl :: Nat -> Decl -> Type
data StrictPosDecl d decl where
    SPDeclData ::
        LogicalParamKinds d ks ->
        StrictPosCons d ks cs ->
        StrictPosDecl d (MkDecl ks cs)
    SPDeclNew ::
        LogicalParamKinds d ks ->
        DeclBoundTy d rep ->
        StrictPosDecl d (MkNewDecl ks rep)

-- | Telescopic strict positivity for a suffix of declarations starting at index @d@.
type StrictPosDecls :: Nat -> List Decl -> Type
data StrictPosDecls d ds where
    SPDeclsNil :: StrictPosDecls d []
    SPDeclsCons ::
        StrictPosDecl d decl ->
        StrictPosDecls (Succ d) ds ->
        StrictPosDecls d (decl : ds)

-- | Strict positivity and guardedness for a complete signature.
type StrictPosSig :: Sig -> Type
type StrictPosSig sig = StrictPosDecls Zero sig

-- | Alias for 'StrictPosSig' used by the standalone logical typing judgment.
type LogicalSig :: Sig -> Type
type LogicalSig sig = StrictPosSig sig

-- | Check that @penv@ maps de Bruijn variable @x@ to @Just k@.
checkParamLookup ::
    foreach (penv :: ParamEnv) (x :: Nat) (k :: Nat) ->
    Maybe (Lookup penv x (Just k))
checkParamLookup [] _ _ = Nothing
checkParamLookup (Nothing : _) Zero _ = Nothing
checkParamLookup (Just k' : _) Zero k = case decEqNat k' k of
    Yes Refl -> Just LHere
    No _ -> Nothing
checkParamLookup (_ : rest) (Succ x) k = case checkParamLookup rest x k of
    Nothing -> Nothing
    Just l -> Just (LThere l)

-- | Decide 'UniformSelfArgs'.
checkUniformSelfArgs ::
    foreach (d :: Nat) (penv :: ParamEnv) (ks :: List Kind) (k :: Nat) (ts :: List Ty) ->
    Maybe (UniformSelfArgs d penv ks k ts)
checkUniformSelfArgs _ _ [] _ [] = Just USANil
checkUniformSelfArgs d penv (KType : ks) k (TVar x : ts) = case checkParamLookup penv x k of
    Nothing -> Nothing
    Just l -> case checkUniformSelfArgs d penv ks (Succ k) ts of
        Nothing -> Nothing
        Just rest -> Just (USAType l rest)
checkUniformSelfArgs d penv (KTy _ : ks) k (arg : ts) = case checkDeclBoundTy d arg of
    Nothing -> Nothing
    Just da -> case checkUniformSelfArgs d penv ks k ts of
        Nothing -> Nothing
        Just rest -> Just (USAIdx da rest)
checkUniformSelfArgs _ _ _ _ _ = Nothing

-- | Helper matching a retained 'ConSpine' equality for 'SPSelf'.
checkSelfSpine ::
    foreach (d :: Nat) (ks :: List Kind) (penv :: ParamEnv) (t :: Ty) (sp :: ConSpine) ->
    tConSpine t :~: sp ->
    Maybe (StrictPosTy d ks penv t)
checkSelfSpine d ks penv _ (IsConSpine d' ts) eq = case decEqNat d' d of
    Yes Refl -> case checkUniformSelfArgs d penv ks Zero ts of
        Nothing -> Nothing
        Just usa -> Just (SPSelf eq usa)
    No _ -> Nothing
checkSelfSpine _ _ _ _ NoConSpine _ = Nothing
checkSelfSpine _ _ _ _ IsCastSpine _ = Nothing

-- | Decide 'StrictPosTy'.
checkStrictPosTy ::
    foreach (d :: Nat) (ks :: List Kind) (penv :: ParamEnv) (t :: Ty) ->
    Maybe (StrictPosTy d ks penv t)
checkStrictPosTy d ks penv t = case checkDeclBoundTy d t of
    Just db -> Just (SPBase db)
    Nothing -> case checkSelfSpine d ks penv t (tConSpine t) Refl of
        Just sp -> Just sp
        Nothing -> case t of
            TArr _ mf mp a b -> case checkDeclBoundTy d mf of
                Nothing -> Nothing
                Just dmf -> case checkDeclBoundTy d mp of
                    Nothing -> Nothing
                    Just dmp -> case checkDeclBoundTy d a of
                        Nothing -> Nothing
                        Just da -> case checkStrictPosTy d ks penv b of
                            Nothing -> Nothing
                            Just spb -> Just (SPArr dmf dmp da spb)
            TPi _ _ mp a b -> case checkDeclBoundTy d mp of
                Nothing -> Nothing
                Just dmp -> case checkDeclBoundTy d a of
                    Nothing -> Nothing
                    Just da -> case checkStrictPosTy d ks (Nothing : penv) b of
                        Nothing -> Nothing
                        Just spb -> Just (SPPi dmp da spb)
            TAll _ mf (KTy a) b -> case checkDeclBoundTy d mf of
                Nothing -> Nothing
                Just dmf -> case checkDeclBoundTy d a of
                    Nothing -> Nothing
                    Just da -> case checkStrictPosTy d ks (Nothing : penv) b of
                        Nothing -> Nothing
                        Just spb -> Just (SPAllIdx dmf da spb)
            TCoArr t1 t2 b -> case checkDeclBoundTy d t1 of
                Nothing -> Nothing
                Just d1 -> case checkDeclBoundTy d t2 of
                    Nothing -> Nothing
                    Just d2 -> case checkStrictPosTy d ks (Nothing : penv) b of
                        Nothing -> Nothing
                        Just spb -> Just (SPCoArr d1 d2 spb)
            TCoArrR t1 t2 b -> case checkDeclBoundTy d t1 of
                Nothing -> Nothing
                Just d1 -> case checkDeclBoundTy d t2 of
                    Nothing -> Nothing
                    Just d2 -> case checkStrictPosTy d ks (Nothing : penv) b of
                        Nothing -> Nothing
                        Just spb -> Just (SPCoArrR d1 d2 spb)
            _ -> Nothing

-- | Decide 'StrictPosSlots'.
checkStrictPosSlots ::
    foreach (d :: Nat) (ks :: List Kind) (penv :: ParamEnv) (slots :: List Slot) ->
    Maybe (StrictPosSlots d ks penv slots)
checkStrictPosSlots _ _ _ [] = Just SPSNil
checkStrictPosSlots d ks penv (SEx (KTy a) : slots) = case checkDeclBoundTy d a of
    Nothing -> Nothing
    Just da -> case checkStrictPosSlots d ks (Nothing : penv) slots of
        Nothing -> Nothing
        Just rest -> Just (SPSExIdx da rest)
checkStrictPosSlots _ _ _ (SEx KType : _) = Nothing
checkStrictPosSlots _ _ _ (SEx (KUnboxed _) : _) = Nothing
checkStrictPosSlots _ _ _ (SEx (KFun _ _ _) : _) = Nothing
checkStrictPosSlots _ _ _ (SEx (KCoFun _ _ _) : _) = Nothing
checkStrictPosSlots d ks penv (SEq (MkEqn l r) : slots) = case checkDeclBoundTy d l of
    Nothing -> Nothing
    Just dl -> case checkDeclBoundTy d r of
        Nothing -> Nothing
        Just dr -> case checkStrictPosSlots d ks (Nothing : penv) slots of
            Nothing -> Nothing
            Just rest -> Just (SPSEq dl dr rest)
checkStrictPosSlots d ks penv (SEqR (MkEqn l r) : slots) = case checkDeclBoundTy d l of
    Nothing -> Nothing
    Just dl -> case checkDeclBoundTy d r of
        Nothing -> Nothing
        Just dr -> case checkStrictPosSlots d ks penv slots of
            Nothing -> Nothing
            Just rest -> Just (SPSEqR dl dr rest)
checkStrictPosSlots _ _ _ (SSizeOrd _ _ _ _ : _) = Nothing
checkStrictPosSlots d ks penv (SPrimField _ : slots) = case checkStrictPosSlots d ks penv slots of
    Nothing -> Nothing
    Just rest -> Just (SPSPrim rest)
checkStrictPosSlots d ks penv (SField mp f : slots) = case checkDeclBoundTy d mp of
    Nothing -> Nothing
    Just dmp -> case checkStrictPosTy d ks penv f of
        Nothing -> Nothing
        Just sf -> case checkStrictPosSlots d ks (Nothing : penv) slots of
            Nothing -> Nothing
            Just rest -> Just (SPSField dmp sf rest)

-- | Decide 'StrictPosCon'.
checkStrictPosCon ::
    foreach (d :: Nat) (ks :: List Kind) (con :: Con) ->
    Maybe (StrictPosCon d ks con)
checkStrictPosCon d ks (MkCon slots) = case checkStrictPosSlots d ks (paramEnv ks) slots of
    Nothing -> Nothing
    Just sps -> Just (StrictPosCon sps)

-- | Decide 'StrictPosCons'.
checkStrictPosCons ::
    foreach (d :: Nat) (ks :: List Kind) (cs :: List Con) ->
    Maybe (StrictPosCons d ks cs)
checkStrictPosCons _ _ [] = Just SPConsNil
checkStrictPosCons d ks (c : cs) = case checkStrictPosCon d ks c of
    Nothing -> Nothing
    Just sc -> case checkStrictPosCons d ks cs of
        Nothing -> Nothing
        Just scs -> Just (SPConsCons sc scs)

-- | Decide 'StrictPosDecl'.
checkStrictPosDecl ::
    foreach (d :: Nat) (decl :: Decl) ->
    Maybe (StrictPosDecl d decl)
checkStrictPosDecl d (MkDecl ks cs) = case checkLogicalParamKinds d ks of
    Nothing -> Nothing
    Just lks -> case checkStrictPosCons d ks cs of
        Nothing -> Nothing
        Just scs -> Just (SPDeclData lks scs)
checkStrictPosDecl d (MkNewDecl ks rep) = case checkLogicalParamKinds d ks of
    Nothing -> Nothing
    Just lks -> case checkDeclBoundTy d rep of
        Nothing -> Nothing
        Just drep -> Just (SPDeclNew lks drep)
checkStrictPosDecl _ (MkCoDecl _ _) = Nothing
checkStrictPosDecl _ (MkFamilyDecl _ _ _) = Nothing

-- | Decide 'StrictPosDecls'.
checkStrictPosDecls ::
    foreach (d :: Nat) (ds :: List Decl) ->
    Maybe (StrictPosDecls d ds)
checkStrictPosDecls _ [] = Just SPDeclsNil
checkStrictPosDecls d (decl : ds) = case checkStrictPosDecl d decl of
    Nothing -> Nothing
    Just sd -> case checkStrictPosDecls (Succ d) ds of
        Nothing -> Nothing
        Just sds -> Just (SPDeclsCons sd sds)

-- | Decide whether a signature satisfies Slice 10a strict positivity and guardedness.
checkLogicalSig :: foreach (sig :: Sig) -> Maybe (LogicalSig sig)
checkLogicalSig sig = checkStrictPosDecls Zero sig

-- | Helper: look up a declaration witness in a suffix starting at @base@.
strictPosDeclsAt ::
    forall base ds i decl.
    StrictPosDecls base ds ->
    Lookup ds i decl ->
    StrictPosDecl (addOffset base i) decl
strictPosDeclsAt SPDeclsNil l = case l of {}
strictPosDeclsAt (SPDeclsCons sd _) LHere = sd
strictPosDeclsAt (SPDeclsCons _ sds) (LThere l) = strictPosDeclsAt sds l

-- | Add an offset accumulator (tail-recursive so @addOffset Zero i@ needs no commutativity).
addOffset :: Nat -> Nat -> Nat
addOffset acc Zero = acc
addOffset acc (Succ n) = addOffset (Succ acc) n

-- | @addOffset Zero d@ equals @d@.
addOffsetZero :: foreach (acc :: Nat) (n :: Nat) -> addOffset (Succ acc) n :~: Succ (addOffset acc n)
addOffsetZero _ Zero = Refl
addOffsetZero acc (Succ n) = addOffsetZero (Succ acc) n

-- | @addOffset Zero d :~: d@.
addOffsetZeroId :: foreach (d :: Nat) -> addOffset Zero d :~: d
addOffsetZeroId Zero = Refl
addOffsetZeroId (Succ n) = case addOffsetZero Zero n of
    Refl -> case addOffsetZeroId n of
        Refl -> Refl

-- | Extract the 'StrictPosDecl' witness for declaration @d@ from a 'LogicalSig'.
strictPosDeclAt ::
    foreach (d :: Nat) ->
    LogicalSig sig ->
    Lookup sig d decl ->
    StrictPosDecl d decl
strictPosDeclAt d lsig l = case addOffsetZeroId d of
    Refl -> strictPosDeclsAt lsig l

-- | Weaken a 'DeclBoundTy' bound monotonically.
declBoundWeakenTy ::
    forall b1 b2 t.
    LE b1 b2 ->
    DeclBoundTy b1 t ->
    DeclBoundTy b2 t
declBoundWeakenTy _ DBVar = DBVar
declBoundWeakenTy _ DBMatch = DBMatch
declBoundWeakenTy _ DBMultiplicity = DBMultiplicity
declBoundWeakenTy _ DBMultOne = DBMultOne
declBoundWeakenTy _ DBMultMany = DBMultMany
declBoundWeakenTy le (DBMultMul dp dq) =
    DBMultMul (declBoundWeakenTy le dp) (declBoundWeakenTy le dq)
declBoundWeakenTy _ DBPrim = DBPrim
declBoundWeakenTy le (DBArr dmf dmp da db) =
    DBArr (declBoundWeakenTy le dmf) (declBoundWeakenTy le dmp) (declBoundWeakenTy le da) (declBoundWeakenTy le db)
declBoundWeakenTy le (DBPi dmp da db) =
    DBPi (declBoundWeakenTy le dmp) (declBoundWeakenTy le da) (declBoundWeakenTy le db)
declBoundWeakenTy le (DBAllIdx dmf da db) =
    DBAllIdx (declBoundWeakenTy le dmf) (declBoundWeakenTy le da) (declBoundWeakenTy le db)
declBoundWeakenTy le (DBCoArr d1 d2 db) =
    DBCoArr (declBoundWeakenTy le d1) (declBoundWeakenTy le d2) (declBoundWeakenTy le db)
declBoundWeakenTy le (DBCoArrR d1 d2 db) =
    DBCoArrR (declBoundWeakenTy le d1) (declBoundWeakenTy le d2) (declBoundWeakenTy le db)
declBoundWeakenTy le (DBCon lt) = DBCon (ltLeTrans lt le)
declBoundWeakenTy le (DBApp df da) =
    DBApp (declBoundWeakenTy le df) (declBoundWeakenTy le da)
declBoundWeakenTy le (DBPro lt dts dfs) =
    DBPro (ltLeTrans lt le) (declBoundWeakenTys le dts) (declBoundWeakenTys le dfs)
declBoundWeakenTy _ (DBTm nt) = DBTm nt

-- | Weaken a 'DeclBoundTys' bound monotonically.
declBoundWeakenTys ::
    forall b1 b2 ts.
    LE b1 b2 ->
    DeclBoundTys b1 ts ->
    DeclBoundTys b2 ts
declBoundWeakenTys _ DBTysNil = DBTysNil
declBoundWeakenTys le (DBTysCons dt dts) =
    DBTysCons (declBoundWeakenTy le dt) (declBoundWeakenTys le dts)

-- | Weaken a 'DeclBoundKind' bound monotonically.
declBoundWeakenKind ::
    forall b1 b2 k.
    LE b1 b2 ->
    DeclBoundKind b1 k ->
    DeclBoundKind b2 k
declBoundWeakenKind _ DBKType = DBKType
declBoundWeakenKind le (DBKTy da) = DBKTy (declBoundWeakenTy le da)

-- | Look up a parameter kind witness in 'LogicalParamKinds'.
logicalParamKindsAt ::
    LogicalParamKinds bound ks ->
    Lookup ks i k ->
    DeclBoundKind bound k
logicalParamKindsAt LPKNil l = case l of {}
logicalParamKindsAt (LPKCons dk _) LHere = dk
logicalParamKindsAt (LPKCons _ dks) (LThere l) = logicalParamKindsAt dks l

-- | Every @Just j@ in @penv@ satisfies @j < k@.
type AllJustLt :: ParamEnv -> Nat -> Type
data AllJustLt penv k where
    AJLNil :: AllJustLt [] k
    AJLNothing :: AllJustLt penv k -> AllJustLt (Nothing : penv) k
    AJLJust :: LTNat j k -> AllJustLt penv k -> AllJustLt (Just j : penv) k

-- | Monotonically raise the upper bound of 'AllJustLt'.
allJustLtSucc :: AllJustLt penv k -> AllJustLt penv (Succ k)
allJustLtSucc AJLNil = AJLNil
allJustLtSucc (AJLNothing rest) = AJLNothing (allJustLtSucc rest)
allJustLtSucc (AJLJust lt rest) = AJLJust (leSuccR lt) (allJustLtSucc rest)

-- | Extract @LTNat j k@ from a lookup into an 'AllJustLt' environment.
allJustLtLookup :: AllJustLt penv k -> Lookup penv x (Just j) -> LTNat j k
allJustLtLookup AJLNil l = case l of {}
allJustLtLookup (AJLNothing rest) (LThere l) = allJustLtLookup rest l
allJustLtLookup (AJLJust lt _) LHere = lt
allJustLtLookup (AJLJust _ rest) (LThere l) = allJustLtLookup rest l

-- | Every @Just idx@ stored in 'paramEnvAcc' satisfies @idx < k + countTypeParams ks@.
lookupParamEnvJust ::
    foreach (k :: Nat) ->
    AllJustLt acc k ->
    LogicalParamKinds bound ks ->
    Lookup (paramEnvAcc acc k ks) x (Just idx) ->
    LTNat idx (addOffset k (countTypeParams ks))
lookupParamEnvJust _ ajl LPKNil l = allJustLtLookup ajl l
lookupParamEnvJust k ajl (LPKCons DBKType dks) l =
    lookupParamEnvJust (Succ k) (AJLJust (leToLtSucc (leRefl k)) (allJustLtSucc ajl)) dks l
lookupParamEnvJust k ajl (LPKCons (DBKTy _) dks) l =
    lookupParamEnvJust k (AJLNothing ajl) dks l
