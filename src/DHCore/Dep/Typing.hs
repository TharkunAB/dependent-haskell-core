{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The judgments of the second kernel: kinding, coercions, index terms and
typing for index-disciplined Dependent Core. This module is the
specification. See Note [Contexts are telescopes], Note [Relevance] and
Note [Retained matches].
-}
module DHCore.Dep.Typing (
    Decl (..),
    Sig,
    Entry (..),
    shiftEntry (..),
    substEntry (..),
    substEntryAt0 (..),
    Lt (..),
    Lookup (..),
    LookupEntry (..),
    IdxDecl (..),
    IdxCons (..),
    IdxFields (..),
    WfKind (..),
    HasKind (..),
    KArgs (..),
    KFields (..),
    CoHas (..),
    CoArgs (..),
    Reflect (..),
    Reflects (..),
    HasType (..),
    ArgsOk (..),
    AltsOk (..),
    AltsROk (..),
    paramCtx (..),
    WfSig,
    WfDecls (..),
    WfCons (..),
    WfFields (..),
) where

import DHCore.Dep.Syntax
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

{- Note [Contexts are telescopes]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A context is a list of entries; index 0 is the most recent entry. The types
of an entry are relative to the entries after it in the list (the entries
that were in scope when it was bound). A binder conses its entry without a
change to the rest. A lookup at position @x@ shifts the entry @x + 1@ times
('LookupEntry'), so that its types are relative to the whole context.
-}

{- Note [Relevance]
~~~~~~~~~~~~~~~~~~~
Only type variables and retained term variables can occur in types: 'KVarT'
and 'KVarR' give them kinds, and no rule gives a kind to an ordinary term
variable or a coercion variable. A retained variable is bound by 'ELamR'
or by a field of a retained match ('ECaseR'). An argument of a retained
function and the scrutinee of a retained match are index terms ('Reflect').
Thus a reduction step substitutes only index terms into types. This is the
fragment of Core that we call index-disciplined Core; see PLAN.md.

A derivation of 'Reflect' contains the typing of the index term and the
kinding of its index form ('DHCore.Dep.Subst.reflectTyped' and
'DHCore.Dep.Subst.reflectKind'), so the rules of retained terms do not
have a separate typing premise for it.
-}

{- Note [Retained matches]
~~~~~~~~~~~~~~~~~~~~~~~~~~
In the fork's Core, an alternative of a match on a retained index binds the
fields and a coercion @scrut ~# C fields@. Here an alternative of
'ECaseR' is a retained function of the fields and then a function of that
coercion; 'altTy' gives its type. A match on a constructor tree applies the
alternative to the fields and to 'CoRefl' of the tree.
-}

{- | A datatype declaration: the kinds of the parameters, and for each
constructor the types of its fields. Parameter @j@ is @TVar j@ in the field
types.
-}
data Decl = MkDecl (List Kind) (List (List Ty))
    deriving (Eq, Show)

-- | A signature: the datatype declarations.
type Sig = List Decl

-- | An entry of a context.
data Entry
    = -- | A type variable of a kind.
      EType Kind
    | -- | An ordinary term variable of a type.
      ETerm Ty
    | -- | A retained term variable of a type.
      ERet Ty
    | -- | A coercion variable for @t1 ~ t2@.
      ECoer Ty Ty
    deriving (Eq, Show)

-- | Shift the types of an entry.
shiftEntry :: Nat -> Entry -> Entry
shiftEntry _ (EType k) = EType k
shiftEntry c (ETerm a) = ETerm (shiftTy c a)
shiftEntry c (ERet a) = ERet (shiftTy c a)
shiftEntry c (ECoer t1 t2) = ECoer (shiftTy c t1) (shiftTy c t2)

-- | Substitute a type in the types of an entry.
substEntry :: Nat -> Ty -> Entry -> Entry
substEntry _ _ (EType k) = EType k
substEntry c s (ETerm a) = ETerm (substTy c s a)
substEntry c s (ERet a) = ERet (substTy c s a)
substEntry c s (ECoer t1 t2) = ECoer (substTy c s t1) (substTy c s t2)

{- | Substitute at position 0 in an entry. This caller makes GHC certify
'substEntry' (repros/UncalledNotCertified).
-}
substEntryAt0 :: Ty -> Entry -> Entry
substEntryAt0 s en = substEntry Zero s en

-- | @Lt x n@ is evidence that @x < n@.
type Lt :: Nat -> Nat -> Type
data Lt x n where
    LtZero :: Lt Zero (Succ n)
    LtSucc :: Lt x n -> Lt (Succ x) (Succ n)

-- | @Lookup xs i x@ is evidence that @x@ is at position @i@ of @xs@.
type Lookup :: forall a. List a -> Nat -> a -> Type
data Lookup xs i x where
    Here :: Lookup (x : xs) Zero x
    There :: Lookup xs i x -> Lookup (y : xs) (Succ i) x

{- | @LookupEntry g x en@: the entry at position @x@ of the context @g@ is
@en@, with its types relative to the whole context. See Note [Contexts are
telescopes].
-}
type LookupEntry :: List Entry -> Nat -> Entry -> Type
data LookupEntry g x en where
    EHere :: LookupEntry (en : g) Zero (shiftEntry Zero en)
    EThere :: LookupEntry g x en -> LookupEntry (b : g) (Succ x) (shiftEntry Zero en)

{- | @IdxDecl sig d@: datatype @d@ is an index datatype: it has no
parameters, and each field of each constructor is an index datatype
without parameters.
-}
type IdxDecl :: Sig -> Nat -> Type
data IdxDecl sig d where
    MkIdxDecl :: Lookup sig d (MkDecl [] cs) -> IdxCons sig cs -> IdxDecl sig d

-- | Each field of each constructor is a datatype without parameters.
type IdxCons :: Sig -> List (List Ty) -> Type
data IdxCons sig cs where
    IdxConsNil :: IdxCons sig []
    IdxConsCons :: IdxFields sig fs -> IdxCons sig cs -> IdxCons sig (fs : cs)

-- | Each field is a datatype without parameters.
type IdxFields :: Sig -> List Ty -> Type
data IdxFields sig fs where
    IdxFieldsNil :: IdxFields sig []
    IdxFieldsCons :: Lookup sig d (MkDecl [] cs) -> IdxFields sig fs -> IdxFields sig (TCon d [] : fs)

-- | A well-formed kind.
type WfKind :: Sig -> Kind -> Type
data WfKind sig k where
    WfKType :: WfKind sig KType
    WfKIdx :: IdxDecl sig d -> WfKind sig (KIdx d)

-- | The kinding judgment. See Note [Relevance].
type HasKind :: Sig -> List Entry -> Ty -> Kind -> Type
data HasKind sig g t k where
    KVarT :: LookupEntry g x (EType k) -> HasKind sig g (TVar x) k
    KVarR :: LookupEntry g x (ERet (TCon d [])) -> HasKind sig g (TVar x) (KIdx d)
    KArr :: HasKind sig g a KType -> HasKind sig g b KType -> HasKind sig g (TArr a b) KType
    KAll :: WfKind sig k -> HasKind sig (EType k : g) b KType -> HasKind sig g (TAll k b) KType
    KPi :: IdxDecl sig d -> HasKind sig (ERet (TCon d []) : g) b KType -> HasKind sig g (TPi (TCon d []) b) KType
    KCoArr ::
        HasKind sig g t1 (KIdx d) ->
        HasKind sig g t2 (KIdx d) ->
        HasKind sig (ECoer t1 t2 : g) b KType ->
        HasKind sig g (TCoArr t1 t2 b) KType
    KCon :: Lookup sig d (MkDecl ks cs) -> KArgs sig g ts ks -> HasKind sig g (TCon d ts) KType
    KPro ::
        Lookup sig d (MkDecl [] cs) ->
        Lookup cs i fs ->
        KFields sig g ts fs ->
        HasKind sig g (TPro d i ts) (KIdx d)

-- | Each argument has the kind of its parameter.
type KArgs :: Sig -> List Entry -> List Ty -> List Kind -> Type
data KArgs sig g ts ks where
    KArgsNil :: KArgs sig g [] []
    KArgsCons :: HasKind sig g t k -> KArgs sig g ts ks -> KArgs sig g (t : ts) (k : ks)

-- | Each index term has the kind of its field (an index datatype).
type KFields :: Sig -> List Entry -> List Ty -> List Ty -> Type
data KFields sig g ts fs where
    KFieldsNil :: KFields sig g [] []
    KFieldsCons :: HasKind sig g t (KIdx d) -> KFields sig g ts fs -> KFields sig g (t : ts) (TCon d [] : fs)

-- | The coercion judgment: @co@ proves @t1 ~ t2@.
type CoHas :: Sig -> List Entry -> Co -> Ty -> Ty -> Type
data CoHas sig g co t1 t2 where
    CRefl :: CoHas sig g (CoRefl t) t t
    CSym :: CoHas sig g co t1 t2 -> CoHas sig g (CoSym co) t2 t1
    CTrans :: CoHas sig g c1 t1 t2 -> CoHas sig g c2 t2 t3 -> CoHas sig g (CoTrans c1 c2) t1 t3
    CVar :: LookupEntry g x (ECoer t1 t2) -> CoHas sig g (CoVar x) t1 t2
    CCon :: CoArgs sig g kos ts1 ts2 -> CoHas sig g (CoCon d kos) (TCon d ts1) (TCon d ts2)
    CPro :: CoArgs sig g kos ts1 ts2 -> CoHas sig g (CoPro d i kos) (TPro d i ts1) (TPro d i ts2)

-- | Each coercion relates the arguments at its position.
type CoArgs :: Sig -> List Entry -> List Co -> List Ty -> List Ty -> Type
data CoArgs sig g kos ts1 ts2 where
    CoArgsNil :: CoArgs sig g [] [] []
    CoArgsCons :: CoHas sig g co t1 t2 -> CoArgs sig g kos ts1 ts2 -> CoArgs sig g (co : kos) (t1 : ts1) (t2 : ts2)

{- | @Reflect sig g e i d@: @e@ is an index term of the index datatype @d@
(a retained variable or a constructor tree of index terms), and @i@ is its
type-level form. See Note [Relevance].
-}
type Reflect :: Sig -> List Entry -> Expr -> Ty -> Nat -> Type
data Reflect sig g e i d where
    RVar :: LookupEntry g x (ERet (TCon d [])) -> Reflect sig g (EVar x) (TVar x) d
    RCon ::
        Lookup sig d (MkDecl [] cs) ->
        Lookup cs j fs ->
        Reflects sig g es is fs ->
        Reflect sig g (ECon d j [] es) (TPro d j is) d

-- | 'Reflect' on the fields of a constructor, with the field types @fs@.
type Reflects :: Sig -> List Entry -> List Expr -> List Ty -> List Ty -> Type
data Reflects sig g es is fs where
    RNil :: Reflects sig g [] [] []
    RCons :: Reflect sig g e i d -> Reflects sig g es is fs -> Reflects sig g (e : es) (i : is) (TCon d [] : fs)

{- | The typing judgment.

The body type of an ordinary binder ('TyLam', 'TyLet' and 'TyCoApp') is in
the context with the binder. The rule removes the binder from it with a
substitution of 'junkTy': an ordinary variable or a coercion variable has no
kind, so it does not occur in a well-kinded type, and the substitution only
lowers the indices. A substitution, not a match with @shiftTy 0 b@, keeps
the result type computable from the derivation.
-}
type HasType :: Sig -> List Entry -> Expr -> Ty -> Type
data HasType sig g e a where
    TyVar :: LookupEntry g x (ETerm a) -> HasType sig g (EVar x) a
    TyVarR :: LookupEntry g x (ERet a) -> HasType sig g (EVar x) a
    TyLam :: HasKind sig g a KType -> HasType sig (ETerm a : g) e b -> HasType sig g (ELam a e) (TArr a (substTy Zero (TCon Zero []) b))
    TyLamR :: IdxDecl sig d -> HasType sig (ERet (TCon d []) : g) e b -> HasType sig g (ELamR (TCon d []) e) (TPi (TCon d []) b)
    TyApp :: HasType sig g f (TArr a b) -> HasType sig g e a -> HasType sig g (EApp f e) b
    TyAppR :: HasType sig g f (TPi (TCon d []) b) -> Reflect sig g e i d -> HasType sig g (EApp f e) (substTy Zero i b)
    TyTLam :: WfKind sig k -> HasType sig (EType k : g) e b -> HasType sig g (ETLam k e) (TAll k b)
    TyTApp :: HasType sig g e (TAll k b) -> HasKind sig g t k -> HasType sig g (ETApp e t) (substTy Zero t b)
    TyCoLam ::
        HasKind sig g t1 (KIdx d) ->
        HasKind sig g t2 (KIdx d) ->
        HasType sig (ECoer t1 t2 : g) e b ->
        HasType sig g (ECoLam t1 t2 e) (TCoArr t1 t2 b)
    TyCoApp ::
        HasType sig g f (TCoArr t1 t2 b) ->
        CoHas sig g co t1 t2 ->
        HasType sig g (ECoApp f co) (substTy Zero (TCon Zero []) b)
    TyCast :: HasType sig g e t1 -> CoHas sig g co t1 t2 -> HasKind sig g t2 KType -> HasType sig g (ECast e co) t2
    TyCon ::
        Lookup sig d (MkDecl ks cs) ->
        Lookup cs i fs ->
        KArgs sig g ts ks ->
        ArgsOk sig g es (substParamsList ts fs) ->
        HasType sig g (ECon d i ts es) (TCon d ts)
    TyCase ::
        HasType sig g e (TCon d ts) ->
        Lookup sig d (MkDecl ks cs) ->
        KArgs sig g ts ks ->
        HasKind sig g r KType ->
        AltsOk sig g alts cs ts r ->
        HasType sig g (ECase e r alts) r
    TyCaseR ::
        Reflect sig g e i d ->
        IdxDecl sig d ->
        Lookup sig d (MkDecl [] cs) ->
        HasKind sig g r KType ->
        AltsROk sig g alts cs i d Zero r ->
        HasType sig g (ECaseR e r alts) r
    TyLet ::
        HasKind sig g a KType ->
        HasType sig g e a ->
        HasType sig (ETerm a : g) b r ->
        HasType sig g (ELet a e b) (substTy Zero (TCon Zero []) r)
    TyFix :: HasKind sig g a KType -> HasType sig (ETerm a : g) e (shiftTy Zero a) -> HasType sig g (EFix a e) a

-- | Each expression has the type at its position.
type ArgsOk :: Sig -> List Entry -> List Expr -> List Ty -> Type
data ArgsOk sig g es ts where
    ArgsNil :: ArgsOk sig g [] []
    ArgsCons :: HasType sig g e t -> ArgsOk sig g es ts -> ArgsOk sig g (e : es) (t : ts)

{- | The alternatives of an ordinary match: one for each constructor, as a
function of the instantiated fields.
-}
type AltsOk :: Sig -> List Entry -> List Expr -> List (List Ty) -> List Ty -> Ty -> Type
data AltsOk sig g alts cs ts r where
    AltsNil :: AltsOk sig g [] [] ts r
    AltsCons ::
        HasType sig g alt (arrows (substParamsList ts fs) r) ->
        AltsOk sig g alts cs ts r ->
        AltsOk sig g (alt : alts) (fs : cs) ts r

{- | The alternatives of a retained match on the index term @i@ of datatype
@d@, from constructor @j@ on. See Note [Retained matches].
-}
type AltsROk :: Sig -> List Entry -> List Expr -> List (List Ty) -> Ty -> Nat -> Nat -> Ty -> Type
data AltsROk sig g alts cs i d j r where
    AltsRNil :: AltsROk sig g [] [] i d j r
    AltsRCons ::
        HasType sig g alt (altTy fs i d j r []) ->
        AltsROk sig g alts cs i d (Succ j) r ->
        AltsROk sig g (alt : alts) (fs : cs) i d j r

{- | The context of the parameters of a declaration: parameter @j@ is a type
variable at position @j@.
-}
paramCtx :: List Kind -> List Entry
paramCtx [] = []
paramCtx (k : ks) = EType k : paramCtx ks

-- | @WfFields sig ps fs@: each field type is a type in the parameters @ps@.
type WfFields :: Sig -> List Entry -> List Ty -> Type
data WfFields sig ps fs where
    WfFieldsNil :: WfFields sig ps []
    WfFieldsCons :: HasKind sig ps f KType -> WfFields sig ps fs -> WfFields sig ps (f : fs)

-- | The fields of each constructor are well formed in the parameters.
type WfCons :: Sig -> List Entry -> List (List Ty) -> Type
data WfCons sig ps cs where
    WfConsNil :: WfCons sig ps []
    WfConsCons :: WfFields sig ps fs -> WfCons sig ps cs -> WfCons sig ps (fs : cs)

{- | Each declaration is well formed: its kinds are well formed, and its
field types are well formed with its parameters as type variables.
-}
type WfDecls :: Sig -> List Decl -> Type
data WfDecls sig ds where
    WfDeclsNil :: WfDecls sig []
    WfDeclsCons :: WfCons sig (paramCtx ks) cs -> WfDecls sig ds -> WfDecls sig (MkDecl ks cs : ds)

-- | A well-formed signature.
type WfSig :: Sig -> Type
type WfSig sig = WfDecls sig sig
