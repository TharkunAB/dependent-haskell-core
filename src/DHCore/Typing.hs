{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The typing rules of the kernel language. This module is the
specification: the checker in "DHCore.Check" builds values of these types.

See Note [Typing rules as the trusted base].
-}
module DHCore.Typing (
    Decl (..),
    Sig,
    Lt (..),
    Lookup (..),
    WfTy (..),
    WfArgs (..),
    WfFields (..),
    WfCons (..),
    WfDecls (..),
    WfSig,
    arrows (..),
    HasType (..),
    ArgsOk (..),
    AltsOk (..),
) where

import DHCore.Expr (Expr (..))
import DHCore.Type (Ty (..), instTy, shiftTys, substParamsList)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

{- Note [Typing rules as the trusted base]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A kernel is the part of a proof checker that a user must trust. In the Lean 4
kernel, the trusted part is the C++ type checker. Lean4Lean writes the checker
again in Lean and gives a separate specification of the typing judgment, so
that a proof can relate the two.

Here the specification and the checker are in one language. The datatype
'HasType' is the typing judgment. Each constructor is one typing rule. A value
of type @HasType sig n g e a@ is a typing derivation. The checker returns such
a derivation, or a refutation that no derivation exists. Thus the checker is
sound and complete by construction, and the trusted base is:

  1. the constructors of the judgments in this module;
  2. the functions that these constructors use in their indices
     ('shiftTys', 'instTy', 'substParamsList' and 'arrows');
  3. the judgment 'WfSig' for signatures. See Note [Well-formed
     signatures];
  4. the Dependent Haskell type checker and Core Lint;
  5. the totality of the checker. See Note [Forcing derivations] in
     "DHCore.Check".

The judgment @HasType sig n g e a@ means: with the datatypes @sig@, @n@ type
variables in scope and term variables of types @g@, expression @e@ has type
@a@. A type variable is an index below @n@. Index 0 of @g@ is the most recent
term variable.
-}

{- | A datatype declaration: the number of type parameters, and for each
constructor the types of its fields. Parameter @j@ is @TVar j@ in the field
types. See 'DHCore.Type.substParams'.
-}
data Decl = MkDecl Nat (List (List Ty))
    deriving (Eq, Show)

{- | A signature: the datatype declarations. A 'TCon' refers to a declaration
by its position.
-}
type Sig = List Decl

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

{- | @WfTy sig n t@ is evidence that @t@ is well formed: all free type
variables of @t@ are below @n@, and each datatype has a declaration with
the right number of type arguments.
-}
type WfTy :: Sig -> Nat -> Ty -> Type
data WfTy sig n t where
    WfVar :: Lt x n -> WfTy sig n (TVar x)
    WfArr :: WfTy sig n a -> WfTy sig n b -> WfTy sig n (TArr a b)
    WfAll :: WfTy sig (Succ n) b -> WfTy sig n (TAll b)
    WfCon :: Lookup sig d (MkDecl k cs) -> WfArgs sig n ts k -> WfTy sig n (TCon d ts)

{- | @WfArgs sig n ts k@ is evidence that @ts@ is a list of @k@ well-formed
types.
-}
type WfArgs :: Sig -> Nat -> List Ty -> Nat -> Type
data WfArgs sig n ts k where
    WfNil :: WfArgs sig n [] Zero
    WfCons :: WfTy sig n t -> WfArgs sig n ts k -> WfArgs sig n (t : ts) (Succ k)

{- Note [Well-formed signatures]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The rules for constructors and case instantiate the field types of a
declaration with 'substParamsList'. A parameter index out of range has no
argument, and 'DHCore.Type.nthTy' keeps it as a type variable. Thus a field
type with a free index (for example @MkDecl 0 [[TVar 0]]@) refers to a type
variable of the use site, and a constructor can then hide a 'Bool' and a case
can give it back as a 'Nat'. The typing rules do not check the signature,
so a derivation is evidence only together with @WfSig sig@: each field type
of a declaration with @k@ parameters is well formed with @k@ type variables.
'DHCore.Check.checkClosed' checks the signature before it checks the
expression.
-}

{- | @WfFields sig k fs@: each type of @fs@ is well formed with @k@ type
variables.
-}
type WfFields :: Sig -> Nat -> List Ty -> Type
data WfFields sig k fs where
    WfFieldsNil :: WfFields sig k []
    WfFieldsCons :: WfTy sig k f -> WfFields sig k fs -> WfFields sig k (f : fs)

{- | @WfCons sig k cs@: the fields of each constructor of @cs@ are well formed
with @k@ type variables.
-}
type WfCons :: Sig -> Nat -> List (List Ty) -> Type
data WfCons sig k cs where
    WfConsNil :: WfCons sig k []
    WfConsCons :: WfFields sig k fs -> WfCons sig k cs -> WfCons sig k (fs : cs)

-- | @WfDecls sig ds@: each declaration of @ds@ is well formed in @sig@.
type WfDecls :: Sig -> List Decl -> Type
data WfDecls sig ds where
    WfDeclsNil :: WfDecls sig []
    WfDeclsCons :: WfCons sig k cs -> WfDecls sig ds -> WfDecls sig (MkDecl k cs : ds)

-- | A well-formed signature. See Note [Well-formed signatures].
type WfSig :: Sig -> Type
type WfSig sig = WfDecls sig sig

-- | @arrows [f1, .., fk] r@ is the type @f1 -> .. -> fk -> r@.
arrows :: List Ty -> Ty -> Ty
arrows [] r = r
arrows (f : fs) r = TArr f (arrows fs r)

{- | The typing judgment. See Note [Typing rules as the trusted base].

The premise @WfArgs sig n ts k@ of 'TyCase' follows from the other
premises when the context is well formed. It is part of the rule because
the preservation proof needs the number of type arguments.
-}
type HasType :: Sig -> Nat -> List Ty -> Expr -> Ty -> Type
data HasType sig n g e a where
    TyVar :: Lookup g x a -> HasType sig n g (EVar x) a
    TyLam :: WfTy sig n a -> HasType sig n (a : g) e b -> HasType sig n g (ELam a e) (TArr a b)
    TyApp :: HasType sig n g f (TArr a b) -> HasType sig n g e a -> HasType sig n g (EApp f e) b
    TyTLam :: HasType sig (Succ n) (shiftTys Zero g) e b -> HasType sig n g (ETLam e) (TAll b)
    TyTApp :: WfTy sig n t -> HasType sig n g e (TAll b) -> HasType sig n g (ETApp e t) (instTy b t)
    TyCon ::
        Lookup sig d (MkDecl k cs) ->
        Lookup cs i fs ->
        WfArgs sig n ts k ->
        ArgsOk sig n g es (substParamsList ts fs) ->
        HasType sig n g (ECon d i ts es) (TCon d ts)
    TyCase ::
        HasType sig n g e (TCon d ts) ->
        Lookup sig d (MkDecl k cs) ->
        WfArgs sig n ts k ->
        WfTy sig n r ->
        AltsOk sig n g alts cs ts r ->
        HasType sig n g (ECase e r alts) r
    TyLet :: WfTy sig n a -> HasType sig n g e a -> HasType sig n (a : g) b r -> HasType sig n g (ELet a e b) r
    TyFix :: WfTy sig n a -> HasType sig n (a : g) e a -> HasType sig n g (EFix a e) a

{- | @ArgsOk sig n g es ts@: each expression of @es@ has the type at the same
position of @ts@.
-}
type ArgsOk :: Sig -> Nat -> List Ty -> List Expr -> List Ty -> Type
data ArgsOk sig n g es ts where
    ArgsNil :: ArgsOk sig n g [] []
    ArgsCons :: HasType sig n g e t -> ArgsOk sig n g es ts -> ArgsOk sig n g (e : es) (t : ts)

{- | @AltsOk sig n g alts cs ts r@: there is one alternative for each
constructor of @cs@, and each alternative is a function from the
instantiated field types to @r@. See Note [Case alternatives as functions]
in "DHCore.Expr".
-}
type AltsOk :: Sig -> Nat -> List Ty -> List Expr -> List (List Ty) -> List Ty -> Ty -> Type
data AltsOk sig n g alts cs ts r where
    AltsNil :: AltsOk sig n g [] [] ts r
    AltsCons ::
        HasType sig n g alt (arrows (substParamsList ts fs) r) ->
        AltsOk sig n g alts cs ts r ->
        AltsOk sig n g (alt : alts) (fs : cs) ts r
