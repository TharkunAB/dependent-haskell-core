{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The syntax of the second kernel: kinds, types, coercions and
expressions of index-disciplined Dependent Core, with one de Bruijn
namespace for all variables.

See Note [One namespace] and Note [Substitution with three replacements].
-}
module DHCore.Dep.Syntax (
    Kind (..),
    Ty (..),
    Co (..),
    Expr (..),
    shiftTy (..),
    shiftTys (..),
    substVar (..),
    substTy (..),
    substTys (..),
    instTy (..),
    shiftCo (..),
    shiftCos (..),
    substCoVar (..),
    substCo (..),
    substCos (..),
    shiftE (..),
    shiftEs (..),
    substEVar (..),
    substE (..),
    substEs (..),
    reflect (..),
    reflects (..),
    junkTy (..),
    junkCo (..),
    junkE (..),
    substTermE (..),
    substTypeE (..),
    substCoerE (..),
    nthTy (..),
    substParams (..),
    substParamsList (..),
    arrows (..),
    snocTy (..),
    appendTys (..),
    altTy (..),
    applyArgs (..),
) where

import DHCore.Type (shiftVar, thick)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

{- Note [One namespace]
~~~~~~~~~~~~~~~~~~~~~~~
Types mention term variables ('TVar' is also the form of @TermVarTy@), so
type variables, term variables and coercion variables share one de Bruijn
namespace, as in GHC Core and in the DC calculus. A context is a telescope
of entries (see "DHCore.Dep.Typing"). Each binder of each syntax category
binds index 0: 'TAll' binds a type variable, 'TPi' a retained term variable,
'TCoArr' a coercion variable, and 'ELam', 'ELamR', 'ETLam', 'ECoLam',
'ELet' and 'EFix' bind the variable of their kind.

Thus one shift function and one substitution function on each syntax
category serve all kinds of variables. The typing rules decide which
variable may occur where.
-}

{- Note [Substitution with three replacements]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A variable can occur in a type position ('TVar'), in a coercion position
('CoVar') and in an expression position ('EVar'). 'substE' therefore takes
one replacement for each position. The callers give the replacements that
fit the kind of the variable:

  * a type variable: the type, 'junkCo' and 'junkE' ('substTypeE');
  * a term variable: its index form ('reflect'), 'junkCo' and the
    expression ('substTermE');
  * a coercion variable: 'junkTy', the coercion and 'junkE' ('substCoerE').

The typing rules ensure that a variable occurs only in the positions of its
kind, so the junk replacements never occur in a well-typed result. With one
substitution function, one set of commutation lemmas and one substitution
lemma for typing cover all binders.
-}

{- | Kinds: the kind of types, and the kind of the values of an index
datatype (a datatype without parameters, such as @Nat@).
-}
data Kind
    = KType
    | KIdx Nat
    deriving (Eq, Show)

-- | Types and index terms.
data Ty
    = {- | A variable: a type variable, or a retained term variable
      (@TermVarTy@).
      -}
      TVar Nat
    | -- | An ordinary function type.
      TArr Ty Ty
    | -- | An erased universal type (@forall@). The body binds index 0.
      TAll Kind Ty
    | {- | A dependent function type (@foreach@). The body binds index 0, a
      retained term variable of the domain type.
      -}
      TPi Ty Ty
    | -- | A function of a coercion for @t1 ~ t2@. The body binds index 0.
      TCoArr Ty Ty Ty
    | -- | A datatype applied to its arguments (types and index terms).
      TCon Nat (List Ty)
    | {- | A promoted constructor: the datatype, the constructor and the
      index terms of the fields.
      -}
      TPro Nat Nat (List Ty)
    deriving (Eq, Show)

-- | Nominal coercions.
data Co
    = CoVar Nat
    | CoRefl Ty
    | CoSym Co
    | CoTrans Co Co
    | -- | Congruence through a datatype.
      CoCon Nat (List Co)
    | -- | Congruence through a promoted constructor.
      CoPro Nat Nat (List Co)
    deriving (Eq, Show)

-- | Expressions.
data Expr
    = EVar Nat
    | -- | An ordinary lambda: the variable cannot occur in types.
      ELam Ty Expr
    | -- | A retained lambda (@foreach@): the variable can occur in types.
      ELamR Ty Expr
    | EApp Expr Expr
    | -- | A type lambda with the kind of its variable.
      ETLam Kind Expr
    | ETApp Expr Ty
    | -- | A coercion lambda for @t1 ~ t2@.
      ECoLam Ty Ty Expr
    | ECoApp Expr Co
    | ECast Expr Co
    | {- | A saturated constructor: datatype, constructor, type arguments
      (types and index terms) and fields.
      -}
      ECon Nat Nat (List Ty) (List Expr)
    | -- | An ordinary match. Each alternative is a function of the fields.
      ECase Expr Ty (List Expr)
    | {- | A retained match. Each alternative is a retained function of the
      fields, then a function of the refinement coercion.
      -}
      ECaseR Expr Ty (List Expr)
    | ELet Ty Expr Expr
    | EFix Ty Expr
    deriving (Eq, Show)

-- | Make a gap for a new variable at position @c@ in a type.
shiftTy :: Nat -> Ty -> Ty
shiftTy c (TVar x) = TVar (shiftVar c x)
shiftTy c (TArr a b) = TArr (shiftTy c a) (shiftTy c b)
shiftTy c (TAll k b) = TAll k (shiftTy (Succ c) b)
shiftTy c (TPi a b) = TPi (shiftTy c a) (shiftTy (Succ c) b)
shiftTy c (TCoArr t1 t2 b) = TCoArr (shiftTy c t1) (shiftTy c t2) (shiftTy (Succ c) b)
shiftTy c (TCon d ts) = TCon d (shiftTys c ts)
shiftTy c (TPro d i ts) = TPro d i (shiftTys c ts)

-- | 'shiftTy' on each type of a list.
shiftTys :: Nat -> List Ty -> List Ty
shiftTys _ [] = []
shiftTys c (t : ts) = shiftTy c t : shiftTys c ts

-- | The result of a substitution at one variable occurrence.
substVar :: Ty -> Maybe Nat -> Ty
substVar s Nothing = s
substVar _ (Just y) = TVar y

{- | Substitute @s@ for the variable at position @c@ in a type, and remove
@c@ from the scope.
-}
substTy :: Nat -> Ty -> Ty -> Ty
substTy c s (TVar x) = substVar s (thick c x)
substTy c s (TArr a b) = TArr (substTy c s a) (substTy c s b)
substTy c s (TAll k b) = TAll k (substTy (Succ c) (shiftTy Zero s) b)
substTy c s (TPi a b) = TPi (substTy c s a) (substTy (Succ c) (shiftTy Zero s) b)
substTy c s (TCoArr t1 t2 b) =
    TCoArr (substTy c s t1) (substTy c s t2) (substTy (Succ c) (shiftTy Zero s) b)
substTy c s (TCon d ts) = TCon d (substTys c s ts)
substTy c s (TPro d i ts) = TPro d i (substTys c s ts)

-- | 'substTy' on each type of a list.
substTys :: Nat -> Ty -> List Ty -> List Ty
substTys _ _ [] = []
substTys c s (t : ts) = substTy c s t : substTys c s ts

{- | Instantiate the bound variable of a body: @instTy b s@ is @b@ with @s@
for index 0. A caller of 'substTy' and 'substTys' in this module, so that
GHC certifies them (repros/UncalledNotCertified).
-}
instTy :: Ty -> Ty -> Ty
instTy b s = substTy Zero s b

-- | Make a gap for a new variable at position @c@ in a coercion.
shiftCo :: Nat -> Co -> Co
shiftCo c (CoVar x) = CoVar (shiftVar c x)
shiftCo c (CoRefl t) = CoRefl (shiftTy c t)
shiftCo c (CoSym k) = CoSym (shiftCo c k)
shiftCo c (CoTrans k1 k2) = CoTrans (shiftCo c k1) (shiftCo c k2)
shiftCo c (CoCon d ks) = CoCon d (shiftCos c ks)
shiftCo c (CoPro d i ks) = CoPro d i (shiftCos c ks)

-- | 'shiftCo' on each coercion of a list.
shiftCos :: Nat -> List Co -> List Co
shiftCos _ [] = []
shiftCos c (k : ks) = shiftCo c k : shiftCos c ks

-- | The result of a substitution at one coercion variable occurrence.
substCoVar :: Co -> Maybe Nat -> Co
substCoVar s Nothing = s
substCoVar _ (Just y) = CoVar y

{- | Substitute for the variable at position @c@ in a coercion: @sTy@ in
types and @sCo@ at coercion variables. See Note [Substitution with three
replacements].
-}
substCo :: Nat -> Ty -> Co -> Co -> Co
substCo c _ sCo (CoVar x) = substCoVar sCo (thick c x)
substCo c sTy _ (CoRefl t) = CoRefl (substTy c sTy t)
substCo c sTy sCo (CoSym k) = CoSym (substCo c sTy sCo k)
substCo c sTy sCo (CoTrans k1 k2) = CoTrans (substCo c sTy sCo k1) (substCo c sTy sCo k2)
substCo c sTy sCo (CoCon d ks) = CoCon d (substCos c sTy sCo ks)
substCo c sTy sCo (CoPro d i ks) = CoPro d i (substCos c sTy sCo ks)

-- | 'substCo' on each coercion of a list.
substCos :: Nat -> Ty -> Co -> List Co -> List Co
substCos _ _ _ [] = []
substCos c sTy sCo (k : ks) = substCo c sTy sCo k : substCos c sTy sCo ks

-- | Make a gap for a new variable at position @c@ in an expression.
shiftE :: Nat -> Expr -> Expr
shiftE c (EVar x) = EVar (shiftVar c x)
shiftE c (ELam a b) = ELam (shiftTy c a) (shiftE (Succ c) b)
shiftE c (ELamR a b) = ELamR (shiftTy c a) (shiftE (Succ c) b)
shiftE c (EApp f e) = EApp (shiftE c f) (shiftE c e)
shiftE c (ETLam k b) = ETLam k (shiftE (Succ c) b)
shiftE c (ETApp e t) = ETApp (shiftE c e) (shiftTy c t)
shiftE c (ECoLam t1 t2 b) = ECoLam (shiftTy c t1) (shiftTy c t2) (shiftE (Succ c) b)
shiftE c (ECoApp e k) = ECoApp (shiftE c e) (shiftCo c k)
shiftE c (ECast e k) = ECast (shiftE c e) (shiftCo c k)
shiftE c (ECon d i ts es) = ECon d i (shiftTys c ts) (shiftEs c es)
shiftE c (ECase e r alts) = ECase (shiftE c e) (shiftTy c r) (shiftEs c alts)
shiftE c (ECaseR e r alts) = ECaseR (shiftE c e) (shiftTy c r) (shiftEs c alts)
shiftE c (ELet a e b) = ELet (shiftTy c a) (shiftE c e) (shiftE (Succ c) b)
shiftE c (EFix a e) = EFix (shiftTy c a) (shiftE (Succ c) e)

-- | 'shiftE' on each expression of a list.
shiftEs :: Nat -> List Expr -> List Expr
shiftEs _ [] = []
shiftEs c (e : es) = shiftE c e : shiftEs c es

-- | The result of a substitution at one term variable occurrence.
substEVar :: Expr -> Maybe Nat -> Expr
substEVar s Nothing = s
substEVar _ (Just y) = EVar y

{- | Substitute for the variable at position @c@ in an expression: @sTy@ in
types, @sCo@ at coercion variables and @sE@ at term variables. See Note
[Substitution with three replacements].
-}
substE :: Nat -> Ty -> Co -> Expr -> Expr -> Expr
substE c _ _ sE (EVar x) = substEVar sE (thick c x)
substE c sTy sCo sE (ELam a b) =
    ELam (substTy c sTy a) (substE (Succ c) (shiftTy Zero sTy) (shiftCo Zero sCo) (shiftE Zero sE) b)
substE c sTy sCo sE (ELamR a b) =
    ELamR (substTy c sTy a) (substE (Succ c) (shiftTy Zero sTy) (shiftCo Zero sCo) (shiftE Zero sE) b)
substE c sTy sCo sE (EApp f e) = EApp (substE c sTy sCo sE f) (substE c sTy sCo sE e)
substE c sTy sCo sE (ETLam k b) =
    ETLam k (substE (Succ c) (shiftTy Zero sTy) (shiftCo Zero sCo) (shiftE Zero sE) b)
substE c sTy sCo sE (ETApp e t) = ETApp (substE c sTy sCo sE e) (substTy c sTy t)
substE c sTy sCo sE (ECoLam t1 t2 b) =
    ECoLam
        (substTy c sTy t1)
        (substTy c sTy t2)
        (substE (Succ c) (shiftTy Zero sTy) (shiftCo Zero sCo) (shiftE Zero sE) b)
substE c sTy sCo sE (ECoApp e k) = ECoApp (substE c sTy sCo sE e) (substCo c sTy sCo k)
substE c sTy sCo sE (ECast e k) = ECast (substE c sTy sCo sE e) (substCo c sTy sCo k)
substE c sTy sCo sE (ECon d i ts es) = ECon d i (substTys c sTy ts) (substEs c sTy sCo sE es)
substE c sTy sCo sE (ECase e r alts) =
    ECase (substE c sTy sCo sE e) (substTy c sTy r) (substEs c sTy sCo sE alts)
substE c sTy sCo sE (ECaseR e r alts) =
    ECaseR (substE c sTy sCo sE e) (substTy c sTy r) (substEs c sTy sCo sE alts)
substE c sTy sCo sE (ELet a e b) =
    ELet
        (substTy c sTy a)
        (substE c sTy sCo sE e)
        (substE (Succ c) (shiftTy Zero sTy) (shiftCo Zero sCo) (shiftE Zero sE) b)
substE c sTy sCo sE (EFix a e) =
    EFix (substTy c sTy a) (substE (Succ c) (shiftTy Zero sTy) (shiftCo Zero sCo) (shiftE Zero sE) e)

-- | 'substE' on each expression of a list.
substEs :: Nat -> Ty -> Co -> Expr -> List Expr -> List Expr
substEs _ _ _ _ [] = []
substEs c sTy sCo sE (e : es) = substE c sTy sCo sE e : substEs c sTy sCo sE es

{- | The index form of an expression: a variable becomes a type variable
(@TermVarTy@), and a constructor becomes a promoted constructor. Other
expressions are not index terms; their result is 'junkTy' (written out, so
that GHC certifies the function), and the typing rules do not use it. See the judgment 'DHCore.Dep.Typing.Reflect'.
-}
reflect :: Expr -> Ty
reflect (EVar x) = TVar x
reflect (ECon d i _ es) = TPro d i (reflects es)
reflect (ELam _ _) = TCon Zero []
reflect (ELamR _ _) = TCon Zero []
reflect (EApp _ _) = TCon Zero []
reflect (ETLam _ _) = TCon Zero []
reflect (ETApp _ _) = TCon Zero []
reflect (ECoLam _ _ _) = TCon Zero []
reflect (ECoApp _ _) = TCon Zero []
reflect (ECast _ _) = TCon Zero []
reflect (ECase _ _ _) = TCon Zero []
reflect (ECaseR _ _ _) = TCon Zero []
reflect (ELet _ _ _) = TCon Zero []
reflect (EFix _ _) = TCon Zero []

-- | 'reflect' on each expression of a list.
reflects :: List Expr -> List Ty
reflects [] = []
reflects (e : es) = reflect e : reflects es

{- | A replacement for a position that the substituted variable cannot have.
See Note [Substitution with three replacements].
-}
junkTy :: Ty
junkTy = TCon Zero []

-- | See 'junkTy'.
junkCo :: Co
junkCo = CoRefl junkTy

-- | See 'junkTy'.
junkE :: Expr
junkE = EVar Zero

-- | Substitute an expression for the term variable at position @c@.
substTermE :: Nat -> Expr -> Expr -> Expr
substTermE c s e = substE c (reflect s) junkCo s e

-- | Substitute a type for the type variable at position @c@.
substTypeE :: Nat -> Ty -> Expr -> Expr
substTypeE c t e = substE c t junkCo junkE e

-- | Substitute a coercion for the coercion variable at position @c@.
substCoerE :: Nat -> Co -> Expr -> Expr
substCoerE c k e = substE c junkTy k junkE e

{- | The type at position @x@ of a list. A position out of range gives
@TVar x@; the typing rules use 'nthTy' only on lists of the right length.
-}
nthTy :: List Ty -> Nat -> Ty
nthTy [] x = TVar x
nthTy (t : _) Zero = t
nthTy (_ : ts) (Succ x) = nthTy ts x

{- | Substitute the arguments of a datatype for its parameters in the type
of a constructor field. Parameter @j@ is @TVar j@ in the field types. Under
a binder, index 0 is the bound variable and the arguments move up by one.
-}
substParams :: List Ty -> Ty -> Ty
substParams ts (TVar x) = nthTy ts x
substParams ts (TArr a b) = TArr (substParams ts a) (substParams ts b)
substParams ts (TAll k b) = TAll k (substParams (TVar Zero : shiftTys Zero ts) b)
substParams ts (TPi a b) = TPi (substParams ts a) (substParams (TVar Zero : shiftTys Zero ts) b)
substParams ts (TCoArr t1 t2 b) =
    TCoArr (substParams ts t1) (substParams ts t2) (substParams (TVar Zero : shiftTys Zero ts) b)
substParams ts (TCon d us) = TCon d (substParamsList ts us)
substParams ts (TPro d i us) = TPro d i (substParamsList ts us)

-- | 'substParams' on each type of a list.
substParamsList :: List Ty -> List Ty -> List Ty
substParamsList _ [] = []
substParamsList ts (u : us) = substParams ts u : substParamsList ts us

-- | @arrows [f1, .., fk] r@ is the type @f1 -> .. -> fk -> r@.
arrows :: List Ty -> Ty -> Ty
arrows [] r = r
arrows (f : fs) r = TArr f (arrows fs r)

-- | Add a type at the end of a list.
snocTy :: List Ty -> Ty -> List Ty
snocTy [] t = [t]
snocTy (u : us) t = u : snocTy us t

-- | Append two lists of types.
appendTys :: List Ty -> List Ty -> List Ty
appendTys [] ts = ts
appendTys (u : us) ts = u : appendTys us ts

{- | The type of an alternative of a retained match: a retained function of
the fields, then a function of the coercion @i ~ C fields@, then the
result. The fields @fs@ are closed types (index datatypes). @acc@ holds the
index forms of the fields that the alternative has bound so far; at the
top it is empty. See Note [Retained matches] in "DHCore.Dep.Typing".
-}
altTy :: List Ty -> Ty -> Nat -> Nat -> Ty -> List Ty -> Ty
altTy [] i d j r acc = TCoArr i (TPro d j acc) (shiftTy Zero r)
altTy (f : fs) i d j r acc =
    TPi f (altTy fs (shiftTy Zero i) d j (shiftTy Zero r) (snocTy (shiftTys Zero acc) (TVar Zero)))

-- | Apply a function to a list of arguments, from left to right.
applyArgs :: Expr -> List Expr -> Expr
applyArgs f [] = f
applyArgs f (e : es) = applyArgs (EApp f e) es
