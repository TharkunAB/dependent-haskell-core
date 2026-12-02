{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Signatures of the second kernel: datatype declarations, list lookups,
and 'TTm'-free slot and representation types.

See Note [Slot and representation types].
-}
module DHCore.Dep.Sig (
    Eqn (..),
    Slot (..),
    Con (..),
    Decl (..),
    declParams (..),
    declKind (..),
    envTysFrom (..),
    instSlotAt (..),
    slotOrder (..),
    FieldsOf (..),
    fieldsOfUnique (..),
    galtTy (..),
    Sig,
    Lookup (..),
    lookupUnique,
    LE (..),
    LTNat,
    NoTmKind (..),
    NoTmTy (..),
    NoTmTys (..),
    Role (..),
    RoleTable,
    composeRole (..),
    rolesOf (..),
    revAppendRoles (..),
    revRoles (..),
    roleSlack (..),
    Is (..),
    Is2 (..),
    lookupVal (..),
) where

import DHCore.Dep.Syntax
import Data.Kind (Type)
import Data.List.Dependent.All (Lookup (..), lookupUnique)
import Data.Nat.Dependent (LE (..), LTNat, Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Slot and representation types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A constructor slot type (equation side or field type) or a newtype
representation type contains no expression form ('NoTmTy', no 'TTm').
Because 'substParams' drops 'TTm', 'NoTmTy' ensures that parameter
instantiation preserves kinding, agreement, and joinability on every
slot and representation type, including higher-order function fields
('TArr', 'TAll', 'TPi', 'TCoArr'). The kinding of each slot type or
representation type in its parameter context scopes it.

A constructor is a telescope (Note [Constructor telescopes]). The sides of
its equations and its fields are 'TTm'-free types over the parameters, the
existential slots and the retained fields before them.
-}

{- Note [Constructor telescopes]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A constructor is a telescope of slots in source order, as in Pico
(Eisenberg's thesis, chapter 5): existential type variables ('SEx'),
equations ('SEq'), ordinary fields ('SField') and retained fields ('SRField')
in any order. @VCons :: forall a n m. (n ~ S m) => a -> Vec a m -> Vec a n@
has the existential @m@, the equation @n ~ S m@ and two fields. Parameter
kinds and constructor slots use standard de Bruijn telescope order: each
parameter, 'SEx' slot, or 'SRField' slot conses onto the front of the scope
(most recent binder at index 0). A slot type mentions only the parameters,
'SEx' slots, and 'SRField' slots before it. A vanilla constructor has only
'SField' slots.

The slot types of a constructor ('instSlotAt' and 'SlotAt') follow the
telescope: an 'SEx KType' slot emits no slot type, an 'SEx (KTy f)' slot
emits its domain type @f@, an 'SEq' slot emits its left and right sides, and
an 'SField' or 'SRField' slot emits its field type. The coercions 'CoField',
'CoFieldR', and 'RCoField' and the push of a cast into a constructor address
slot types by position. A construction @ECon d i ts ord xs kos es@ gives the
'SEx', 'SEq', and field slots in telescope order in its three lists, with
@ord@ the tags of the telescope ('slotOrder'), so the step relation and
erasure apply the arguments in telescope order without the signature. The
typing rule ties @ord@ to the telescope of the constructor.
-}

-- | An equation @l ~ r@ of a constructor.
data Eqn = MkEqn Ty Ty
    deriving (Eq, Show)

-- | One slot of a constructor telescope. See Note [Constructor telescopes].
data Slot
    = -- | An existential type variable of the given kind.
      SEx Kind
    | -- | An equation.
      SEq Eqn
    | -- | A field of the given type.
      SField Ty
    | {- | A retained field: of an index type @TCon d []@. It has a position
      after the slots before it, and later slot types can mention the
      field value at that position.
      -}
      SRField Ty
    deriving (Eq, Show)

-- | A constructor: its telescope. See Note [Constructor telescopes].
data Con = MkCon (List Slot)
    deriving (Eq, Show)

-- | A type declaration: an algebraic datatype or a newtype.
data Decl
    = -- | An algebraic datatype: the kinds of the parameters, and the constructors.
      MkDecl (List Kind) (List Con)
    | -- | A newtype: the kinds of the parameters, and the representation type.
      MkNewDecl (List Kind) Ty
    deriving (Eq, Show)

-- | The parameter kinds of a declaration.
declParams :: Decl -> List Kind
declParams (MkDecl ks _) = ks
declParams (MkNewDecl ks _) = ks

-- | The curried dependent kind of a type constructor from its parameter telescope.
declKind :: List Kind -> Kind
declKind [] = KType
declKind (k : ks) = KFun k (declKind ks)

-- | The tags of a telescope, in order. See Note [Constructor telescopes].
slotOrder :: List Slot -> List SlotTag
slotOrder [] = []
slotOrder (SEx KType : slots) = TagTy : slotOrder slots
slotOrder (SEx (KTy _) : slots) = TagTyK : slotOrder slots
slotOrder (SEx (KFun _ _) : slots) = TagTyArr : slotOrder slots
slotOrder (SEq _ : slots) = TagCo : slotOrder slots
slotOrder (SField _ : slots) = TagTm : slotOrder slots
slotOrder (SRField _ : slots) = TagRet : slotOrder slots

{- | The entries of a telescope consed onto the front of a reversed environment
@env@ in telescope order (most recent entry at index 0).
-}
envTysFrom :: List Ty -> List Slot -> List Ty -> List Expr -> List Ty
envTysFrom env [] _ _ = env
envTysFrom env (SEx _ : slots) (x : xs) es = envTysFrom (x : env) slots xs es
envTysFrom env (SEx _ : _) [] _ = env
envTysFrom env (SEq _ : slots) xs es = envTysFrom env slots xs es
envTysFrom env (SRField _ : slots) xs (e : es) = envTysFrom (reflect e : env) slots xs es
envTysFrom env (SRField _ : _) _ [] = env
envTysFrom env (SField _ : slots) xs (_ : es) = envTysFrom env slots xs es
envTysFrom env (SField _ : _) _ [] = env

{- | Instantiate slot type @k@ of @slots@ in the exact reversed environment of
entries in scope before slot @k@. 'SEx' at 'KType' emits no slot type; 'SEx'
at 'KTy' emits its domain type; 'SEq' emits its left and right sides; 'SField'
and 'SRField' emit their field types.
-}
instSlotAt :: List Slot -> Nat -> List Ty -> List Ty -> List Expr -> Maybe Ty
instSlotAt [] _ _ _ _ = Nothing
instSlotAt (SEx KType : slots) k env (x : xs) es = instSlotAt slots k (x : env) xs es
instSlotAt (SEx KType : _) _ _ [] _ = Nothing
instSlotAt (SEx (KTy f) : _) Zero env _ _ = Just (substParams env f)
instSlotAt (SEx (KTy _) : slots) (Succ k) env (x : xs) es = instSlotAt slots k (x : env) xs es
instSlotAt (SEx (KTy _) : _) (Succ _) _ [] _ = Nothing
instSlotAt (SEx (KFun k1 k2) : _) Zero env _ _ =
    Just (TAll (substParamsKind env (KFun k1 k2)) (TAll KType (TArr (TVar Zero) (TVar Zero))))
instSlotAt (SEx (KFun _ _) : slots) (Succ k) env (x : xs) es = instSlotAt slots k (x : env) xs es
instSlotAt (SEx (KFun _ _) : _) (Succ _) _ [] _ = Nothing
instSlotAt (SEq (MkEqn l _) : _) Zero env _ _ = Just (substParams env l)
instSlotAt (SEq (MkEqn _ r) : _) (Succ Zero) env _ _ = Just (substParams env r)
instSlotAt (SEq _ : slots) (Succ (Succ k)) env xs es = instSlotAt slots k env xs es
instSlotAt (SField f : _) Zero env _ _ = Just (substParams env f)
instSlotAt (SField _ : slots) (Succ k) env xs (_ : es) = instSlotAt slots k env xs es
instSlotAt (SField _ : _) (Succ _) _ _ [] = Nothing
instSlotAt (SRField f : _) Zero env _ _ = Just (substParams env f)
instSlotAt (SRField _ : slots) (Succ k) env xs (e : es) = instSlotAt slots k (reflect e : env) xs es
instSlotAt (SRField _ : _) (Succ _) _ _ [] = Nothing

{- | @FieldsOf slots fs@: every slot is a field, with the field types @fs@.
The promoted constructors and the retained matches use only such constructors.
-}
type FieldsOf :: List Slot -> List Ty -> Type
data FieldsOf slots fs where
    FieldsOfNil :: FieldsOf [] []
    FieldsOfCons :: FieldsOf slots fs -> FieldsOf (SField f : slots) (f : fs)

-- | A telescope has at most one list of field types.
fieldsOfUnique :: FieldsOf slots fs1 -> FieldsOf slots fs2 -> fs1 :~: fs2
fieldsOfUnique FieldsOfNil FieldsOfNil = Refl
fieldsOfUnique (FieldsOfCons a) (FieldsOfCons b) = case fieldsOfUnique a b of
    Refl -> Refl

-- | A signature: the datatype declarations.
type Sig = List Decl

-- | A retained copy of an erased value of any type.
type Is :: forall a. a -> Type
data Is x where
    Is :: foreach (y :: a) -> Is y

-- | A retained copy of two erased values.
type Is2 :: forall a b. a -> b -> Type
data Is2 x y where
    Is2 :: foreach (u :: a) (v :: b) -> Is2 u v

-- | The element at a position of a list, as a retained value.
lookupVal :: forall a i (x :: a). foreach (xs :: List a) -> Lookup xs i x -> Is x
lookupVal (y : _) LHere = Is y
lookupVal (_ : ys) (LThere l) = lookupVal ys l
lookupVal [] l = case l of {}

-- | @NoTmKind k@: @k@ contains no expression form ('TTm') or kind cast ('TCast').
type NoTmKind :: Kind -> Type
data NoTmKind k where
    NoTmKType :: NoTmKind KType
    NoTmKTy :: NoTmTy a -> NoTmKind (KTy a)
    NoTmKFun :: NoTmKind k1 -> NoTmKind k2 -> NoTmKind (KFun k1 k2)

{- | @NoTmTy t@: @t@ contains no expression form ('TTm') or kind cast ('TCast').
Constructor slot types and newtype representation types satisfy this predicate
so that 'substParams' instantiates parameters without dropping terms or casts.
See Note [Slot and representation types].
-}
type NoTmTy :: Ty -> Type
data NoTmTy t where
    NoTmVar :: NoTmTy (TVar x)
    NoTmArr :: NoTmTy a -> NoTmTy b -> NoTmTy (TArr a b)
    NoTmAll :: NoTmKind k -> NoTmTy b -> NoTmTy (TAll k b)
    NoTmPi :: NoTmTy a -> NoTmTy b -> NoTmTy (TPi a b)
    NoTmCoArr :: NoTmTy t1 -> NoTmTy t2 -> NoTmTy b -> NoTmTy (TCoArr t1 t2 b)
    NoTmCon :: NoTmTy (TCon d)
    NoTmApp :: NoTmTy f -> NoTmTy a -> NoTmTy (TApp f a)
    NoTmPro :: NoTmTys ts -> NoTmTys fs -> NoTmTy (TPro d i ts fs)

-- | 'NoTmTy' on each type of a list.
type NoTmTys :: List Ty -> Type
data NoTmTys us where
    NoTmNil :: NoTmTys []
    NoTmCons :: NoTmTy u -> NoTmTys us -> NoTmTys (u : us)

-- | The role of a type parameter: phantom, representational, or nominal.
data Role
    = RPhant
    | RRep
    | RNom
    deriving (Eq, Show)

-- | The parameter roles of every declaration in a signature.
type RoleTable = List (List Role)

{- | Compose an outer role demand with a parameter role of a type constructor.
Inside a nominal demand every argument is nominal; inside a representational
demand each parameter keeps its declared role; inside a phantom demand every
argument is phantom.
-}
composeRole :: Role -> Role -> Role
composeRole RPhant _ = RPhant
composeRole RRep r = r
composeRole RNom _ = RNom

-- | The parameter roles of declaration @d@, or empty out of range.
rolesOf :: RoleTable -> Nat -> List Role
rolesOf [] _ = []
rolesOf (rs : _) Zero = rs
rolesOf (_ : rt) (Succ d) = rolesOf rt d

-- | Reverse a list of roles onto an accumulator.
revAppendRoles :: List Role -> List Role -> List Role
revAppendRoles [] acc = acc
revAppendRoles (r : rs) acc = revAppendRoles rs (r : acc)

-- | Reverse a list of roles (converting source parameter order to de Bruijn telescope order).
revRoles :: List Role -> List Role
revRoles rs = revAppendRoles rs []

-- | Distance of one role to 'RNom', for fixed-point termination.
roleSlack :: Role -> Nat
roleSlack RPhant = Succ (Succ Zero)
roleSlack RRep = Succ Zero
roleSlack RNom = Zero

{- | The type of an alternative of an ordinary match on a constructor with
the telescope @slots@, when the scrutinee has the reversed environment @env@
and the match has the result type @r@: a function of the slots in telescope
order. Each existential or retained-field binder conses index 0 onto @env@.
-}
galtTy :: List Slot -> List Ty -> Ty -> Ty
galtTy [] _ r = r
galtTy (SEx k : slots) env r = TAll (substParamsKind env k) (galtTy slots (TVar Zero : shiftTys Zero env) (shiftTy Zero r))
galtTy (SEq (MkEqn l rt) : slots) env r =
    TCoArr (substParams env l) (substParams env rt) (galtTy slots (shiftTys Zero env) (shiftTy Zero r))
galtTy (SField f : slots) env r = TArr (substParams env f) (galtTy slots env r)
galtTy (SRField f : slots) env r = TPi (substParams env f) (galtTy slots (TVar Zero : shiftTys Zero env) (shiftTy Zero r))
