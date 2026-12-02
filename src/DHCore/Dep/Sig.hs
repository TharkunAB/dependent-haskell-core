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
    slotsTys (..),
    envTys (..),
    envTysFrom (..),
    slotOrder (..),
    conSlots (..),
    FieldsOf (..),
    fieldsOfUnique (..),
    appendKinds (..),
    galtTy (..),
    Sig,
    Lookup (..),
    lookupUnique,
    LE (..),
    LTNat,
    NoTmKind (..),
    NoTmTy (..),
    NoTmTys (..),
    ClosedKind (..),
    ClosedTy (..),
    ClosedTys (..),
    closedNoTmKind (..),
    closedNoTm (..),
    closedNoTmTys (..),
    closedShiftKind (..),
    closedShiftTy (..),
    closedShiftTys (..),
    closedSubstKind (..),
    closedSubstTy (..),
    closedSubstTys (..),
    closedDecKind (..),
    closedDecTy (..),
    closedDecTys (..),
    Role (..),
    RoleTable,
    composeRole (..),
    rolesOf (..),
    snocRole (..),
    roleSlack (..),
    Is (..),
    Is2 (..),
    lookupVal (..),
) where

import DHCore.Arith (Tri (..), ltLeTrans, shiftVarLt, thickLt, tri)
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
has the existential @m@, the equation @n ~ S m@ and two fields. In the types
of a constructor, parameter @p@ is @TVar p@, and each 'SEx' or 'SRField' slot
adds the next variable to the scope. A slot type mentions only the
parameters, 'SEx' slots and 'SRField' slots before it. A vanilla constructor
has only 'SField' slots.

The slot types of a constructor ('conSlots') follow the telescope: an
'SEq' slot gives its two sides, an 'SField' or 'SRField' slot gives its type,
and an 'SEx' slot gives nothing. The coercions 'CoField', 'CoFieldR' and
'RCoField' and the push of a cast into a constructor address the slot types
by position. A construction @ECon d i ts ord xs kos es@ gives the 'SEx',
'SEq' and field slots in telescope order in its three lists, with @ord@ the
tags of the telescope ('slotOrder'), so the step relation and erasure apply
the arguments in telescope order without the signature. The typing rule ties
@ord@ to the telescope of the constructor.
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

-- | The slot types of a telescope. See Note [Constructor telescopes].
slotsTys :: List Slot -> List Ty
slotsTys [] = []
slotsTys (SEx _ : slots) = slotsTys slots
slotsTys (SEq (MkEqn l r) : slots) = l : r : slotsTys slots
slotsTys (SField f : slots) = f : slotsTys slots
slotsTys (SRField f : slots) = f : slotsTys slots

-- | The slot types of a constructor. See Note [Constructor telescopes].
conSlots :: Con -> List Ty
conSlots (MkCon slots) = slotsTys slots

-- | The tags of a telescope, in order. See Note [Constructor telescopes].
slotOrder :: List Slot -> List SlotTag
slotOrder [] = []
slotOrder (SEx _ : slots) = TagTy : slotOrder slots
slotOrder (SEq _ : slots) = TagCo : slotOrder slots
slotOrder (SField _ : slots) = TagTm : slotOrder slots
slotOrder (SRField _ : slots) = TagRet : slotOrder slots

{- | The environment entries of a telescope at existential types and
fields: the type of each existential slot and the form ('reflect') of
each retained field, in telescope order. The full arguments of a slot
type are the parameters and then these entries.
-}
envTys :: List Slot -> List Ty -> List Expr -> List Ty
envTys [] _ _ = []
envTys (SEx _ : slots) (x : xs) es = x : envTys slots xs es
envTys (SEx _ : _) [] _ = []
envTys (SEq _ : slots) xs es = envTys slots xs es
envTys (SRField _ : slots) xs (e : es) = reflect e : envTys slots xs es
envTys (SRField _ : _) _ [] = []
envTys (SField _ : slots) xs (_ : es) = envTys slots xs es
envTys (SField _ : _) _ [] = []

{- | The entries of a telescope added at the end of a list of types, in
one pass: at a well-formed telescope, @envTysFrom env slots xs es@ is
@env@ with the entries of 'envTys' appended. The lemmas on the push use
this form, because 'SlotsOk' grows its environment one entry at a time.
-}
envTysFrom :: List Ty -> List Slot -> List Ty -> List Expr -> List Ty
envTysFrom env [] _ _ = env
envTysFrom env (SEx _ : slots) (x : xs) es = envTysFrom (snocTy env x) slots xs es
envTysFrom env (SEx _ : _) [] _ = env
envTysFrom env (SEq _ : slots) xs es = envTysFrom env slots xs es
envTysFrom env (SRField _ : slots) xs (e : es) = envTysFrom (snocTy env (reflect e)) slots xs es
envTysFrom env (SRField _ : _) _ [] = env
envTysFrom env (SField _ : slots) xs (_ : es) = envTysFrom env slots xs es
envTysFrom env (SField _ : _) _ [] = env

{- | @FieldsOf slots fs@: every slot is a field, with the field types @fs@.
The promoted constructors, the index datatypes and the retained matches
use only such constructors.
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

-- | Append two lists of kinds.
appendKinds :: List Kind -> List Kind -> List Kind
appendKinds [] ks = ks
appendKinds (k : ks) ks' = k : appendKinds ks ks'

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

-- | @NoTmKind k@: @k@ contains no expression form ('TTm').
type NoTmKind :: Kind -> Type
data NoTmKind k where
    NoTmKType :: NoTmKind KType
    NoTmKTy :: NoTmTy a -> NoTmKind (KTy a)

{- | @NoTmTy t@: @t@ contains no expression form ('TTm'). Constructor slot
types and newtype representation types satisfy this predicate so that
'substParams' instantiates parameters without dropping terms. See Note
[Slot and representation types].
-}
type NoTmTy :: Ty -> Type
data NoTmTy t where
    NoTmVar :: NoTmTy (TVar x)
    NoTmArr :: NoTmTy a -> NoTmTy b -> NoTmTy (TArr a b)
    NoTmAll :: NoTmKind k -> NoTmTy b -> NoTmTy (TAll k b)
    NoTmPi :: NoTmTy a -> NoTmTy b -> NoTmTy (TPi a b)
    NoTmCoArr :: NoTmTy t1 -> NoTmTy t2 -> NoTmTy b -> NoTmTy (TCoArr t1 t2 b)
    NoTmCon :: NoTmTys us -> NoTmTy (TCon d us)
    NoTmPro :: NoTmTys ts -> NoTmTys fs -> NoTmTy (TPro d i ts fs)

-- | 'NoTmTy' on each type of a list.
type NoTmTys :: List Ty -> Type
data NoTmTys us where
    NoTmNil :: NoTmTys []
    NoTmCons :: NoTmTy u -> NoTmTys us -> NoTmTys (u : us)

-- | @ClosedKind n k@: @k@ has no 'TTm' and only type variables strictly below @n@.
type ClosedKind :: Nat -> Kind -> Type
data ClosedKind n k where
    ClKType :: ClosedKind n KType
    ClKTy :: ClosedTy n a -> ClosedKind n (KTy a)

-- | @ClosedTy n t@: @t@ has no 'TTm' and only type variables strictly below @n@.
type ClosedTy :: Nat -> Ty -> Type
data ClosedTy n t where
    ClVar :: LTNat x n -> ClosedTy n (TVar x)
    ClArr :: ClosedTy n a -> ClosedTy n b -> ClosedTy n (TArr a b)
    ClAll :: ClosedKind n k -> ClosedTy (Succ n) b -> ClosedTy n (TAll k b)
    ClPi :: ClosedTy n a -> ClosedTy (Succ n) b -> ClosedTy n (TPi a b)
    ClCoArr :: ClosedTy n t1 -> ClosedTy n t2 -> ClosedTy (Succ n) b -> ClosedTy n (TCoArr t1 t2 b)
    ClCon :: ClosedTys n us -> ClosedTy n (TCon d us)
    ClPro :: ClosedTys n ts -> ClosedTys n fs -> ClosedTy n (TPro d i ts fs)

-- | 'ClosedTy' on each type of a list.
type ClosedTys :: Nat -> List Ty -> Type
data ClosedTys n us where
    ClNil :: ClosedTys n []
    ClCons :: ClosedTy n u -> ClosedTys n us -> ClosedTys n (u : us)

-- | Forget the scope bound of 'ClosedKind' to obtain 'NoTmKind'.
closedNoTmKind :: ClosedKind n k -> NoTmKind k
closedNoTmKind ClKType = NoTmKType
closedNoTmKind (ClKTy ca) = NoTmKTy (closedNoTm ca)

-- | Forget the scope bound of 'ClosedTy' to obtain 'NoTmTy'.
closedNoTm :: ClosedTy n t -> NoTmTy t
closedNoTm (ClVar _) = NoTmVar
closedNoTm (ClArr a b) = NoTmArr (closedNoTm a) (closedNoTm b)
closedNoTm (ClAll k b) = NoTmAll (closedNoTmKind k) (closedNoTm b)
closedNoTm (ClPi a b) = NoTmPi (closedNoTm a) (closedNoTm b)
closedNoTm (ClCoArr t1 t2 b) = NoTmCoArr (closedNoTm t1) (closedNoTm t2) (closedNoTm b)
closedNoTm (ClCon us) = NoTmCon (closedNoTmTys us)
closedNoTm (ClPro ts fs) = NoTmPro (closedNoTmTys ts) (closedNoTmTys fs)

-- | Forget the scope bound of 'ClosedTys' to obtain 'NoTmTys'.
closedNoTmTys :: ClosedTys n us -> NoTmTys us
closedNoTmTys ClNil = NoTmNil
closedNoTmTys (ClCons u us) = NoTmCons (closedNoTm u) (closedNoTmTys us)

-- | Shifting at or above the scope bound @n@ leaves a closed kind unchanged.
closedShiftKind :: forall n. foreach (c :: Nat) (k :: Kind) -> LE n c -> ClosedKind n k -> shiftKind c k :~: k
closedShiftKind _ KType _ ClKType = Refl
closedShiftKind c (KTy a) le (ClKTy ca) = case closedShiftTy c a le ca of Refl -> Refl

-- | Shifting at or above the scope bound @n@ leaves a closed type unchanged.
closedShiftTy :: forall n. foreach (c :: Nat) (t :: Ty) -> LE n c -> ClosedTy n t -> shiftTy c t :~: t
closedShiftTy c (TVar x) le (ClVar lt) = case shiftVarLt c x (ltLeTrans lt le) of Refl -> Refl
closedShiftTy c (TArr a b) le (ClArr ca cb) = case closedShiftTy c a le ca of
    Refl -> case closedShiftTy c b le cb of Refl -> Refl
closedShiftTy c (TAll k b) le (ClAll ck cb) = case closedShiftKind c k le ck of
    Refl -> case closedShiftTy (Succ c) b (LESucc le) cb of Refl -> Refl
closedShiftTy c (TPi a b) le (ClPi ca cb) = case closedShiftTy c a le ca of
    Refl -> case closedShiftTy (Succ c) b (LESucc le) cb of Refl -> Refl
closedShiftTy c (TCoArr t1 t2 b) le (ClCoArr c1 c2 cb) = case closedShiftTy c t1 le c1 of
    Refl -> case closedShiftTy c t2 le c2 of
        Refl -> case closedShiftTy (Succ c) b (LESucc le) cb of Refl -> Refl
closedShiftTy c (TCon _ us) le (ClCon cus) = case closedShiftTys c us le cus of Refl -> Refl
closedShiftTy c (TPro _ _ ts fs) le (ClPro cts cfs) = case closedShiftTys c ts le cts of
    Refl -> case closedShiftTys c fs le cfs of Refl -> Refl
closedShiftTy _ (TTm _) _ cl = case cl of {}

-- | 'closedShiftTy' on a list of types.
closedShiftTys :: forall n. foreach (c :: Nat) (us :: List Ty) -> LE n c -> ClosedTys n us -> shiftTys c us :~: us
closedShiftTys _ [] _ ClNil = Refl
closedShiftTys c (u : us) le (ClCons cu cus) = case closedShiftTy c u le cu of
    Refl -> case closedShiftTys c us le cus of Refl -> Refl

-- | Substituting at or above the scope bound @n@ leaves a closed kind unchanged.
closedSubstKind :: forall n. foreach (c :: Nat) (s :: Repl) (k :: Kind) -> LE n c -> ClosedKind n k -> substKind c s k :~: k
closedSubstKind _ _ KType _ ClKType = Refl
closedSubstKind c s (KTy a) le (ClKTy ca) = case closedSubstTy c s a le ca of Refl -> Refl

-- | Substituting at or above the scope bound @n@ leaves a closed type unchanged.
closedSubstTy :: forall n. foreach (c :: Nat) (s :: Repl) (t :: Ty) -> LE n c -> ClosedTy n t -> substTy c s t :~: t
closedSubstTy c _ (TVar x) le (ClVar lt) = case thickLt c x (ltLeTrans lt le) of Refl -> Refl
closedSubstTy c s (TArr a b) le (ClArr ca cb) = case closedSubstTy c s a le ca of
    Refl -> case closedSubstTy c s b le cb of Refl -> Refl
closedSubstTy c s (TAll k b) le (ClAll ck cb) = case closedSubstKind c s k le ck of
    Refl -> case closedSubstTy (Succ c) (shiftRepl Zero s) b (LESucc le) cb of Refl -> Refl
closedSubstTy c s (TPi a b) le (ClPi ca cb) = case closedSubstTy c s a le ca of
    Refl -> case closedSubstTy (Succ c) (shiftRepl Zero s) b (LESucc le) cb of Refl -> Refl
closedSubstTy c s (TCoArr t1 t2 b) le (ClCoArr c1 c2 cb) = case closedSubstTy c s t1 le c1 of
    Refl -> case closedSubstTy c s t2 le c2 of
        Refl -> case closedSubstTy (Succ c) (shiftRepl Zero s) b (LESucc le) cb of Refl -> Refl
closedSubstTy c s (TCon _ us) le (ClCon cus) = case closedSubstTys c s us le cus of Refl -> Refl
closedSubstTy c s (TPro _ _ ts fs) le (ClPro cts cfs) = case closedSubstTys c s ts le cts of
    Refl -> case closedSubstTys c s fs le cfs of Refl -> Refl
closedSubstTy _ _ (TTm _) _ cl = case cl of {}

-- | 'closedSubstTy' on a list of types.
closedSubstTys :: forall n. foreach (c :: Nat) (s :: Repl) (us :: List Ty) -> LE n c -> ClosedTys n us -> substTys c s us :~: us
closedSubstTys _ _ [] _ ClNil = Refl
closedSubstTys c s (u : us) le (ClCons cu cus) = case closedSubstTy c s u le cu of
    Refl -> case closedSubstTys c s us le cus of Refl -> Refl

-- | Decide 'ClosedKind'.
closedDecKind :: foreach (n :: Nat) (k :: Kind) -> Maybe (ClosedKind n k)
closedDecKind _ KType = Just ClKType
closedDecKind n (KTy a) = case closedDecTy n a of
    Just ca -> Just (ClKTy ca)
    Nothing -> Nothing

-- | Decide 'ClosedTy'.
closedDecTy :: foreach (n :: Nat) (t :: Ty) -> Maybe (ClosedTy n t)
closedDecTy n (TVar x) = case tri x n of
    TriLt lt -> Just (ClVar lt)
    TriEq _ -> Nothing
    TriGt _ _ _ -> Nothing
closedDecTy n (TArr a b) = case closedDecTy n a of
    Just ca -> case closedDecTy n b of
        Just cb -> Just (ClArr ca cb)
        Nothing -> Nothing
    Nothing -> Nothing
closedDecTy n (TAll k b) = case closedDecKind n k of
    Just ck -> case closedDecTy (Succ n) b of
        Just cb -> Just (ClAll ck cb)
        Nothing -> Nothing
    Nothing -> Nothing
closedDecTy n (TPi a b) = case closedDecTy n a of
    Just ca -> case closedDecTy (Succ n) b of
        Just cb -> Just (ClPi ca cb)
        Nothing -> Nothing
    Nothing -> Nothing
closedDecTy n (TCoArr t1 t2 b) = case closedDecTy n t1 of
    Just c1 -> case closedDecTy n t2 of
        Just c2 -> case closedDecTy (Succ n) b of
            Just cb -> Just (ClCoArr c1 c2 cb)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
closedDecTy n (TCon _ us) = case closedDecTys n us of
    Just cus -> Just (ClCon cus)
    Nothing -> Nothing
closedDecTy n (TPro _ _ ts fs) = case closedDecTys n ts of
    Just cts -> case closedDecTys n fs of
        Just cfs -> Just (ClPro cts cfs)
        Nothing -> Nothing
    Nothing -> Nothing
closedDecTy _ (TTm _) = Nothing

-- | Decide 'ClosedTys'.
closedDecTys :: foreach (n :: Nat) (us :: List Ty) -> Maybe (ClosedTys n us)
closedDecTys _ [] = Just ClNil
closedDecTys n (u : us) = case closedDecTy n u of
    Just cu -> case closedDecTys n us of
        Just cus -> Just (ClCons cu cus)
        Nothing -> Nothing
    Nothing -> Nothing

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

-- | Add a role at the end of a list of roles.
snocRole :: List Role -> Role -> List Role
snocRole [] r = [r]
snocRole (x : rs) r = x : snocRole rs r

-- | Distance of one role to 'RNom', for fixed-point termination.
roleSlack :: Role -> Nat
roleSlack RPhant = Succ (Succ Zero)
roleSlack RRep = Succ Zero
roleSlack RNom = Zero

{- | The type of an alternative of an ordinary match on a constructor with
the telescope @slots@, when the scrutinee has the type arguments @env@ and
the match has the result type @r@: a function of the slots in telescope
order. Each existential or retained-field binder adds a variable to @env@.
-}
galtTy :: List Slot -> List Ty -> Ty -> Ty
galtTy [] _ r = r
galtTy (SEx k : slots) env r = TAll (substParamsKind env k) (galtTy slots (snocTy (shiftTys Zero env) (TVar Zero)) (shiftTy Zero r))
galtTy (SEq (MkEqn l rt) : slots) env r =
    TCoArr (substParams env l) (substParams env rt) (galtTy slots (shiftTys Zero env) (shiftTy Zero r))
galtTy (SField f : slots) env r = TArr (substParams env f) (galtTy slots env r)
galtTy (SRField f : slots) env r = TPi (substParams env f) (galtTy slots (snocTy (shiftTys Zero env) (TVar Zero)) (shiftTy Zero r))
