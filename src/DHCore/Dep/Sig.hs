{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Signatures of the second kernel: datatype declarations, list lookups,
and role tables.

See Note [Slot and representation types].
-}
module DHCore.Dep.Sig (
    TypeRetKind (..),
    typeRetKindDec (..),
    shiftKindTRK (..),
    substKindTRK (..),
    Eqn (..),
    Slot (..),
    Con (..),
    Decl (..),
    AlgDecl (..),
    AlgEq (..),
    LookupAlg (..),
    lookupAlgInd (..),
    lookupAlgCo (..),
    lookupAlgUnique (..),
    lookupAlgParams (..),
    lookupAlgRigid (..),
    declParams (..),
    rigidDecl (..),
    familyRules (..),
    familyRulesAt (..),
    nominalParams (..),
    declKind (..),
    envTysFrom (..),
    instSlotAt (..),
    slotOrder (..),
    FieldsOf (..),
    fieldsOfUnique (..),
    fieldsOfMultsUnique (..),
    MultProd (..),
    caseFieldMult (..),
    caseFieldMultOk (..),
    shiftMultProd (..),
    substMultProd (..),
    substParamsMultProd (..),
    shiftSlotPis (..),
    substSlotPis (..),
    shiftFieldPis (..),
    substFieldPis (..),
    galtTy (..),
    Sig,
    Found (..),
    lookupAt,
    ShiftNat (..),
    NatTable (..),
    lookupNTWith,
    lookupNT,
    mapNT,
    buildFoundTable,
    Lookup (..),
    lookupUnique,
    LE (..),
    LTNat,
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

import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Family.Equation (FamilyRule)
import DHCore.Dep.Family.Pattern (FamilyMode)
import DHCore.Dep.Retained (mkRetFun (..))
import DHCore.Dep.Syntax
import Data.Kind (Type)
import Data.List.Dependent.All (
    Found (..),
    Lookup (..),
    NatTable (..),
    ShiftNat (..),
    buildFoundTable,
    lookupAt,
    lookupNT,
    lookupNTWith,
    lookupUnique,
    mapNT,
 )
import Data.Nat.Dependent (LE (..), LTNat, Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Witness that a kind returns 'KType' (is 'KType', 'KFun', or 'KCoFun', never 'KTy').
type TypeRetKind :: Kind -> Type
data TypeRetKind k where
    TRKType :: TypeRetKind KType
    TRKFun :: TypeRetKind (KFun m k1 k2)
    TRKCoFun :: TypeRetKind (KCoFun t1 t2 k)

-- | Decide whether a kind returns 'KType' ('KType', 'KFun', or 'KCoFun').
typeRetKindDec :: foreach (k :: Kind) -> Maybe (TypeRetKind k)
typeRetKindDec KType = Just TRKType
typeRetKindDec (KUnboxed _) = Nothing
typeRetKindDec (KFun _ _ _) = Just TRKFun
typeRetKindDec (KCoFun _ _ _) = Just TRKCoFun
typeRetKindDec (KTy _) = Nothing

-- | Shifting preserves 'TypeRetKind'.
shiftKindTRK :: forall (c :: Nat) k. TypeRetKind k -> TypeRetKind (shiftKind c k)
shiftKindTRK TRKType = TRKType
shiftKindTRK TRKFun = TRKFun
shiftKindTRK TRKCoFun = TRKCoFun

-- | Substitution preserves 'TypeRetKind'.
substKindTRK :: forall (c :: Nat) (s :: Repl) k. TypeRetKind k -> TypeRetKind (substKind c s k)
substKindTRK TRKType = TRKType
substKindTRK TRKFun = TRKFun
substKindTRK TRKCoFun = TRKCoFun

{- Note [Slot and representation types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A constructor slot type (existential kind, equation side, or field type) or
a newtype representation type can contain any well-kinded type form,
including expressions ('TTm') and kind casts ('TCast'). Signature
well-formedness ('WfKinds', 'WfSlots', 'WfNew' in "DHCore.Dep.Typing") pairs
kinding with syntactic scoping ('ScopedK', 'ScopedTy' in "DHCore.Dep.Scoped")
so that every variable in a slot or representation type stays within the
parameter, existential, nominal-equation, and retained-field telescope before
it. 'substParamsD' substitutes across all syntax categories and agrees with
iterated single-variable substitution on scoped types ("DHCore.Dep.Params").

A constructor is a telescope (Note [Constructor telescopes]). The sides of
its equations and its fields are scoped types over the parameters, the
existential slots, the nominal-equation slots, and the retained fields before
them.
-}

{- Note [Constructor telescopes]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A constructor is a telescope of slots in source order, as in Pico
(Eisenberg's thesis, chapter 5): existential type variables ('SEx'),
equations ('SEq', 'SEqR'), strict primitive fields ('SPrimField'), and
value fields ('SField') in any order. @VCons :: forall a n m. (n ~ S m) => a -> Vec a m -> Vec a n@
has the existential @m@, the nominal equation @n ~ S m@ and two fields.
Parameter kinds and constructor slots use standard de Bruijn telescope order:
each parameter, 'SEx' slot, 'SEq' slot, or 'SField' slot conses onto the
front of the scope (most recent binder at index 0). 'SEqR' and 'SPrimField'
push no entry onto the scope. A slot type mentions only the parameters,
'SEx' slots, 'SEq' slots, and 'SField' slots before it. A vanilla constructor
has only 'SField' slots.

The slot types of a constructor ('instSlotAt' and 'SlotAt') follow the
telescope: an 'SEx KType' slot emits no slot type, an 'SEx (KTy f)' slot
emits its domain type @f@, an 'SEq' or 'SEqR' slot emits its left and right
sides, and an 'SField' slot emits its field type. The coercions 'CoFieldR'
and 'RCoField' and the representational push 'SPushRCon' address slot types by
position. The nominal push 'SPush' instead builds slot coercions by
instantiating the constructor telescope type ('conPushTy') with 'kpushParams'
and the standard nominal coercion constructors. A construction @ECon d i ts ord xs kos es@ gives the
'SEx', 'SEq', and field slots in telescope order in its three lists, with
@ord@ the tags of the telescope ('slotOrder'), so the step relation and
erasure apply the arguments in telescope order without the signature. The
typing rule ties @ord@ to the telescope of the constructor.
-}

-- | An equation @l ~ r@ of a constructor.
data Eqn = MkEqn Ty Ty
    deriving (Eq, Show)

{- Note [Strict primitive constructor fields]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A strict primitive field stores a term of the fixed type TPrim p. It
adds no declaration binder. TagPrim records its position among the
ordinary, retained, and erased arguments. The typed and runtime
semantics demand such fields from left to right. A constructor value
contains a bare literal at each of these positions.

The alternative receives the observed literal through a constant
function of type TMatchability -> TPrim p. The alternative's ordinary
lambda binds this lifted function. Reading the native pattern
variable applies that function to EMatch Matchable. Construct the
function only after observing the constructor. A constructor cast
leaves this field unchanged because TPrim p contains no parameters.
-}

-- | One slot of a constructor telescope. See Note [Constructor telescopes].
data Slot
    = -- | An existential type variable of the given kind.
      SEx Kind
    | -- | An equation.
      SEq Eqn
    | SEqR Eqn
    | {- | A value field with its multiplicity and type. It binds index 0 in the
      scope of later slots, so later slot types can mention its value.
      -}
      SField Ty Ty
    | -- | A strict field of a fixed primitive type. See Note [Strict primitive constructor fields].
      SPrimField PrimTy
    | -- | A zero-bit size ordering constraint slot @(l <# r)@ or @(l <=# r)@.
      SSizeOrd SizeOrdRel SizeSort Ty Ty
    deriving (Eq, Show)

-- | A constructor: its telescope. See Note [Constructor telescopes].
data Con = MkCon (List Slot)
    deriving (Eq, Show)

-- | A type declaration: an algebraic datatype, a coinductive datatype, a newtype, or a family.
data Decl
    = -- | An inductive algebraic datatype: the kinds of the parameters, and the constructors.
      MkDecl (List Kind) (List Con)
    | -- | A coinductive algebraic datatype: the kinds of the parameters, and the constructors.
      MkCoDecl (List Kind) (List Con)
    | -- | A newtype: the kinds of the parameters, and the representation type.
      MkNewDecl (List Kind) Ty
    | -- | A saturated lifted family with its complete declaration-order rule list.
      MkFamilyDecl (List Kind) FamilyMode (List FamilyRule)
    deriving (Eq, Show)

-- | Witness that a declaration is an algebraic datatype ('MkDecl' or 'MkCoDecl') with parameters and constructors.
type AlgDecl :: Decl -> List Kind -> List Con -> Type
data AlgDecl decl ks cs where
    AlgInd :: AlgDecl (MkDecl ks cs) ks cs
    AlgCo :: AlgDecl (MkCoDecl ks cs) ks cs

-- | A signature lookup yielding an inductive or coinductive algebraic declaration.
type LookupAlg :: Sig -> Nat -> List Kind -> List Con -> Type
data LookupAlg sig d ks cs where
    LookupAlg :: Lookup sig d decl -> AlgDecl decl ks cs -> LookupAlg sig d ks cs

-- | Lift an inductive datatype lookup into 'LookupAlg'.
lookupAlgInd :: Lookup sig d (MkDecl ks cs) -> LookupAlg sig d ks cs
lookupAlgInd l = LookupAlg l AlgInd

-- | Lift a coinductive datatype lookup into 'LookupAlg'.
lookupAlgCo :: Lookup sig d (MkCoDecl ks cs) -> LookupAlg sig d ks cs
lookupAlgCo l = LookupAlg l AlgCo

-- | Equality of parameter and constructor lists from two algebraic lookups.
type AlgEq :: List Kind -> List Con -> List Kind -> List Con -> Type
data AlgEq ks1 cs1 ks2 cs2 where
    AlgEq :: ks1 :~: ks2 -> cs1 :~: cs2 -> AlgEq ks1 cs1 ks2 cs2

-- | Two algebraic lookups at the same index agree on parameters and constructors.
lookupAlgUnique :: LookupAlg sig d ks1 cs1 -> LookupAlg sig d ks2 cs2 -> AlgEq ks1 cs1 ks2 cs2
lookupAlgUnique (LookupAlg l1 a1) (LookupAlg l2 a2) = case lookupUnique l1 l2 of
    Refl -> case a1 of
        AlgInd -> case a2 of
            AlgInd -> AlgEq Refl Refl
        AlgCo -> case a2 of
            AlgCo -> AlgEq Refl Refl

-- | Parameter kinds of an algebraic declaration match its 'declParams'.
lookupAlgParams :: AlgDecl decl ks cs -> declParams decl :~: ks
lookupAlgParams AlgInd = Refl
lookupAlgParams AlgCo = Refl

-- | An algebraic declaration is rigid.
lookupAlgRigid :: AlgDecl decl ks cs -> rigidDecl decl :~: True
lookupAlgRigid AlgInd = Refl
lookupAlgRigid AlgCo = Refl

-- | The parameter kinds of a declaration.
declParams :: Decl -> List Kind
declParams (MkDecl ks _) = ks
declParams (MkCoDecl ks _) = ks
declParams (MkNewDecl ks _) = ks
declParams (MkFamilyDecl ks _ _) = ks

-- | A bare constructor application can only refer to an algebraic datatype, coinductive datatype, or newtype.
rigidDecl :: Decl -> Bool
rigidDecl (MkDecl _ _) = True
rigidDecl (MkCoDecl _ _) = True
rigidDecl (MkNewDecl _ _) = True
rigidDecl (MkFamilyDecl _ _ _) = False

-- | The nominal family table. Algebraic, coinductive, and newtype entries have no family equations.
familyRules :: Sig -> Nat -> List FamilyRule
familyRules [] _ = []
familyRules (MkDecl _ _ : _) Zero = []
familyRules (MkCoDecl _ _ : _) Zero = []
familyRules (MkNewDecl _ _ : _) Zero = []
familyRules (MkFamilyDecl _ _ rules : _) Zero = rules
familyRules (_ : ds) (Succ i) = familyRules ds i

-- | A family requires nominal evidence for each argument.
nominalParams :: List Kind -> List Role
nominalParams [] = []
nominalParams (_ : ks) = RNom : nominalParams ks

-- | The curried dependent kind of a type constructor from its parameter telescope.
declKind :: List Kind -> Kind
declKind [] = KType
declKind (k : ks) = KFun (TTm (EMatch Matchable)) k (declKind ks)

-- | The tags of a telescope, in order. See Note [Constructor telescopes].
slotOrder :: List Slot -> List SlotTag
slotOrder [] = []
slotOrder (SEx KType : slots) = TagTy : slotOrder slots
slotOrder (SEx (KUnboxed _) : slots) = TagTy : slotOrder slots
slotOrder (SEx (KTy _) : slots) = TagTyK : slotOrder slots
slotOrder (SEx (KFun _ _ _) : slots) = TagTyArr : slotOrder slots
slotOrder (SEx (KCoFun _ _ _) : slots) = TagTyArr : slotOrder slots
slotOrder (SEq _ : slots) = TagCo : slotOrder slots
slotOrder (SEqR _ : slots) = TagCo : slotOrder slots
slotOrder (SPrimField _ : slots) = TagPrim : slotOrder slots
slotOrder (SSizeOrd _ _ _ _ : slots) = TagCo : slotOrder slots
slotOrder (SField _ _ : slots) = TagTm : slotOrder slots

{- | The entries of a telescope consed onto the front of a reversed environment
@env@ in telescope order (most recent entry at index 0). 'SEq' consumes a
nominal coercion from @kos@ and pushes 'ArgCo'; 'SEqR' consumes one element
from @kos@ without pushing.
-}
envTysFrom :: List Arg -> List Slot -> List Ty -> List RArg -> List Expr -> List Arg
envTysFrom env [] _ _ _ = env
envTysFrom env (SEx _ : slots) (x : xs) kos es = envTysFrom (ArgTy x : env) slots xs kos es
envTysFrom env (SEx _ : _) [] _ _ = env
envTysFrom env (SEq _ : slots) xs (RANom ko : kos) es = envTysFrom (ArgCo ko : env) slots xs kos es
envTysFrom env (SEq _ : _) _ [] _ = env
envTysFrom env (SEq _ : _) _ (RARep _ : _) _ = env
envTysFrom env (SEq _ : _) _ (RAPhant _ _ : _) _ = env
envTysFrom env (SEq _ : _) _ (RASizeOrd _ : _) _ = env
envTysFrom env (SEq _ : _) _ (RASizeSub _ : _) _ = env
envTysFrom env (SEqR _ : slots) xs (_ : kos) es = envTysFrom env slots xs kos es
envTysFrom env (SEqR _ : _) _ [] _ = env
envTysFrom env (SSizeOrd _ _ _ _ : slots) xs (_ : kos) es = envTysFrom env slots xs kos es
envTysFrom env (SSizeOrd _ _ _ _ : _) _ [] _ = env
envTysFrom env (SPrimField _ : slots) xs kos (_ : es) = envTysFrom env slots xs kos es
envTysFrom env (SPrimField _ : _) _ _ [] = env
envTysFrom env (SField _ _ : slots) xs kos (e : es) = envTysFrom (ArgTy (reflect e) : env) slots xs kos es
envTysFrom env (SField _ _ : _) _ _ [] = env

{- | Instantiate slot type @k@ of @slots@ in the exact reversed environment of
entries in scope before slot @k@. 'SEx' at 'KType' emits no slot type; 'SEx'
at 'KTy' emits its domain type; 'SEq' emits its left and right sides and
pushes 'ArgCo' for later slots; 'SEqR' emits its left and right sides and
consumes one coercion argument without pushing; 'SField' emits its field type
and pushes 'ArgTy' of its reflected expression for later slots.
-}
instSlotAt :: List Slot -> Nat -> List Arg -> List Ty -> List RArg -> List Expr -> Maybe Ty
instSlotAt [] _ _ _ _ _ = Nothing
instSlotAt (SEx KType : slots) k env (x : xs) kos es = instSlotAt slots k (ArgTy x : env) xs kos es
instSlotAt (SEx (KUnboxed _) : slots) k env (x : xs) kos es = instSlotAt slots k (ArgTy x : env) xs kos es
instSlotAt (SEx KType : _) _ _ [] _ _ = Nothing
instSlotAt (SEx (KUnboxed _) : _) _ _ [] _ _ = Nothing
instSlotAt (SEx (KTy f) : _) Zero env _ _ _ = Just (substParamsD Zero env f)
instSlotAt (SEx (KTy _) : slots) (Succ k) env (x : xs) kos es = instSlotAt slots k (ArgTy x : env) xs kos es
instSlotAt (SEx (KTy _) : _) (Succ _) _ [] _ _ = Nothing
instSlotAt (SEx (KFun m k1 k2) : _) Zero env _ _ _ =
    Just (TAll ModeP (TTm (EMatch Unmatchable)) (substParamsKindD Zero env (KFun m k1 k2)) (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
instSlotAt (SEx (KFun _ _ _) : slots) (Succ k) env (x : xs) kos es = instSlotAt slots k (ArgTy x : env) xs kos es
instSlotAt (SEx (KFun _ _ _) : _) (Succ _) _ [] _ _ = Nothing
instSlotAt (SEx (KCoFun t1 t2 k) : _) Zero env _ _ _ =
    Just (TAll ModeP (TTm (EMatch Unmatchable)) (substParamsKindD Zero env (KCoFun t1 t2 k)) (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
instSlotAt (SEx (KCoFun _ _ _) : slots) (Succ k) env (x : xs) kos es = instSlotAt slots k (ArgTy x : env) xs kos es
instSlotAt (SEx (KCoFun _ _ _) : _) (Succ _) _ [] _ _ = Nothing
instSlotAt (SEq (MkEqn l _) : _) Zero env _ _ _ = Just (substParamsD Zero env l)
instSlotAt (SEqR (MkEqn l _) : _) Zero env _ _ _ = Just (substParamsD Zero env l)
instSlotAt (SEq (MkEqn _ r) : _) (Succ Zero) env _ _ _ = Just (substParamsD Zero env r)
instSlotAt (SEqR (MkEqn _ r) : _) (Succ Zero) env _ _ _ = Just (substParamsD Zero env r)
instSlotAt (SEq _ : slots) (Succ (Succ k)) env xs (RANom ko : kos) es = instSlotAt slots k (ArgCo ko : env) xs kos es
instSlotAt (SEq _ : _) (Succ (Succ _)) _ _ [] _ = Nothing
instSlotAt (SEq _ : _) (Succ (Succ _)) _ _ (RARep _ : _) _ = Nothing
instSlotAt (SEq _ : _) (Succ (Succ _)) _ _ (RAPhant _ _ : _) _ = Nothing
instSlotAt (SEq _ : _) (Succ (Succ _)) _ _ (RASizeOrd _ : _) _ = Nothing
instSlotAt (SEq _ : _) (Succ (Succ _)) _ _ (RASizeSub _ : _) _ = Nothing
instSlotAt (SEqR _ : slots) (Succ (Succ k)) env xs (_ : kos) es = instSlotAt slots k env xs kos es
instSlotAt (SEqR _ : _) (Succ (Succ _)) _ _ [] _ = Nothing
instSlotAt (SSizeOrd _ _ l _ : _) Zero env _ _ _ = Just (substParamsD Zero env l)
instSlotAt (SSizeOrd _ _ _ r : _) (Succ Zero) env _ _ _ = Just (substParamsD Zero env r)
instSlotAt (SSizeOrd _ _ _ _ : slots) (Succ (Succ k)) env xs (_ : kos) es = instSlotAt slots k env xs kos es
instSlotAt (SSizeOrd _ _ _ _ : _) (Succ (Succ _)) _ _ [] _ = Nothing
instSlotAt (SPrimField _ : _) Zero _ _ _ _ = Nothing
instSlotAt (SPrimField _ : slots) (Succ k) env xs kos (_ : es) = instSlotAt slots k env xs kos es
instSlotAt (SPrimField _ : _) (Succ _) _ _ _ [] = Nothing
instSlotAt (SField _ f : _) Zero env _ _ _ = Just (substParamsD Zero env f)
instSlotAt (SField _ _ : slots) (Succ k) env xs kos (e : es) = instSlotAt slots k (ArgTy (reflect e) : env) xs kos es
instSlotAt (SField _ _ : _) (Succ _) _ _ _ [] = Nothing

{- | @FieldsOf slots mpis fs@: every slot is a value field, with field
multiplicities @mpis@ and field types @fs@. The promoted constructors and the
retained matches use only such constructors.
-}
type FieldsOf :: List Slot -> List Ty -> List Ty -> Type
data FieldsOf slots mpis fs where
    FieldsOfNil :: FieldsOf [] [] []
    FieldsOfCons :: FieldsOf slots mpis fs -> FieldsOf (SField mpi f : slots) (mpi : mpis) (f : fs)

-- | A telescope has at most one list of field types.
fieldsOfUnique :: FieldsOf slots mpis1 fs1 -> FieldsOf slots mpis2 fs2 -> fs1 :~: fs2
fieldsOfUnique FieldsOfNil FieldsOfNil = Refl
fieldsOfUnique (FieldsOfCons a) (FieldsOfCons b) = case fieldsOfUnique a b of
    Refl -> Refl

-- | A telescope has at most one list of field multiplicities.
fieldsOfMultsUnique :: FieldsOf slots mpis1 fs1 -> FieldsOf slots mpis2 fs2 -> mpis1 :~: mpis2
fieldsOfMultsUnique FieldsOfNil FieldsOfNil = Refl
fieldsOfMultsUnique (FieldsOfCons a) (FieldsOfCons b) = case fieldsOfMultsUnique a b of
    Refl -> Refl

{- | Substitution-invariant product @p * q = r@ of a case scrutinee multiplicity
and a constructor field multiplicity (matching @GHC.Core.Lint.checkCaseLinearity@).
Every constructor is stable under shifting, substitution, and parameter
instantiation without requiring beta simplification on 'TMultMul'.
-}
type MultProd :: Ty -> Ty -> Ty -> Type
data MultProd p q r where
    MPOneL :: MultProd TMultOne q q
    MPOneR :: MultProd p TMultOne p
    MPManyL :: MultProd TMultMany q TMultMany
    MPManyR :: MultProd p TMultMany TMultMany
    MPMul :: MultProd p q (TMultMul p q)

-- | Compute a canonical product when the left factor is neither 'TMultOne' nor 'TMultMany'.
caseFieldMultOther :: Ty -> Ty -> Ty
caseFieldMultOther p TMultOne = p
caseFieldMultOther _ TMultMany = TMultMany
caseFieldMultOther p q = TMultMul p q

-- | Compute a canonical product of two multiplicities, matching 'MultProd'.
caseFieldMult :: Ty -> Ty -> Ty
caseFieldMult TMultOne q = q
caseFieldMult TMultMany _ = TMultMany
caseFieldMult p q = caseFieldMultOther p q

-- | 'caseFieldMultOther' satisfies 'MultProd'.
caseFieldMultOtherOk :: forall (a :: Ty). foreach (b :: Ty) -> MultProd a b (caseFieldMultOther a b)
caseFieldMultOtherOk TMultOne = MPOneR
caseFieldMultOtherOk TMultMany = MPManyR
caseFieldMultOtherOk (TVar _) = MPMul
caseFieldMultOtherOk TMatchability = MPMul
caseFieldMultOtherOk TMultiplicity = MPMul
caseFieldMultOtherOk (TMultMul _ _) = MPMul
caseFieldMultOtherOk TSize = MPMul
caseFieldMultOtherOk TExtSize = MPMul
caseFieldMultOtherOk TSize0 = MPMul
caseFieldMultOtherOk (TSizeUp _) = MPMul
caseFieldMultOtherOk (TSizeMax _ _) = MPMul
caseFieldMultOtherOk (TSizeFin _) = MPMul
caseFieldMultOtherOk TSizeInfty = MPMul
caseFieldMultOtherOk (TSizeLt _ _ _) = MPMul
caseFieldMultOtherOk (TSizeLe _ _ _) = MPMul
caseFieldMultOtherOk (TSizeSub _ _) = MPMul
caseFieldMultOtherOk (TDelayed _ _ _) = MPMul
caseFieldMultOtherOk (TSizeArr _ _) = MPMul
caseFieldMultOtherOk (TArr _ _ _ _ _) = MPMul
caseFieldMultOtherOk (TAll _ _ _ _) = MPMul
caseFieldMultOtherOk (TExists _ _ _) = MPMul
caseFieldMultOtherOk (TPi _ _ _ _ _) = MPMul
caseFieldMultOtherOk (TCoArr _ _ _) = MPMul
caseFieldMultOtherOk (TCoArrR _ _ _) = MPMul
caseFieldMultOtherOk (TCon _) = MPMul
caseFieldMultOtherOk (TFam _ _) = MPMul
caseFieldMultOtherOk (THidden _) = MPMul
caseFieldMultOtherOk (TPrim _) = MPMul
caseFieldMultOtherOk (TApp _ _) = MPMul
caseFieldMultOtherOk (TCast _ _) = MPMul
caseFieldMultOtherOk (TCApp _ _) = MPMul
caseFieldMultOtherOk (TPro _ _ _ _) = MPMul
caseFieldMultOtherOk (TTm _) = MPMul

-- | 'caseFieldMult' satisfies 'MultProd'.
caseFieldMultOk :: foreach (p :: Ty) (q :: Ty) -> MultProd p q (caseFieldMult p q)
caseFieldMultOk TMultOne _ = MPOneL
caseFieldMultOk TMultMany _ = MPManyL
caseFieldMultOk (TVar _) q = caseFieldMultOtherOk q
caseFieldMultOk TMatchability q = caseFieldMultOtherOk q
caseFieldMultOk TMultiplicity q = caseFieldMultOtherOk q
caseFieldMultOk (TMultMul _ _) q = caseFieldMultOtherOk q
caseFieldMultOk TSize q = caseFieldMultOtherOk q
caseFieldMultOk TExtSize q = caseFieldMultOtherOk q
caseFieldMultOk TSize0 q = caseFieldMultOtherOk q
caseFieldMultOk (TSizeUp _) q = caseFieldMultOtherOk q
caseFieldMultOk (TSizeMax _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TSizeFin _) q = caseFieldMultOtherOk q
caseFieldMultOk TSizeInfty q = caseFieldMultOtherOk q
caseFieldMultOk (TSizeLt _ _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TSizeLe _ _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TSizeSub _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TDelayed _ _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TSizeArr _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TArr _ _ _ _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TAll _ _ _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TExists _ _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TPi _ _ _ _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TCoArr _ _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TCoArrR _ _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TCon _) q = caseFieldMultOtherOk q
caseFieldMultOk (TFam _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (THidden _) q = caseFieldMultOtherOk q
caseFieldMultOk (TPrim _) q = caseFieldMultOtherOk q
caseFieldMultOk (TApp _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TCast _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TCApp _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TPro _ _ _ _) q = caseFieldMultOtherOk q
caseFieldMultOk (TTm _) q = caseFieldMultOtherOk q

-- | Shifting preserves 'MultProd'.
shiftMultProd :: forall (c :: Nat) p q r. MultProd p q r -> MultProd (shiftTy c p) (shiftTy c q) (shiftTy c r)
shiftMultProd MPOneL = MPOneL
shiftMultProd MPOneR = MPOneR
shiftMultProd MPManyL = MPManyL
shiftMultProd MPManyR = MPManyR
shiftMultProd MPMul = MPMul

-- | Substitution preserves 'MultProd'.
substMultProd :: forall (c :: Nat) (s :: Repl) p q r. MultProd p q r -> MultProd (substTy c s p) (substTy c s q) (substTy c s r)
substMultProd MPOneL = MPOneL
substMultProd MPOneR = MPOneR
substMultProd MPManyL = MPManyL
substMultProd MPManyR = MPManyR
substMultProd MPMul = MPMul

-- | Parameter substitution preserves 'MultProd'.
substParamsMultProd :: forall (d :: Nat) (env :: List Arg) p q r. MultProd p q r -> MultProd (substParamsD d env p) (substParamsD d env q) (substParamsD d env r)
substParamsMultProd MPOneL = MPOneL
substParamsMultProd MPOneR = MPOneR
substParamsMultProd MPManyL = MPManyL
substParamsMultProd MPManyR = MPManyR
substParamsMultProd MPMul = MPMul

-- | Shift telescope-scoped field multiplicities of a constructor telescope at cutoff @c@.
shiftSlotPis :: Nat -> List Slot -> List Ty -> List Ty
shiftSlotPis _ [] pis = pis
shiftSlotPis c (SEx _ : slots) pis = shiftSlotPis (Succ c) slots pis
shiftSlotPis c (SEq _ : slots) pis = shiftSlotPis (Succ c) slots pis
shiftSlotPis c (SEqR _ : slots) pis = shiftSlotPis (Succ c) slots pis
shiftSlotPis c (SPrimField _ : slots) pis = shiftSlotPis c slots pis
shiftSlotPis c (SSizeOrd _ _ _ _ : slots) pis = shiftSlotPis c slots pis
shiftSlotPis c (SField _ _ : slots) (altPi : pis) = shiftTy c altPi : shiftSlotPis (Succ c) slots pis
shiftSlotPis _ (SField _ _ : _) [] = []

-- | Substitute into telescope-scoped field multiplicities of a constructor telescope at cutoff @c@.
substSlotPis :: Nat -> Repl -> List Slot -> List Ty -> List Ty
substSlotPis _ _ [] pis = pis
substSlotPis c s (SEx _ : slots) pis = substSlotPis (Succ c) (shiftRepl Zero s) slots pis
substSlotPis c s (SEq _ : slots) pis = substSlotPis (Succ c) (shiftRepl Zero s) slots pis
substSlotPis c s (SEqR _ : slots) pis = substSlotPis (Succ c) (shiftRepl Zero s) slots pis
substSlotPis c s (SPrimField _ : slots) pis = substSlotPis c s slots pis
substSlotPis c s (SSizeOrd _ _ _ _ : slots) pis = substSlotPis c s slots pis
substSlotPis c s (SField _ _ : slots) (altPi : pis) = substTy c s altPi : substSlotPis (Succ c) (shiftRepl Zero s) slots pis
substSlotPis _ _ (SField _ _ : _) [] = []

-- | Shift telescope-scoped field multiplicities of an all-field constructor at cutoff @c@.
shiftFieldPis :: Nat -> List Ty -> List Ty
shiftFieldPis _ [] = []
shiftFieldPis c (altPi : pis) = shiftTy c altPi : shiftFieldPis (Succ c) pis

-- | Substitute into telescope-scoped field multiplicities of an all-field constructor at cutoff @c@.
substFieldPis :: Nat -> Repl -> List Ty -> List Ty
substFieldPis _ _ [] = []
substFieldPis c s (altPi : pis) = substTy c s altPi : substFieldPis (Succ c) (shiftRepl Zero s) pis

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
the telescope @slots@, telescope-scoped field multiplicities @pis@, when the
scrutinee has the reversed environment @env@ and the match has the result type
@r@: a function of the slots in telescope order. Each existential or
retained-field binder conses index 0 onto @env@.
-}
galtTy :: List Slot -> List Ty -> List Arg -> Ty -> Ty
galtTy [] _ _ r = r
galtTy (SEx k : slots) pis env r = TAll ModeP (TTm (EMatch Unmatchable)) (substParamsKindD Zero env k) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))
galtTy (SEq (MkEqn l rt) : slots) pis env r =
    TCoArr (substParamsD Zero env l) (substParamsD Zero env rt) (galtTy slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r))
galtTy (SEqR (MkEqn l rt) : slots) pis env r =
    TCoArrR (substParamsD Zero env l) (substParamsD Zero env rt) (galtTy slots pis (shiftArgs Zero env) (shiftTy Zero r))
galtTy (SPrimField p : slots) pis env r = TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability (TPrim p)) (galtTy slots pis env r)
galtTy (SSizeOrd rel s l rt : slots) pis env r =
    TSizeArr (sizeOrdPred rel s (substParamsD Zero env l) (substParamsD Zero env rt)) (galtTy slots pis env r)
galtTy (SField _ f : slots) (altPi : pis) env r = mkRetFun ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))
galtTy (SField _ f : slots) [] env r = mkRetFun ModeP Required TMultMany (substParamsD Zero env f) (galtTy slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))

-- | A signature lookup identifies the ordered equations used in nominal reduction.
familyRulesAt :: foreach (sig :: Sig) -> Lookup sig f (MkFamilyDecl ks mode rules) -> familyRules sig f :~: rules
familyRulesAt (MkFamilyDecl _ _ _ : _) LHere = Refl
familyRulesAt (MkDecl _ _ : rest) (LThere l) = familyRulesAt rest l
familyRulesAt (MkCoDecl _ _ : rest) (LThere l) = familyRulesAt rest l
familyRulesAt (MkNewDecl _ _ : rest) (LThere l) = familyRulesAt rest l
familyRulesAt (MkFamilyDecl _ _ _ : rest) (LThere l) = familyRulesAt rest l
