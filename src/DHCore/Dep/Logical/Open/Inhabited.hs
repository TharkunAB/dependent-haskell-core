{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | A decision procedure for the inhabitation of closed index types, with a
closed witness for each Yes answer. See Note [Closed inhabitation].
-}
module DHCore.Dep.Logical.Open.Inhabited (
    Inh (..),
    inh,
    SkTree (..),
    Ans (..),
    tyAns,
    Witness (..),
    KindsOf (..),
    kindClosed,
    buildWit,
    primWitness,
) where

import DHCore.Dep.Logical.Skeleton (lenSig (..), lookupDeclAt (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType (..), LogicalKArgs (..), LogicalKind (..), LogicalSlotsOk (..))
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), Signed (..))
import DHCore.Dep.Sig
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), eqNat (..))
import GHC.List (List)

{- Note [Closed inhabitation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'inh' decides if a closed index type has a closed logical term. It gives
one of two answers:

  * 'InhYes' gives a closed term and its 'LogicalHasType' derivation at the
    empty context, at level 'L0'.
  * 'InhUnknown' gives no information.

There is no No answer yet. Restriction R8 (a) of the function
extensionality design reads only Yes.

The universe. A closed type @T ts@ is in the closed index universe if:

  * @T@ is an inductive datatype ('MkDecl'), and each parameter has kind
    'KType';
  * each constructor of @T@ has only value fields ('SField') and primitive
    fields ('SPrimField');
  * each field type, after the substitution of @ts@ for the parameters, is
    @T ts@ itself (a recursive field), a primitive type, or a type in the
    universe.

The universe is hereditary: a field type outside the universe puts @T ts@
outside it. These give a type outside the universe: an existential slot
('SEx'), an equality slot ('SEq', 'SEqR'), a size slot, a field type that
mentions an earlier field, a type variable, a function, a coercion arrow,
a family, a newtype, a matchability and a multiplicity. The universe
follows 'nativeIndexTypeWith' of the fork (GHC/Core/Type.hs), which walks
the fields of each constructor in the same way.

The answer. In the universe, the answer is the least fixed point over the
constructors and the fields:

  * Int#, Word#, ByteArray# and Unit# are Yes. Char#, Float# and Double# are in
    the universe but not Yes: the kernel builds no literal of these types.
  * @T ts@ is Yes if a constructor of @T@ has no recursive field and each
    field type is Yes.

A type outside the universe, and a type in the universe that is not Yes,
give 'InhUnknown'.

The computation ('tyAns') is a walk over values. It does not use the
skeletons, because a skeleton does not show the slots and the index
parameters. The walk has two parts:

  * It computes the answers for the arguments of an application first, by
    structural recursion on the type.
  * 'declAns' then evaluates each field type of the declaration on these
    answers. A parameter is a lookup in the answers. Only a datatype
    application inside a field type recurses, and it uses the fuel.

Strict positivity and the order of the declarations give the shape of
each field (Note [Telescopic declaration bounds and positivity] in
"DHCore.Dep.Logical.Positivity"). In a 'LogicalSig' signature, a field of
@T@ is @T@ itself with the same arguments, or it mentions only the
parameters and the declarations before @T@. A constructor with a recursive
field cannot give the first inhabitant, so the local rule above is the
least fixed point. The chain of declarations is shorter than 'lenSig', so
the fuel does not end. This argument is in this Note only; the code does
not prove it. If the fuel ends, the type is outside the universe.

The proof. 'tyAns' gives a tree of constructor choices ('SkTree') for a
Yes answer. 'buildWit' follows the tree on the type and builds the
constructor application with 'LTyCon'. It checks each step: the kinds of
the arguments ('kindClosed', with 'KType' parameters only), the
constructor, and the slots. If a check fails, the answer is
'InhUnknown'. Thus each Yes answer has a derivation, for each signature.

Relation to the fork. The fork has its own predicate,
'isInhabitedIndexType' (GHC/Core/Type.hs in the function extensionality
work of the fork, Note [Inhabited logical domains]). The two predicates
are different. The fork handles mutual recursion where 'inh' can give
Unknown, and its walk bound (64 types) is not the fuel of 'inh'. Neither
predicate trusts the other:

  * The kernel checks its own condition, with a witness, before a codomain
    projection at a logical arrow. If the fork collapses a binder and 'inh'
    does not give Yes, the kernel rejects the term. This is a loss of
    completeness, not of soundness.
  * If 'inh' gives Yes and the fork says False (Int#, Word#, ByteArray#),
    the fork keeps a dependent function type. This is not a loss of
    soundness either.

Both predicates must be sound: True or Yes only for an inhabited type.
Two differences from R8 as written:

  * R8 has a clause for a logical arrow type. Here a function field puts
    the type outside the universe, and an arrow type is Unknown. In the
    closed index universe a field is never a function, and the domain of a
    logical arrow is never a function, so the two agree there.
  * The fork counts an equality field as not inhabited. Here an equality
    slot puts the type outside the universe. Neither form gives Yes.

The closed mode of 'nativeIndexTypeWith' accepts only vanilla, lifted
algebraic type constructors at each field. Thus the universe of the fork
has no primitive fields, and the fork never collapses a binder whose domain
has a primitive field. On primitive types the Yes answers of the kernel
are a superset.
-}

-- | The result of 'inh'. See Note [Closed inhabitation].
type Inh :: Sig -> Ty -> Type
data Inh sig t where
    InhYes :: foreach (e :: Expr) -> LogicalHasType sig [] L0 e t -> Inh sig t
    InhUnknown :: Inh sig t

-- | The constructor choices of a Yes answer, one subtree for each field.
data SkTree = SkLeaf | SkNode Nat (List SkTree)

-- | The answer of 'tyAns' at a closed type.
data Ans
    = -- | Outside the closed index universe.
      AOut
    | -- | In the universe, with a tree of constructor choices if the answer is Yes.
      AIn (Maybe SkTree)

-- | The answer at a field type of a constructor.
data FieldAns
    = -- | The datatype itself.
      FSelf
    | FType Ans

-- | The answers of the fields of one constructor.
data ConAns
    = -- | A field is outside the universe.
      COut
    | -- | No inhabitant from this constructor.
      CNo
    | -- | The trees of the fields.
      CYes (List SkTree)

--------------------------------------------------------------------------------
-- The analysis
--------------------------------------------------------------------------------

-- | The answer at a primitive type.
primAns :: PrimTy -> Ans
primAns PInt = AIn (Just SkLeaf)
primAns PWord = AIn (Just SkLeaf)
primAns PByteArray = AIn (Just SkLeaf)
primAns PUnit = AIn (Just SkLeaf)
primAns PChar = AIn Nothing
primAns PFloat = AIn Nothing
primAns PDouble = AIn Nothing

-- | The answer at position @i@, or outside the universe past the end.
nthAns :: List Ans -> Nat -> Ans
nthAns [] _ = AOut
nthAns (a : _) Zero = a
nthAns (_ : as) (Succ i) = nthAns as i

-- | The answer at variable @i@ under @m@ earlier fields. An earlier field is outside the universe.
paramAns :: Nat -> List Ans -> Nat -> Ans
paramAns Zero pas i = nthAns pas i
paramAns (Succ _) _ Zero = AOut
paramAns (Succ m) pas (Succ i) = paramAns m pas i

-- | Reverse a list of answers onto an accumulator.
revAns :: List Ans -> List Ans -> List Ans
revAns [] acc = acc
revAns (a : as) acc = revAns as (a : acc)

-- | Test if a declaration is the one whose fields the walk evaluates.
isSelf :: Maybe Nat -> Nat -> Bool
isSelf (Just d0) d = eqNat d0 d
isSelf Nothing _ = False

-- | Test if each kind is 'KType' and the two lists have the same length.
typeParams :: List Kind -> List Ans -> Bool
typeParams [] [] = True
typeParams (KType : ks) (_ : as) = typeParams ks as
typeParams _ _ = False

{- | The answer at a type inside a field type of declaration @self@, under
@m@ earlier fields and the parameter answers @pas@. See Note [Closed
inhabitation].
-}
tyAns :: Sig -> Nat -> Maybe Nat -> Nat -> List Ans -> Ty -> Ans
tyAns _ _ _ m pas (TVar i) = paramAns m pas i
tyAns _ _ _ _ _ (TPrim p) = primAns p
tyAns sig fuel self m pas t = tyAnsSpine sig fuel self m pas t []

-- | Walk an application spine. Compute the answers for the arguments first.
tyAnsSpine :: Sig -> Nat -> Maybe Nat -> Nat -> List Ans -> Ty -> List Ans -> Ans
tyAnsSpine sig fuel self m pas (TApp f a) acc = tyAnsSpine sig fuel self m pas f (tyAns sig fuel self m pas a : acc)
tyAnsSpine sig fuel self _ _ (TCon d) acc = case isSelf self d of
    True -> AOut
    False -> declAns sig fuel d acc
tyAnsSpine _ _ _ _ _ _ _ = AOut

-- | The answer at a field type of declaration @d@: the datatype itself, or another type.
fieldAns :: Sig -> Nat -> Nat -> Nat -> List Ans -> Ty -> FieldAns
fieldAns sig fuel d m pas f = case tConSpine f of
    IsConSpine d' _ -> case eqNat d' d of
        True -> FSelf
        False -> FType (tyAns sig fuel (Just d) m pas f)
    _ -> FType (tyAns sig fuel (Just d) m pas f)

-- | The answers of the fields of a constructor telescope. 'Nothing' for a slot outside the universe.
slotsAns :: Sig -> Nat -> Nat -> List Ans -> Nat -> List Slot -> Maybe (List FieldAns)
slotsAns _ _ _ _ _ [] = Just []
slotsAns sig fuel d pas m (SField _ f : slots) = case slotsAns sig fuel d pas (Succ m) slots of
    Just fas -> Just (fieldAns sig fuel d m pas f : fas)
    Nothing -> Nothing
slotsAns sig fuel d pas m (SPrimField p : slots) = case slotsAns sig fuel d pas m slots of
    Just fas -> Just (FType (primAns p) : fas)
    Nothing -> Nothing
slotsAns _ _ _ _ _ (_ : _) = Nothing

-- | Combine the answers of the fields of one constructor.
conAns :: List FieldAns -> ConAns
conAns [] = CYes []
conAns (FType AOut : _) = COut
conAns (FType (AIn (Just tr)) : fas) = case conAns fas of
    CYes trs -> CYes (tr : trs)
    CNo -> CNo
    COut -> COut
conAns (FType (AIn Nothing) : fas) = case conAns fas of
    COut -> COut
    _ -> CNo
conAns (FSelf : fas) = case conAns fas of
    COut -> COut
    _ -> CNo

-- | Combine the constructors from index @j@: the first Yes constructor, if no constructor is outside the universe.
consAns :: Sig -> Nat -> Nat -> List Ans -> Nat -> List Con -> Ans
consAns _ _ _ _ _ [] = AIn Nothing
consAns sig fuel d pas j (MkCon slots : cs) = case slotsAns sig fuel d pas Zero slots of
    Nothing -> AOut
    Just fas -> case conAns fas of
        COut -> AOut
        CNo -> consAns sig fuel d pas (Succ j) cs
        CYes trs -> case consAns sig fuel d pas (Succ j) cs of
            AOut -> AOut
            AIn _ -> AIn (Just (SkNode j trs))

{- | The answer at @T ts@ from the answers for @ts@, in order. The fuel bounds
the chain of declarations. See Note [Closed inhabitation].
-}
declAns :: Sig -> Nat -> Nat -> List Ans -> Ans
declAns _ Zero _ _ = AOut
declAns sig (Succ fuel) d as = case lookupDeclAt sig d of
    Just (MkDecl ks cs) -> case typeParams ks as of
        True -> consAns sig fuel d (revAns as []) Zero cs
        False -> AOut
    _ -> AOut

--------------------------------------------------------------------------------
-- Witnesses
--------------------------------------------------------------------------------

-- | A closed logical term of a type.
type Witness :: Sig -> Ty -> Type
data Witness sig t where
    Witness :: foreach (e :: Expr) -> LogicalHasType sig [] L0 e t -> Witness sig t

-- | The logical kinds of a list of closed types, each 'KType'.
type KindsOf :: Sig -> List Ty -> Type
data KindsOf sig ts where
    KONil :: KindsOf sig []
    KOCons :: LogicalKind sig [] L0 t KType -> KindsOf sig ts -> KindsOf sig (t : ts)

-- | A closed datatype application with kinded arguments.
type ConSpine0 :: Sig -> Ty -> Type
data ConSpine0 sig t where
    ConSpine0 :: foreach (d :: Nat) (ts :: List Ty) -> KindsOf sig ts -> ConSpine0 sig (tConApp d ts)

-- | A closed primitive literal, when admitted by the index universe. See Note [Closed inhabitation].
primWitness :: foreach (p :: PrimTy) -> Maybe (Witness sig (TPrim p))
primWitness PInt = Just (Witness (ELit (LInt (Nonnegative BZero))) LTyLit)
primWitness PWord = Just (Witness (ELit (LWord BZero)) LTyLit)
primWitness PByteArray = Just (Witness (ELit (LBigNat BZero)) LTyLit)
primWitness PUnit = Just (Witness (ELit LUnit) LTyLit)
primWitness PChar = Nothing
primWitness PFloat = Nothing
primWitness PDouble = Nothing

-- | Split a type application spine at a type constructor, and kind each argument.
spineKinds :: foreach (sig :: Sig) (t :: Ty) (acc :: List Ty) -> KindsOf sig acc -> Maybe (ConSpine0 sig (applyTyArgs t acc))
spineKinds _ (TCon d) acc ks = Just (ConSpine0 d acc ks)
spineKinds sig (TApp f a) acc ks = case kindClosed sig a of
    Just ka -> spineKinds sig f (a : acc) (KOCons ka ks)
    Nothing -> Nothing
spineKinds _ _ _ _ = Nothing

-- | The arguments of a declaration with 'KType' parameters only.
kargsOf :: foreach (ks :: List Kind) -> KindsOf sig ts -> Maybe (LogicalKArgs sig [] ts ks env)
kargsOf [] KONil = Just LKArgsNil
kargsOf (KType : ks) (KOCons k kos) = case kargsOf ks kos of
    Just r -> Just (LKArgsType k r)
    Nothing -> Nothing
kargsOf _ _ = Nothing

-- | The logical kind of a datatype or newtype application.
conKind :: foreach (sig :: Sig) (d :: Nat) (ts :: List Ty) (decl :: Decl) -> Lookup sig d decl -> KindsOf sig ts -> Maybe (LogicalKind sig [] L0 (tConApp d ts) KType)
conKind _ d ts (MkDecl ks _) ld kos = case kargsOf ks kos of
    Just ka -> Just (LKConApp (Is d) (Is ts) ld ka)
    Nothing -> Nothing
conKind _ d ts (MkNewDecl ks _) ld kos = case kargsOf ks kos of
    Just ka -> Just (LKConApp (Is d) (Is ts) ld ka)
    Nothing -> Nothing
conKind _ _ _ _ _ _ = Nothing

-- | The logical kind 'KType' of a closed datatype application, if each check passes.
kindClosed :: foreach (sig :: Sig) (t :: Ty) -> Maybe (LogicalKind sig [] L0 t KType)
kindClosed sig t = case spineKinds sig t [] KONil of
    Just (ConSpine0 d ts kos) -> case lookupAt sig d of
        Just (Found decl ld) -> conKind sig d ts decl ld kos
        Nothing -> Nothing
    Nothing -> Nothing

-- | A closed list of field terms for a constructor telescope.
type SlotsWit :: Sig -> List Slot -> List Arg -> Type
data SlotsWit sig slots env where
    SlotsWit :: foreach (es :: List Expr) -> LogicalSlotsOk sig [] slots [] [] es env -> SlotsWit sig slots env

-- | Build the field terms of a constructor, one subtree for each field.
slotsWit :: foreach (sig :: Sig) -> List SkTree -> foreach (slots :: List Slot) (env :: List Arg) -> Maybe (SlotsWit sig slots env)
slotsWit _ [] [] _ = Just (SlotsWit [] LSlotsNil)
slotsWit sig (_ : trs) (SPrimField p : slots) env = case primWitness p of
    Just (Witness e de) -> case slotsWit sig trs slots env of
        Just (SlotsWit es r) -> Just (SlotsWit (e : es) (LSlotsPrim de r))
        Nothing -> Nothing
    Nothing -> Nothing
slotsWit sig (tr : trs) (SField _ f : slots) env = case buildWit sig tr (substParamsD Zero env f) of
    Just (Witness e de) -> case slotsWit sig trs slots (ArgTy (reflect e) : env) of
        Just (SlotsWit es r) -> Just (SlotsWit (e : es) (LSlotsField de r))
        Nothing -> Nothing
    Nothing -> Nothing
slotsWit _ _ _ _ = Nothing

-- | Build the constructor application that a tree node chooses.
conWitness ::
    foreach (sig :: Sig) (d :: Nat) (ts :: List Ty) (decl :: Decl) ->
    Lookup sig d decl ->
    KindsOf sig ts ->
    foreach (j :: Nat) ->
    List SkTree ->
    Maybe (Witness sig (tConApp d ts))
conWitness sig d ts (MkDecl ks cs) ld kos j trs = case kargsOf ks kos of
    Just ka -> case lookupAt cs j of
        Just (Found (MkCon slots) lc) -> case slotsWit sig trs slots (tyArgs (revTys ts)) of
            Just (SlotsWit es lso) -> Just (Witness (ECon d j ts (slotOrder slots) [] [] es) (LTyCon ld lc ka lso))
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
conWitness _ _ _ _ _ _ _ _ = Nothing

-- | Build a closed logical term of a type along a tree of constructor choices. See Note [Closed inhabitation].
buildWit :: foreach (sig :: Sig) -> SkTree -> foreach (t :: Ty) -> Maybe (Witness sig t)
buildWit _ _ (TPrim p) = primWitness p
buildWit sig (SkNode j trs) t = case spineKinds sig t [] KONil of
    Just (ConSpine0 d ts kos) -> case lookupAt sig d of
        Just (Found decl ld) -> conWitness sig d ts decl ld kos j trs
        Nothing -> Nothing
    Nothing -> Nothing
buildWit _ SkLeaf _ = Nothing

--------------------------------------------------------------------------------
-- The decision
--------------------------------------------------------------------------------

-- | Decide the inhabitation of a closed index type. See Note [Closed inhabitation].
inh :: foreach (sig :: Sig) (t :: Ty) -> Inh sig t
inh sig t = case tyAns sig (lenSig sig) Nothing Zero [] t of
    AIn (Just tr) -> case buildWit sig tr t of
        Just (Witness e de) -> InhYes e de
        Nothing -> InhUnknown
    _ -> InhUnknown
