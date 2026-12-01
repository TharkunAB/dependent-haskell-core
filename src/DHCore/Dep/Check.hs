{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | The checker of the second kernel. It is sound by construction: a
success carries a derivation of "DHCore.Dep.Typing". It is not complete:
a failure carries no refutation. See Note [A sound checker].
-}
module DHCore.Dep.Check (
    Found (..),
    lookupAt (..),
    FoundEntry (..),
    lookupEntry (..),
    Flags (..),
    flagsOf (..),
    CheckRoles (..),
    checkRolesOf (..),
    wfKind (..),
    idxDecl (..),
    checkKind (..),
    CoSynth (..),
    coSynth (..),
    RCoSynth (..),
    rcoSynth (..),
    RCoChecked (..),
    checkRCoClosed (..),
    Stepped (..),
    stepOf (..),
    Synth (..),
    synth (..),
    check (..),
    wfSig (..),
    Checked (..),
    checkClosed (..),
) where

import DHCore.Dep.Ends (coRight, pushEsOrd (..), pushEsOrdR (..), rcoRight)
import DHCore.Dep.Eq
import DHCore.Dep.Fresh (freshDecTy, neqDec)
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles (..), inferLeastRoles)
import DHCore.Dep.Sig (conSlots, envTys (..), galtTy (..), slotOrder (..))
import DHCore.Dep.Step
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Type (decEqNat)
import Data.Decision (Dec (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [A sound checker]
~~~~~~~~~~~~~~~~~~~~~~~~~
The checker of the first kernel decides its judgment: a failure carries a
refutation of every derivation. For the second kernel, a refutation needs
uniqueness lemmas for each judgment and adds no trust: a success carries a
derivation, and the derivation is what the proofs use. A wrong rejection is
a completeness bug, not a soundness bug. The checker therefore returns
'Maybe'.

The checker splits a retained type with helpers such as 'appHead': a match
on the retained type in an equation refines the type of the derivation
argument. An equality @t :~: TArr a b@ between a retained variable and a
constructor term does not refine the derivation: GHC does not use such a
Given (repros/RetainedReflGiven.hs).

The flags of the index datatypes (Note [Index datatypes] in
"DHCore.Dep.Typing") are a greatest fixed point: a datatype is an index
datatype when it has no parameters and each field is an index datatype.
'iterFlags' refines all flags set ('allFlags'); each refinement clears a
flag or changes nothing, so @n + 1@ refinements reach the fixed point for
@n@ declarations ('sigSize'). 'flagsOf' writes this expression out, because
GHC certifies no wrapper of it for a retained argument
(repros/WrapperNotCertified). 'checkFlags' then checks the flags once, and
the checker passes the result ('Flags') to each rule that needs
'IdxDecl'.

'CoStep' needs the step of its expression: 'stepOf' computes it with its
derivation, and the checker compares the result with the second
expression of the coercion.
-}

-- | An element of a list, with its position.
data Found (xs :: List a) (i :: Nat) where
    Found :: foreach (x :: a) -> Lookup xs i x -> Found xs i

-- | Look up a position of a list.
lookupAt :: forall a. foreach (xs :: List a) (i :: Nat) -> Maybe (Found xs i)
lookupAt [] _ = Nothing
lookupAt (x : _) Zero = Just (Found x Here)
lookupAt (_ : xs) (Succ i) = case lookupAt xs i of
    Just (Found x p) -> Just (Found x (There p))
    Nothing -> Nothing

-- | An entry of a context, with its types relative to the whole context.
data FoundEntry (g :: List Entry) (x :: Nat) where
    FoundEntry :: foreach (en :: Entry) -> LookupEntry g x en -> FoundEntry g x

-- | Look up a position of a context.
lookupEntry :: foreach (g :: List Entry) (x :: Nat) -> Maybe (FoundEntry g x)
lookupEntry [] _ = Nothing
lookupEntry (b : _) Zero = Just (FoundEntry (shiftEntry Zero b) EHere)
lookupEntry (_ : g) (Succ x) = case lookupEntry g x of
    Just (FoundEntry en l) -> Just (FoundEntry (shiftEntry Zero en) (EThere l))
    Nothing -> Nothing

-- | Conjunction.
andB :: Bool -> Bool -> Bool
andB True b = b
andB False _ = False

-- | The flag at a position, or 'False' out of range.
flagAt :: List Bool -> Nat -> Bool
flagAt [] _ = False
flagAt (b : _) Zero = b
flagAt (_ : bs) (Succ d) = flagAt bs d

-- | A field is an index field: a flagged datatype without arguments.
fieldFlag :: List Bool -> Ty -> Bool
fieldFlag fl (TCon d []) = flagAt fl d
fieldFlag _ (TCon _ (_ : _)) = False
fieldFlag _ (TVar _) = False
fieldFlag _ (TArr _ _) = False
fieldFlag _ (TAll _ _) = False
fieldFlag _ (TPi _ _) = False
fieldFlag _ (TCoArr _ _ _) = False
fieldFlag _ (TPro _ _ _) = False
fieldFlag _ (TTm _) = False

-- | 'fieldFlag' on each field.
fieldsFlag :: List Bool -> List Ty -> Bool
fieldsFlag _ [] = True
fieldsFlag fl (f : fs) = andB (fieldFlag fl f) (fieldsFlag fl fs)

-- | 'fieldsFlag' on each constructor.
consFlag :: List Bool -> List Con -> Bool
consFlag _ [] = True
consFlag fl (con : cs) = andB (conFlag fl con) (consFlag fl cs)

-- | A constructor of an index datatype is vanilla, with index fields.
conFlag :: List Bool -> Con -> Bool
conFlag fl (MkCon slots) = slotsFlag fl slots

-- | 'conFlag' on the slots of a telescope.
slotsFlag :: List Bool -> List Slot -> Bool
slotsFlag _ [] = True
slotsFlag fl (SField f : slots) = andB (fieldFlag fl f) (slotsFlag fl slots)
slotsFlag _ (SEx _ : _) = False
slotsFlag _ (SEq _ : _) = False
slotsFlag _ (SRField _ : _) = False

-- | The flag of a declaration, from the flags of its field datatypes.
declFlag :: List Bool -> Decl -> Bool
declFlag fl (MkDecl [] cs) = consFlag fl cs
declFlag _ (MkDecl (_ : _) _) = False
declFlag _ (MkNewDecl _ _) = False

-- | One refinement of the flags.
refineFlags :: List Bool -> List Decl -> List Bool
refineFlags _ [] = []
refineFlags fl (decl : ds) = declFlag fl decl : refineFlags fl ds

-- | Refine the flags @n@ times.
iterFlags :: Nat -> List Bool -> Sig -> List Bool
iterFlags Zero fl _ = fl
iterFlags (Succ n) fl sig = iterFlags n (refineFlags fl sig) sig

-- | A set flag for each declaration.
allFlags :: List Decl -> List Bool
allFlags [] = []
allFlags (_ : ds) = True : allFlags ds

-- | The number of declarations plus one.
sigSize :: List Decl -> Nat
sigSize [] = Succ Zero
sigSize (_ : ds) = Succ (sigSize ds)

-- | The position of a set flag.
flagLookup :: foreach (fl :: List Bool) (d :: Nat) -> Maybe (Lookup fl d True)
flagLookup fl d = case lookupAt fl d of
    Just (Found b l) -> case b of
        True -> Just l
        False -> Nothing
    Nothing -> Nothing

-- | A datatype without parameters.
data NoParams (sig :: Sig) (d :: Nat) where
    NoParams :: foreach (cs :: List Con) -> Lookup sig d (MkDecl [] cs) -> NoParams sig d

-- | Look up a datatype without parameters.
noParams :: foreach (sig :: Sig) (d :: Nat) -> Maybe (NoParams sig d)
noParams sig d = case lookupAt sig d of
    Just (Found decl l) -> case decl of
        MkDecl ks cs -> case ks of
            [] -> Just (NoParams cs l)
            _ : _ -> Nothing
        MkNewDecl _ _ -> Nothing
    Nothing -> Nothing

-- | Check the flags of a list of declarations.
checkFlags ::
    foreach (sig :: Sig) (fl :: List Bool) (ds :: List Decl) (fs :: List Bool) ->
    Maybe (IdxFlags sig fl ds fs)
checkFlags _ _ [] [] = Just IFNil
checkFlags sig fl (decl : ds) (b : rest) = case checkFlags sig fl ds rest of
    Just r -> flagOne sig fl decl b r
    Nothing -> Nothing
checkFlags _ _ _ _ = Nothing

-- | Check the flag of one declaration.
flagOne ::
    foreach (sig :: Sig) (fl :: List Bool) (decl :: Decl) (b :: Bool) ->
    IdxFlags sig fl ds rest ->
    Maybe (IdxFlags sig fl (decl : ds) (b : rest))
flagOne _ _ _ False r = Just (IFNot r)
flagOne sig fl decl True r = case decl of
    MkDecl ks cs -> case ks of
        [] -> case idxConsCheck sig fl cs of
            Just ic -> Just (IFIdx ic r)
            Nothing -> Nothing
        _ : _ -> Nothing
    MkNewDecl _ _ -> Nothing

-- | The fields of an all-fields telescope, checked.
data IdxSlotsChecked (sig :: Sig) (fl :: List Bool) (slots :: List Slot) where
    IdxSlotsChecked :: FieldsOf slots fs -> IdxFields sig fl fs -> IdxSlotsChecked sig fl slots

-- | Check that a telescope has only index fields.
idxSlotsCheck :: foreach (sig :: Sig) (fl :: List Bool) (slots :: List Slot) -> Maybe (IdxSlotsChecked sig fl slots)
idxSlotsCheck _ _ [] = Just (IdxSlotsChecked FieldsOfNil IdxFieldsNil)
idxSlotsCheck sig fl (SField f : slots) = case idxSlotsCheck sig fl slots of
    Just (IdxSlotsChecked fo ifs) -> case idxFieldCheck sig fl f ifs of
        Just ifs' -> Just (IdxSlotsChecked (FieldsOfCons fo) ifs')
        Nothing -> Nothing
    Nothing -> Nothing
idxSlotsCheck _ _ (SEx _ : _) = Nothing
idxSlotsCheck _ _ (SEq _ : _) = Nothing
idxSlotsCheck _ _ (SRField _ : _) = Nothing

-- | Check that each constructor has index fields.
idxConsCheck :: foreach (sig :: Sig) (fl :: List Bool) (cs :: List Con) -> Maybe (IdxCons sig fl cs)
idxConsCheck _ _ [] = Just IdxConsNil
idxConsCheck sig fl (con : cs) = case con of
    MkCon slots -> case idxSlotsCheck sig fl slots of
        Just (IdxSlotsChecked fo ifs) -> case idxConsCheck sig fl cs of
            Just ic -> Just (IdxConsCons fo ifs ic)
            Nothing -> Nothing
        Nothing -> Nothing

-- | Check that each field is a flagged datatype without parameters.
idxFieldsCheck :: foreach (sig :: Sig) (fl :: List Bool) (fs :: List Ty) -> Maybe (IdxFields sig fl fs)
idxFieldsCheck _ _ [] = Just IdxFieldsNil
idxFieldsCheck sig fl (f : fs) = case idxFieldsCheck sig fl fs of
    Just ifs -> idxFieldCheck sig fl f ifs
    Nothing -> Nothing

-- | Check one field of 'idxFieldsCheck'.
idxFieldCheck ::
    foreach (sig :: Sig) (fl :: List Bool) (f :: Ty) ->
    IdxFields sig fl fs ->
    Maybe (IdxFields sig fl (f : fs))
idxFieldCheck sig fl (TCon d []) ifs = case noParams sig d of
    Just (NoParams _ l) -> case flagLookup fl d of
        Just lf -> Just (IdxFieldsCons l lf ifs)
        Nothing -> Nothing
    Nothing -> Nothing
idxFieldCheck _ _ (TCon _ (_ : _)) _ = Nothing
idxFieldCheck _ _ (TVar _) _ = Nothing
idxFieldCheck _ _ (TArr _ _) _ = Nothing
idxFieldCheck _ _ (TAll _ _) _ = Nothing
idxFieldCheck _ _ (TPi _ _) _ = Nothing
idxFieldCheck _ _ (TCoArr _ _ _) _ = Nothing
idxFieldCheck _ _ (TPro _ _ _) _ = Nothing
idxFieldCheck _ _ (TTm _) _ = Nothing

-- | The checked flags of a signature. See Note [A sound checker].
data Flags (sig :: Sig) where
    Flags :: foreach (fl :: List Bool) -> IdxFlags sig fl sig fl -> Flags sig

-- | Optional role table for checking representational coercions.
data CheckRoles (sig :: Sig) where
    NoRoles :: CheckRoles sig
    WithRoles :: foreach (rt :: RoleTable) -> RolesSig sig rt -> CheckRoles sig

-- | Infer the least sound role table for checking expressions in a well-formed signature.
checkRolesOf :: foreach (sig :: Sig) -> WfSig sig -> CheckRoles sig
checkRolesOf sig ws = case inferLeastRoles sig ws of
    HasLeastRoles rt (MkLeastRoles rsig _) -> WithRoles rt rsig

-- | Compute and check the flags of a signature. See Note [A sound checker].
flagsOf :: foreach (sig :: Sig) -> Maybe (Flags sig)
flagsOf sig = case checkFlags sig (iterFlags (sigSize sig) (allFlags sig) sig) sig (iterFlags (sigSize sig) (allFlags sig) sig) of
    Just flags -> Just (Flags (iterFlags (sigSize sig) (allFlags sig) sig) flags)
    Nothing -> Nothing

-- | Check that a datatype is an index datatype.
idxDecl :: Flags sig -> foreach (d :: Nat) -> Maybe (IdxDecl sig d)
idxDecl (Flags fl flags) d = case flagLookup fl d of
    Just lf -> Just (MkIdxDecl flags lf)
    Nothing -> Nothing

-- | Check that a kind is well formed.
wfKind :: Flags sig -> foreach (k :: Kind) -> Maybe (WfKind sig k)
wfKind _ KType = Just WfKType
wfKind fls (KIdx d) = case idxDecl fls d of
    Just idx -> Just (WfKIdx idx)
    Nothing -> Nothing

-- | A variable of an index datatype type: retained or ordinary.
data IdxVar (g :: List Entry) (x :: Nat) where
    IdxVarR :: foreach (d :: Nat) -> LookupEntry g x (ERet (TCon d [])) -> IdxVar g x
    IdxVarO :: foreach (d :: Nat) -> LookupEntry g x (ETerm (TCon d [])) -> IdxVar g x

-- | Check that a retained variable has an index datatype type @TCon d []@.
idxVarR :: foreach (a :: Ty) -> LookupEntry g x (ERet a) -> Maybe (IdxVar g x)
idxVarR (TCon d []) l = Just (IdxVarR d l)
idxVarR (TCon _ (_ : _)) _ = Nothing
idxVarR (TVar _) _ = Nothing
idxVarR (TArr _ _) _ = Nothing
idxVarR (TAll _ _) _ = Nothing
idxVarR (TPi _ _) _ = Nothing
idxVarR (TCoArr _ _ _) _ = Nothing
idxVarR (TPro _ _ _) _ = Nothing
idxVarR (TTm _) _ = Nothing

-- | Check that an ordinary variable has an index datatype type @TCon d []@.
idxVarO :: foreach (a :: Ty) -> LookupEntry g x (ETerm a) -> Maybe (IdxVar g x)
idxVarO (TCon d []) l = Just (IdxVarO d l)
idxVarO (TCon _ (_ : _)) _ = Nothing
idxVarO (TVar _) _ = Nothing
idxVarO (TArr _ _) _ = Nothing
idxVarO (TAll _ _) _ = Nothing
idxVarO (TPi _ _) _ = Nothing
idxVarO (TCoArr _ _ _) _ = Nothing
idxVarO (TPro _ _ _) _ = Nothing
idxVarO (TTm _) _ = Nothing

-- | An expression of an index datatype type.
data IdxTyped (sig :: Sig) (g :: List Entry) (e :: Expr) where
    IdxTyped :: foreach (d :: Nat) -> HasType sig g e (TCon d []) -> IdxTyped sig g e

-- | Check that a type is an index datatype type @TCon d []@.
idxTyped :: foreach (a :: Ty) -> HasType sig g e a -> Maybe (IdxTyped sig g e)
idxTyped (TCon d []) de = Just (IdxTyped d de)
idxTyped (TCon _ (_ : _)) _ = Nothing
idxTyped (TVar _) _ = Nothing
idxTyped (TArr _ _) _ = Nothing
idxTyped (TAll _ _) _ = Nothing
idxTyped (TPi _ _) _ = Nothing
idxTyped (TCoArr _ _ _) _ = Nothing
idxTyped (TPro _ _ _) _ = Nothing
idxTyped (TTm _) _ = Nothing

-- | The derivation of a function at a function type.
data AppHead (sig :: Sig) (g :: List Entry) (f :: Expr) where
    HeadArr :: foreach (a :: Ty) (b :: Ty) -> HasType sig g f (TArr a b) -> AppHead sig g f
    HeadPi :: foreach (a :: Ty) (b :: Ty) -> HasType sig g f (TPi a b) -> AppHead sig g f

-- | See 'AppHead'.
appHead :: foreach (t :: Ty) -> HasType sig g f t -> Maybe (AppHead sig g f)
appHead (TArr a b) df = Just (HeadArr a b df)
appHead (TPi a b) df = Just (HeadPi a b df)
appHead (TVar _) _ = Nothing
appHead (TAll _ _) _ = Nothing
appHead (TCoArr _ _ _) _ = Nothing
appHead (TCon _ _) _ = Nothing
appHead (TPro _ _ _) _ = Nothing
appHead (TTm _) _ = Nothing

-- | The derivation of an expression at a universal type.
data AllHead (sig :: Sig) (g :: List Entry) (e :: Expr) where
    AllHead :: foreach (k :: Kind) (b :: Ty) -> HasType sig g e (TAll k b) -> AllHead sig g e

-- | See 'AllHead'.
allHead :: foreach (t :: Ty) -> HasType sig g e t -> Maybe (AllHead sig g e)
allHead (TAll k b) de = Just (AllHead k b de)
allHead (TVar _) _ = Nothing
allHead (TArr _ _) _ = Nothing
allHead (TPi _ _) _ = Nothing
allHead (TCoArr _ _ _) _ = Nothing
allHead (TCon _ _) _ = Nothing
allHead (TPro _ _ _) _ = Nothing
allHead (TTm _) _ = Nothing

-- | The derivation of an expression at a coercion function type.
data CoArrHead (sig :: Sig) (g :: List Entry) (e :: Expr) where
    CoArrHead :: foreach (t1 :: Ty) (t2 :: Ty) (b :: Ty) -> HasType sig g e (TCoArr t1 t2 b) -> CoArrHead sig g e

-- | See 'CoArrHead'.
coArrHead :: foreach (t :: Ty) -> HasType sig g e t -> Maybe (CoArrHead sig g e)
coArrHead (TCoArr t1 t2 b) de = Just (CoArrHead t1 t2 b de)
coArrHead (TVar _) _ = Nothing
coArrHead (TArr _ _) _ = Nothing
coArrHead (TAll _ _) _ = Nothing
coArrHead (TPi _ _) _ = Nothing
coArrHead (TCon _ _) _ = Nothing
coArrHead (TPro _ _ _) _ = Nothing
coArrHead (TTm _) _ = Nothing

-- | The derivation of an expression at a datatype type.
data ConHead (sig :: Sig) (g :: List Entry) (e :: Expr) where
    ConHead :: foreach (d :: Nat) (ts :: List Ty) -> HasType sig g e (TCon d ts) -> ConHead sig g e

-- | See 'ConHead'.
conHead :: foreach (t :: Ty) -> HasType sig g e t -> Maybe (ConHead sig g e)
conHead (TCon d ts) de = Just (ConHead d ts de)
conHead (TVar _) _ = Nothing
conHead (TArr _ _) _ = Nothing
conHead (TAll _ _) _ = Nothing
conHead (TPi _ _) _ = Nothing
conHead (TCoArr _ _ _) _ = Nothing
conHead (TPro _ _ _) _ = Nothing
conHead (TTm _) _ = Nothing

-- | A kinding at 'KType', at a given kind.
atType :: foreach (k :: Kind) -> HasKind sig g t KType -> Maybe (HasKind sig g t k)
atType KType hk = Just hk
atType (KIdx _) _ = Nothing

-- | A kinding at an index kind, at a given kind.
atIdx :: foreach (k :: Kind) (d :: Nat) -> HasKind sig g t (KIdx d) -> Maybe (HasKind sig g t k)
atIdx (KIdx d') d hk = case decEqNat d' d of
    Yes Refl -> Just hk
    No _ -> Nothing
atIdx KType _ _ = Nothing

-- | A type of an index kind, with its datatype.
data IdxKind (sig :: Sig) (g :: List Entry) (t :: Ty) where
    IdxKind :: foreach (d :: Nat) -> HasKind sig g t (KIdx d) -> IdxKind sig g t

-- | The index kind of a variable of an index datatype type.
varKind :: Flags sig -> IdxVar g x -> Maybe (IdxKind sig g (TVar x))
varKind fls (IdxVarR d l) = case idxDecl fls d of
    Just idx -> Just (IdxKind d (KVarR l idx))
    Nothing -> Nothing
varKind fls (IdxVarO d l) = case idxDecl fls d of
    Just idx -> Just (IdxKind d (KVarO l idx))
    Nothing -> Nothing

{- | Find the index kind of a type: a variable, a promoted constructor or an
expression.
-}
idxKind :: foreach (sig :: Sig) -> Flags sig -> CheckRoles sig -> foreach (g :: List Entry) (t :: Ty) -> Maybe (IdxKind sig g t)
idxKind _ fls _ g (TVar x) = case lookupEntry g x of
    Just (FoundEntry en l) -> case en of
        EType k -> case k of
            KIdx d -> Just (IdxKind d (KVarT l))
            KType -> Nothing
        ERet a -> case idxVarR a l of
            Just iv -> varKind fls iv
            Nothing -> Nothing
        ETerm a -> case idxVarO a l of
            Just iv -> varKind fls iv
            Nothing -> Nothing
        ECoer _ _ -> Nothing
        ETypeR d -> Just (IdxKind d (KVarTR l))
    Nothing -> Nothing
idxKind sig fls cr g (TPro d i ts) = case proKind sig fls cr g d i ts of
    Just k -> Just (IdxKind d k)
    Nothing -> Nothing
idxKind sig fls cr g (TTm e) = case synth sig fls cr (relCtx g) e of
    Just (Synth a de0) -> case idxTyped a de0 of
        Just (IdxTyped d de) -> case idxDecl fls d of
            Just idx -> case eqTy (reflect e) (TTm e) of
                Just eq -> Just (IdxKind d (KTm de idx eq))
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
idxKind _ _ _ _ (TArr _ _) = Nothing
idxKind _ _ _ _ (TAll _ _) = Nothing
idxKind _ _ _ _ (TPi _ _) = Nothing
idxKind _ _ _ _ (TCoArr _ _ _) = Nothing
idxKind _ _ _ _ (TCon _ _) = Nothing

-- | The kind of a promoted constructor.
proKind ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (d :: Nat) (i :: Nat) (ts :: List Ty) ->
    Maybe (HasKind sig g (TPro d i ts) (KIdx d))
proKind sig fls cr g d i ts = case noParams sig d of
    Just (NoParams cs l) -> case lookupAt cs i of
        Just (Found con lc) -> case con of
            MkCon slots -> case fieldsOfCheck slots of
                Just (ConFields fs fo) -> case checkKFields sig fls cr g ts fs of
                    Just kf -> Just (KPro l lc fo kf)
                    Nothing -> Nothing
                Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing

-- | The field types of a telescope, when every slot is a field.
data ConFields (slots :: List Slot) where
    ConFields :: foreach (fs :: List Ty) -> FieldsOf slots fs -> ConFields slots

-- | Check that every slot of a telescope is a field.
fieldsOfCheck :: foreach (slots :: List Slot) -> Maybe (ConFields slots)
fieldsOfCheck [] = Just (ConFields [] FieldsOfNil)
fieldsOfCheck (SField f : slots) = case fieldsOfCheck slots of
    Just (ConFields fs fo) -> Just (ConFields (f : fs) (FieldsOfCons fo))
    Nothing -> Nothing
fieldsOfCheck (SEx _ : _) = Nothing
fieldsOfCheck (SEq _ : _) = Nothing
fieldsOfCheck (SRField _ : _) = Nothing

-- | The kind of a dependent function type. The domain has kind 'KType'.
piKind ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (a :: Ty) (b :: Ty) ->
    Maybe (HasKind sig g (TPi a b) KType)
piKind sig fls cr g a b = case checkKind sig fls cr g a KType of
    Just ka -> case checkKind sig fls cr (ERet a : g) b KType of
        Just kb -> Just (KPi ka kb)
        Nothing -> Nothing
    Nothing -> Nothing

{- | Find the kind 'KType' of a type that is not a variable, a promoted
constructor or an expression.
-}
typeKind :: foreach (sig :: Sig) -> Flags sig -> CheckRoles sig -> foreach (g :: List Entry) (t :: Ty) -> Maybe (HasKind sig g t KType)
typeKind sig fls cr g (TArr a b) = case checkKind sig fls cr g a KType of
    Just ka -> case checkKind sig fls cr g b KType of
        Just kb -> Just (KArr ka kb)
        Nothing -> Nothing
    Nothing -> Nothing
typeKind sig fls cr g (TAll k b) = case wfKind fls k of
    Just wk -> case checkKind sig fls cr (EType k : g) b KType of
        Just kb -> Just (KAll wk kb)
        Nothing -> Nothing
    Nothing -> Nothing
typeKind sig fls cr g (TPi a b) = piKind sig fls cr g a b
typeKind sig fls cr g (TCoArr t1 t2 b) = case idxKind sig fls cr g t1 of
    Just (IdxKind d k1) -> case checkKind sig fls cr g t2 (KIdx d) of
        Just k2 -> case checkKind sig fls cr (ECoer t1 t2 : g) b KType of
            Just kb -> Just (KCoArr k1 k2 kb)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
typeKind sig fls cr g (TCon d ts) = case lookupAt sig d of
    Just (Found decl l) -> case decl of
        MkDecl ks _ -> case checkKArgs sig fls cr g ts ks of
            Just ka -> Just (KCon l ka)
            Nothing -> Nothing
        MkNewDecl ks _ -> case checkKArgs sig fls cr g ts ks of
            Just ka -> Just (KNew l ka)
            Nothing -> Nothing
    Nothing -> Nothing
typeKind _ _ _ _ (TVar _) = Nothing
typeKind _ _ _ _ (TPro _ _ _) = Nothing
typeKind _ _ _ _ (TTm _) = Nothing

-- | Check the kind of a type.
checkKind ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (t :: Ty) (k :: Kind) ->
    Maybe (HasKind sig g t k)
checkKind sig fls cr g (TVar x) k = case lookupEntry g x of
    Just (FoundEntry en l) -> case en of
        EType k' -> case eqKind k k' of
            Just Refl -> Just (KVarT l)
            Nothing -> Nothing
        ERet _ -> withIdx sig fls cr g (TVar x) k
        ETerm _ -> withIdx sig fls cr g (TVar x) k
        ETypeR _ -> withIdx sig fls cr g (TVar x) k
        ECoer _ _ -> Nothing
    Nothing -> Nothing
checkKind sig fls cr g (TPro d i ts) k = withIdx sig fls cr g (TPro d i ts) k
checkKind sig fls cr g (TTm e) k = withIdx sig fls cr g (TTm e) k
checkKind sig fls cr g (TArr a b) k = withType sig fls cr g (TArr a b) k
checkKind sig fls cr g (TAll k' b) k = withType sig fls cr g (TAll k' b) k
checkKind sig fls cr g (TPi a b) k = withType sig fls cr g (TPi a b) k
checkKind sig fls cr g (TCoArr t1 t2 b) k = withType sig fls cr g (TCoArr t1 t2 b) k
checkKind sig fls cr g (TCon d ts) k = withType sig fls cr g (TCon d ts) k

-- | 'idxKind', at a given kind.
withIdx :: foreach (sig :: Sig) -> Flags sig -> CheckRoles sig -> foreach (g :: List Entry) (t :: Ty) (k :: Kind) -> Maybe (HasKind sig g t k)
withIdx sig fls cr g t k = case idxKind sig fls cr g t of
    Just (IdxKind d kt) -> atIdx k d kt
    Nothing -> Nothing

-- | 'typeKind', at a given kind.
withType :: foreach (sig :: Sig) -> Flags sig -> CheckRoles sig -> foreach (g :: List Entry) (t :: Ty) (k :: Kind) -> Maybe (HasKind sig g t k)
withType sig fls cr g t k = case typeKind sig fls cr g t of
    Just kt -> atType k kt
    Nothing -> Nothing

-- | Check the arguments of a datatype against its parameter kinds.
checkKArgs ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (ts :: List Ty) (ks :: List Kind) ->
    Maybe (KArgs sig g ts ks)
checkKArgs _ _ _ _ [] [] = Just KArgsNil
checkKArgs sig fls cr g (t : ts) (k : ks) = case checkKind sig fls cr g t k of
    Just kt -> case checkKArgs sig fls cr g ts ks of
        Just ka -> Just (KArgsCons kt ka)
        Nothing -> Nothing
    Nothing -> Nothing
checkKArgs _ _ _ _ _ _ = Nothing

-- | Check the index terms of a promoted constructor against its fields.
checkKFields ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (ts :: List Ty) (fs :: List Ty) ->
    Maybe (KFields sig g ts fs)
checkKFields _ _ _ _ [] [] = Just KFieldsNil
checkKFields sig fls cr g (t : ts) (f : fs) = case checkKFields sig fls cr g ts fs of
    Just kf -> kfield sig fls cr g t f kf
    Nothing -> Nothing
checkKFields _ _ _ _ _ _ = Nothing

-- | Check one index term of 'checkKFields'.
kfield ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (t :: Ty) (f :: Ty) ->
    KFields sig g ts fs ->
    Maybe (KFields sig g (t : ts) (f : fs))
kfield sig fls cr g t (TCon d []) kf = case checkKind sig fls cr g t (KIdx d) of
    Just kt -> Just (KFieldsCons kt kf)
    Nothing -> Nothing
kfield _ _ _ _ _ (TCon _ (_ : _)) _ = Nothing
kfield _ _ _ _ _ (TVar _) _ = Nothing
kfield _ _ _ _ _ (TArr _ _) _ = Nothing
kfield _ _ _ _ _ (TAll _ _) _ = Nothing
kfield _ _ _ _ _ (TPi _ _) _ = Nothing
kfield _ _ _ _ _ (TCoArr _ _ _) _ = Nothing
kfield _ _ _ _ _ (TPro _ _ _) _ = Nothing
kfield _ _ _ _ _ (TTm _) _ = Nothing

-- | An expression after one step, with the derivation of the step.
data Stepped (sig :: Sig) (e :: Expr) where
    Stepped :: foreach (e' :: Expr) -> Step sig e e' -> Stepped sig e

-- | Check whether @ECastR v rco@ is a representational-cast value.
castRValOf :: foreach (sig :: Sig) (v :: Expr) (rco :: RCo) -> Maybe (CastRValue sig v rco)
castRValOf _ (ELam _ _) _ = Just (CRVLam LVLam)
castRValOf _ (ELamR _ _) _ = Just (CRVLam LVLamR)
castRValOf _ (ETLam _ _) _ = Just (CRVLam LVTLam)
castRValOf _ (ECoLam _ _ _) _ = Just (CRVLam LVCoLam)
castRValOf sig (ECon d _ _ _ _ _ _) rco = castRValNew d rco (rcoRight sig rco) Refl
castRValOf _ (EVar _) _ = Nothing
castRValOf _ (EApp _ _) _ = Nothing
castRValOf _ (ETApp _ _) _ = Nothing
castRValOf _ (ECoApp _ _) _ = Nothing
castRValOf _ (ECast _ _) _ = Nothing
castRValOf _ (ECastR _ _) _ = Nothing
castRValOf _ (ECase _ _ _) _ = Nothing
castRValOf _ (ECaseR _ _ _ _ _) _ = Nothing
castRValOf _ (ELet _ _ _) _ = Nothing
castRValOf _ (EFix _ _) _ = Nothing
castRValOf _ (ETy _) _ = Nothing
castRValOf _ (EAbsurd _ _) _ = Nothing

-- | See 'castRValOf'.
castRValNew ::
    forall sig j ts ord xs kos es.
    foreach (d :: Nat) (rco :: RCo) (m :: Maybe Ty) ->
    m :~: rcoRight sig rco ->
    Maybe (CastRValue sig (ECon d j ts ord xs kos es) rco)
castRValNew d _ (Just (TCon d' _)) eq = case neqDec d d' of
    Just neq -> case eq of
        Refl -> Just (CRVNew neq Refl)
    Nothing -> Nothing
castRValNew _ _ _ _ = Nothing

{- | The step of an expression, if it takes one. It needs no types; the
checker uses it for 'CoStep'.
-}
stepOf :: foreach (sig :: Sig) (e :: Expr) -> Maybe (Stepped sig e)
stepOf _ (EApp (ELam _ b) x) = Just (Stepped (substE Zero (termRepl x) b) SBeta)
stepOf _ (EApp (ELamR _ b) x) = Just (Stepped (substE Zero (termRepl x) b) SBetaR)
stepOf _ (EApp (ECastR (ELam a b) rco) x) =
    Just (Stepped (ECastR (EApp (ELam a b) (ECastR x (RCoSym (RCoDom rco)))) (RCoCod rco)) SPushRApp)
stepOf _ (EApp (ECastR (ELamR a b) rco) x) =
    Just (Stepped (ECastR (EApp (ELamR a b) (ECastR x (RCoSym (RCoPiDom rco)))) (RCoInstR rco x)) SPushRAppR)
stepOf sig (EApp f x) = case stepOf sig f of
    Just (Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
    Nothing -> Nothing
stepOf _ (ETApp (ETLam _ b) t) = Just (Stepped (substE Zero (typeRepl t) b) STBeta)
stepOf _ (ETApp (ECastR (ETLam k b) rco) t) =
    Just (Stepped (ECastR (ETApp (ETLam k b) t) (RCoInst rco t)) SPushRTApp)
stepOf sig (ETApp e t) = case stepOf sig e of
    Just (Stepped e' st) -> Just (Stepped (ETApp e' t) (STAppL st))
    Nothing -> Nothing
stepOf _ (ECoApp (ECoLam _ _ b) co) = Just (Stepped (substE Zero (coerRepl co) b) SCoBeta)
stepOf _ (ECoApp (ECastR (ECoLam t1 t2 b) rco) co) =
    Just
        ( Stepped
            (ECastR (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co))
            SPushRCoApp
        )
stepOf sig (ECoApp f co) = case stepOf sig f of
    Just (Stepped f' st) -> Just (Stepped (ECoApp f' co) (SCoAppL st))
    Nothing -> Nothing
stepOf _ (ECast (ELam a b) _) = Just (Stepped (ELam a b) (SCastLam LVLam))
stepOf _ (ECast (ELamR a b) _) = Just (Stepped (ELamR a b) (SCastLam LVLamR))
stepOf _ (ECast (ETLam k b) _) = Just (Stepped (ETLam k b) (SCastLam LVTLam))
stepOf _ (ECast (ECoLam t1 t2 b) _) = Just (Stepped (ECoLam t1 t2 b) (SCastLam LVCoLam))
stepOf sig (ECast (ECastR v rco) co) = case castRValOf sig v rco of
    Just crv -> Just (Stepped (ECastR v (RCoTrans rco (RCoSub co))) (SCastNomR crv))
    Nothing -> case stepOf sig (ECastR v rco) of
        Just (Stepped e' st) -> Just (Stepped (ECast e' co) (SCastCong st))
        Nothing -> Nothing
stepOf sig (ECast (ECon d j _ ord xs kos es) co) = pushOf sig d j ord xs kos es co (coRight sig co) Refl
stepOf sig (ECast e co) = case stepOf sig e of
    Just (Stepped e' st) -> Just (Stepped (ECast e' co) (SCastCong st))
    Nothing -> Nothing
stepOf sig (ECastR (ECon d j _ ord xs kos es) rco) = pushROf sig d j ord xs kos es rco (rcoRight sig rco) Refl
stepOf sig (ECastR (ECastR v r1) r2) = case castRValOf sig v r1 of
    Just crv -> Just (Stepped (ECastR v (RCoTrans r1 r2)) (SCastRTrans crv))
    Nothing -> case stepOf sig (ECastR v r1) of
        Just (Stepped e' st) -> Just (Stepped (ECastR e' r2) (SCastRCong st))
        Nothing -> Nothing
stepOf sig (ECastR e rco) = case stepOf sig e of
    Just (Stepped e' st) -> Just (Stepped (ECastR e' rco) (SCastRCong st))
    Nothing -> Nothing
stepOf _ (ECase (ECon _ i _ ord xs kos es) _ alts) = case lookupAt alts i of
    Just (Found alt la) -> Just (Stepped (applyOrd ord alt xs kos es) (SCase la))
    Nothing -> Nothing
stepOf sig (ECase e r alts) = case stepOf sig e of
    Just (Stepped e' st) -> Just (Stepped (ECase e' r alts) (SCaseScrut st))
    Nothing -> Nothing
stepOf sig (ECaseR i e co r alts) = caseRStepOf sig i e co r alts
stepOf _ (ELet _ e b) = Just (Stepped (substE Zero (termRepl e) b) SLet)
stepOf _ (EFix a e) = Just (Stepped (substE Zero (termRepl (EFix a e)) e) SFix)
stepOf _ (EVar _) = Nothing
stepOf _ (ELam _ _) = Nothing
stepOf _ (ELamR _ _) = Nothing
stepOf _ (ETLam _ _) = Nothing
stepOf _ (ECoLam _ _ _) = Nothing
stepOf _ (ECon _ _ _ _ _ _ _) = Nothing
stepOf _ (ETy _) = Nothing
stepOf _ (EAbsurd _ _) = Nothing

-- | 'stepOf' for a retained match, by the form of its scrutinee.
caseRStepOf ::
    foreach (sig :: Sig) (i :: Ty) (e :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    Maybe (Stepped sig (ECaseR i e co r alts))
caseRStepOf _ _ (ECon _ j [] ord [] [] es) co _ alts = case lookupAt alts j of
    Just (Found alt la) -> Just (Stepped (ECoApp (applyOrd ord alt [] [] es) co) (SCaseR la))
    Nothing -> Nothing
caseRStepOf _ _ (ECon _ _ (_ : _) _ _ _ _) _ _ _ = Nothing
caseRStepOf _ _ (ECon _ _ [] _ (_ : _) _ _) _ _ _ = Nothing
caseRStepOf _ _ (ECon _ _ [] _ [] (_ : _) _) _ _ _ = Nothing
caseRStepOf _ _ (EAbsurd _ _) _ _ _ = Nothing
caseRStepOf _ _ (EVar _) _ _ _ = Nothing
caseRStepOf _ _ (ELam _ _) _ _ _ = Nothing
caseRStepOf _ _ (ELamR _ _) _ _ _ = Nothing
caseRStepOf _ _ (ETLam _ _) _ _ _ = Nothing
caseRStepOf _ _ (ECoLam _ _ _) _ _ _ = Nothing
caseRStepOf _ _ (ETy _) _ _ _ = Nothing
caseRStepOf sig i (EApp f x) co r alts = scrutStepR sig i (EApp f x) co r alts
caseRStepOf sig i (ETApp f t) co r alts = scrutStepR sig i (ETApp f t) co r alts
caseRStepOf sig i (ECoApp f k) co r alts = scrutStepR sig i (ECoApp f k) co r alts
caseRStepOf sig i (ECast x k) co r alts = scrutStepR sig i (ECast x k) co r alts
caseRStepOf sig i (ECastR x rco) co r alts = scrutStepR sig i (ECastR x rco) co r alts
caseRStepOf sig i (ECase x r' xs) co r alts = scrutStepR sig i (ECase x r' xs) co r alts
caseRStepOf sig i (ECaseR i' x k r' xs) co r alts = scrutStepR sig i (ECaseR i' x k r' xs) co r alts
caseRStepOf sig i (ELet a x b) co r alts = scrutStepR sig i (ELet a x b) co r alts
caseRStepOf sig i (EFix a x) co r alts = scrutStepR sig i (EFix a x) co r alts

{- | A step of the scrutinee of a retained match, with a generic scrutinee.
The step coercion extends the coercion of the match.
-}
scrutStepR ::
    foreach (sig :: Sig) (i :: Ty) (e :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    Maybe (Stepped sig (ECaseR i e co r alts))
scrutStepR sig i e co r alts = case stepOf sig e of
    Just (Stepped e' st) -> Just (Stepped (ECaseR i e' (CoTrans co (CoStep e e')) r alts) (SCaseRScrut st))
    Nothing -> Nothing

{- | The push of a cast into a constructor, at the computed right type @r@ of
the coercion.
-}
pushOf ::
    forall ts.
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (co :: Co) (r :: Maybe Ty) ->
    r :~: coRight sig co ->
    Maybe (Stepped sig (ECast (ECon d j ts ord xs kos es) co))
pushOf _ d j ord xs kos es co (Just t) eq = pushTo d j ord xs kos es co t eq
pushOf _ _ _ _ _ _ _ _ Nothing _ = Nothing

-- | See 'pushOf'.
pushTo ::
    forall sig ts.
    foreach (d :: Nat) (j :: Nat) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (co :: Co) (t :: Ty) ->
    Just t :~: coRight sig co ->
    Maybe (Stepped sig (ECast (ECon d j ts ord xs kos es) co))
pushTo d j ord xs kos es co (TCon d' ts') eq = case decEqNat d d' of
    Yes Refl -> case eq of
        Refl -> Just (Stepped (ECon d j ts' ord xs (pushKosOrd ord j co xs Zero kos es kos es) (pushEsOrd ord j co xs Zero kos es kos es)) (SPush Refl))
    No _ -> Nothing
pushTo _ _ _ _ _ _ _ (TVar _) _ = Nothing
pushTo _ _ _ _ _ _ _ (TArr _ _) _ = Nothing
pushTo _ _ _ _ _ _ _ (TAll _ _) _ = Nothing
pushTo _ _ _ _ _ _ _ (TPi _ _) _ = Nothing
pushTo _ _ _ _ _ _ _ (TCoArr _ _ _) _ = Nothing
pushTo _ _ _ _ _ _ _ (TPro _ _ _) _ = Nothing
pushTo _ _ _ _ _ _ _ (TTm _) _ = Nothing

-- | The push of a representational cast into a constructor.
pushROf ::
    forall ts.
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (rco :: RCo) (r :: Maybe Ty) ->
    r :~: rcoRight sig rco ->
    Maybe (Stepped sig (ECastR (ECon d j ts ord xs kos es) rco))
pushROf _ d j ord xs kos es rco (Just t) eq = pushRTo d j ord xs kos es rco t eq
pushROf _ _ _ _ _ _ _ _ Nothing _ = Nothing

-- | See 'pushROf'.
pushRTo ::
    forall sig ts.
    foreach (d :: Nat) (j :: Nat) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (rco :: RCo) (t :: Ty) ->
    Just t :~: rcoRight sig rco ->
    Maybe (Stepped sig (ECastR (ECon d j ts ord xs kos es) rco))
pushRTo d j ord xs kos es rco (TCon d' ts') eq = case decEqNat d d' of
    Yes Refl -> case eq of
        Refl -> Just (Stepped (ECon d j ts' ord xs (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es)) (SPushRCon Refl))
    No _ -> Nothing
pushRTo _ _ _ _ _ _ _ (TVar _) _ = Nothing
pushRTo _ _ _ _ _ _ _ (TArr _ _) _ = Nothing
pushRTo _ _ _ _ _ _ _ (TAll _ _) _ = Nothing
pushRTo _ _ _ _ _ _ _ (TPi _ _) _ = Nothing
pushRTo _ _ _ _ _ _ _ (TCoArr _ _ _) _ = Nothing
pushRTo _ _ _ _ _ _ _ (TPro _ _ _) _ = Nothing
pushRTo _ _ _ _ _ _ _ (TTm _) _ = Nothing

-- | A coercion with its two types.
data CoSynth (sig :: Sig) (g :: List Entry) (co :: Co) where
    CoSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> CoSynth sig g co

-- | Synthesize the two types of a coercion.
coSynth :: foreach (sig :: Sig) -> Flags sig -> CheckRoles sig -> foreach (g :: List Entry) (co :: Co) -> Maybe (CoSynth sig g co)
coSynth _ _ _ _ (CoRefl t) = Just (CoSynth t t CRefl)
coSynth sig fls cr g (CoSym co) = case coSynth sig fls cr g co of
    Just (CoSynth t1 t2 k) -> Just (CoSynth t2 t1 (CSym k))
    Nothing -> Nothing
coSynth sig fls cr g (CoTrans co1 co2) = case coSynth sig fls cr g co1 of
    Just (CoSynth t1 t2 k1) -> case coSynth sig fls cr g co2 of
        Just (CoSynth u1 u2 k2) -> case eqTy t2 u1 of
            Just Refl -> Just (CoSynth t1 u2 (CTrans k1 k2))
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
coSynth _ _ _ g (CoVar x) = case lookupEntry g x of
    Just (FoundEntry en l) -> case en of
        ECoer t1 t2 -> Just (CoSynth t1 t2 (CVar l))
        EType _ -> Nothing
        ETerm _ -> Nothing
        ERet _ -> Nothing
        ETypeR _ -> Nothing
    Nothing -> Nothing
coSynth sig fls cr g (CoCon d kos) = case coArgsSynth sig fls cr g kos of
    Just (CoArgsSynth ts1 ts2 ks) -> Just (CoSynth (TCon d ts1) (TCon d ts2) (CCon ks))
    Nothing -> Nothing
coSynth sig fls cr g (CoPro d i kos) = case coArgsSynth sig fls cr g kos of
    Just (CoArgsSynth ts1 ts2 ks) -> Just (CoSynth (TPro d i ts1) (TPro d i ts2) (CPro ks))
    Nothing -> Nothing
coSynth sig fls cr g (CoStep e e') = case stepOf sig e of
    Just (Stepped e'' st) -> case eqE e'' e' of
        Just Refl -> case synth sig fls cr (relCtx g) e' of
            Just (Synth a de0) -> case idxTyped a de0 of
                Just (IdxTyped _ de) -> Just (CoSynth (TTm e) (reflect e') (CStep st de))
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
coSynth sig fls cr g (CoNth k co) = case coSynth sig fls cr g co of
    Just (CoSynth t1 t2 dco) -> nthSynth k t1 t2 dco
    Nothing -> Nothing
coSynth sig fls cr g (CoCall f kos) = case coArgsSynth sig fls cr g kos of
    Just (CoArgsSynth ts1 ts2 ks) -> Just (CoSynth (reflect (applyArgs f (unreflects ts1))) (reflect (applyArgs f (unreflects ts2))) (CCall ks))
    Nothing -> Nothing
coSynth sig fls cr g (CoField j k xs kos es co) = case coSynth sig fls cr g co of
    Just (CoSynth t1 t2 dco) -> fieldSynth sig fls cr j k xs kos es co g t1 t2 dco
    Nothing -> Nothing
coSynth sig fls cr g (CoFieldR j k xs kos es rco) = case rcoSynth sig fls cr g rco of
    Just (RCoSynth t1 t2 drco) -> fieldRSynth sig fls cr j k xs kos es rco g t1 t2 drco
    Nothing -> Nothing
coSynth sig fls cr g (CoCoArrL rco) = case rcoSynth sig fls cr g rco of
    Just (RCoSynth t1 t2 drco) -> coArrLSynth sig fls cr g t1 t2 drco
    Nothing -> Nothing
coSynth sig fls cr g (CoCoArrR rco) = case rcoSynth sig fls cr g rco of
    Just (RCoSynth t1 t2 drco) -> coArrRSynth sig fls cr g t1 t2 drco
    Nothing -> Nothing

-- | The types of a decomposition: the arguments at a position.
nthSynth :: foreach (k :: Nat) (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoNth k co))
nthSynth k (TCon _ ts1) (TCon _ ts2) dco = case lookupAt ts1 k of
    Just (Found u1 l1) -> case lookupAt ts2 k of
        Just (Found u2 l2) -> Just (CoSynth u1 u2 (CNthCon dco l1 l2))
        Nothing -> Nothing
    Nothing -> Nothing
nthSynth k (TPro _ _ ts1) (TPro _ _ ts2) dco = case lookupAt ts1 k of
    Just (Found u1 l1) -> case lookupAt ts2 k of
        Just (Found u2 l2) -> Just (CoSynth u1 u2 (CNthPro dco l1 l2))
        Nothing -> Nothing
    Nothing -> Nothing
nthSynth _ _ _ _ = Nothing

-- | A looked-up equation slot side, with its 'EqSlotAt' witness.
data FoundEqSlot (slots :: List Slot) (k :: Nat) where
    FoundEqSlot :: foreach (f :: Ty) -> EqSlotAt slots k f -> FoundEqSlot slots k

-- | Locate an equation slot side at slot-type position @k@.
findEqSlot :: foreach (slots :: List Slot) (k :: Nat) -> Maybe (FoundEqSlot slots k)
findEqSlot [] _ = Nothing
findEqSlot (SEx _ : slots) k = case findEqSlot slots k of
    Just (FoundEqSlot f e) -> Just (FoundEqSlot f (EqSlotSkipEx e))
    Nothing -> Nothing
findEqSlot (SEq (MkEqn l _) : _) Zero = Just (FoundEqSlot l EqSlotL)
findEqSlot (SEq (MkEqn _ r) : _) (Succ Zero) = Just (FoundEqSlot r EqSlotR)
findEqSlot (SEq (MkEqn _ _) : slots) (Succ (Succ k)) = case findEqSlot slots k of
    Just (FoundEqSlot f e) -> Just (FoundEqSlot f (EqSlotSkipEq e))
    Nothing -> Nothing
findEqSlot (SField _ : _) Zero = Nothing
findEqSlot (SField _ : slots) (Succ k) = case findEqSlot slots k of
    Just (FoundEqSlot f e) -> Just (FoundEqSlot f (EqSlotSkipField e))
    Nothing -> Nothing
findEqSlot (SRField _ : _) Zero = Nothing
findEqSlot (SRField _ : slots) (Succ k) = case findEqSlot slots k of
    Just (FoundEqSlot f e) -> Just (FoundEqSlot f (EqSlotSkipFieldR e))
    Nothing -> Nothing

-- | The types of a field coercion: the field type at the two arguments.
fieldSynth ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (co :: Co) (g :: List Entry) (t1 :: Ty) (t2 :: Ty) ->
    CoHas sig g co t1 t2 ->
    Maybe (CoSynth sig g (CoField j k xs kos es co))
fieldSynth sig fls cr j k xs kos es co g (TCon d1 ts1) (TCon d2 ts2) dco = case decEqNat d1 d2 of
    Yes Refl -> case lookupAt sig d1 of
        Just (Found decl ld) -> case decl of
            MkDecl _ cs -> case lookupAt cs j of
                Just (Found con lc) -> case con of
                    MkCon slots -> case lookupAt (conSlots con) k of
                        Just (Found f lf) -> case foFieldDec f of
                            Just fo -> case checkSlots sig fls cr g slots xs kos es ts1 of
                                Just ok ->
                                    Just
                                        ( CoSynth
                                            (substParams (appendTys ts1 (envTys slots xs es)) f)
                                            (substParams (appendTys ts2 (envTys slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es))) f)
                                            (CField dco ld lc lf fo ok)
                                        )
                                Nothing -> Nothing
                            Nothing -> Nothing
                        Nothing -> Nothing
                Nothing -> Nothing
            MkNewDecl _ _ -> Nothing
        Nothing -> Nothing
    No _ -> Nothing
fieldSynth _ _ _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | The types of a nominal equation-slot coercion extracted from a representational coercion.
fieldRSynth ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (rco :: RCo) (g :: List Entry) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (CoSynth sig g (CoFieldR j k xs kos es rco))
fieldRSynth sig fls cr j k xs kos es rco g (TCon d1 ts1) (TCon d2 ts2) drco = case decEqNat d1 d2 of
    Yes Refl -> case lookupAt sig d1 of
        Just (Found decl ld) -> case decl of
            MkDecl _ cs -> case lookupAt cs j of
                Just (Found con lc) -> case con of
                    MkCon slots -> case findEqSlot slots k of
                        Just (FoundEqSlot f eqs) -> case foFieldDec f of
                            Just fo -> case checkSlots sig fls cr g slots xs kos es ts1 of
                                Just ok ->
                                    case idxKind sig fls cr g (substParams (appendTys ts1 (envTys slots xs es)) f) of
                                        Just (IdxKind _ k1) ->
                                            case idxKind sig fls cr g (substParams (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))) f) of
                                                Just (IdxKind _ k2) ->
                                                    Just
                                                        ( CoSynth
                                                            (substParams (appendTys ts1 (envTys slots xs es)) f)
                                                            (substParams (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))) f)
                                                            (CFieldR drco ld lc eqs fo ok k1 k2)
                                                        )
                                                Nothing -> Nothing
                                        Nothing -> Nothing
                                Nothing -> Nothing
                            Nothing -> Nothing
                        Nothing -> Nothing
                Nothing -> Nothing
            MkNewDecl _ _ -> Nothing
        Nothing -> Nothing
    No _ -> Nothing
fieldRSynth _ _ _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Left nominal index endpoint decomposition of a coercion-arrow representational coercion.
coArrLSynth ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (CoSynth sig g (CoCoArrL rco))
coArrLSynth sig fls cr g (TCoArr a1 _ _) (TCoArr b1 _ _) drco = case idxKind sig fls cr g a1 of
    Just (IdxKind _ k1) -> case idxKind sig fls cr g b1 of
        Just (IdxKind _ k2) -> Just (CoSynth a1 b1 (CCoArrL drco k1 k2))
        Nothing -> Nothing
    Nothing -> Nothing
coArrLSynth _ _ _ _ _ _ _ = Nothing

-- | Right nominal index endpoint decomposition of a coercion-arrow representational coercion.
coArrRSynth ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (CoSynth sig g (CoCoArrR rco))
coArrRSynth sig fls cr g (TCoArr _ a2 _) (TCoArr _ b2 _) drco = case idxKind sig fls cr g a2 of
    Just (IdxKind _ k1) -> case idxKind sig fls cr g b2 of
        Just (IdxKind _ k2) -> Just (CoSynth a2 b2 (CCoArrR drco k1 k2))
        Nothing -> Nothing
    Nothing -> Nothing
coArrRSynth _ _ _ _ _ _ _ = Nothing

-- | A list of coercions with their types.
data CoArgsSynth (sig :: Sig) (g :: List Entry) (kos :: List Co) where
    CoArgsSynth :: foreach (ts1 :: List Ty) (ts2 :: List Ty) -> CoArgs sig g kos ts1 ts2 -> CoArgsSynth sig g kos

-- | 'coSynth' on each coercion of a list.
coArgsSynth :: foreach (sig :: Sig) -> Flags sig -> CheckRoles sig -> foreach (g :: List Entry) (kos :: List Co) -> Maybe (CoArgsSynth sig g kos)
coArgsSynth _ _ _ _ [] = Just (CoArgsSynth [] [] CoArgsNil)
coArgsSynth sig fls cr g (co : kos) = case coSynth sig fls cr g co of
    Just (CoSynth t1 t2 k) -> case coArgsSynth sig fls cr g kos of
        Just (CoArgsSynth ts1 ts2 ks) -> Just (CoArgsSynth (t1 : ts1) (t2 : ts2) (CoArgsCons k ks))
        Nothing -> Nothing
    Nothing -> Nothing

-- | Decide that a field type is first order.
foFieldDec :: foreach (f :: Ty) -> Maybe (FoField f)
foFieldDec (TVar p) = Just (FoVar (IsNat p))
foFieldDec (TCon _ us) = case foFieldsDec us of
    Just fos -> Just (FoCon fos)
    Nothing -> Nothing
foFieldDec (TPro _ _ us) = case foFieldsDec us of
    Just fos -> Just (FoPro fos)
    Nothing -> Nothing
foFieldDec (TArr _ _) = Nothing
foFieldDec (TAll _ _) = Nothing
foFieldDec (TPi _ _) = Nothing
foFieldDec (TCoArr _ _ _) = Nothing
foFieldDec (TTm _) = Nothing

-- | 'foFieldDec' on each type of a list.
foFieldsDec :: foreach (us :: List Ty) -> Maybe (FoFields us)
foFieldsDec [] = Just FoNil
foFieldsDec (u : us) = case foFieldDec u of
    Just fo -> case foFieldsDec us of
        Just fos -> Just (FoCons fo fos)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Decide that a type contains no 'TTm'.
noTmDec :: foreach (t :: Ty) -> Maybe (NoTmTy t)
noTmDec (TVar _) = Just NoTmVar
noTmDec (TArr a b) = case noTmDec a of
    Just na -> case noTmDec b of
        Just nb -> Just (NoTmArr na nb)
        Nothing -> Nothing
    Nothing -> Nothing
noTmDec (TAll _ b) = case noTmDec b of
    Just nb -> Just (NoTmAll nb)
    Nothing -> Nothing
noTmDec (TPi a b) = case noTmDec a of
    Just na -> case noTmDec b of
        Just nb -> Just (NoTmPi na nb)
        Nothing -> Nothing
    Nothing -> Nothing
noTmDec (TCoArr t1 t2 b) = case noTmDec t1 of
    Just n1 -> case noTmDec t2 of
        Just n2 -> case noTmDec b of
            Just nb -> Just (NoTmCoArr n1 n2 nb)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
noTmDec (TCon _ us) = case noTmTysDec us of
    Just nus -> Just (NoTmCon nus)
    Nothing -> Nothing
noTmDec (TPro _ _ us) = case noTmTysDec us of
    Just nus -> Just (NoTmPro nus)
    Nothing -> Nothing
noTmDec (TTm _) = Nothing

-- | 'noTmDec' on each type of a list.
noTmTysDec :: foreach (us :: List Ty) -> Maybe (NoTmTys us)
noTmTysDec [] = Just NoTmNil
noTmTysDec (u : us) = case noTmDec u of
    Just nu -> case noTmTysDec us of
        Just nus -> Just (NoTmCons nu nus)
        Nothing -> Nothing
    Nothing -> Nothing

-- | A type with a derivation.
data Synth (sig :: Sig) (g :: List Entry) (e :: Expr) where
    Synth :: foreach (a :: Ty) -> HasType sig g e a -> Synth sig g e

-- | Synthesize the type of an expression.
synth :: foreach (sig :: Sig) -> Flags sig -> CheckRoles sig -> foreach (g :: List Entry) (e :: Expr) -> Maybe (Synth sig g e)
synth _ _ _ g (EVar x) = case lookupEntry g x of
    Just (FoundEntry en l) -> case en of
        ETerm a -> Just (Synth a (TyVar l))
        ERet a -> Just (Synth a (TyVarR l))
        ETypeR d -> Just (Synth (TCon d []) (TyVarTR l))
        EType _ -> Nothing
        ECoer _ _ -> Nothing
    Nothing -> Nothing
synth sig fls cr g (ELam a body) = case checkKind sig fls cr g a KType of
    Just ka -> case synth sig fls cr (ETerm a : g) body of
        Just (Synth b db) -> case freshDecTy Zero b of
            Just fr -> Just (Synth (TArr a (lowerTy b)) (TyLam ka db fr))
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig fls cr g (ELamR a body) = lamR sig fls cr g a body
synth sig fls cr g (EApp f e) = case synth sig fls cr g f of
    Just (Synth tf df0) -> case appHead tf df0 of
        Just (HeadArr a b df) -> case check sig fls cr g e a of
            Just de -> Just (Synth b (TyApp df de))
            Nothing -> Nothing
        Just (HeadPi a b df) -> case check sig fls cr g e a of
            Just de -> Just (Synth (instTm b e) (TyAppR df de))
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig fls cr g (ETLam k body) = case wfKind fls k of
    Just wk -> case synth sig fls cr (EType k : g) body of
        Just (Synth b db) -> Just (Synth (TAll k b) (TyTLam wk db))
        Nothing -> Nothing
    Nothing -> Nothing
synth sig fls cr g (ETApp e t) = case synth sig fls cr g e of
    Just (Synth te de0) -> case allHead te de0 of
        Just (AllHead k b de) -> case checkKind sig fls cr g t k of
            Just kt -> Just (Synth (instTy b t) (TyTApp de kt))
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig fls cr g (ECoLam t1 t2 body) = case idxKind sig fls cr g t1 of
    Just (IdxKind d k1) -> case checkKind sig fls cr g t2 (KIdx d) of
        Just k2 -> case synth sig fls cr (ECoer t1 t2 : g) body of
            Just (Synth b db) -> Just (Synth (TCoArr t1 t2 b) (TyCoLam k1 k2 db))
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig fls cr g (ECoApp f co) = case synth sig fls cr g f of
    Just (Synth tf df0) -> case coArrHead tf df0 of
        Just (CoArrHead t1 t2 b df) -> case coSynth sig fls cr g co of
            Just (CoSynth u1 u2 dco) -> case eqTy t1 u1 of
                Just Refl -> case eqTy t2 u2 of
                    Just Refl -> Just (Synth (instCo b co) (TyCoApp df dco))
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig fls cr g (ECast e co) = case synth sig fls cr g e of
    Just (Synth t1 de) -> case coSynth sig fls cr g co of
        Just (CoSynth u1 u2 dco) -> case eqTy t1 u1 of
            Just Refl -> case checkKind sig fls cr g u2 KType of
                Just k2 -> Just (Synth u2 (TyCast de dco k2))
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig fls cr g (ECastR e rco) = case synth sig fls cr g e of
    Just (Synth t1 de) -> case rcoSynth sig fls cr g rco of
        Just (RCoSynth u1 u2 drco) -> case eqTy t1 u1 of
            Just Refl -> case checkKind sig fls cr g u2 KType of
                Just k2 -> Just (Synth u2 (TyCastR de drco k2))
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig fls cr g (ECon d i ts ord xs kos es) = case lookupAt sig d of
    Just (Found decl l) -> case decl of
        MkDecl ks cs -> case lookupAt cs i of
            Just (Found con lc) -> case con of
                MkCon slots -> case checkKArgs sig fls cr g ts ks of
                    Just ka -> case checkSlots sig fls cr g slots xs kos es ts of
                        Just slotsOk -> case eqTags ord (slotOrder slots) of
                            Just Refl -> Just (Synth (TCon d ts) (TyCon l lc ka slotsOk))
                            Nothing -> Nothing
                        Nothing -> Nothing
                    Nothing -> Nothing
            Nothing -> Nothing
        MkNewDecl _ _ -> Nothing
    Nothing -> Nothing
synth sig fls cr g (ECase e r alts) = case synth sig fls cr g e of
    Just (Synth te de0) -> case conHead te de0 of
        Just (ConHead d ts de) -> case lookupAt sig d of
            Just (Found decl l) -> case decl of
                MkDecl ks cs -> case checkKArgs sig fls cr g ts ks of
                    Just ka -> case checkKind sig fls cr g r KType of
                        Just kr -> case checkAlts sig fls cr g alts cs ts r of
                            Just ok -> Just (Synth r (TyCase de l ka kr ok))
                            Nothing -> Nothing
                        Nothing -> Nothing
                    Nothing -> Nothing
                MkNewDecl _ _ -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig fls cr g (ECaseR i e co r alts) = case synth sig fls cr g e of
    Just (Synth te de0) -> case idxTyped te de0 of
        Just (IdxTyped d de) -> case checkKind sig fls cr g i (KIdx d) of
            Just ki -> case coSynth sig fls cr g co of
                Just (CoSynth u1 u2 dco) -> case eqTy u1 i of
                    Just Refl -> case eqTy u2 (reflect e) of
                        Just Refl -> case idxDecl fls d of
                            Just idx -> case noParams sig d of
                                Just (NoParams cs l) -> case checkKind sig fls cr g r KType of
                                    Just kr -> case checkAltsR sig fls cr g alts cs i d Zero r of
                                        Just ok -> Just (Synth r (TyCaseR de ki dco idx l kr ok))
                                        Nothing -> Nothing
                                    Nothing -> Nothing
                                Nothing -> Nothing
                            Nothing -> Nothing
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig fls cr g (ELet a e b) = case checkKind sig fls cr g a KType of
    Just ka -> case check sig fls cr g e a of
        Just de -> case synth sig fls cr (ETerm a : g) b of
            Just (Synth r db) -> case freshDecTy Zero r of
                Just fr -> Just (Synth (lowerTy r) (TyLet ka de db fr))
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig fls cr g (EFix a e) = case checkKind sig fls cr g a KType of
    Just ka -> case check sig fls cr (ETerm a : g) e (shiftTy Zero a) of
        Just de -> Just (Synth a (TyFix ka de))
        Nothing -> Nothing
    Nothing -> Nothing
synth sig fls cr g (EAbsurd r co) = case coSynth sig fls cr g co of
    Just (CoSynth t1 t2 dco) -> case apartDec t1 t2 of
        Just ap -> case checkKind sig fls cr g r KType of
            Just kr -> Just (Synth r (TyAbsurd dco ap kr))
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth _ _ _ _ (ETy _) = Nothing

-- | Synthesize the type of a retained lambda. Its binder has kind 'KType'.
lamR :: foreach (sig :: Sig) -> Flags sig -> CheckRoles sig -> foreach (g :: List Entry) (a :: Ty) (body :: Expr) -> Maybe (Synth sig g (ELamR a body))
lamR sig fls cr g a body = case checkKind sig fls cr g a KType of
    Just ka -> case synth sig fls cr (ERet a : g) body of
        Just (Synth b db) -> Just (Synth (TPi a b) (TyLamR ka db))
        Nothing -> Nothing
    Nothing -> Nothing

-- | Check an expression against a type.
check :: foreach (sig :: Sig) -> Flags sig -> CheckRoles sig -> foreach (g :: List Entry) (e :: Expr) (a :: Ty) -> Maybe (HasType sig g e a)
check sig fls cr g e a = case synth sig fls cr g e of
    Just (Synth a' d) -> case eqTy a a' of
        Just Refl -> Just d
        Nothing -> Nothing
    Nothing -> Nothing

-- | Check a list of expressions against a list of types.
checkArgs ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (es :: List Expr) (ts :: List Ty) ->
    Maybe (ArgsOk sig g es ts)
checkArgs _ _ _ _ [] [] = Just ArgsNil
checkArgs sig fls cr g (e : es) (t : ts) = case check sig fls cr g e t of
    Just d -> case checkArgs sig fls cr g es ts of
        Just ds -> Just (ArgsCons d ds)
        Nothing -> Nothing
    Nothing -> Nothing
checkArgs _ _ _ _ _ _ = Nothing

-- | Check the alternatives of an ordinary match.
checkAlts ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    Maybe (AltsOk sig g alts cs ts r)
checkAlts _ _ _ _ [] [] _ _ = Just AltsNil
checkAlts sig fls cr g (alt : alts) (con : cs) ts r = case con of
    MkCon slots -> case check sig fls cr g alt (galtTy slots ts r) of
        Just d -> case checkAlts sig fls cr g alts cs ts r of
            Just ds -> Just (AltsCons d ds)
            Nothing -> Nothing
        Nothing -> Nothing
checkAlts _ _ _ _ _ _ _ _ = Nothing

-- | Check the alternatives of a retained match, from constructor @j@ on.
checkAltsR ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (alts :: List Expr) (cs :: List Con) ->
    foreach (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) ->
    Maybe (AltsROk sig g alts cs i d j r)
checkAltsR _ _ _ _ [] [] _ _ _ _ = Just AltsRNil
checkAltsR sig fls cr g (alt : alts) (con : cs) i d j r = case con of
    MkCon slots -> case fieldsOfCheck slots of
        Just (ConFields fs fo) -> case check sig fls cr g alt (altTy fs i d j r []) of
            Just da -> case checkAltsR sig fls cr g alts cs i d (Succ j) r of
                Just ds -> Just (AltsRCons fo da ds)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
checkAltsR _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Check that the slots of a telescope are well formed.
wfSlots :: foreach (sig :: Sig) -> Flags sig -> foreach (ps :: List Entry) (slots :: List Slot) -> Maybe (WfSlots sig ps slots)
wfSlots _ _ _ [] = Just WfSlotsNil
wfSlots sig fls ps (SEx k : slots) = case wfKind fls k of
    Just wk -> case wfSlots sig fls (snocEntry ps (EType k)) slots of
        Just ws -> Just (WfSlotsEx wk ws)
        Nothing -> Nothing
    Nothing -> Nothing
wfSlots sig fls ps (SEq (MkEqn l rt) : slots) = case idxKind sig fls NoRoles ps l of
    Just (IdxKind d kl) -> case checkKind sig fls NoRoles ps rt (KIdx d) of
        Just kr -> case foFieldDec l of
            Just fol -> case foFieldDec rt of
                Just for -> case wfSlots sig fls ps slots of
                    Just ws -> Just (WfSlotsEq kl kr fol for ws)
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
wfSlots sig fls ps (SField f : slots) = case checkKind sig fls NoRoles ps f KType of
    Just k -> case foFieldDec f of
        Just fo -> case wfSlots sig fls ps slots of
            Just ws -> Just (WfSlotsField k fo ws)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
wfSlots sig fls ps (SRField (TCon d []) : slots) = case idxDecl fls d of
    Just idx -> case checkKind sig fls NoRoles ps (TCon d []) KType of
        Just k -> case wfSlots sig fls (snocEntry ps (ERet (TCon d []))) slots of
            Just ws -> Just (WfSlotsFieldR idx k (FoCon FoNil) ws)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
wfSlots _ _ _ (SRField _ : _) = Nothing

-- | Check the kinds of the parameters of a declaration.
wfKinds :: Flags sig -> foreach (ks :: List Kind) -> Maybe (WfKinds sig ks)
wfKinds _ [] = Just WfKindsNil
wfKinds fls (k : ks) = case wfKind fls k of
    Just wk -> case wfKinds fls ks of
        Just wks -> Just (WfKindsCons wk wks)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Check the arguments of a construction at a telescope.
checkSlots ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) ->
    Maybe (SlotsOk sig g slots xs kos es env)
checkSlots _ _ _ _ [] [] [] [] _ = Just SlotsNil
checkSlots sig fls cr g (SEx k : slots) (x : xs) kos es env = case checkKind sig fls cr g x k of
    Just kx -> case checkSlots sig fls cr g slots xs kos es (snocTy env x) of
        Just rest -> Just (SlotsEx kx rest)
        Nothing -> Nothing
    Nothing -> Nothing
checkSlots sig fls cr g (SEq (MkEqn l rt) : slots) xs (k : kos) es env = case coSynth sig fls cr g k of
    Just (CoSynth u1 u2 dk) -> case eqTy u1 (substParams env l) of
        Just Refl -> case eqTy u2 (substParams env rt) of
            Just Refl -> case checkSlots sig fls cr g slots xs kos es env of
                Just rest -> Just (SlotsEq dk rest)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkSlots sig fls cr g (SField f : slots) xs kos (e : es) env = case check sig fls cr g e (substParams env f) of
    Just d -> case checkSlots sig fls cr g slots xs kos es env of
        Just rest -> Just (SlotsField d rest)
        Nothing -> Nothing
    Nothing -> Nothing
checkSlots sig fls cr g (SRField (TCon d []) : slots) xs kos (e : es) env = case check sig fls cr g e (TCon d []) of
    Just de -> case checkSlots sig fls cr g slots xs kos es (snocTy env (reflect e)) of
        Just rest -> Just (SlotsFieldR de rest)
        Nothing -> Nothing
    Nothing -> Nothing
checkSlots _ _ _ _ _ _ _ _ _ = Nothing

-- | Decide that two types are promoted constructors with different indices.
apartDec :: foreach (t1 :: Ty) (t2 :: Ty) -> Maybe (Apart t1 t2)
apartDec (TPro _ i _) (TPro _ j _) = case neqDec i j of
    Just n -> Just (ApartPro n)
    Nothing -> Nothing
apartDec _ _ = Nothing

-- | Check each constructor of a declaration with the parameter kinds @ks@.
wfCons :: foreach (sig :: Sig) -> Flags sig -> foreach (ks :: List Kind) (cs :: List Con) -> Maybe (WfCons sig ks cs)
wfCons _ _ _ [] = Just WfConsNil
wfCons sig fls ks (con : cs) = case con of
    MkCon slots -> case wfSlots sig fls (paramCtx ks) slots of
        Just ws -> case wfCons sig fls ks cs of
            Just wc -> Just (WfConsCons (WfCon ws) wc)
            Nothing -> Nothing
        Nothing -> Nothing

-- | Check that each declaration of a list is well formed.
wfDecls :: foreach (sig :: Sig) -> Flags sig -> foreach (ds :: List Decl) -> Maybe (WfDecls sig ds)
wfDecls _ _ [] = Just WfDeclsNil
wfDecls sig fls (decl : ds) = case decl of
    MkDecl ks cs -> case wfCons sig fls ks cs of
        Just wc -> case wfDecls sig fls ds of
            Just wd -> Just (WfDeclsCons wc wd)
            Nothing -> Nothing
        Nothing -> Nothing
    MkNewDecl ks rep -> case wfKinds fls ks of
        Just wks -> case checkKind sig fls NoRoles (paramCtx ks) rep KType of
            Just krep -> case noTmDec rep of
                Just nt -> case wfDecls sig fls ds of
                    Just wd -> Just (WfDeclsNew (WfNew wks krep nt) wd)
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing

-- | Check that a signature is well formed.
wfSig :: foreach (sig :: Sig) -> Flags sig -> Maybe (WfSig sig)
wfSig sig fls = wfDecls sig fls sig

-- | A closed expression with its type, in a well-formed signature.
data Checked (sig :: Sig) (e :: Expr) where
    Checked :: WfSig sig -> foreach (a :: Ty) -> HasType sig [] e a -> Checked sig e

-- | Check a signature and a closed expression.
checkClosed :: foreach (sig :: Sig) (e :: Expr) -> Maybe (Checked sig e)
checkClosed sig e = case flagsOf sig of
    Just fls -> case wfSig sig fls of
        Just ws -> case synth sig fls (checkRolesOf sig ws) [] e of
            Just (Synth a d) -> Just (Checked ws a d)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing

-- | A representational coercion with its two types.
data RCoSynth (sig :: Sig) (g :: List Entry) (rco :: RCo) where
    RCoSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> RCoSynth sig g rco

-- | Synthesize the two types of a representational coercion.
rcoSynth ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rco :: RCo) ->
    Maybe (RCoSynth sig g rco)
rcoSynth _ _ _ _ (RCoRefl t) = Just (RCoSynth t t RCRefl)
rcoSynth sig fls cr g (RCoSym rco) = case rcoSynth sig fls cr g rco of
    Just (RCoSynth t1 t2 d) -> Just (RCoSynth t2 t1 (RCSym d))
    Nothing -> Nothing
rcoSynth sig fls cr g (RCoTrans r1 r2) = case rcoSynth sig fls cr g r1 of
    Just (RCoSynth t1 t2 d1) -> case rcoSynth sig fls cr g r2 of
        Just (RCoSynth u1 u2 d2) -> case eqTy t2 u1 of
            Just Refl -> Just (RCoSynth t1 u2 (RCTrans d1 d2))
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
rcoSynth sig fls cr g (RCoSub co) = case coSynth sig fls cr g co of
    Just (CoSynth t1 t2 d) -> Just (RCoSynth t1 t2 (RCSub d))
    Nothing -> Nothing
rcoSynth sig fls cr g (RCoNew d ts) = case lookupAt sig d of
    Just (Found decl ld) -> case decl of
        MkNewDecl ks rep -> case checkKArgs sig fls cr g ts ks of
            Just kargs -> Just (RCoSynth (TCon d ts) (substParams ts rep) (RCNew ld kargs))
            Nothing -> Nothing
        MkDecl _ _ -> Nothing
    Nothing -> Nothing
rcoSynth sig fls cr g (RCoArr r1 r2) = case rcoSynth sig fls cr g r1 of
    Just (RCoSynth a1 a2 d1) -> case rcoSynth sig fls cr g r2 of
        Just (RCoSynth b1 b2 d2) -> Just (RCoSynth (TArr a1 b1) (TArr a2 b2) (RCArr d1 d2))
        Nothing -> Nothing
    Nothing -> Nothing
rcoSynth sig fls cr g (RCoAll k r) = case wfKind fls k of
    Just wk -> case rcoSynth sig fls cr (EType k : g) r of
        Just (RCoSynth b1 b2 d) -> Just (RCoSynth (TAll k b1) (TAll k b2) (RCAll wk d))
        Nothing -> Nothing
    Nothing -> Nothing
rcoSynth sig fls cr g (RCoPi a r) = case checkKind sig fls cr g a KType of
    Just ka -> case rcoSynth sig fls cr (ERet a : g) r of
        Just (RCoSynth b1 b2 d) -> Just (RCoSynth (TPi a b1) (TPi a b2) (RCPi ka d))
        Nothing -> Nothing
    Nothing -> Nothing
rcoSynth sig fls cr g (RCoCon d rargs) = case cr of
    NoRoles -> Nothing
    WithRoles rt rsig -> case lookupAt rt d of
        Just (Found rs lrs) -> case rcoArgsSynth sig fls cr g rargs rs of
            Just (RCoArgsSynth ts1 ts2 args) -> Just (RCoSynth (TCon d ts1) (TCon d ts2) (RCCon rsig lrs args))
            Nothing -> Nothing
        Nothing -> Nothing
rcoSynth sig fls cr g (RCoDom rco) = case rcoSynth sig fls cr g rco of
    Just (RCoSynth t1 t2 d) -> rcoDomSynth t1 t2 d
    Nothing -> Nothing
rcoSynth sig fls cr g (RCoCod rco) = case rcoSynth sig fls cr g rco of
    Just (RCoSynth t1 t2 d) -> rcoCodSynth t1 t2 d
    Nothing -> Nothing
rcoSynth sig fls cr g (RCoInst rco t) = case rcoSynth sig fls cr g rco of
    Just (RCoSynth t1 t2 d) -> rcoInstSynth sig fls cr g t t1 t2 d
    Nothing -> Nothing
rcoSynth sig fls cr g (RCoPiDom rco) = case rcoSynth sig fls cr g rco of
    Just (RCoSynth t1 t2 d) -> rcoPiDomSynth t1 t2 d
    Nothing -> Nothing
rcoSynth sig fls cr g (RCoInstR rco e) = case rcoSynth sig fls cr g rco of
    Just (RCoSynth t1 t2 d) -> rcoInstRSynth sig fls cr g rco e t1 t2 d
    Nothing -> Nothing
rcoSynth sig fls cr g (RCoCoInst rco co) = case rcoSynth sig fls cr g rco of
    Just (RCoSynth t1 t2 d) -> rcoCoInstSynth sig fls cr g rco co t1 t2 d
    Nothing -> Nothing
rcoSynth sig fls cr g (RCoField j k xs kos es rco) = case rcoSynth sig fls cr g rco of
    Just (RCoSynth t1 t2 d) -> rcoFieldSynth sig fls cr j k xs kos es rco g t1 t2 d
    Nothing -> Nothing

-- | The two type lists of the role-tagged arguments of 'RCoCon'.
data RCoArgsSynth (sig :: Sig) (g :: List Entry) (rargs :: List RArg) (rs :: List Role) where
    RCoArgsSynth ::
        foreach (ts1 :: List Ty) (ts2 :: List Ty) ->
        RCoArgs sig g rargs rs ts1 ts2 ->
        RCoArgsSynth sig g rargs rs

-- | Synthesize the argument coercions of 'RCoCon' against declared roles.
rcoArgsSynth ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rargs :: List RArg) (rs :: List Role) ->
    Maybe (RCoArgsSynth sig g rargs rs)
rcoArgsSynth _ _ _ _ [] [] = Just (RCoArgsSynth [] [] RCoArgsNil)
rcoArgsSynth sig fls cr g (RANom co : rargs) (RNom : rs) = case coSynth sig fls cr g co of
    Just (CoSynth t1 t2 c) -> case rcoArgsSynth sig fls cr g rargs rs of
        Just (RCoArgsSynth ts1 ts2 rest) -> Just (RCoArgsSynth (t1 : ts1) (t2 : ts2) (RCoArgsNom c rest))
        Nothing -> Nothing
    Nothing -> Nothing
rcoArgsSynth sig fls cr g (RARep rco : rargs) (RRep : rs) = case rcoSynth sig fls cr g rco of
    Just (RCoSynth t1 t2 r) -> case rcoArgsSynth sig fls cr g rargs rs of
        Just (RCoArgsSynth ts1 ts2 rest) -> Just (RCoArgsSynth (t1 : ts1) (t2 : ts2) (RCoArgsRep r rest))
        Nothing -> Nothing
    Nothing -> Nothing
rcoArgsSynth sig fls cr g (RAPhant t1 t2 : rargs) (RPhant : rs) = case rcoArgsSynth sig fls cr g rargs rs of
    Just (RCoArgsSynth ts1 ts2 rest) -> Just (RCoArgsSynth (t1 : ts1) (t2 : ts2) (RCoArgsPhant rest))
    Nothing -> Nothing
rcoArgsSynth _ _ _ _ _ _ = Nothing

-- | Domain decomposition of an arrow representational coercion.
rcoDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g (RCoDom rco))
rcoDomSynth (TArr a1 _) (TArr a2 _) d = Just (RCoSynth a1 a2 (RCDom d))
rcoDomSynth _ _ _ = Nothing

-- | Codomain decomposition of an arrow representational coercion.
rcoCodSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g (RCoCod rco))
rcoCodSynth (TArr _ b1) (TArr _ b2) d = Just (RCoSynth b1 b2 (RCCod d))
rcoCodSynth _ _ _ = Nothing

-- | Instantiation of a universal representational coercion.
rcoInstSynth ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (t :: Ty) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoInst rco t))
rcoInstSynth sig fls cr g t (TAll k1 b1) (TAll k2 b2) d = case eqKind k1 k2 of
    Just Refl -> case checkKind sig fls cr g t k1 of
        Just kt -> Just (RCoSynth (instTy b1 t) (instTy b2 t) (RCInst d kt))
        Nothing -> Nothing
    Nothing -> Nothing
rcoInstSynth _ _ _ _ _ _ _ _ = Nothing

-- | Domain decomposition of a dependent function representational coercion.
rcoPiDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g (RCoPiDom rco))
rcoPiDomSynth (TPi a1 _) (TPi a2 _) d = Just (RCoSynth a1 a2 (RCPiDom d))
rcoPiDomSynth _ _ _ = Nothing

-- | Instantiation of a dependent function representational coercion.
rcoInstRSynth ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rco :: RCo) (e :: Expr) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoInstR rco e))
rcoInstRSynth sig fls cr g rco e (TPi _ b1) (TPi a2 b2) d = case check sig fls cr g e a2 of
    Just de -> Just (RCoSynth (instTm b1 (ECastR e (RCoSym (RCoPiDom rco)))) (instTm b2 e) (RCInstR d de))
    Nothing -> Nothing
rcoInstRSynth _ _ _ _ _ _ _ _ _ = Nothing

-- | Instantiation of a coercion-arrow representational coercion.
rcoCoInstSynth ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rco :: RCo) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoCoInst rco co))
rcoCoInstSynth sig fls cr g rco co (TCoArr _ _ b1) (TCoArr u1 u2 b2) d = case coSynth sig fls cr g co of
    Just (CoSynth v1 v2 dco) -> case eqTy u1 v1 of
        Just Refl -> case eqTy u2 v2 of
            Just Refl ->
                Just
                    ( RCoSynth
                        (instCo b1 (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco)))))
                        (instCo b2 co)
                        (RCCoInst d dco)
                    )
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
rcoCoInstSynth _ _ _ _ _ _ _ _ _ = Nothing

-- | The types of a representational field coercion.
rcoFieldSynth ::
    foreach (sig :: Sig) ->
    Flags sig ->
    CheckRoles sig ->
    foreach (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (rco :: RCo) (g :: List Entry) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoField j k xs kos es rco))
rcoFieldSynth sig fls cr j k xs kos es rco g (TCon d1 ts1) (TCon d2 ts2) drco = case decEqNat d1 d2 of
    Yes Refl -> case lookupAt sig d1 of
        Just (Found decl ld) -> case decl of
            MkDecl _ cs -> case lookupAt cs j of
                Just (Found con lc) -> case con of
                    MkCon slots -> case lookupAt (conSlots con) k of
                        Just (Found f lf) -> case foFieldDec f of
                            Just fo -> case checkSlots sig fls cr g slots xs kos es ts1 of
                                Just ok ->
                                    Just
                                        ( RCoSynth
                                            (substParams (appendTys ts1 (envTys slots xs es)) f)
                                            (substParams (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))) f)
                                            (RCField drco ld lc lf fo ok)
                                        )
                                Nothing -> Nothing
                            Nothing -> Nothing
                        Nothing -> Nothing
                Nothing -> Nothing
            MkNewDecl _ _ -> Nothing
        Nothing -> Nothing
    No _ -> Nothing
rcoFieldSynth _ _ _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | A closed representational coercion with its least role table and endpoints.
data RCoChecked (sig :: Sig) (rco :: RCo) where
    RCoChecked ::
        WfSig sig ->
        foreach (rt :: RoleTable) ->
        LeastRoles sig rt ->
        foreach (t1 :: Ty) (t2 :: Ty) ->
        RCoHas sig [] rco t1 t2 ->
        RCoChecked sig rco

-- | Check a signature, infer its least sound role table, and synthesize a closed representational coercion.
checkRCoClosed :: foreach (sig :: Sig) (rco :: RCo) -> Maybe (RCoChecked sig rco)
checkRCoClosed sig rco = case flagsOf sig of
    Just fls -> case wfSig sig fls of
        Just ws -> case inferLeastRoles sig ws of
            HasLeastRoles rt lr@(MkLeastRoles rsig _) -> case rcoSynth sig fls (WithRoles rt rsig) [] rco of
                Just (RCoSynth t1 t2 d) -> Just (RCoChecked ws rt lr t1 t2 d)
                Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
