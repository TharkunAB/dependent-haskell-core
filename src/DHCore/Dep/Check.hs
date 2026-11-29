{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | The checker of the second kernel. It is sound by construction: a
success carries a derivation of "DHCore.Dep.Typing". It is not complete:
a failure carries no refutation. See Note [A sound checker].
-}
module DHCore.Dep.Check (
    eqTy (..),
    Found (..),
    lookupAt (..),
    FoundEntry (..),
    lookupEntry (..),
    wfKind (..),
    idxDecl (..),
    checkKind (..),
    CoSynth (..),
    coSynth (..),
    ReflSynth (..),
    reflSynth (..),
    Synth (..),
    synth (..),
    check (..),
    wfSig (..),
    Checked (..),
    checkClosed (..),
) where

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
Given (repros/RetainedGivenCongruence.hs).
-}

-- | Syntactic equality of kinds.
eqKind :: foreach (a :: Kind) (b :: Kind) -> Maybe (a :~: b)
eqKind KType KType = Just Refl
eqKind (KIdx d1) (KIdx d2) = case decEqNat d1 d2 of
    Yes Refl -> Just Refl
    No _ -> Nothing
eqKind _ _ = Nothing

-- | Syntactic equality of types.
eqTy :: foreach (a :: Ty) (b :: Ty) -> Maybe (a :~: b)
eqTy (TVar x) (TVar y) = case decEqNat x y of
    Yes Refl -> Just Refl
    No _ -> Nothing
eqTy (TArr a1 b1) (TArr a2 b2) = case eqTy a1 a2 of
    Just Refl -> case eqTy b1 b2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TAll k1 b1) (TAll k2 b2) = case eqKind k1 k2 of
    Just Refl -> case eqTy b1 b2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TPi a1 b1) (TPi a2 b2) = case eqTy a1 a2 of
    Just Refl -> case eqTy b1 b2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TCoArr s1 t1 b1) (TCoArr s2 t2 b2) = case eqTy s1 s2 of
    Just Refl -> case eqTy t1 t2 of
        Just Refl -> case eqTy b1 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TCon d1 ts1) (TCon d2 ts2) = case decEqNat d1 d2 of
    Yes Refl -> case eqTys ts1 ts2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    No _ -> Nothing
eqTy (TPro d1 i1 ts1) (TPro d2 i2 ts2) = case decEqNat d1 d2 of
    Yes Refl -> case decEqNat i1 i2 of
        Yes Refl -> case eqTys ts1 ts2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        No _ -> Nothing
    No _ -> Nothing
eqTy _ _ = Nothing

-- | Syntactic equality of lists of types.
eqTys :: foreach (as :: List Ty) (bs :: List Ty) -> Maybe (as :~: bs)
eqTys [] [] = Just Refl
eqTys (a : as) (b : bs) = case eqTy a b of
    Just Refl -> case eqTys as bs of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTys _ _ = Nothing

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

-- | A retained variable of an index datatype.
data IdxVar (g :: List Entry) (x :: Nat) where
    IdxVar :: foreach (d :: Nat) -> LookupEntry g x (ERet (TCon d [])) -> IdxVar g x

-- | Check that a retained variable has an index datatype type @TCon d []@.
idxVar :: foreach (a :: Ty) -> LookupEntry g x (ERet a) -> Maybe (IdxVar g x)
idxVar (TCon d []) l = Just (IdxVar d l)
idxVar (TCon _ (_ : _)) _ = Nothing
idxVar (TVar _) _ = Nothing
idxVar (TArr _ _) _ = Nothing
idxVar (TAll _ _) _ = Nothing
idxVar (TPi _ _) _ = Nothing
idxVar (TCoArr _ _ _) _ = Nothing
idxVar (TPro _ _ _) _ = Nothing

-- | The derivation of a function at a function type.
data AppHead (sig :: Sig) (g :: List Entry) (f :: Expr) where
    HeadArr :: foreach (a :: Ty) (b :: Ty) -> HasType sig g f (TArr a b) -> AppHead sig g f
    HeadPi :: foreach (d :: Nat) (b :: Ty) -> HasType sig g f (TPi (TCon d []) b) -> AppHead sig g f

-- | See 'AppHead'.
appHead :: foreach (t :: Ty) -> HasType sig g f t -> Maybe (AppHead sig g f)
appHead (TArr a b) df = Just (HeadArr a b df)
appHead (TPi a b) df = piHead a b df
appHead (TVar _) _ = Nothing
appHead (TAll _ _) _ = Nothing
appHead (TCoArr _ _ _) _ = Nothing
appHead (TCon _ _) _ = Nothing
appHead (TPro _ _ _) _ = Nothing

-- | See 'AppHead'.
piHead :: foreach (a :: Ty) (b :: Ty) -> HasType sig g f (TPi a b) -> Maybe (AppHead sig g f)
piHead (TCon d []) b df = Just (HeadPi d b df)
piHead (TCon _ (_ : _)) _ _ = Nothing
piHead (TVar _) _ _ = Nothing
piHead (TArr _ _) _ _ = Nothing
piHead (TAll _ _) _ _ = Nothing
piHead (TPi _ _) _ _ = Nothing
piHead (TCoArr _ _ _) _ _ = Nothing
piHead (TPro _ _ _) _ _ = Nothing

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

-- | Check that a kind is well formed.
wfKind :: foreach (sig :: Sig) (k :: Kind) -> Maybe (WfKind sig k)
wfKind _ KType = Just WfKType
wfKind sig (KIdx d) = case idxDecl sig d of
    Just idx -> Just (WfKIdx idx)
    Nothing -> Nothing

-- | Check that a datatype is an index datatype.
idxDecl :: foreach (sig :: Sig) (d :: Nat) -> Maybe (IdxDecl sig d)
idxDecl sig d = case lookupAt sig d of
    Just (Found decl l) -> case decl of
        MkDecl ks cs -> case ks of
            [] -> case idxCons sig cs of
                Just ic -> Just (MkIdxDecl l ic)
                Nothing -> Nothing
            _ : _ -> Nothing
    Nothing -> Nothing

-- | Check that each constructor has index fields.
idxCons :: foreach (sig :: Sig) (cs :: List (List Ty)) -> Maybe (IdxCons sig cs)
idxCons _ [] = Just IdxConsNil
idxCons sig (fs : cs) = case idxFields sig fs of
    Just ifs -> case idxCons sig cs of
        Just ic -> Just (IdxConsCons ifs ic)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Check that each field is an index datatype without parameters.
idxFields :: foreach (sig :: Sig) (fs :: List Ty) -> Maybe (IdxFields sig fs)
idxFields _ [] = Just IdxFieldsNil
idxFields sig (f : fs) = case idxFields sig fs of
    Just ifs -> idxField sig f ifs
    Nothing -> Nothing

-- | Check one field of 'idxFields'.
idxField :: foreach (sig :: Sig) (f :: Ty) -> IdxFields sig fs -> Maybe (IdxFields sig (f : fs))
idxField sig (TCon d []) ifs = case noParams sig d of
    Just (NoParams _ l) -> Just (IdxFieldsCons l ifs)
    Nothing -> Nothing
idxField _ (TCon _ (_ : _)) _ = Nothing
idxField _ (TVar _) _ = Nothing
idxField _ (TArr _ _) _ = Nothing
idxField _ (TAll _ _) _ = Nothing
idxField _ (TPi _ _) _ = Nothing
idxField _ (TCoArr _ _ _) _ = Nothing
idxField _ (TPro _ _ _) _ = Nothing

-- | A datatype without parameters.
data NoParams (sig :: Sig) (d :: Nat) where
    NoParams :: foreach (cs :: List (List Ty)) -> Lookup sig d (MkDecl [] cs) -> NoParams sig d

-- | Look up a datatype without parameters.
noParams :: foreach (sig :: Sig) (d :: Nat) -> Maybe (NoParams sig d)
noParams sig d = case lookupAt sig d of
    Just (Found decl l) -> case decl of
        MkDecl ks cs -> case ks of
            [] -> Just (NoParams cs l)
            _ : _ -> Nothing
    Nothing -> Nothing

-- | A type of an index kind, with its datatype.
data IdxKind (sig :: Sig) (g :: List Entry) (t :: Ty) where
    IdxKind :: foreach (d :: Nat) -> HasKind sig g t (KIdx d) -> IdxKind sig g t

-- | Find the index kind of a type: a variable or a promoted constructor.
idxKind :: foreach (sig :: Sig) (g :: List Entry) (t :: Ty) -> Maybe (IdxKind sig g t)
idxKind _ g (TVar x) = case lookupEntry g x of
    Just (FoundEntry en l) -> case en of
        EType k -> case k of
            KIdx d -> Just (IdxKind d (KVarT l))
            KType -> Nothing
        ERet a -> case idxVar a l of
            Just (IdxVar d l') -> Just (IdxKind d (KVarR l'))
            Nothing -> Nothing
        ETerm _ -> Nothing
        ECoer _ _ -> Nothing
    Nothing -> Nothing
idxKind sig g (TPro d i ts) = case proKind sig g d i ts of
    Just k -> Just (IdxKind d k)
    Nothing -> Nothing
idxKind _ _ (TArr _ _) = Nothing
idxKind _ _ (TAll _ _) = Nothing
idxKind _ _ (TPi _ _) = Nothing
idxKind _ _ (TCoArr _ _ _) = Nothing
idxKind _ _ (TCon _ _) = Nothing

-- | The kind of a promoted constructor.
proKind ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) (i :: Nat) (ts :: List Ty) ->
    Maybe (HasKind sig g (TPro d i ts) (KIdx d))
proKind sig g d i ts = case noParams sig d of
    Just (NoParams cs l) -> case lookupAt cs i of
        Just (Found fs lc) -> case checkKFields sig g ts fs of
            Just kf -> Just (KPro l lc kf)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing

-- | The kind of a dependent function type.
piKind :: foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (b :: Ty) -> Maybe (HasKind sig g (TPi a b) KType)
piKind sig g (TCon d []) b = case idxDecl sig d of
    Just idx -> case checkKind sig (ERet (TCon d []) : g) b KType of
        Just kb -> Just (KPi idx kb)
        Nothing -> Nothing
    Nothing -> Nothing
piKind _ _ (TCon _ (_ : _)) _ = Nothing
piKind _ _ (TVar _) _ = Nothing
piKind _ _ (TArr _ _) _ = Nothing
piKind _ _ (TAll _ _) _ = Nothing
piKind _ _ (TPi _ _) _ = Nothing
piKind _ _ (TCoArr _ _ _) _ = Nothing
piKind _ _ (TPro _ _ _) _ = Nothing

{- | Find the kind 'KType' of a type that is not a variable or a promoted
constructor.
-}
typeKind :: foreach (sig :: Sig) (g :: List Entry) (t :: Ty) -> Maybe (HasKind sig g t KType)
typeKind sig g (TArr a b) = case checkKind sig g a KType of
    Just ka -> case checkKind sig g b KType of
        Just kb -> Just (KArr ka kb)
        Nothing -> Nothing
    Nothing -> Nothing
typeKind sig g (TAll k b) = case wfKind sig k of
    Just wk -> case checkKind sig (EType k : g) b KType of
        Just kb -> Just (KAll wk kb)
        Nothing -> Nothing
    Nothing -> Nothing
typeKind sig g (TPi a b) = piKind sig g a b
typeKind sig g (TCoArr t1 t2 b) = case idxKind sig g t1 of
    Just (IdxKind d k1) -> case checkKind sig g t2 (KIdx d) of
        Just k2 -> case checkKind sig (ECoer t1 t2 : g) b KType of
            Just kb -> Just (KCoArr k1 k2 kb)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
typeKind sig g (TCon d ts) = case lookupAt sig d of
    Just (Found decl l) -> case decl of
        MkDecl ks _ -> case checkKArgs sig g ts ks of
            Just ka -> Just (KCon l ka)
            Nothing -> Nothing
    Nothing -> Nothing
typeKind _ _ (TVar _) = Nothing
typeKind _ _ (TPro _ _ _) = Nothing

-- | Check the kind of a type.
checkKind :: foreach (sig :: Sig) (g :: List Entry) (t :: Ty) (k :: Kind) -> Maybe (HasKind sig g t k)
checkKind _ g (TVar x) k = case lookupEntry g x of
    Just (FoundEntry en l) -> case en of
        EType k' -> case eqKind k k' of
            Just Refl -> Just (KVarT l)
            Nothing -> Nothing
        ERet a -> case idxVar a l of
            Just (IdxVar d l') -> atIdx k d (KVarR l')
            Nothing -> Nothing
        ETerm _ -> Nothing
        ECoer _ _ -> Nothing
    Nothing -> Nothing
checkKind sig g (TPro d i ts) k = case proKind sig g d i ts of
    Just kp -> atIdx k d kp
    Nothing -> Nothing
checkKind sig g (TArr a b) k = withType sig g (TArr a b) k
checkKind sig g (TAll k' b) k = withType sig g (TAll k' b) k
checkKind sig g (TPi a b) k = withType sig g (TPi a b) k
checkKind sig g (TCoArr t1 t2 b) k = withType sig g (TCoArr t1 t2 b) k
checkKind sig g (TCon d ts) k = withType sig g (TCon d ts) k

-- | 'typeKind', at a given kind.
withType :: foreach (sig :: Sig) (g :: List Entry) (t :: Ty) (k :: Kind) -> Maybe (HasKind sig g t k)
withType sig g t k = case typeKind sig g t of
    Just kt -> atType k kt
    Nothing -> Nothing

-- | Check the arguments of a datatype against its parameter kinds.
checkKArgs :: foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) (ks :: List Kind) -> Maybe (KArgs sig g ts ks)
checkKArgs _ _ [] [] = Just KArgsNil
checkKArgs sig g (t : ts) (k : ks) = case checkKind sig g t k of
    Just kt -> case checkKArgs sig g ts ks of
        Just ka -> Just (KArgsCons kt ka)
        Nothing -> Nothing
    Nothing -> Nothing
checkKArgs _ _ _ _ = Nothing

-- | Check the index terms of a promoted constructor against its fields.
checkKFields :: foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) (fs :: List Ty) -> Maybe (KFields sig g ts fs)
checkKFields _ _ [] [] = Just KFieldsNil
checkKFields sig g (t : ts) (f : fs) = case checkKFields sig g ts fs of
    Just kf -> kfield sig g t f kf
    Nothing -> Nothing
checkKFields _ _ _ _ = Nothing

-- | Check one index term of 'checkKFields'.
kfield ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) (f :: Ty) ->
    KFields sig g ts fs ->
    Maybe (KFields sig g (t : ts) (f : fs))
kfield sig g t (TCon d []) kf = case checkKind sig g t (KIdx d) of
    Just kt -> Just (KFieldsCons kt kf)
    Nothing -> Nothing
kfield _ _ _ (TCon _ (_ : _)) _ = Nothing
kfield _ _ _ (TVar _) _ = Nothing
kfield _ _ _ (TArr _ _) _ = Nothing
kfield _ _ _ (TAll _ _) _ = Nothing
kfield _ _ _ (TPi _ _) _ = Nothing
kfield _ _ _ (TCoArr _ _ _) _ = Nothing
kfield _ _ _ (TPro _ _ _) _ = Nothing

-- | A coercion with its two types.
data CoSynth (sig :: Sig) (g :: List Entry) (co :: Co) where
    CoSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> CoSynth sig g co

-- | Synthesize the two types of a coercion.
coSynth :: foreach (sig :: Sig) (g :: List Entry) (co :: Co) -> Maybe (CoSynth sig g co)
coSynth _ _ (CoRefl t) = Just (CoSynth t t CRefl)
coSynth sig g (CoSym co) = case coSynth sig g co of
    Just (CoSynth t1 t2 k) -> Just (CoSynth t2 t1 (CSym k))
    Nothing -> Nothing
coSynth sig g (CoTrans co1 co2) = case coSynth sig g co1 of
    Just (CoSynth t1 t2 k1) -> case coSynth sig g co2 of
        Just (CoSynth u1 u2 k2) -> case eqTy t2 u1 of
            Just Refl -> Just (CoSynth t1 u2 (CTrans k1 k2))
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
coSynth _ g (CoVar x) = case lookupEntry g x of
    Just (FoundEntry en l) -> case en of
        ECoer t1 t2 -> Just (CoSynth t1 t2 (CVar l))
        EType _ -> Nothing
        ETerm _ -> Nothing
        ERet _ -> Nothing
    Nothing -> Nothing
coSynth sig g (CoCon d kos) = case coArgsSynth sig g kos of
    Just (CoArgsSynth ts1 ts2 ks) -> Just (CoSynth (TCon d ts1) (TCon d ts2) (CCon ks))
    Nothing -> Nothing
coSynth sig g (CoPro d i kos) = case coArgsSynth sig g kos of
    Just (CoArgsSynth ts1 ts2 ks) -> Just (CoSynth (TPro d i ts1) (TPro d i ts2) (CPro ks))
    Nothing -> Nothing

-- | A list of coercions with their types.
data CoArgsSynth (sig :: Sig) (g :: List Entry) (kos :: List Co) where
    CoArgsSynth :: foreach (ts1 :: List Ty) (ts2 :: List Ty) -> CoArgs sig g kos ts1 ts2 -> CoArgsSynth sig g kos

-- | 'coSynth' on each coercion of a list.
coArgsSynth :: foreach (sig :: Sig) (g :: List Entry) (kos :: List Co) -> Maybe (CoArgsSynth sig g kos)
coArgsSynth _ _ [] = Just (CoArgsSynth [] [] CoArgsNil)
coArgsSynth sig g (co : kos) = case coSynth sig g co of
    Just (CoSynth t1 t2 k) -> case coArgsSynth sig g kos of
        Just (CoArgsSynth ts1 ts2 ks) -> Just (CoArgsSynth (t1 : ts1) (t2 : ts2) (CoArgsCons k ks))
        Nothing -> Nothing
    Nothing -> Nothing

-- | An index term with its index form and datatype.
data ReflSynth (sig :: Sig) (g :: List Entry) (e :: Expr) where
    ReflSynth :: foreach (i :: Ty) (d :: Nat) -> Reflect sig g e i d -> ReflSynth sig g e

-- | Check that an expression is an index term.
reflSynth :: foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> Maybe (ReflSynth sig g e)
reflSynth _ g (EVar x) = case lookupEntry g x of
    Just (FoundEntry en l) -> case en of
        ERet a -> case idxVar a l of
            Just (IdxVar d l') -> Just (ReflSynth (TVar x) d (RVar l'))
            Nothing -> Nothing
        EType _ -> Nothing
        ETerm _ -> Nothing
        ECoer _ _ -> Nothing
    Nothing -> Nothing
reflSynth sig g (ECon d j ts es) = case ts of
    [] -> case noParams sig d of
        Just (NoParams cs l) -> case lookupAt cs j of
            Just (Found fs lc) -> case reflsSynth sig g es fs of
                Just (ReflsSynth is rs) -> Just (ReflSynth (TPro d j is) d (RCon l lc rs))
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    _ : _ -> Nothing
reflSynth _ _ _ = Nothing

-- | Index terms for the fields of a constructor.
data ReflsSynth (sig :: Sig) (g :: List Entry) (es :: List Expr) (fs :: List Ty) where
    ReflsSynth :: foreach (is :: List Ty) -> Reflects sig g es is fs -> ReflsSynth sig g es fs

-- | 'reflSynth' on each field of a constructor.
reflsSynth :: foreach (sig :: Sig) (g :: List Entry) (es :: List Expr) (fs :: List Ty) -> Maybe (ReflsSynth sig g es fs)
reflsSynth _ _ [] [] = Just (ReflsSynth [] RNil)
reflsSynth sig g (e : es) (f : fs) = case reflsSynth sig g es fs of
    Just (ReflsSynth is rs) -> reflField sig g e f is rs
    Nothing -> Nothing
reflsSynth _ _ _ _ = Nothing

-- | Check one field of 'reflsSynth'.
reflField ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (f :: Ty) (is :: List Ty) ->
    Reflects sig g es is fs ->
    Maybe (ReflsSynth sig g (e : es) (f : fs))
reflField sig g e (TCon d []) is rs = case reflSynth sig g e of
    Just (ReflSynth i d' r) -> case decEqNat d d' of
        Yes Refl -> Just (ReflsSynth (i : is) (RCons r rs))
        No _ -> Nothing
    Nothing -> Nothing
reflField _ _ _ (TCon _ (_ : _)) _ _ = Nothing
reflField _ _ _ (TVar _) _ _ = Nothing
reflField _ _ _ (TArr _ _) _ _ = Nothing
reflField _ _ _ (TAll _ _) _ _ = Nothing
reflField _ _ _ (TPi _ _) _ _ = Nothing
reflField _ _ _ (TCoArr _ _ _) _ _ = Nothing
reflField _ _ _ (TPro _ _ _) _ _ = Nothing

-- | A type with a derivation.
data Synth (sig :: Sig) (g :: List Entry) (e :: Expr) where
    Synth :: foreach (a :: Ty) -> HasType sig g e a -> Synth sig g e

-- | Synthesize the type of an expression.
synth :: foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> Maybe (Synth sig g e)
synth _ g (EVar x) = case lookupEntry g x of
    Just (FoundEntry en l) -> case en of
        ETerm a -> Just (Synth a (TyVar l))
        ERet a -> Just (Synth a (TyVarR l))
        EType _ -> Nothing
        ECoer _ _ -> Nothing
    Nothing -> Nothing
synth sig g (ELam a body) = case checkKind sig g a KType of
    Just ka -> case synth sig (ETerm a : g) body of
        Just (Synth b db) -> Just (Synth (TArr a (substTy Zero (TCon Zero []) b)) (TyLam ka db))
        Nothing -> Nothing
    Nothing -> Nothing
synth sig g (ELamR a body) = lamR sig g a body
synth sig g (EApp f e) = case synth sig g f of
    Just (Synth tf df0) -> case appHead tf df0 of
        Just (HeadArr a b df) -> case check sig g e a of
            Just de -> Just (Synth b (TyApp df de))
            Nothing -> Nothing
        Just (HeadPi d b df) -> case reflSynth sig g e of
            Just (ReflSynth i d' re) -> case decEqNat d d' of
                Yes Refl -> Just (Synth (substTy Zero i b) (TyAppR df re))
                No _ -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig g (ETLam k body) = case wfKind sig k of
    Just wk -> case synth sig (EType k : g) body of
        Just (Synth b db) -> Just (Synth (TAll k b) (TyTLam wk db))
        Nothing -> Nothing
    Nothing -> Nothing
synth sig g (ETApp e t) = case synth sig g e of
    Just (Synth te de0) -> case allHead te de0 of
        Just (AllHead k b de) -> case checkKind sig g t k of
            Just kt -> Just (Synth (substTy Zero t b) (TyTApp de kt))
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig g (ECoLam t1 t2 body) = case idxKind sig g t1 of
    Just (IdxKind d k1) -> case checkKind sig g t2 (KIdx d) of
        Just k2 -> case synth sig (ECoer t1 t2 : g) body of
            Just (Synth b db) -> Just (Synth (TCoArr t1 t2 b) (TyCoLam k1 k2 db))
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig g (ECoApp f co) = case synth sig g f of
    Just (Synth tf df0) -> case coArrHead tf df0 of
        Just (CoArrHead t1 t2 b df) -> case coSynth sig g co of
            Just (CoSynth u1 u2 dco) -> case eqTy t1 u1 of
                Just Refl -> case eqTy t2 u2 of
                    Just Refl -> Just (Synth (substTy Zero (TCon Zero []) b) (TyCoApp df dco))
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig g (ECast e co) = case synth sig g e of
    Just (Synth t1 de) -> case coSynth sig g co of
        Just (CoSynth u1 u2 dco) -> case eqTy t1 u1 of
            Just Refl -> case checkKind sig g u2 KType of
                Just k2 -> Just (Synth u2 (TyCast de dco k2))
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig g (ECon d i ts es) = case lookupAt sig d of
    Just (Found decl l) -> case decl of
        MkDecl ks cs -> case lookupAt cs i of
            Just (Found fs lc) -> case checkKArgs sig g ts ks of
                Just ka -> case checkArgs sig g es (substParamsList ts fs) of
                    Just args -> Just (Synth (TCon d ts) (TyCon l lc ka args))
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
    Nothing -> Nothing
synth sig g (ECase e r alts) = case synth sig g e of
    Just (Synth te de0) -> case conHead te de0 of
        Just (ConHead d ts de) -> case lookupAt sig d of
            Just (Found decl l) -> case decl of
                MkDecl ks cs -> case checkKArgs sig g ts ks of
                    Just ka -> case checkKind sig g r KType of
                        Just kr -> case checkAlts sig g alts cs ts r of
                            Just ok -> Just (Synth r (TyCase de l ka kr ok))
                            Nothing -> Nothing
                        Nothing -> Nothing
                    Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig g (ECaseR e r alts) = case reflSynth sig g e of
    Just (ReflSynth i d re) -> case idxDecl sig d of
        Just idx -> case noParams sig d of
            Just (NoParams cs l) -> case checkKind sig g r KType of
                Just kr -> case checkAltsR sig g alts cs i d Zero r of
                    Just ok -> Just (Synth r (TyCaseR re idx l kr ok))
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig g (ELet a e b) = case checkKind sig g a KType of
    Just ka -> case check sig g e a of
        Just de -> case synth sig (ETerm a : g) b of
            Just (Synth r db) -> Just (Synth (substTy Zero (TCon Zero []) r) (TyLet ka de db))
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
synth sig g (EFix a e) = case checkKind sig g a KType of
    Just ka -> case check sig (ETerm a : g) e (shiftTy Zero a) of
        Just de -> Just (Synth a (TyFix ka de))
        Nothing -> Nothing
    Nothing -> Nothing

{- | Synthesize the type of a retained lambda. Its binder has an index
datatype type.
-}
lamR :: foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (body :: Expr) -> Maybe (Synth sig g (ELamR a body))
lamR sig g (TCon d []) body = case idxDecl sig d of
    Just idx -> case synth sig (ERet (TCon d []) : g) body of
        Just (Synth b db) -> Just (Synth (TPi (TCon d []) b) (TyLamR idx db))
        Nothing -> Nothing
    Nothing -> Nothing
lamR _ _ (TCon _ (_ : _)) _ = Nothing
lamR _ _ (TVar _) _ = Nothing
lamR _ _ (TArr _ _) _ = Nothing
lamR _ _ (TAll _ _) _ = Nothing
lamR _ _ (TPi _ _) _ = Nothing
lamR _ _ (TCoArr _ _ _) _ = Nothing
lamR _ _ (TPro _ _ _) _ = Nothing

-- | Check an expression against a type.
check :: foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (a :: Ty) -> Maybe (HasType sig g e a)
check sig g e a = case synth sig g e of
    Just (Synth a' d) -> case eqTy a a' of
        Just Refl -> Just d
        Nothing -> Nothing
    Nothing -> Nothing

-- | Check a list of expressions against a list of types.
checkArgs :: foreach (sig :: Sig) (g :: List Entry) (es :: List Expr) (ts :: List Ty) -> Maybe (ArgsOk sig g es ts)
checkArgs _ _ [] [] = Just ArgsNil
checkArgs sig g (e : es) (t : ts) = case check sig g e t of
    Just d -> case checkArgs sig g es ts of
        Just ds -> Just (ArgsCons d ds)
        Nothing -> Nothing
    Nothing -> Nothing
checkArgs _ _ _ _ = Nothing

-- | Check the alternatives of an ordinary match.
checkAlts ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) (cs :: List (List Ty)) (ts :: List Ty) (r :: Ty) ->
    Maybe (AltsOk sig g alts cs ts r)
checkAlts _ _ [] [] _ _ = Just AltsNil
checkAlts sig g (alt : alts) (fs : cs) ts r = case check sig g alt (arrows (substParamsList ts fs) r) of
    Just d -> case checkAlts sig g alts cs ts r of
        Just ds -> Just (AltsCons d ds)
        Nothing -> Nothing
    Nothing -> Nothing
checkAlts _ _ _ _ _ _ = Nothing

-- | Check the alternatives of a retained match, from constructor @j@ on.
checkAltsR ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) (cs :: List (List Ty)) ->
    foreach (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) ->
    Maybe (AltsROk sig g alts cs i d j r)
checkAltsR _ _ [] [] _ _ _ _ = Just AltsRNil
checkAltsR sig g (alt : alts) (fs : cs) i d j r = case check sig g alt (altTy fs i d j r []) of
    Just da -> case checkAltsR sig g alts cs i d (Succ j) r of
        Just ds -> Just (AltsRCons da ds)
        Nothing -> Nothing
    Nothing -> Nothing
checkAltsR _ _ _ _ _ _ _ _ = Nothing

-- | Check that the field types of a constructor are types.
wfFields :: foreach (sig :: Sig) (ps :: List Entry) (fs :: List Ty) -> Maybe (WfFields sig ps fs)
wfFields _ _ [] = Just WfFieldsNil
wfFields sig ps (f : fs) = case checkKind sig ps f KType of
    Just k -> case wfFields sig ps fs of
        Just wf -> Just (WfFieldsCons k wf)
        Nothing -> Nothing
    Nothing -> Nothing

-- | 'wfFields' on each constructor.
wfCons :: foreach (sig :: Sig) (ps :: List Entry) (cs :: List (List Ty)) -> Maybe (WfCons sig ps cs)
wfCons _ _ [] = Just WfConsNil
wfCons sig ps (fs : cs) = case wfFields sig ps fs of
    Just wf -> case wfCons sig ps cs of
        Just wc -> Just (WfConsCons wf wc)
        Nothing -> Nothing
    Nothing -> Nothing

-- | 'wfCons' on each declaration.
wfDecls :: foreach (sig :: Sig) (ds :: List Decl) -> Maybe (WfDecls sig ds)
wfDecls _ [] = Just WfDeclsNil
wfDecls sig (decl : ds) = case decl of
    MkDecl ks cs -> case wfCons sig (paramCtx ks) cs of
        Just wc -> case wfDecls sig ds of
            Just wd -> Just (WfDeclsCons wc wd)
            Nothing -> Nothing
        Nothing -> Nothing

-- | Check that a signature is well formed.
wfSig :: foreach (sig :: Sig) -> Maybe (WfSig sig)
wfSig sig = wfDecls sig sig

-- | A closed expression with its type, in a well-formed signature.
data Checked (sig :: Sig) (e :: Expr) where
    Checked :: WfSig sig -> foreach (a :: Ty) -> HasType sig [] e a -> Checked sig e

-- | Check a signature and a closed expression.
checkClosed :: foreach (sig :: Sig) (e :: Expr) -> Maybe (Checked sig e)
checkClosed sig e = case wfSig sig of
    Just ws -> case synth sig [] e of
        Just (Synth a d) -> Just (Checked ws a d)
        Nothing -> Nothing
    Nothing -> Nothing
