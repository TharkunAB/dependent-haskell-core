{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | Context operations for the metatheory of the second kernel: retained
copies of erased entries and types, lemmas on entries, the insertion of an
entry, and type reconstruction from a derivation.

See Note [Type reconstruction].
-}
module DHCore.Dep.Context (
    IsTy (..),
    IsTys (..),
    IsEntry (..),
    entryAt (..),
    shiftShiftEntry (..),
    substShiftEntry (..),
    shiftSubstEntry (..),
    Insert (..),
    lookupWk (..),
    lookupUnique (..),
    typeOfD (..),
    IsTy2 (..),
    coEnds (..),
    arrResult (..),
    piBody (..),
    allBody (..),
    coArrBody (..),
    conArgs (..),
    wfDeclAt (..),
    wfConAt (..),
    idxConsOf (..),
) where

import DHCore.Arith (Le (..))
import DHCore.Dep.Lemmas
import DHCore.Dep.Meta (reflectEq)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Type (shiftVar)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Type reconstruction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The lemmas of "DHCore.Dep.Lemmas" recurse on types, so they take types as
retained arguments, but the types in a derivation are erased indices. The
first kernel recovers them with its complete checker. The checker of the
second kernel is not complete, so 'typeOfD' computes the type of an
expression from its derivation, with the context and the expression as
retained arguments. Each rule gives its result from the types of its
premises.
-}

-- | A retained copy of an erased type.
type IsTy :: Ty -> Type
data IsTy t where
    IsTy :: foreach (u :: Ty) -> IsTy u

-- | A retained copy of an erased list of types.
type IsTys :: List Ty -> Type
data IsTys ts where
    IsTys :: foreach (us :: List Ty) -> IsTys us

-- | A retained copy of an erased entry.
type IsEntry :: Entry -> Type
data IsEntry en where
    IsEntry :: foreach (en' :: Entry) -> IsEntry en'

-- | The entry of a lookup, as a retained value.
entryAt :: foreach (g :: List Entry) -> LookupEntry g x en -> IsEntry en
entryAt (b : _) EHere = IsEntry (shiftEntry Zero b)
entryAt (_ : g) (EThere l) = case entryAt g l of
    IsEntry en -> IsEntry (shiftEntry Zero en)
entryAt [] l = case l of {}

-- | 'shiftShiftTy' on an entry.
shiftShiftEntry ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (en :: Entry) ->
    shiftEntry (Succ c) (shiftEntry i en) :~: shiftEntry i (shiftEntry c en)
shiftShiftEntry _ (EType _) = Refl
shiftShiftEntry le (ETerm a) = case shiftShiftTy le a of
    Refl -> Refl
shiftShiftEntry le (ERet a) = case shiftShiftTy le a of
    Refl -> Refl
shiftShiftEntry le (ECoer t1 t2) = case shiftShiftTy le t1 of
    Refl -> case shiftShiftTy le t2 of
        Refl -> Refl

-- | 'substShiftTy' on an entry.
substShiftEntry ::
    foreach (c :: Nat) (s :: Ty) (en :: Entry) ->
    substEntry c s (shiftEntry c en) :~: en
substShiftEntry _ _ (EType _) = Refl
substShiftEntry c s (ETerm a) = case substShiftTy c s a of
    Refl -> Refl
substShiftEntry c s (ERet a) = case substShiftTy c s a of
    Refl -> Refl
substShiftEntry c s (ECoer t1 t2) = case substShiftTy c s t1 of
    Refl -> case substShiftTy c s t2 of
        Refl -> Refl

-- | 'shiftSubstTy' on an entry.
shiftSubstEntry ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Ty) (en :: Entry) ->
    substEntry (Succ c) (shiftTy i s) (shiftEntry i en) :~: shiftEntry i (substEntry c s en)
shiftSubstEntry _ _ _ _ (EType _) = Refl
shiftSubstEntry i c le s (ETerm a) = case shiftSubstTy i c le s a of
    Refl -> Refl
shiftSubstEntry i c le s (ERet a) = case shiftSubstTy i c le s a of
    Refl -> Refl
shiftSubstEntry i c le s (ECoer t1 t2) = case shiftSubstTy i c le s t1 of
    Refl -> case shiftSubstTy i c le s t2 of
        Refl -> Refl

{- | @Insert c en g g'@: @g'@ is @g@ with the entry @en@ at position @c@. The
types of @en@ are relative to the entries of @g@ below position @c@; the
entries above it get a gap at their position. See Note [Contexts are
telescopes] in "DHCore.Dep.Typing".
-}
type Insert :: Nat -> Entry -> List Entry -> List Entry -> Type
data Insert c en g g' where
    InsZ :: Insert Zero en g (en : g)
    InsS :: Insert c en g g' -> Insert (Succ c) en (b : g) (shiftEntry c b : g')

-- | A lookup moves past an inserted entry.
lookupWk ::
    forall c en g' x e.
    foreach (g :: List Entry) ->
    Insert c en g g' ->
    LookupEntry g x e ->
    LookupEntry g' (shiftVar c x) (shiftEntry c e)
lookupWk g ins l = case ins of
    InsZ -> EThere l
    InsS (ins' :: Insert c0 en g0 g0') -> case g of
        b : g1 -> case l of
            EHere -> case shiftShiftEntry (LeZero :: Le Zero c0) b of
                Refl -> EHere
            EThere l' -> case entryAt g1 l' of
                IsEntry e0 -> case shiftShiftEntry (LeZero :: Le Zero c0) e0 of
                    Refl -> EThere (lookupWk g1 ins' l')
        [] -> case l of {}

-- | A position of a list holds at most one element.
lookupUnique :: Lookup xs i x -> Lookup xs i y -> x :~: y
lookupUnique Here Here = Refl
lookupUnique (There p) (There q) = lookupUnique p q

-- | The type of a term variable, as a retained value.
termTypeAt :: forall x a. foreach (g :: List Entry) -> LookupEntry g x (ETerm a) -> IsTy a
termTypeAt g l = case entryAt g l of
    IsEntry en -> case en of
        ETerm a' -> IsTy a'
        EType k -> case (Refl :: ETerm a :~: EType k) of {}
        ERet b -> case (Refl :: ETerm a :~: ERet b) of {}
        ECoer t1 t2 -> case (Refl :: ETerm a :~: ECoer t1 t2) of {}

-- | The type of a retained variable, as a retained value.
retTypeAt :: forall x a. foreach (g :: List Entry) -> LookupEntry g x (ERet a) -> IsTy a
retTypeAt g l = case entryAt g l of
    IsEntry en -> case en of
        ERet a' -> IsTy a'
        EType k -> case (Refl :: ERet a :~: EType k) of {}
        ETerm b -> case (Refl :: ERet a :~: ETerm b) of {}
        ECoer t1 t2 -> case (Refl :: ERet a :~: ECoer t1 t2) of {}

{- | The type of an expression, from its derivation. See Note [Type
reconstruction].
-}
typeOfD :: foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> HasType sig g e a -> IsTy a
typeOfD _ g (EVar _) (TyVar l) = termTypeAt g l
typeOfD _ g (EVar _) (TyVarR l) = retTypeAt g l
typeOfD sig g (ELam a body) (TyLam _ d) = case typeOfD sig (ETerm a : g) body d of
    IsTy b -> IsTy (TArr a (substTy Zero (TCon Zero []) b))
typeOfD sig g (ELamR a body) (TyLamR _ d) = case typeOfD sig (ERet a : g) body d of
    IsTy b -> IsTy (TPi a b)
typeOfD sig g (EApp f _) (TyApp df _) = arrResult (typeOfD sig g f df)
typeOfD sig g (EApp f e) (TyAppR df re) = case piBody (typeOfD sig g f df) of
    IsTy b -> case reflectEq re of
        Refl -> IsTy (substTy Zero (reflect e) b)
typeOfD sig g (ETLam k body) (TyTLam _ d) = case typeOfD sig (EType k : g) body d of
    IsTy b -> IsTy (TAll k b)
typeOfD sig g (ETApp e t) (TyTApp de _) = case allBody (typeOfD sig g e de) of
    IsTy b -> IsTy (substTy Zero t b)
typeOfD sig g (ECoLam t1 t2 body) (TyCoLam _ _ d) = case typeOfD sig (ECoer t1 t2 : g) body d of
    IsTy b -> IsTy (TCoArr t1 t2 b)
typeOfD sig g (ECoApp f _) (TyCoApp df _) = case coArrBody (typeOfD sig g f df) of
    IsTy b -> IsTy (substTy Zero (TCon Zero []) b)
typeOfD _ g (ECast _ co) (TyCast _ c _) = case coEnds g co c of
    IsTy2 _ t2 -> IsTy t2
typeOfD _ _ (ECon d _ ts _) (TyCon{}) = IsTy (TCon d ts)
typeOfD _ _ (ECase _ r _) (TyCase{}) = IsTy r
typeOfD _ _ (ECaseR _ r _) (TyCaseR{}) = IsTy r
typeOfD sig g (ELet a _ b) (TyLet _ _ db) = case typeOfD sig (ETerm a : g) b db of
    IsTy r -> IsTy (substTy Zero (TCon Zero []) r)
typeOfD _ _ (EFix a _) (TyFix{}) = IsTy a

-- | The result of a function type, as a retained value.
arrResult :: forall a b. IsTy (TArr a b) -> IsTy b
arrResult (IsTy t) = case t of
    TArr _ b' -> IsTy b'
    TVar x -> case (Refl :: TArr a b :~: TVar x) of {}
    TAll k u -> case (Refl :: TArr a b :~: TAll k u) of {}
    TPi u v -> case (Refl :: TArr a b :~: TPi u v) of {}
    TCoArr u v w -> case (Refl :: TArr a b :~: TCoArr u v w) of {}
    TCon d us -> case (Refl :: TArr a b :~: TCon d us) of {}
    TPro d i us -> case (Refl :: TArr a b :~: TPro d i us) of {}

-- | The body of a dependent function type, as a retained value.
piBody :: forall a b. IsTy (TPi a b) -> IsTy b
piBody (IsTy t) = case t of
    TPi _ b' -> IsTy b'
    TVar x -> case (Refl :: TPi a b :~: TVar x) of {}
    TArr u v -> case (Refl :: TPi a b :~: TArr u v) of {}
    TAll k u -> case (Refl :: TPi a b :~: TAll k u) of {}
    TCoArr u v w -> case (Refl :: TPi a b :~: TCoArr u v w) of {}
    TCon d us -> case (Refl :: TPi a b :~: TCon d us) of {}
    TPro d i us -> case (Refl :: TPi a b :~: TPro d i us) of {}

-- | The body of a universal type, as a retained value.
allBody :: forall k b. IsTy (TAll k b) -> IsTy b
allBody (IsTy t) = case t of
    TAll _ b' -> IsTy b'
    TVar x -> case (Refl :: TAll k b :~: TVar x) of {}
    TArr u v -> case (Refl :: TAll k b :~: TArr u v) of {}
    TPi u v -> case (Refl :: TAll k b :~: TPi u v) of {}
    TCoArr u v w -> case (Refl :: TAll k b :~: TCoArr u v w) of {}
    TCon d us -> case (Refl :: TAll k b :~: TCon d us) of {}
    TPro d i us -> case (Refl :: TAll k b :~: TPro d i us) of {}

-- | The body of a coercion function type, as a retained value.
coArrBody :: forall t1 t2 b. IsTy (TCoArr t1 t2 b) -> IsTy b
coArrBody (IsTy t) = case t of
    TCoArr _ _ b' -> IsTy b'
    TVar x -> case (Refl :: TCoArr t1 t2 b :~: TVar x) of {}
    TArr u v -> case (Refl :: TCoArr t1 t2 b :~: TArr u v) of {}
    TAll k u -> case (Refl :: TCoArr t1 t2 b :~: TAll k u) of {}
    TPi u v -> case (Refl :: TCoArr t1 t2 b :~: TPi u v) of {}
    TCon d us -> case (Refl :: TCoArr t1 t2 b :~: TCon d us) of {}
    TPro d i us -> case (Refl :: TCoArr t1 t2 b :~: TPro d i us) of {}

-- | The arguments of a datatype type, as a retained value.
conArgs :: forall d ts. IsTy (TCon d ts) -> IsTys ts
conArgs (IsTy t) = case t of
    TCon _ ts' -> IsTys ts'
    TVar x -> case (Refl :: TCon d ts :~: TVar x) of {}
    TArr u v -> case (Refl :: TCon d ts :~: TArr u v) of {}
    TAll k u -> case (Refl :: TCon d ts :~: TAll k u) of {}
    TPi u v -> case (Refl :: TCon d ts :~: TPi u v) of {}
    TCoArr u v w -> case (Refl :: TCon d ts :~: TCoArr u v w) of {}
    TPro d' i us -> case (Refl :: TCon d ts :~: TPro d' i us) of {}

-- | A retained copy of two erased types.
type IsTy2 :: Ty -> Ty -> Type
data IsTy2 t1 t2 where
    IsTy2 :: foreach (u1 :: Ty) (u2 :: Ty) -> IsTy2 u1 u2

-- | A retained copy of two erased lists of types.
type IsTys2 :: List Ty -> List Ty -> Type
data IsTys2 ts1 ts2 where
    IsTys2 :: foreach (us1 :: List Ty) (us2 :: List Ty) -> IsTys2 us1 us2

-- | The endpoints of a coercion, from its derivation.
coEnds :: foreach (g :: List Entry) (co :: Co) -> CoHas sig g co t1 t2 -> IsTy2 t1 t2
coEnds _ (CoRefl t) CRefl = IsTy2 t t
coEnds g (CoSym co) (CSym c) = case coEnds g co c of
    IsTy2 t1 t2 -> IsTy2 t2 t1
coEnds g (CoTrans co1 co2) (CTrans c1 c2) = case coEnds g co1 c1 of
    IsTy2 t1 _ -> case coEnds g co2 c2 of
        IsTy2 _ t3 -> IsTy2 t1 t3
coEnds g (CoVar _) (CVar l) = coVarEnds g l
coEnds g (CoCon d kos) (CCon cs) = case coEndsArgs g kos cs of
    IsTys2 ts1 ts2 -> IsTy2 (TCon d ts1) (TCon d ts2)
coEnds g (CoPro d i kos) (CPro cs) = case coEndsArgs g kos cs of
    IsTys2 ts1 ts2 -> IsTy2 (TPro d i ts1) (TPro d i ts2)

-- | The endpoints of a coercion variable, as retained values.
coVarEnds :: forall x t1 t2. foreach (g :: List Entry) -> LookupEntry g x (ECoer t1 t2) -> IsTy2 t1 t2
coVarEnds g l = case entryAt g l of
    IsEntry en -> case en of
        ECoer u1 u2 -> IsTy2 u1 u2
        EType k -> case (Refl :: ECoer t1 t2 :~: EType k) of {}
        ETerm b -> case (Refl :: ECoer t1 t2 :~: ETerm b) of {}
        ERet b -> case (Refl :: ECoer t1 t2 :~: ERet b) of {}

-- | 'coEnds' on each coercion of a list.
coEndsArgs :: foreach (g :: List Entry) (kos :: List Co) -> CoArgs sig g kos ts1 ts2 -> IsTys2 ts1 ts2
coEndsArgs _ [] CoArgsNil = IsTys2 [] []
coEndsArgs g (co : kos) (CoArgsCons c cs) = case coEnds g co c of
    IsTy2 t1 t2 -> case coEndsArgs g kos cs of
        IsTys2 ts1 ts2 -> IsTys2 (t1 : ts1) (t2 : ts2)

-- | The well-formedness of a declaration of a well-formed signature.
wfDeclAt :: WfDecls sig ds -> Lookup ds d (MkDecl ks cs) -> WfCons sig (paramCtx ks) cs
wfDeclAt WfDeclsNil l = case l of {}
wfDeclAt (WfDeclsCons wc _) Here = wc
wfDeclAt (WfDeclsCons _ wd) (There l) = wfDeclAt wd l

-- | The well-formedness of the fields of a constructor.
wfConAt :: WfCons sig ctx cs -> Lookup cs i fs -> WfFields sig ctx fs
wfConAt WfConsNil l = case l of {}
wfConAt (WfConsCons wf _) Here = wf
wfConAt (WfConsCons _ wc) (There l) = wfConAt wc l

-- | The constructors of an index datatype have index fields.
idxConsOf :: IdxDecl sig d -> Lookup sig d (MkDecl [] cs) -> IdxCons sig cs
idxConsOf (MkIdxDecl l' ic) l = case lookupUnique l l' of
    Refl -> ic
