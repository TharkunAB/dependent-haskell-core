{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | The substitution lemma for the judgments of the second kernel.

See Note [Substitution derivations].
-}
module DHCore.Dep.Subst (
    IsNat (..),
    Thick (..),
    thickOf (..),
    SubstAt (..),
    Hit (..),
    hitOf (..),
    LookupSub (..),
    lookupSubst (..),
    under (..),
    reflectKind (..),
    reflectTyped (..),
    kindSubst (..),
    coSubst (..),
    reflSubst (..),
    tySubst (..),
) where

import DHCore.Arith (Le (..), thickEq)
import DHCore.Dep.Context
import DHCore.Dep.Lemmas
import DHCore.Dep.Meta (reflectEq, substAltTy)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Weaken
import DHCore.Type (thick)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Substitution derivations]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
@SubstAt sig c g g' sTy sCo sE h@ says that a substitution at position @c@
takes the context @g@ to @g'@, with the replacements @sTy@, @sCo@ and @sE@
of Note [Substitution with three replacements] in "DHCore.Dep.Syntax". The
entry at position @c@ of @g@ becomes @h@ in @g'@, and each level holds the
derivation of the replacement for @h@ ('hitOf'). The base cases hold the
derivation that the caller gives; 'SS' moves the substitution under one more
entry and holds the weakened derivation ('under').

The lemmas take the cutoff, the contexts and the replacements as retained
arguments, because the commutation lemmas recurse on them. 'lookupSubst'
matches on a 'SubstAt' and gets the inner cutoff and type replacement of
'SS' from its fields 'IsNat' and 'IsTy': these values cannot be computed
back from the shifted outer values. (A retained field of a GADT constructor
must occur directly in the result type, so the fields are retained copies.
A retained copy of a context in the form of 'IsTy' is not possible
(repros/RetainedNestedList.hs). Thus each level holds its weakened
derivation, and 'lookupSubst' does not weaken.)
-}

-- | A retained copy of an erased number.
type IsNat :: Nat -> Type
data IsNat n where
    IsNat :: foreach (m :: Nat) -> IsNat m

-- | @Thick c x y@: @thick c x = Just y@.
type Thick :: Nat -> Nat -> Nat -> Type
data Thick c x y where
    ThZ :: Thick Zero (Succ y) y
    ThS0 :: Thick (Succ c) Zero Zero
    ThSS :: Thick c x y -> Thick (Succ c) (Succ x) (Succ y)

-- | The equation of a 'Thick' derivation.
thickOf :: Thick c x y -> thick c x :~: Just y
thickOf ThZ = Refl
thickOf ThS0 = Refl
thickOf (ThSS p) = case thickOf p of
    Refl -> Refl

-- | The derivation of the replacement for the substituted entry.
type Hit :: Sig -> List Entry -> Ty -> Co -> Expr -> Entry -> Type
data Hit sig g s co e en where
    HitType :: HasKind sig g s k -> Hit sig g s co e (EType k)
    HitTerm :: HasType sig g e a -> Hit sig g s co e (ETerm a)
    HitRet :: Reflect sig g e s d -> Hit sig g s co e (ERet (TCon d []))
    HitCoer :: CoHas sig g co t1 t2 -> Hit sig g s co e (ECoer t1 t2)

-- | A substitution at position @c@. See Note [Substitution derivations].
type SubstAt :: Sig -> Nat -> List Entry -> List Entry -> Ty -> Co -> Expr -> Entry -> Type
data SubstAt sig c g g' sTy sCo sE h where
    SZType ::
        IsTy s ->
        HasKind sig g s k ->
        SubstAt sig Zero (EType k : g) g s (CoRefl (TCon Zero [])) (EVar Zero) (EType k)
    SZTerm ::
        IsTy a ->
        HasType sig g s a ->
        SubstAt sig Zero (ETerm a : g) g (TCon Zero []) (CoRefl (TCon Zero [])) s (ETerm a)
    SZRet ::
        IsTy i ->
        Reflect sig g s i d ->
        SubstAt sig Zero (ERet (TCon d []) : g) g i (CoRefl (TCon Zero [])) s (ERet (TCon d []))
    SZCoer ::
        IsTy t1 ->
        IsTy t2 ->
        CoHas sig g co t1 t2 ->
        SubstAt sig Zero (ECoer t1 t2 : g) g (TCon Zero []) co (EVar Zero) (ECoer t1 t2)
    SS ::
        IsNat c ->
        IsTy sTy ->
        Hit sig (substEntry c sTy b : g') (shiftTy Zero sTy) (shiftCo Zero sCo) (shiftE Zero sE) (shiftEntry Zero h) ->
        SubstAt sig c g g' sTy sCo sE h ->
        SubstAt
            sig
            (Succ c)
            (b : g)
            (substEntry c sTy b : g')
            (shiftTy Zero sTy)
            (shiftCo Zero sCo)
            (shiftE Zero sE)
            (shiftEntry Zero h)

-- | The derivation of the replacement at the level of a substitution.
hitOf :: SubstAt sig c g g' sTy sCo sE h -> Hit sig g' sTy sCo sE h
hitOf (SZType _ k) = HitType k
hitOf (SZTerm _ d) = HitTerm d
hitOf (SZRet _ r) = HitRet r
hitOf (SZCoer _ _ k) = HitCoer k
hitOf (SS _ _ hit _) = hit

-- | A lookup under a substitution: the substituted variable, or another one.
type LookupSub :: Nat -> Ty -> Entry -> List Entry -> Nat -> Entry -> Type
data LookupSub c sTy h g' x en where
    LSHit :: h :~: substEntry c sTy en -> LookupSub c sTy h g' c en
    LSMiss :: Thick c x y -> LookupEntry g' y (substEntry c sTy en) -> LookupSub c sTy h g' x en

-- | Weakening for the derivation of a replacement.
hitWk ::
    forall b co en.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (g :: List Entry) (s :: Ty) (e :: Expr) ->
    Hit sig g s co e en ->
    Hit sig (b : g) (shiftTy Zero s) (shiftCo Zero co) (shiftE Zero e) (shiftEntry Zero en)
hitWk sig ws g s e hit = case hit of
    HitType k -> HitType (kindWk g s InsZ k)
    HitTerm d -> HitTerm (tyWk sig ws Zero g e InsZ d)
    HitRet r -> HitRet (reflWk g InsZ r)
    HitCoer k -> HitCoer (coWk g InsZ k)

-- | Move a substitution under one more entry.
under ::
    forall b g sCo h.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (c :: Nat) (g' :: List Entry) (sTy :: Ty) (sE :: Expr) ->
    SubstAt sig c g g' sTy sCo sE h ->
    SubstAt
        sig
        (Succ c)
        (b : g)
        (substEntry c sTy b : g')
        (shiftTy Zero sTy)
        (shiftCo Zero sCo)
        (shiftE Zero sE)
        (shiftEntry Zero h)
under sig ws c g' sTy sE sub = SS (IsNat c) (IsTy sTy) (hitWk sig ws g' sTy sE (hitOf sub)) sub

{- | A lookup in the context of a substitution. See Note [Substitution
derivations].
-}
lookupSubst ::
    forall sig c g' sTy sCo sE h x en.
    foreach (g :: List Entry) ->
    SubstAt sig c g g' sTy sCo sE h ->
    LookupEntry g x en ->
    LookupSub c sTy h g' x en
lookupSubst g sub l = case sub of
    SZType (IsTy s) _ -> case l of
        EHere -> LSHit Refl
        EThere l' -> case g of
            _ : g0 -> case entryAt g0 l' of
                IsEntry en0 -> case substShiftEntry Zero s en0 of
                    Refl -> LSMiss ThZ l'
            [] -> case l of {}
    SZTerm (IsTy a) _ -> case l of
        EHere -> case substShiftTy Zero (TCon Zero []) a of
            Refl -> LSHit Refl
        EThere l' -> case g of
            _ : g0 -> case entryAt g0 l' of
                IsEntry en0 -> case substShiftEntry Zero (TCon Zero []) en0 of
                    Refl -> LSMiss ThZ l'
            [] -> case l of {}
    SZRet (IsTy i) _ -> case l of
        EHere -> LSHit Refl
        EThere l' -> case g of
            _ : g0 -> case entryAt g0 l' of
                IsEntry en0 -> case substShiftEntry Zero i en0 of
                    Refl -> LSMiss ThZ l'
            [] -> case l of {}
    SZCoer (IsTy t1) (IsTy t2) _ -> case l of
        EHere -> case substShiftTy Zero (TCon Zero []) t1 of
            Refl -> case substShiftTy Zero (TCon Zero []) t2 of
                Refl -> LSHit Refl
        EThere l' -> case g of
            _ : g0 -> case entryAt g0 l' of
                IsEntry en0 -> case substShiftEntry Zero (TCon Zero []) en0 of
                    Refl -> LSMiss ThZ l'
            [] -> case l of {}
    SS (IsNat c0) (IsTy sTy0) _ sub' -> case g of
        b : g0 -> case l of
            EHere -> case shiftSubstEntry Zero c0 LeZero sTy0 b of
                Refl -> LSMiss ThS0 EHere
            EThere l' -> case entryAt g0 l' of
                IsEntry en0 -> case shiftSubstEntry Zero c0 LeZero sTy0 en0 of
                    Refl -> case lookupSubst g0 sub' l' of
                        LSMiss th l'' -> LSMiss (ThSS th) (EThere l'')
                        LSHit Refl -> LSHit Refl
        [] -> case l of {}

{- | The variable cases of the substitution lemmas. The variable is erased:
the Given @x ~ c@ of a hit then relates an erased variable to the retained
cutoff (repros/RetainedGivenCongruence.hs).
-}
kindVarT ::
    forall x k sig c g' sTy sCo sE h.
    foreach (c :: Nat) (g :: List Entry) ->
    SubstAt sig c g g' sTy sCo sE h ->
    LookupEntry g x (EType k) ->
    HasKind sig g' (substTy c sTy (TVar x)) k
kindVarT c g sub l = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> KVarT l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitType k -> k

-- | See 'kindVarT'.
kindVarR ::
    forall x d sig c g' sTy sCo sE h.
    foreach (c :: Nat) (g :: List Entry) ->
    SubstAt sig c g g' sTy sCo sE h ->
    LookupEntry g x (ERet (TCon d [])) ->
    HasKind sig g' (substTy c sTy (TVar x)) (KIdx d)
kindVarR c g sub l = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> KVarR l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitRet r -> reflectKind r

-- | See 'kindVarT'.
tyVar ::
    forall x a sig c g' sTy sCo sE h.
    foreach (c :: Nat) (g :: List Entry) ->
    SubstAt sig c g g' sTy sCo sE h ->
    LookupEntry g x (ETerm a) ->
    HasType sig g' (substE c sTy sCo sE (EVar x)) (substTy c sTy a)
tyVar c g sub l = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> TyVar l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitTerm d -> d

-- | See 'kindVarT'.
tyVarR ::
    forall x a sig c g' sTy sCo sE h.
    foreach (c :: Nat) (g :: List Entry) ->
    SubstAt sig c g g' sTy sCo sE h ->
    LookupEntry g x (ERet a) ->
    HasType sig g' (substE c sTy sCo sE (EVar x)) (substTy c sTy a)
tyVarR c g sub l = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> TyVarR l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitRet r -> reflectTyped r

-- | The index form of an index term is well kinded.
reflectKind :: Reflect sig g e i d -> HasKind sig g i (KIdx d)
reflectKind (RVar l) = KVarR l
reflectKind (RCon l lc rs) = KPro l lc (reflectsKind rs)

-- | 'reflectKind' on the fields of a constructor.
reflectsKind :: Reflects sig g es is fs -> KFields sig g is fs
reflectsKind RNil = KFieldsNil
reflectsKind (RCons r rs) = KFieldsCons (reflectKind r) (reflectsKind rs)

-- | An index term is well typed.
reflectTyped :: Reflect sig g e i d -> HasType sig g e (TCon d [])
reflectTyped (RVar l) = TyVarR l
reflectTyped (RCon l lc rs) = TyCon l lc KArgsNil (reflectsTyped rs)

-- | 'reflectTyped' on the fields of a constructor.
reflectsTyped :: Reflects sig g es is fs -> ArgsOk sig g es (substParamsList [] fs)
reflectsTyped RNil = ArgsNil
reflectsTyped (RCons r rs) = ArgsCons (reflectTyped r) (reflectsTyped rs)

-- | A substitution moves into a list lookup in range.
nthSubst :: forall c s ts ctx x en. SameLen ts ctx -> LookupEntry ctx x en -> substTy c s (nthTy ts x) :~: nthTy (substTys c s ts) x
nthSubst (SLCons _) EHere = Refl
nthSubst (SLCons sl) (EThere l) = nthSubst @c @s sl l
nthSubst SLNil l = case l of {}

-- | A substitution moves into the instantiation of a well-kinded field type.
substParamsTy ::
    forall sig ctx f k.
    foreach (c :: Nat) (s :: Ty) (ts :: List Ty) ->
    SameLen ts ctx ->
    HasKind sig ctx f k ->
    substTy c s (substParams ts f) :~: substParams (substTys c s ts) f
substParamsTy c s _ sl (KVarT l) = nthSubst @c @s sl l
substParamsTy c s _ sl (KVarR l) = nthSubst @c @s sl l
substParamsTy c s ts sl (KArr ka kb) = case substParamsTy c s ts sl ka of
    Refl -> case substParamsTy c s ts sl kb of
        Refl -> Refl
substParamsTy c s ts sl (KAll _ kb) = case shiftSubstTys Zero c LeZero s ts of
    Refl -> case substParamsTy (Succ c) (shiftTy Zero s) (TVar Zero : shiftTys Zero ts) (SLCons (sameLenShift @Zero sl)) kb of
        Refl -> Refl
substParamsTy c s ts sl (KPi _ kb) = case shiftSubstTys Zero c LeZero s ts of
    Refl -> case substParamsTy (Succ c) (shiftTy Zero s) (TVar Zero : shiftTys Zero ts) (SLCons (sameLenShift @Zero sl)) kb of
        Refl -> Refl
substParamsTy c s ts sl (KCoArr k1 k2 kb) = case substParamsTy c s ts sl k1 of
    Refl -> case substParamsTy c s ts sl k2 of
        Refl -> case shiftSubstTys Zero c LeZero s ts of
            Refl -> case substParamsTy (Succ c) (shiftTy Zero s) (TVar Zero : shiftTys Zero ts) (SLCons (sameLenShift @Zero sl)) kb of
                Refl -> Refl
substParamsTy c s ts sl (KCon _ ka) = case substParamsArgs c s ts sl ka of
    Refl -> Refl
substParamsTy c s ts sl (KPro _ _ kf) = case substParamsKFields c s ts sl kf of
    Refl -> Refl

-- | 'substParamsTy' on the arguments of a datatype.
substParamsArgs ::
    forall sig ctx us ks.
    foreach (c :: Nat) (s :: Ty) (ts :: List Ty) ->
    SameLen ts ctx ->
    KArgs sig ctx us ks ->
    substTys c s (substParamsList ts us) :~: substParamsList (substTys c s ts) us
substParamsArgs _ _ _ _ KArgsNil = Refl
substParamsArgs c s ts sl (KArgsCons k ka) = case substParamsTy c s ts sl k of
    Refl -> case substParamsArgs c s ts sl ka of
        Refl -> Refl

-- | 'substParamsTy' on the index terms of a promoted constructor.
substParamsKFields ::
    forall sig ctx us fs.
    foreach (c :: Nat) (s :: Ty) (ts :: List Ty) ->
    SameLen ts ctx ->
    KFields sig ctx us fs ->
    substTys c s (substParamsList ts us) :~: substParamsList (substTys c s ts) us
substParamsKFields _ _ _ _ KFieldsNil = Refl
substParamsKFields c s ts sl (KFieldsCons k kf) = case substParamsTy c s ts sl k of
    Refl -> case substParamsKFields c s ts sl kf of
        Refl -> Refl

-- | 'substParamsTy' on the field types of a constructor.
substParamsFields ::
    forall sig ctx fs.
    foreach (c :: Nat) (s :: Ty) (ts :: List Ty) ->
    SameLen ts ctx ->
    WfFields sig ctx fs ->
    substTys c s (substParamsList ts fs) :~: substParamsList (substTys c s ts) fs
substParamsFields _ _ _ _ WfFieldsNil = Refl
substParamsFields c s ts sl (WfFieldsCons k wf) = case substParamsTy c s ts sl k of
    Refl -> case substParamsFields c s ts sl wf of
        Refl -> Refl

-- | A substitution moves into a function type with many arguments.
arrowsSubstFields ::
    forall c s r ts sig ctx fs.
    WfFields sig ctx fs ->
    substTy c s (arrows (substParamsList ts fs) r) :~: arrows (substTys c s (substParamsList ts fs)) (substTy c s r)
arrowsSubstFields WfFieldsNil = Refl
arrowsSubstFields (WfFieldsCons _ wf) = case arrowsSubstFields @c @s @r @ts wf of
    Refl -> Refl

-- | Substitution for kinding.
kindSubst ::
    forall sCo h k.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (sTy :: Ty) (sE :: Expr) (t :: Ty) ->
    SubstAt sig c g g' sTy sCo sE h ->
    HasKind sig g t k ->
    HasKind sig g' (substTy c sTy t) k
kindSubst _ _ c g _ _ _ (TVar _) sub (KVarT l) = kindVarT c g sub l
kindSubst _ _ c g _ _ _ (TVar _) sub (KVarR l) = kindVarR c g sub l
kindSubst sig ws c g g' sTy sE (TArr a b) sub (KArr ka kb) =
    KArr (kindSubst sig ws c g g' sTy sE a sub ka) (kindSubst sig ws c g g' sTy sE b sub kb)
kindSubst sig ws c g g' sTy sE (TAll k b) sub (KAll wk kb) =
    KAll
        wk
        ( kindSubst
            sig
            ws
            (Succ c)
            (EType k : g)
            (EType k : g')
            (shiftTy Zero sTy)
            (shiftE Zero sE)
            b
            (under sig ws c g' sTy sE sub)
            kb
        )
kindSubst sig ws c g g' sTy sE (TPi (TCon d []) b) sub (KPi idx kb) =
    KPi
        idx
        ( kindSubst
            sig
            ws
            (Succ c)
            (ERet (TCon d []) : g)
            (ERet (TCon d []) : g')
            (shiftTy Zero sTy)
            (shiftE Zero sE)
            b
            (under sig ws c g' sTy sE sub)
            kb
        )
kindSubst _ _ _ _ _ _ _ (TPi (TCon _ (_ : _)) _) _ k = case k of {}
kindSubst _ _ _ _ _ _ _ (TPi (TVar _) _) _ k = case k of {}
kindSubst _ _ _ _ _ _ _ (TPi (TArr _ _) _) _ k = case k of {}
kindSubst _ _ _ _ _ _ _ (TPi (TAll _ _) _) _ k = case k of {}
kindSubst _ _ _ _ _ _ _ (TPi (TPi _ _) _) _ k = case k of {}
kindSubst _ _ _ _ _ _ _ (TPi (TCoArr _ _ _) _) _ k = case k of {}
kindSubst _ _ _ _ _ _ _ (TPi (TPro _ _ _) _) _ k = case k of {}
kindSubst sig ws c g g' sTy sE (TCoArr t1 t2 b) sub (KCoArr k1 k2 kb) =
    KCoArr
        (kindSubst sig ws c g g' sTy sE t1 sub k1)
        (kindSubst sig ws c g g' sTy sE t2 sub k2)
        ( kindSubst
            sig
            ws
            (Succ c)
            (ECoer t1 t2 : g)
            (ECoer (substTy c sTy t1) (substTy c sTy t2) : g')
            (shiftTy Zero sTy)
            (shiftE Zero sE)
            b
            (under sig ws c g' sTy sE sub)
            kb
        )
kindSubst sig ws c g g' sTy sE (TCon _ ts) sub (KCon l ka) = KCon l (kargsSubst sig ws c g g' sTy sE ts sub ka)
kindSubst sig ws c g g' sTy sE (TPro _ _ ts) sub (KPro l lc kf) = KPro l lc (kfieldsSubst sig ws c g g' sTy sE ts sub kf)

-- | 'kindSubst' on the arguments of a datatype.
kargsSubst ::
    forall sCo h ks.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (sTy :: Ty) (sE :: Expr) (ts :: List Ty) ->
    SubstAt sig c g g' sTy sCo sE h ->
    KArgs sig g ts ks ->
    KArgs sig g' (substTys c sTy ts) ks
kargsSubst _ _ _ _ _ _ _ [] _ KArgsNil = KArgsNil
kargsSubst sig ws c g g' sTy sE (t : ts) sub (KArgsCons k ka) =
    KArgsCons (kindSubst sig ws c g g' sTy sE t sub k) (kargsSubst sig ws c g g' sTy sE ts sub ka)

-- | 'kindSubst' on the index terms of a promoted constructor.
kfieldsSubst ::
    forall sCo h fs.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (sTy :: Ty) (sE :: Expr) (ts :: List Ty) ->
    SubstAt sig c g g' sTy sCo sE h ->
    KFields sig g ts fs ->
    KFields sig g' (substTys c sTy ts) fs
kfieldsSubst _ _ _ _ _ _ _ [] _ KFieldsNil = KFieldsNil
kfieldsSubst sig ws c g g' sTy sE (t : ts) sub (KFieldsCons k kf) =
    KFieldsCons (kindSubst sig ws c g g' sTy sE t sub k) (kfieldsSubst sig ws c g g' sTy sE ts sub kf)

-- | Substitution for coercions.
coSubst ::
    forall g' sTy sCo sE h co t1 t2 sig.
    foreach (c :: Nat) (g :: List Entry) ->
    SubstAt sig c g g' sTy sCo sE h ->
    CoHas sig g co t1 t2 ->
    CoHas sig g' (substCo c sTy sCo co) (substTy c sTy t1) (substTy c sTy t2)
coSubst _ _ _ CRefl = CRefl
coSubst c g sub (CSym k) = CSym (coSubst c g sub k)
coSubst c g sub (CTrans k1 k2) = CTrans (coSubst c g sub k1) (coSubst c g sub k2)
coSubst c g sub (CVar l) = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> CVar l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitCoer k -> k
coSubst c g sub (CCon ks) = CCon (coArgsSubst c g sub ks)
coSubst c g sub (CPro ks) = CPro (coArgsSubst c g sub ks)

-- | 'coSubst' on each coercion of a list.
coArgsSubst ::
    forall g' sTy sCo sE h kos ts1 ts2 sig.
    foreach (c :: Nat) (g :: List Entry) ->
    SubstAt sig c g g' sTy sCo sE h ->
    CoArgs sig g kos ts1 ts2 ->
    CoArgs sig g' (substCos c sTy sCo kos) (substTys c sTy ts1) (substTys c sTy ts2)
coArgsSubst _ _ _ CoArgsNil = CoArgsNil
coArgsSubst c g sub (CoArgsCons k ks) = CoArgsCons (coSubst c g sub k) (coArgsSubst c g sub ks)

-- | Substitution for index terms.
reflSubst ::
    forall g' sTy sCo sE h e i d sig.
    foreach (c :: Nat) (g :: List Entry) ->
    SubstAt sig c g g' sTy sCo sE h ->
    Reflect sig g e i d ->
    Reflect sig g' (substE c sTy sCo sE e) (substTy c sTy i) d
reflSubst c g sub (RVar l) = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> RVar l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitRet r -> r
reflSubst c g sub (RCon l lc rs) = RCon l lc (reflsSubst c g sub rs)

-- | 'reflSubst' on each expression of a list.
reflsSubst ::
    forall g' sTy sCo sE h es is fs sig.
    foreach (c :: Nat) (g :: List Entry) ->
    SubstAt sig c g g' sTy sCo sE h ->
    Reflects sig g es is fs ->
    Reflects sig g' (substEs c sTy sCo sE es) (substTys c sTy is) fs
reflsSubst _ _ _ RNil = RNil
reflsSubst c g sub (RCons r rs) = RCons (reflSubst c g sub r) (reflsSubst c g sub rs)

-- | Substitution for typing.
tySubst ::
    forall sCo h r.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (sTy :: Ty) (sE :: Expr) (e :: Expr) ->
    SubstAt sig c g g' sTy sCo sE h ->
    HasType sig g e r ->
    HasType sig g' (substE c sTy sCo sE e) (substTy c sTy r)
tySubst _ _ c g _ _ _ (EVar _) sub (TyVar l) = tyVar c g sub l
tySubst _ _ c g _ _ _ (EVar _) sub (TyVarR l) = tyVarR c g sub l
tySubst sig ws c g g' sTy sE (ELam a body) sub (TyLam ka db) = case typeOfD sig (ETerm a : g) body db of
    IsTy b -> case substSubstTy Zero c LeZero sTy (TCon Zero []) b of
        Refl ->
            TyLam
                (kindSubst sig ws c g g' sTy sE a sub ka)
                ( tySubst
                    sig
                    ws
                    (Succ c)
                    (ETerm a : g)
                    (ETerm (substTy c sTy a) : g')
                    (shiftTy Zero sTy)
                    (shiftE Zero sE)
                    body
                    (under sig ws c g' sTy sE sub)
                    db
                )
tySubst sig ws c g g' sTy sE (ELamR (TCon d []) body) sub (TyLamR idx db) =
    TyLamR
        idx
        ( tySubst
            sig
            ws
            (Succ c)
            (ERet (TCon d []) : g)
            (ERet (TCon d []) : g')
            (shiftTy Zero sTy)
            (shiftE Zero sE)
            body
            (under sig ws c g' sTy sE sub)
            db
        )
tySubst _ _ _ _ _ _ _ (ELamR (TCon _ (_ : _)) _) _ der = case der of {}
tySubst _ _ _ _ _ _ _ (ELamR (TVar _) _) _ der = case der of {}
tySubst _ _ _ _ _ _ _ (ELamR (TArr _ _) _) _ der = case der of {}
tySubst _ _ _ _ _ _ _ (ELamR (TAll _ _) _) _ der = case der of {}
tySubst _ _ _ _ _ _ _ (ELamR (TPi _ _) _) _ der = case der of {}
tySubst _ _ _ _ _ _ _ (ELamR (TCoArr _ _ _) _) _ der = case der of {}
tySubst _ _ _ _ _ _ _ (ELamR (TPro _ _ _) _) _ der = case der of {}
tySubst sig ws c g g' sTy sE (EApp f e) sub (TyApp df de) =
    TyApp (tySubst sig ws c g g' sTy sE f sub df) (tySubst sig ws c g g' sTy sE e sub de)
tySubst sig ws c g g' sTy sE (EApp f e) sub (TyAppR df re) = case piBody (typeOfD sig g f df) of
    IsTy b -> case reflectEq re of
        Refl -> case substSubstTy Zero c LeZero sTy (reflect e) b of
            Refl -> TyAppR (tySubst sig ws c g g' sTy sE f sub df) (reflSubst c g sub re)
tySubst sig ws c g g' sTy sE (ETLam k body) sub (TyTLam wk db) =
    TyTLam
        wk
        ( tySubst
            sig
            ws
            (Succ c)
            (EType k : g)
            (EType k : g')
            (shiftTy Zero sTy)
            (shiftE Zero sE)
            body
            (under sig ws c g' sTy sE sub)
            db
        )
tySubst sig ws c g g' sTy sE (ETApp e t) sub (TyTApp de kt) = case allBody (typeOfD sig g e de) of
    IsTy b -> case substSubstTy Zero c LeZero sTy t b of
        Refl -> TyTApp (tySubst sig ws c g g' sTy sE e sub de) (kindSubst sig ws c g g' sTy sE t sub kt)
tySubst sig ws c g g' sTy sE (ECoLam t1 t2 body) sub (TyCoLam k1 k2 db) =
    TyCoLam
        (kindSubst sig ws c g g' sTy sE t1 sub k1)
        (kindSubst sig ws c g g' sTy sE t2 sub k2)
        ( tySubst
            sig
            ws
            (Succ c)
            (ECoer t1 t2 : g)
            (ECoer (substTy c sTy t1) (substTy c sTy t2) : g')
            (shiftTy Zero sTy)
            (shiftE Zero sE)
            body
            (under sig ws c g' sTy sE sub)
            db
        )
tySubst sig ws c g g' sTy sE (ECoApp f _) sub (TyCoApp df dco) = case coArrBody (typeOfD sig g f df) of
    IsTy b -> case substSubstTy Zero c LeZero sTy (TCon Zero []) b of
        Refl -> TyCoApp (tySubst sig ws c g g' sTy sE f sub df) (coSubst c g sub dco)
tySubst sig ws c g g' sTy sE (ECast e co) sub (TyCast de dco kt) = case coEnds g co dco of
    IsTy2 _ t2 ->
        TyCast
            (tySubst sig ws c g g' sTy sE e sub de)
            (coSubst c g sub dco)
            (kindSubst sig ws c g g' sTy sE t2 sub kt)
tySubst sig ws c g g' sTy sE (ECon _ _ ts es) sub (TyCon l lc ka args) =
    case substParamsFields c sTy ts (kargsSameLen ka) (wfConAt (wfDeclAt ws l) lc) of
        Refl -> TyCon l lc (kargsSubst sig ws c g g' sTy sE ts sub ka) (argsSubst sig ws c g g' sTy sE es sub args)
tySubst sig ws c g g' sTy sE (ECase e r alts) sub (TyCase de l ka kr ok) = case conArgs (typeOfD sig g e de) of
    IsTys ts ->
        TyCase
            (tySubst sig ws c g g' sTy sE e sub de)
            l
            (kargsSubst sig ws c g g' sTy sE ts sub ka)
            (kindSubst sig ws c g g' sTy sE r sub kr)
            (altsSubst sig ws c g g' sTy sE alts ts r sub (wfDeclAt ws l) (kargsSameLen ka) ok)
tySubst sig ws c g g' sTy sE (ECaseR e r alts) sub (TyCaseR re idx l kr ok) = case reflectEq re of
    Refl ->
        TyCaseR
            (reflSubst c g sub re)
            idx
            l
            (kindSubst sig ws c g g' sTy sE r sub kr)
            (altsRSubst sig ws c g g' sTy sE alts (reflect e) r sub (idxConsOf idx l) ok)
tySubst sig ws c g g' sTy sE (ELet a e b) sub (TyLet ka de db) = case typeOfD sig (ETerm a : g) b db of
    IsTy r -> case substSubstTy Zero c LeZero sTy (TCon Zero []) r of
        Refl ->
            TyLet
                (kindSubst sig ws c g g' sTy sE a sub ka)
                (tySubst sig ws c g g' sTy sE e sub de)
                ( tySubst
                    sig
                    ws
                    (Succ c)
                    (ETerm a : g)
                    (ETerm (substTy c sTy a) : g')
                    (shiftTy Zero sTy)
                    (shiftE Zero sE)
                    b
                    (under sig ws c g' sTy sE sub)
                    db
                )
tySubst sig ws c g g' sTy sE (EFix a e) sub (TyFix ka de) = case shiftSubstTy Zero c LeZero sTy a of
    Refl ->
        TyFix
            (kindSubst sig ws c g g' sTy sE a sub ka)
            ( tySubst
                sig
                ws
                (Succ c)
                (ETerm a : g)
                (ETerm (substTy c sTy a) : g')
                (shiftTy Zero sTy)
                (shiftE Zero sE)
                e
                (under sig ws c g' sTy sE sub)
                de
            )

-- | 'tySubst' on the arguments of a constructor.
argsSubst ::
    forall sCo h ts.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (sTy :: Ty) (sE :: Expr) (es :: List Expr) ->
    SubstAt sig c g g' sTy sCo sE h ->
    ArgsOk sig g es ts ->
    ArgsOk sig g' (substEs c sTy sCo sE es) (substTys c sTy ts)
argsSubst _ _ _ _ _ _ _ [] _ ArgsNil = ArgsNil
argsSubst sig ws c g g' sTy sE (e : es) sub (ArgsCons d ds) =
    ArgsCons (tySubst sig ws c g g' sTy sE e sub d) (argsSubst sig ws c g g' sTy sE es sub ds)

-- | 'tySubst' on the alternatives of an ordinary match.
altsSubst ::
    forall sCo h cs ctx.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (sTy :: Ty) (sE :: Expr) ->
    foreach (alts :: List Expr) (ts :: List Ty) (r :: Ty) ->
    SubstAt sig c g g' sTy sCo sE h ->
    WfCons sig ctx cs ->
    SameLen ts ctx ->
    AltsOk sig g alts cs ts r ->
    AltsOk sig g' (substEs c sTy sCo sE alts) cs (substTys c sTy ts) (substTy c sTy r)
altsSubst _ _ _ _ _ _ _ [] _ _ _ _ _ AltsNil = AltsNil
altsSubst sig ws c g g' sTy sE (alt : alts) ts r sub (WfConsCons wf wc) sl (AltsCons d ds) =
    case arrowsSubstFields @c @sTy @r @ts wf of
        Refl -> case substParamsFields c sTy ts sl wf of
            Refl ->
                AltsCons
                    (tySubst sig ws c g g' sTy sE alt sub d)
                    (altsSubst sig ws c g g' sTy sE alts ts r sub wc sl ds)
altsSubst _ _ _ _ _ _ _ (_ : _) _ _ _ WfConsNil _ ok = case ok of {}

-- | 'tySubst' on the alternatives of a retained match.
altsRSubst ::
    forall sCo h cs d j.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (sTy :: Ty) (sE :: Expr) ->
    foreach (alts :: List Expr) (i :: Ty) (r :: Ty) ->
    SubstAt sig c g g' sTy sCo sE h ->
    IdxCons sig cs ->
    AltsROk sig g alts cs i d j r ->
    AltsROk sig g' (substEs c sTy sCo sE alts) cs (substTy c sTy i) d j (substTy c sTy r)
altsRSubst _ _ _ _ _ _ _ [] _ _ _ _ AltsRNil = AltsRNil
altsRSubst sig ws c g g' sTy sE (alt : alts) i r sub (IdxConsCons fs ic) (AltsRCons d ds) =
    case substAltTy @d @j c sTy fs i r [] of
        Refl ->
            AltsRCons
                (tySubst sig ws c g g' sTy sE alt sub d)
                (altsRSubst sig ws c g g' sTy sE alts i r sub ic ds)
altsRSubst _ _ _ _ _ _ _ (_ : _) _ _ _ IdxConsNil ok = case ok of {}
