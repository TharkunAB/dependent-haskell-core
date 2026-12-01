{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | The substitution lemma for the judgments of the second kernel.

See Note [Substitution derivations].
-}
module DHCore.Dep.Subst (
    Thick (..),
    thickOf (..),
    Hit (..),
    SubstAt (..),
    hitOf (..),
    LookupSub (..),
    lookupSubst (..),
    under (..),
    kindSubst (..),
    coSubst (..),
    rcoSubst (..),
    rcoArgsSubst (..),
    tySubst (..),
) where

import DHCore.Arith (Le (..), thickEq)
import DHCore.Dep.Context
import DHCore.Dep.Ends (pushEsOrd (..), pushEsOrdR (..))
import DHCore.Dep.Fresh (freshShiftedRepl, freshSubstTy)
import DHCore.Dep.Lemmas
import DHCore.Dep.Meta (kindedCanon, reflectKind, substAltTy, substGAltTy, substTysSnoc, typedCanon, unreflectTyping)
import DHCore.Dep.Rel (relWk, relWkCo, relWkKind)
import DHCore.Dep.Sig (envTys (..), fieldsOfUnique, slotOrder (..))
import DHCore.Dep.StepLemmas (shiftCohRepl, shiftUnreflect, stepSubst, substAppendTys, substCall, substCanonTm, substCohRepl, substEnvTys, substParamsListU, substParamsU, substPushEsOrd, substPushEsOrdR, substReflect, substUnreflect)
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
Every substitution of the kernel is coherent: its replacements are
@cohRepl k0 e0@ (Note [Coherent replacements] in "DHCore.Dep.Syntax"). So
the lemmas take the coercion @k0@ and the expression @e0@, and the lemmas on
'reflect' and 'Step' under substitution apply.

@SubstAt sig c g g' k0 e0 h@ says that the substitution at position @c@
takes the context @g@ to @g'@. The entry at position @c@ of @g@ becomes @h@
in @g'@, and each level holds the derivation of the replacement for @h@
('Hit'), with retained copies of the replacements. 'SZ' holds the
derivation that the caller gives; 'SS' moves the substitution under one more
entry and holds the weakened derivation ('under').

'lookupSubst' matches on a 'SubstAt' and gets the inner cutoff from the
field 'IsNat' and the inner replacements from the 'Hit': these values cannot
be computed back from the shifted outer values. Under a binder, the shifted
replacements @cohRepl (shiftCo Zero k0) (shiftE Zero e0)@ are the shift of
the coherent replacements ('shiftCohRepl').
-}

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

{- | The derivation of the replacement for the substituted entry, with
retained copies of the replacements.
-}
type Hit :: Sig -> List Entry -> Co -> Expr -> Entry -> Type
data Hit sig g k0 e0 en where
    HitType :: IsTy t -> HasKind sig g t k -> Hit sig g (CoRefl (TCon Zero [])) (unreflect t) (EType k)
    HitTerm :: IsExpr e -> HasType sig g e a -> Hit sig g (CoRefl (TCon Zero [])) e (ETerm a)
    HitRet :: IsExpr e -> HasType sig g e a -> Hit sig g (CoRefl (TCon Zero [])) e (ERet a)
    HitCoer :: IsCo k -> CoHas sig g k t1 t2 -> Hit sig g k (ETy (TCon Zero [])) (ECoer t1 t2)
    {- | A relevant type variable (Note [Relevance in types] in
    "DHCore.Dep.Typing"): the type, and the typing of its canonical
    expression.
    -}
    HitTypeR ::
        IsTy t ->
        HasKind sig g t (KIdx d) ->
        HasType sig g (unreflect t) (TCon d []) ->
        Hit sig g (CoRefl (TCon Zero [])) (unreflect t) (ETypeR d)

-- | Retained copies of the replacements of a substitution.
type IsKE :: Co -> Expr -> Type
data IsKE k0 e0 where
    IsKE :: foreach (k :: Co) (e :: Expr) -> IsKE k e

-- | The replacements of a 'Hit', as retained values.
hitKE :: Hit sig g k0 e0 en -> IsKE k0 e0
hitKE (HitType (IsTy t) _) = IsKE (CoRefl (TCon Zero [])) (unreflect t)
hitKE (HitTerm (IsExpr e) _) = IsKE (CoRefl (TCon Zero [])) e
hitKE (HitRet (IsExpr e) _) = IsKE (CoRefl (TCon Zero [])) e
hitKE (HitCoer (IsCo k) _) = IsKE k (ETy (TCon Zero []))
hitKE (HitTypeR (IsTy t) _ _) = IsKE (CoRefl (TCon Zero [])) (unreflect t)

{- | The replacement of a 'Hit' is the canonical expression of its type form
(the premise of 'stepSubst').
-}
hitCanon :: foreach (sig :: Sig) -> Hit sig g k0 e0 en -> unreflect (reflect e0) :~: e0
hitCanon _ (HitType (IsTy t) k) = case kindedCanon t k of
    Refl -> Refl
hitCanon sig (HitTerm (IsExpr e) d) = typedCanon sig e d
hitCanon sig (HitRet (IsExpr e) d) = typedCanon sig e d
hitCanon _ (HitCoer _ _) = Refl
hitCanon _ (HitTypeR (IsTy t) k _) = case kindedCanon t k of
    Refl -> Refl

{- | The 'Hit' of a substitution in @Rel(Γ)@. See Note [Relevance in types] in
"DHCore.Dep.Typing".
-}
relHit :: foreach (en :: Entry) (g :: List Entry) -> Hit sig g k0 e0 en -> Hit sig (relCtx g) k0 e0 (relEntry en)
relHit (EType KType) g (HitType it k) = HitType it (relWkKind g k)
relHit (EType (KIdx _)) g (HitType (IsTy t) k) = HitTypeR (IsTy t) (relWkKind g k) (unreflectTyping g t k)
relHit (ETerm _) g (HitTerm ie d) = HitTerm ie (relWk g d)
relHit (ERet _) g (HitRet ie d) = HitRet ie (relWk g d)
relHit (ECoer _ _) g (HitCoer ic d) = HitCoer ic (relWkCo g d)
relHit (ETypeR _) g (HitTypeR it k d) = HitTypeR it (relWkKind g k) (relWk g d)

-- | A substitution at position @c@. See Note [Substitution derivations].
type SubstAt :: Sig -> Nat -> List Entry -> List Entry -> Co -> Expr -> Entry -> Type
data SubstAt sig c g g' k0 e0 h where
    SZ :: IsEntry h -> Hit sig g k0 e0 h -> SubstAt sig Zero (h : g) g k0 e0 h
    SS ::
        IsNat c ->
        Hit sig (substEntry c (cohRepl k0 e0) b : g') (shiftCo Zero k0) (shiftE Zero e0) (shiftEntry Zero h) ->
        SubstAt sig c g g' k0 e0 h ->
        SubstAt
            sig
            (Succ c)
            (b : g)
            (substEntry c (cohRepl k0 e0) b : g')
            (shiftCo Zero k0)
            (shiftE Zero e0)
            (shiftEntry Zero h)

-- | The substituted entry of a substitution, as a retained value.
subEntry :: SubstAt sig c g g' k0 e0 h -> IsEntry h
subEntry (SZ ie _) = ie
subEntry (SS _ _ sub) = case subEntry sub of
    IsEntry h -> IsEntry (shiftEntry Zero h)

{- | A substitution in @Rel(Γ)@: the same replacements, with the 'Hit' of
each level in @Rel(Γ)@ ('relHit'). See Note [Relevance in types] in
"DHCore.Dep.Typing".
-}
relSub ::
    foreach (g :: List Entry) (g' :: List Entry) ->
    SubstAt sig c g g' k0 e0 h ->
    SubstAt sig c (relCtx g) (relCtx g') k0 e0 (relEntry h)
relSub g g' sub = case sub of
    SZ (IsEntry h) hit -> SZ (IsEntry (relEntry h)) (relHit h g' hit)
    SS (IsNat c0) hit sub' -> case g of
        b : g0 -> case g' of
            b' : g0' -> case subEntry sub' of
                IsEntry h -> case hitKE (hitOf sub') of
                    IsKE k e -> case relSubstEntry c0 (cohRepl k e) b of
                        Refl -> case relShiftEntry @Zero h of
                            Refl -> SS (IsNat c0) (relHit (shiftEntry Zero h) (b' : g0') hit) (relSub g0 g0' sub')

-- | The derivation of the replacement at the level of a substitution.
hitOf :: SubstAt sig c g g' k0 e0 h -> Hit sig g' k0 e0 h
hitOf (SZ _ hit) = hit
hitOf (SS _ hit _) = hit

-- | A lookup under a substitution: the substituted variable, or another one.
type LookupSub :: Nat -> Repl -> Entry -> List Entry -> Nat -> Entry -> Type
data LookupSub c s h g' x en where
    LSHit :: h :~: substEntry c s en -> LookupSub c s h g' c en
    LSMiss :: Thick c x y -> LookupEntry g' y (substEntry c s en) -> LookupSub c s h g' x en

-- | Weakening for the derivation of a replacement.
hitWk ::
    forall b en k0 e0.
    foreach (sig :: Sig) (g :: List Entry) ->
    Hit sig g k0 e0 en ->
    Hit sig (b : g) (shiftCo Zero k0) (shiftE Zero e0) (shiftEntry Zero en)
hitWk sig g hit = case hit of
    HitType (IsTy t) k -> case shiftUnreflect Zero t of
        Refl -> HitType (IsTy (shiftTy Zero t)) (kindWk sig Zero g t InsZ k)
    HitTerm (IsExpr e) d -> HitTerm (IsExpr (shiftE Zero e)) (tyWk sig Zero g e InsZ d)
    HitRet (IsExpr e) d -> HitRet (IsExpr (shiftE Zero e)) (tyWk sig Zero g e InsZ d)
    HitCoer (IsCo k) d -> HitCoer (IsCo (shiftCo Zero k)) (coWk sig Zero g k InsZ d)
    HitTypeR (IsTy t) k d -> case shiftUnreflect Zero t of
        Refl -> HitTypeR (IsTy (shiftTy Zero t)) (kindWk sig Zero g t InsZ k) (tyWk sig Zero g (unreflect t) InsZ d)

-- | Move a substitution under one more entry.
under ::
    forall b g h k0 e0.
    foreach (sig :: Sig) (c :: Nat) (g' :: List Entry) ->
    SubstAt sig c g g' k0 e0 h ->
    SubstAt
        sig
        (Succ c)
        (b : g)
        (substEntry c (cohRepl k0 e0) b : g')
        (shiftCo Zero k0)
        (shiftE Zero e0)
        (shiftEntry Zero h)
under sig c g' sub = SS (IsNat c) (hitWk sig g' (hitOf sub)) sub

{- | A lookup in the context of a substitution. See Note [Substitution
derivations].
-}
lookupSubst ::
    forall sig c g' k0 e0 h x en.
    foreach (g :: List Entry) ->
    SubstAt sig c g g' k0 e0 h ->
    LookupEntry g x en ->
    LookupSub c (cohRepl k0 e0) h g' x en
lookupSubst g sub l = case sub of
    SZ (IsEntry h) hit -> case hitKE hit of
        IsKE k e -> case l of
            EHere -> case substShiftEntry Zero (cohRepl k e) h of
                Refl -> LSHit Refl
            EThere l' -> case g of
                _ : g0 -> case entryAt g0 l' of
                    IsEntry en0 -> case substShiftEntry Zero (cohRepl k e) en0 of
                        Refl -> LSMiss ThZ l'
                [] -> case l of {}
    SS (IsNat c0) _ sub' -> case hitKE (hitOf sub') of
        IsKE k e -> case shiftCohRepl Zero k e of
            Refl -> case g of
                b : g0 -> case l of
                    EHere -> case shiftSubstEntry Zero c0 LeZero (cohRepl k e) b of
                        Refl -> LSMiss ThS0 EHere
                    EThere l' -> case entryAt g0 l' of
                        IsEntry en0 -> case shiftSubstEntry Zero c0 LeZero (cohRepl k e) en0 of
                            Refl -> case lookupSubst g0 sub' l' of
                                LSMiss th l'' -> LSMiss (ThSS th) (EThere l'')
                                LSHit Refl -> LSHit Refl
                [] -> case l of {}

{- | The variable cases of the substitution lemmas. The variable is erased:
the Given @x ~ c@ of a hit relates an erased variable to the retained
cutoff (repros/RetainedGivenCongruence.hs), so 'thickEq' gives the equation.
-}
kindVarT ::
    forall x k sig c g' k0 e0 h.
    foreach (c :: Nat) (g :: List Entry) ->
    SubstAt sig c g g' k0 e0 h ->
    LookupEntry g x (EType k) ->
    HasKind sig g' (substTy c (cohRepl k0 e0) (TVar x)) k
kindVarT c g sub l = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> KVarT l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitType (IsTy t) k -> case kindedCanon t k of
                Refl -> k

-- | See 'kindVarT'.
kindVarTR ::
    forall x d sig c g' k0 e0 h.
    foreach (c :: Nat) (g :: List Entry) ->
    SubstAt sig c g g' k0 e0 h ->
    LookupEntry g x (ETypeR d) ->
    HasKind sig g' (substTy c (cohRepl k0 e0) (TVar x)) (KIdx d)
kindVarTR c g sub l = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> KVarTR l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitTypeR (IsTy t) k _ -> case kindedCanon t k of
                Refl -> k

-- | See 'kindVarT'.
tyVarTR ::
    forall x d sig c g' k0 e0 h.
    foreach (c :: Nat) (g :: List Entry) ->
    SubstAt sig c g g' k0 e0 h ->
    LookupEntry g x (ETypeR d) ->
    HasType sig g' (substE c (cohRepl k0 e0) (EVar x)) (TCon d [])
tyVarTR c g sub l = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> TyVarTR l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitTypeR _ _ d -> d

-- | See 'kindVarT'.
kindVarR ::
    forall x d c g k0 e0 h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) ->
    SubstAt sig c g g' k0 e0 h ->
    LookupEntry g x (ERet (TCon d [])) ->
    IdxDecl sig d ->
    HasKind sig g' (substTy c (cohRepl k0 e0) (TVar x)) (KIdx d)
kindVarR sig c g g' sub l idx = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> KVarR l' idx
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitRet (IsExpr e) de -> reflectKind @d sig g' e de idx

-- | See 'kindVarT'.
kindVarO ::
    forall x d c g k0 e0 h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) ->
    SubstAt sig c g g' k0 e0 h ->
    LookupEntry g x (ETerm (TCon d [])) ->
    IdxDecl sig d ->
    HasKind sig g' (substTy c (cohRepl k0 e0) (TVar x)) (KIdx d)
kindVarO sig c g g' sub l idx = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> KVarO l' idx
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitTerm (IsExpr e) de -> reflectKind @d sig g' e de idx

-- | See 'kindVarT'.
tyVar ::
    forall x a sig c g' k0 e0 h.
    foreach (c :: Nat) (g :: List Entry) ->
    SubstAt sig c g g' k0 e0 h ->
    LookupEntry g x (ETerm a) ->
    HasType sig g' (substE c (cohRepl k0 e0) (EVar x)) (substTy c (cohRepl k0 e0) a)
tyVar c g sub l = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> TyVar l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitTerm _ d -> d

-- | See 'kindVarT'.
tyVarR ::
    forall x a sig c g' k0 e0 h.
    foreach (c :: Nat) (g :: List Entry) ->
    SubstAt sig c g g' k0 e0 h ->
    LookupEntry g x (ERet a) ->
    HasType sig g' (substE c (cohRepl k0 e0) (EVar x)) (substTy c (cohRepl k0 e0) a)
tyVarR c g sub l = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> TyVarR l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitRet _ d -> d

-- | See 'kindVarT'.
coVar ::
    forall x t1 t2 sig c g' k0 e0 h.
    foreach (c :: Nat) (g :: List Entry) ->
    SubstAt sig c g g' k0 e0 h ->
    LookupEntry g x (ECoer t1 t2) ->
    CoHas sig g' (substCo c (cohRepl k0 e0) (CoVar x)) (substTy c (cohRepl k0 e0) t1) (substTy c (cohRepl k0 e0) t2)
coVar c g sub l = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> CVar l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitCoer _ k -> k

-- | A lookup moves into a list of types under a substitution.
lookupSubstTy :: foreach (c :: Nat) (s :: Repl) -> Lookup ts k t -> Lookup (substTys c s ts) k (substTy c s t)
lookupSubstTy _ _ Here = Here
lookupSubstTy c s (There l) = There (lookupSubstTy c s l)

-- | Substitution for kinding.
kindSubst ::
    forall h k.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) (t :: Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    HasKind sig g t k ->
    HasKind sig g' (substTy c (cohRepl k0 e0) t) k
kindSubst _ c g _ _ _ (TVar _) sub (KVarT l) = kindVarT c g sub l
kindSubst _ c g _ _ _ (TVar _) sub (KVarTR l) = kindVarTR c g sub l
kindSubst sig c g g' _ _ (TVar _) sub (KVarR l idx) = kindVarR sig c g g' sub l idx
kindSubst sig c g g' _ _ (TVar _) sub (KVarO l idx) = kindVarO sig c g g' sub l idx
kindSubst sig c g g' k0 e0 (TArr a b) sub (KArr ka kb) =
    KArr (kindSubst sig c g g' k0 e0 a sub ka) (kindSubst sig c g g' k0 e0 b sub kb)
kindSubst sig c g g' k0 e0 (TAll k b) sub (KAll wk kb) = case shiftCohRepl Zero k0 e0 of
    Refl ->
        KAll
            wk
            ( kindSubst
                sig
                (Succ c)
                (EType k : g)
                (EType k : g')
                (shiftCo Zero k0)
                (shiftE Zero e0)
                b
                (under sig c g' sub)
                kb
            )
kindSubst sig c g g' k0 e0 (TPi a b) sub (KPi ka kb) = case shiftCohRepl Zero k0 e0 of
    Refl ->
        KPi
            (kindSubst sig c g g' k0 e0 a sub ka)
            ( kindSubst
                sig
                (Succ c)
                (ERet a : g)
                (ERet (substTy c (cohRepl k0 e0) a) : g')
                (shiftCo Zero k0)
                (shiftE Zero e0)
                b
                (under sig c g' sub)
                kb
            )
kindSubst sig c g g' k0 e0 (TCoArr t1 t2 b) sub (KCoArr k1 k2 kb) = case shiftCohRepl Zero k0 e0 of
    Refl ->
        KCoArr
            (kindSubst sig c g g' k0 e0 t1 sub k1)
            (kindSubst sig c g g' k0 e0 t2 sub k2)
            ( kindSubst
                sig
                (Succ c)
                (ECoer t1 t2 : g)
                (ECoer (substTy c (cohRepl k0 e0) t1) (substTy c (cohRepl k0 e0) t2) : g')
                (shiftCo Zero k0)
                (shiftE Zero e0)
                b
                (under sig c g' sub)
                kb
            )
kindSubst sig c g g' k0 e0 (TCon _ ts) sub (KCon l ka) = KCon l (kargsSubst sig c g g' k0 e0 ts sub ka)
kindSubst sig c g g' k0 e0 (TCon _ ts) sub (KNew l ka) = KNew l (kargsSubst sig c g g' k0 e0 ts sub ka)
kindSubst sig c g g' k0 e0 (TPro _ _ ts) sub (KPro l lc fo kf) = KPro l lc fo (kfieldsSubst sig c g g' k0 e0 ts sub kf)
kindSubst sig c g g' k0 e0 (TTm e) sub (KTm de idx eq) = KTm (tySubst sig c (relCtx g) (relCtx g') k0 e0 e (relSub g g' sub) de) idx (substCanonTm c k0 e0 e eq)

-- | 'kindSubst' on the arguments of a datatype.
kargsSubst ::
    forall h ks.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) (ts :: List Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    KArgs sig g ts ks ->
    KArgs sig g' (substTys c (cohRepl k0 e0) ts) ks
kargsSubst _ _ _ _ _ _ [] _ KArgsNil = KArgsNil
kargsSubst sig c g g' k0 e0 (t : ts) sub (KArgsCons k ka) =
    KArgsCons (kindSubst sig c g g' k0 e0 t sub k) (kargsSubst sig c g g' k0 e0 ts sub ka)

-- | 'kindSubst' on the index terms of a promoted constructor.
kfieldsSubst ::
    forall h fs.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) (ts :: List Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    KFields sig g ts fs ->
    KFields sig g' (substTys c (cohRepl k0 e0) ts) fs
kfieldsSubst _ _ _ _ _ _ [] _ KFieldsNil = KFieldsNil
kfieldsSubst sig c g g' k0 e0 (t : ts) sub (KFieldsCons k kf) =
    KFieldsCons (kindSubst sig c g g' k0 e0 t sub k) (kfieldsSubst sig c g g' k0 e0 ts sub kf)

-- | Substitution for coercions.
coSubst ::
    forall h t1 t2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) (co :: Co) ->
    SubstAt sig c g g' k0 e0 h ->
    CoHas sig g co t1 t2 ->
    CoHas sig g' (substCo c (cohRepl k0 e0) co) (substTy c (cohRepl k0 e0) t1) (substTy c (cohRepl k0 e0) t2)
coSubst _ _ _ _ _ _ (CoRefl _) _ CRefl = CRefl
coSubst sig c g g' k0 e0 (CoSym co) sub (CSym k) = CSym (coSubst sig c g g' k0 e0 co sub k)
coSubst sig c g g' k0 e0 (CoTrans co1 co2) sub (CTrans k1 k2) =
    CTrans (coSubst sig c g g' k0 e0 co1 sub k1) (coSubst sig c g g' k0 e0 co2 sub k2)
coSubst _ c g _ _ _ (CoVar _) sub (CVar l) = coVar c g sub l
coSubst sig c g g' k0 e0 (CoCon _ kos) sub (CCon ks) = CCon (coArgsSubst sig c g g' k0 e0 kos sub ks)
coSubst sig c g g' k0 e0 (CoPro _ _ kos) sub (CPro ks) = CPro (coArgsSubst sig c g g' k0 e0 kos sub ks)
coSubst sig c g g' k0 e0 (CoStep e e') sub (CStep st de') = case substReflect c k0 e0 e' of
    Refl -> CStep (stepSubst sig c k0 e0 (hitCanon sig (hitOf sub)) e st) (tySubst sig c (relCtx g) (relCtx g') k0 e0 e' (relSub g g' sub) de')
coSubst sig c g g' k0 e0 (CoNth _ co) sub (CNthCon k l1 l2) =
    CNthCon (coSubst sig c g g' k0 e0 co sub k) (lookupSubstTy c (cohRepl k0 e0) l1) (lookupSubstTy c (cohRepl k0 e0) l2)
coSubst sig c g g' k0 e0 (CoNth _ co) sub (CNthPro k l1 l2) =
    CNthPro (coSubst sig c g g' k0 e0 co sub k) (lookupSubstTy c (cohRepl k0 e0) l1) (lookupSubstTy c (cohRepl k0 e0) l2)
coSubst sig c g g' k0 e0 (CoCall f kos) sub (CCall ks) = case coEndsArgs sig g kos ks of
    IsTys2 ts1 ts2 Refl Refl -> case substCall c k0 e0 (hitCanon sig (hitOf sub)) f ts1 of
        Refl -> case substCall c k0 e0 (hitCanon sig (hitOf sub)) f ts2 of
            Refl -> CCall (coArgsSubst sig c g g' k0 e0 kos sub ks)
coSubst sig c g g' k0 e0 (CoField j _ xs kos es co) sub (CField k ld lc lf fo ok) = case coEnds sig g co k of
    IsTy2 u1 u2 -> case conArgs (IsTy u1) of
        IsTys ts1 Refl -> case conArgs (IsTy u2) of
            IsTys ts2 Refl -> case fieldVal sig ld lc lf of
                IsTy f -> case lookupVal sig ld of
                    Got decl Refl -> case decl of
                        MkDecl _ cs' -> case lookupVal cs' lc of
                            Got con Refl -> case con of
                                MkCon slots -> case substParamsU c (cohRepl k0 e0) (appendTys ts1 (envTys slots xs es)) f of
                                    Refl -> case substParamsU c (cohRepl k0 e0) (appendTys ts2 (envTys slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es))) f of
                                        Refl -> case substAppendTys c (cohRepl k0 e0) ts1 (envTys slots xs es) of
                                            Refl -> case substAppendTys c (cohRepl k0 e0) ts2 (envTys slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es)) of
                                                Refl -> case substEnvTys c k0 e0 slots xs es of
                                                    Refl -> case substPushEsOrd c (cohRepl k0 e0) (slotOrder slots) j co xs Zero kos es kos es of
                                                        Refl -> case substEnvTys c k0 e0 slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es) of
                                                            Refl -> CField (coSubst sig c g g' k0 e0 co sub k) ld lc lf fo (slotsOkSubst sig c g g' k0 e0 slots xs kos es ts1 sub ok)
coSubst sig c g g' k0 e0 (CoFieldR j _ xs kos es rco) sub (CFieldR r ld lc eqs fo ok k1 k2) = case rcoEnds sig g rco r of
    IsTy2 u1 u2 -> case conArgs (IsTy u1) of
        IsTys ts1 Refl -> case conArgs (IsTy u2) of
            IsTys ts2 Refl -> case fieldVal sig ld lc (eqSlotLookup eqs) of
                IsTy f -> case lookupVal sig ld of
                    Got decl Refl -> case decl of
                        MkDecl _ cs' -> case lookupVal cs' lc of
                            Got con Refl -> case con of
                                MkCon slots -> case substParamsU c (cohRepl k0 e0) (appendTys ts1 (envTys slots xs es)) f of
                                    Refl -> case substParamsU c (cohRepl k0 e0) (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))) f of
                                        Refl -> case substAppendTys c (cohRepl k0 e0) ts1 (envTys slots xs es) of
                                            Refl -> case substAppendTys c (cohRepl k0 e0) ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)) of
                                                Refl -> case substEnvTys c k0 e0 slots xs es of
                                                    Refl -> case substPushEsOrdR c (cohRepl k0 e0) (slotOrder slots) j rco xs Zero kos es kos es of
                                                        Refl -> case substEnvTys c k0 e0 slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es) of
                                                            Refl ->
                                                                CFieldR
                                                                    (rcoSubst sig c g g' k0 e0 rco sub r)
                                                                    ld
                                                                    lc
                                                                    eqs
                                                                    fo
                                                                    (slotsOkSubst sig c g g' k0 e0 slots xs kos es ts1 sub ok)
                                                                    (kindSubst sig c g g' k0 e0 (substParams (appendTys ts1 (envTys slots xs es)) f) sub k1)
                                                                    (kindSubst sig c g g' k0 e0 (substParams (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))) f) sub k2)
coSubst sig c g g' k0 e0 (CoCoArrL rco) sub (CCoArrL r k1 k2) = case rcoEnds sig g rco r of
    IsTy2 u1 u2 -> case coArrL (IsTy u1) of
        IsTy t1 -> case coArrL (IsTy u2) of
            IsTy t2 ->
                CCoArrL
                    (rcoSubst sig c g g' k0 e0 rco sub r)
                    (kindSubst sig c g g' k0 e0 t1 sub k1)
                    (kindSubst sig c g g' k0 e0 t2 sub k2)
coSubst sig c g g' k0 e0 (CoCoArrR rco) sub (CCoArrR r k1 k2) = case rcoEnds sig g rco r of
    IsTy2 u1 u2 -> case coArrR (IsTy u1) of
        IsTy t1 -> case coArrR (IsTy u2) of
            IsTy t2 ->
                CCoArrR
                    (rcoSubst sig c g g' k0 e0 rco sub r)
                    (kindSubst sig c g g' k0 e0 t1 sub k1)
                    (kindSubst sig c g g' k0 e0 t2 sub k2)

-- | 'coSubst' on each coercion of a list.
coArgsSubst ::
    forall h ts1 ts2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) (kos :: List Co) ->
    SubstAt sig c g g' k0 e0 h ->
    CoArgs sig g kos ts1 ts2 ->
    CoArgs sig g' (substCos c (cohRepl k0 e0) kos) (substTys c (cohRepl k0 e0) ts1) (substTys c (cohRepl k0 e0) ts2)
coArgsSubst _ _ _ _ _ _ [] _ CoArgsNil = CoArgsNil
coArgsSubst sig c g g' k0 e0 (co : kos) sub (CoArgsCons k ks) =
    CoArgsCons (coSubst sig c g g' k0 e0 co sub k) (coArgsSubst sig c g g' k0 e0 kos sub ks)

-- | Substitution for representational coercions.
rcoSubst ::
    forall h t1 t2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) (rco :: RCo) ->
    SubstAt sig c g g' k0 e0 h ->
    RCoHas sig g rco t1 t2 ->
    RCoHas sig g' (substRCo c (cohRepl k0 e0) rco) (substTy c (cohRepl k0 e0) t1) (substTy c (cohRepl k0 e0) t2)
rcoSubst _ _ _ _ _ _ (RCoRefl _) _ RCRefl = RCRefl
rcoSubst sig c g g' k0 e0 (RCoSym r) sub (RCSym d) = RCSym (rcoSubst sig c g g' k0 e0 r sub d)
rcoSubst sig c g g' k0 e0 (RCoTrans r1 r2) sub (RCTrans d1 d2) =
    RCTrans (rcoSubst sig c g g' k0 e0 r1 sub d1) (rcoSubst sig c g g' k0 e0 r2 sub d2)
rcoSubst sig c g g' k0 e0 (RCoSub co) sub (RCSub d) = RCSub (coSubst sig c g g' k0 e0 co sub d)
rcoSubst sig c g g' k0 e0 (RCoNew _ ts) sub (RCNew ld ka) = case lookupVal sig ld of
    Got decl Refl -> case decl of
        MkNewDecl _ rep -> case substParamsU c (cohRepl k0 e0) ts rep of
            Refl -> RCNew ld (kargsSubst sig c g g' k0 e0 ts sub ka)
rcoSubst sig c g g' k0 e0 (RCoArr r1 r2) sub (RCArr d1 d2) =
    RCArr (rcoSubst sig c g g' k0 e0 r1 sub d1) (rcoSubst sig c g g' k0 e0 r2 sub d2)
rcoSubst sig c g g' k0 e0 (RCoAll k r) sub (RCAll wk d) = case shiftCohRepl Zero k0 e0 of
    Refl ->
        RCAll
            wk
            ( rcoSubst
                sig
                (Succ c)
                (EType k : g)
                (EType k : g')
                (shiftCo Zero k0)
                (shiftE Zero e0)
                r
                (under sig c g' sub)
                d
            )
rcoSubst sig c g g' k0 e0 (RCoPi a r) sub (RCPi ka d) = case shiftCohRepl Zero k0 e0 of
    Refl ->
        RCPi
            (kindSubst sig c g g' k0 e0 a sub ka)
            ( rcoSubst
                sig
                (Succ c)
                (ERet a : g)
                (ERet (substTy c (cohRepl k0 e0) a) : g')
                (shiftCo Zero k0)
                (shiftE Zero e0)
                r
                (under sig c g' sub)
                d
            )
rcoSubst sig c g g' k0 e0 (RCoCon _ rargs) sub (RCCon rsig lr drs) =
    RCCon rsig lr (rcoArgsSubst sig c g g' k0 e0 rargs sub drs)
rcoSubst sig c g g' k0 e0 (RCoDom r) sub (RCDom d) = RCDom (rcoSubst sig c g g' k0 e0 r sub d)
rcoSubst sig c g g' k0 e0 (RCoCod r) sub (RCCod d) = RCCod (rcoSubst sig c g g' k0 e0 r sub d)
rcoSubst sig c g g' k0 e0 (RCoInst r t) sub (RCInst d kt) = case rcoEnds sig g r d of
    IsTy2 u1 u2 -> case allBody (IsTy u1) of
        IsTy b1 -> case allBody (IsTy u2) of
            IsTy b2 -> case substSubstTy Zero c LeZero (cohRepl k0 e0) (typeRepl t) b1 of
                Refl -> case substSubstTy Zero c LeZero (cohRepl k0 e0) (typeRepl t) b2 of
                    Refl -> case substCohRepl c k0 e0 (CoRefl (TCon Zero [])) (unreflect t) of
                        Refl -> case substUnreflect c k0 e0 t (hitCanon sig (hitOf sub)) of
                            Refl -> RCInst (rcoSubst sig c g g' k0 e0 r sub d) (kindSubst sig c g g' k0 e0 t sub kt)
rcoSubst sig c g g' k0 e0 (RCoPiDom r) sub (RCPiDom d) = RCPiDom (rcoSubst sig c g g' k0 e0 r sub d)
rcoSubst sig c g g' k0 e0 (RCoInstR r e) sub (RCInstR d de) = case rcoEnds sig g r d of
    IsTy2 u1 u2 -> case piBody (IsTy u1) of
        IsTy b1 -> case piBody (IsTy u2) of
            IsTy b2 -> case substSubstTy Zero c LeZero (cohRepl k0 e0) (termRepl (ECastR e (RCoSym (RCoPiDom r)))) b1 of
                Refl -> case substSubstTy Zero c LeZero (cohRepl k0 e0) (termRepl e) b2 of
                    Refl -> case substCohRepl c k0 e0 (CoRefl (TCon Zero [])) (ECastR e (RCoSym (RCoPiDom r))) of
                        Refl -> case substCohRepl c k0 e0 (CoRefl (TCon Zero [])) e of
                            Refl -> RCInstR (rcoSubst sig c g g' k0 e0 r sub d) (tySubst sig c g g' k0 e0 e sub de)
rcoSubst sig c g g' k0 e0 (RCoCoInst r co) sub (RCCoInst d dco) = case rcoEnds sig g r d of
    IsTy2 u1 u2 -> case coArrBody (IsTy u1) of
        IsTy b1 -> case coArrBody (IsTy u2) of
            IsTy b2 -> case substSubstTy Zero c LeZero (cohRepl k0 e0) (coerRepl (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r))))) b1 of
                Refl -> case substSubstTy Zero c LeZero (cohRepl k0 e0) (coerRepl co) b2 of
                    Refl -> RCCoInst (rcoSubst sig c g g' k0 e0 r sub d) (coSubst sig c g g' k0 e0 co sub dco)
rcoSubst sig c g g' k0 e0 (RCoField j _ xs kos es r) sub (RCField d ld lc lf fo ok) = case rcoEnds sig g r d of
    IsTy2 u1 u2 -> case conArgs (IsTy u1) of
        IsTys ts1 Refl -> case conArgs (IsTy u2) of
            IsTys ts2 Refl -> case fieldVal sig ld lc lf of
                IsTy f -> case lookupVal sig ld of
                    Got decl Refl -> case decl of
                        MkDecl _ cs' -> case lookupVal cs' lc of
                            Got con Refl -> case con of
                                MkCon slots -> case substParamsU c (cohRepl k0 e0) (appendTys ts1 (envTys slots xs es)) f of
                                    Refl -> case substParamsU c (cohRepl k0 e0) (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j r xs Zero kos es kos es))) f of
                                        Refl -> case substAppendTys c (cohRepl k0 e0) ts1 (envTys slots xs es) of
                                            Refl -> case substAppendTys c (cohRepl k0 e0) ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j r xs Zero kos es kos es)) of
                                                Refl -> case substEnvTys c k0 e0 slots xs es of
                                                    Refl -> case substPushEsOrdR c (cohRepl k0 e0) (slotOrder slots) j r xs Zero kos es kos es of
                                                        Refl -> case substEnvTys c k0 e0 slots xs (pushEsOrdR (slotOrder slots) j r xs Zero kos es kos es) of
                                                            Refl -> RCField (rcoSubst sig c g g' k0 e0 r sub d) ld lc lf fo (slotsOkSubst sig c g g' k0 e0 slots xs kos es ts1 sub ok)

-- | 'rcoSubst' on the role-tagged arguments of 'RCoCon'.
rcoArgsSubst ::
    forall h rs ts1 ts2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) (rargs :: List RArg) ->
    SubstAt sig c g g' k0 e0 h ->
    RCoArgs sig g rargs rs ts1 ts2 ->
    RCoArgs sig g' (substRArgs c (cohRepl k0 e0) rargs) rs (substTys c (cohRepl k0 e0) ts1) (substTys c (cohRepl k0 e0) ts2)
rcoArgsSubst _ _ _ _ _ _ [] _ RCoArgsNil = RCoArgsNil
rcoArgsSubst sig c g g' k0 e0 (RANom co : rargs) sub (RCoArgsNom d rest) =
    RCoArgsNom (coSubst sig c g g' k0 e0 co sub d) (rcoArgsSubst sig c g g' k0 e0 rargs sub rest)
rcoArgsSubst sig c g g' k0 e0 (RARep r : rargs) sub (RCoArgsRep d rest) =
    RCoArgsRep (rcoSubst sig c g g' k0 e0 r sub d) (rcoArgsSubst sig c g g' k0 e0 rargs sub rest)
rcoArgsSubst sig c g g' k0 e0 (RAPhant _ _ : rargs) sub (RCoArgsPhant rest) =
    RCoArgsPhant (rcoArgsSubst sig c g g' k0 e0 rargs sub rest)

-- | Substitution for typing.
tySubst ::
    forall h r.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) (e :: Expr) ->
    SubstAt sig c g g' k0 e0 h ->
    HasType sig g e r ->
    HasType sig g' (substE c (cohRepl k0 e0) e) (substTy c (cohRepl k0 e0) r)
tySubst _ c g _ _ _ (EVar _) sub (TyVar l) = tyVar c g sub l
tySubst _ c g _ _ _ (EVar _) sub (TyVarR l) = tyVarR c g sub l
tySubst _ c g _ _ _ (EVar _) sub (TyVarTR l) = tyVarTR c g sub l
tySubst sig c g g' k0 e0 (ELam a body) sub (TyLam ka db fr) = case typeOfD sig (ETerm a : g) body db of
    IsTy b -> case substSubstTy Zero c LeZero (cohRepl k0 e0) (Repl (TCon Zero []) (CoRefl (TCon Zero [])) (ETy (TCon Zero []))) b of
        Refl -> case shiftCohRepl Zero k0 e0 of
            Refl ->
                TyLam
                    (kindSubst sig c g g' k0 e0 a sub ka)
                    ( tySubst
                        sig
                        (Succ c)
                        (ETerm a : g)
                        (ETerm (substTy c (cohRepl k0 e0) a) : g')
                        (shiftCo Zero k0)
                        (shiftE Zero e0)
                        body
                        (under sig c g' sub)
                        db
                    )
                    (freshSubstTy (Succ c) b LtZero (freshShiftedRepl (cohRepl k0 e0)) fr)
tySubst sig c g g' k0 e0 (ELamR a body) sub (TyLamR ka db) = case shiftCohRepl Zero k0 e0 of
    Refl ->
        TyLamR
            (kindSubst sig c g g' k0 e0 a sub ka)
            ( tySubst
                sig
                (Succ c)
                (ERet a : g)
                (ERet (substTy c (cohRepl k0 e0) a) : g')
                (shiftCo Zero k0)
                (shiftE Zero e0)
                body
                (under sig c g' sub)
                db
            )
tySubst sig c g g' k0 e0 (EApp f e) sub (TyApp df de) =
    TyApp (tySubst sig c g g' k0 e0 f sub df) (tySubst sig c g g' k0 e0 e sub de)
tySubst sig c g g' k0 e0 (EApp f e) sub (TyAppR df de) = case piBody (typeOfD sig g f df) of
    IsTy b -> case substSubstTy Zero c LeZero (cohRepl k0 e0) (termRepl e) b of
        Refl -> case substReflect c k0 e0 e of
            Refl -> TyAppR (tySubst sig c g g' k0 e0 f sub df) (tySubst sig c g g' k0 e0 e sub de)
tySubst sig c g g' k0 e0 (ETLam k body) sub (TyTLam wk db) = case shiftCohRepl Zero k0 e0 of
    Refl ->
        TyTLam
            wk
            ( tySubst
                sig
                (Succ c)
                (EType k : g)
                (EType k : g')
                (shiftCo Zero k0)
                (shiftE Zero e0)
                body
                (under sig c g' sub)
                db
            )
tySubst sig c g g' k0 e0 (ETApp e t) sub (TyTApp de kt) = case allBody (typeOfD sig g e de) of
    IsTy b -> case substSubstTy Zero c LeZero (cohRepl k0 e0) (typeRepl t) b of
        Refl -> case substCohRepl c k0 e0 (CoRefl (TCon Zero [])) (unreflect t) of
            Refl -> case substUnreflect c k0 e0 t (hitCanon sig (hitOf sub)) of
                Refl -> TyTApp (tySubst sig c g g' k0 e0 e sub de) (kindSubst sig c g g' k0 e0 t sub kt)
tySubst sig c g g' k0 e0 (ECoLam t1 t2 body) sub (TyCoLam k1 k2 db) = case shiftCohRepl Zero k0 e0 of
    Refl ->
        TyCoLam
            (kindSubst sig c g g' k0 e0 t1 sub k1)
            (kindSubst sig c g g' k0 e0 t2 sub k2)
            ( tySubst
                sig
                (Succ c)
                (ECoer t1 t2 : g)
                (ECoer (substTy c (cohRepl k0 e0) t1) (substTy c (cohRepl k0 e0) t2) : g')
                (shiftCo Zero k0)
                (shiftE Zero e0)
                body
                (under sig c g' sub)
                db
            )
tySubst sig c g g' k0 e0 (ECoApp f co) sub (TyCoApp df dco) = case coArrBody (typeOfD sig g f df) of
    IsTy b -> case substSubstTy Zero c LeZero (cohRepl k0 e0) (coerRepl co) b of
        Refl -> TyCoApp (tySubst sig c g g' k0 e0 f sub df) (coSubst sig c g g' k0 e0 co sub dco)
tySubst sig c g g' k0 e0 (ECast e co) sub (TyCast de dco kt) = case coEnds sig g co dco of
    IsTy2 _ t2 ->
        TyCast
            (tySubst sig c g g' k0 e0 e sub de)
            (coSubst sig c g g' k0 e0 co sub dco)
            (kindSubst sig c g g' k0 e0 t2 sub kt)
tySubst sig c g g' k0 e0 (ECastR e rco) sub (TyCastR de drco kt) = case rcoEnds sig g rco drco of
    IsTy2 _ t2 ->
        TyCastR
            (tySubst sig c g g' k0 e0 e sub de)
            (rcoSubst sig c g g' k0 e0 rco sub drco)
            (kindSubst sig c g g' k0 e0 t2 sub kt)
tySubst sig c g g' k0 e0 (ECon _ _ ts _ xs kos es) sub (TyCon l lc ka slotsOk) = case consVal sig l of
    Got cs Refl -> case lookupVal cs lc of
        Got con Refl -> case con of
            MkCon slots ->
                TyCon
                    l
                    lc
                    (kargsSubst sig c g g' k0 e0 ts sub ka)
                    (slotsOkSubst sig c g g' k0 e0 slots xs kos es ts sub slotsOk)
tySubst sig c g g' k0 e0 (ECase e r alts) sub (TyCase de l ka kr ok) = case conArgs (typeOfD sig g e de) of
    IsTys ts Refl -> case consVal sig l of
        Got cs Refl ->
            TyCase
                (tySubst sig c g g' k0 e0 e sub de)
                l
                (kargsSubst sig c g g' k0 e0 ts sub ka)
                (kindSubst sig c g g' k0 e0 r sub kr)
                (altsSubst sig c g g' k0 e0 alts cs ts r sub ok)
tySubst sig c g g' k0 e0 (ECaseR i e co r alts) sub (TyCaseR de ki dco idx l kr ok) = case substReflect c k0 e0 e of
    Refl -> case idxConsOf idx l of
        IdxConsOf _ ic ->
            TyCaseR
                (tySubst sig c g g' k0 e0 e sub de)
                (kindSubst sig c g g' k0 e0 i sub ki)
                (coSubst sig c g g' k0 e0 co sub dco)
                idx
                l
                (kindSubst sig c g g' k0 e0 r sub kr)
                (altsRSubst sig c g g' k0 e0 alts i r sub ic ok)
tySubst sig c g g' k0 e0 (ELet a e b) sub (TyLet ka de db fr) = case typeOfD sig (ETerm a : g) b db of
    IsTy r -> case substSubstTy Zero c LeZero (cohRepl k0 e0) (Repl (TCon Zero []) (CoRefl (TCon Zero [])) (ETy (TCon Zero []))) r of
        Refl -> case shiftCohRepl Zero k0 e0 of
            Refl ->
                TyLet
                    (kindSubst sig c g g' k0 e0 a sub ka)
                    (tySubst sig c g g' k0 e0 e sub de)
                    ( tySubst
                        sig
                        (Succ c)
                        (ETerm a : g)
                        (ETerm (substTy c (cohRepl k0 e0) a) : g')
                        (shiftCo Zero k0)
                        (shiftE Zero e0)
                        b
                        (under sig c g' sub)
                        db
                    )
                    (freshSubstTy (Succ c) r LtZero (freshShiftedRepl (cohRepl k0 e0)) fr)
tySubst sig c g g' k0 e0 (EFix a e) sub (TyFix ka de) = case shiftSubstTy Zero c LeZero (cohRepl k0 e0) a of
    Refl -> case shiftCohRepl Zero k0 e0 of
        Refl ->
            TyFix
                (kindSubst sig c g g' k0 e0 a sub ka)
                ( tySubst
                    sig
                    (Succ c)
                    (ETerm a : g)
                    (ETerm (substTy c (cohRepl k0 e0) a) : g')
                    (shiftCo Zero k0)
                    (shiftE Zero e0)
                    e
                    (under sig c g' sub)
                    de
                )
tySubst sig c g g' k0 e0 (EAbsurd r co) sub (TyAbsurd dco ap kr) =
    TyAbsurd (coSubst sig c g g' k0 e0 co sub dco) (apartSubst c (cohRepl k0 e0) ap) (kindSubst sig c g g' k0 e0 r sub kr)
tySubst _ _ _ _ _ _ (ETy _) _ der = case der of {}

-- | 'tySubst' on the arguments of a constructor.
argsSubst ::
    forall h ts.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) (es :: List Expr) ->
    SubstAt sig c g g' k0 e0 h ->
    ArgsOk sig g es ts ->
    ArgsOk sig g' (substEs c (cohRepl k0 e0) es) (substTys c (cohRepl k0 e0) ts)
argsSubst _ _ _ _ _ _ [] _ ArgsNil = ArgsNil
argsSubst sig c g g' k0 e0 (e : es) sub (ArgsCons d ds) =
    ArgsCons (tySubst sig c g g' k0 e0 e sub d) (argsSubst sig c g g' k0 e0 es sub ds)

-- | 'tySubst' on the alternatives of an ordinary match.
altsSubst ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) ->
    foreach (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    AltsOk sig g alts cs ts r ->
    AltsOk sig g' (substEs c (cohRepl k0 e0) alts) cs (substTys c (cohRepl k0 e0) ts) (substTy c (cohRepl k0 e0) r)
altsSubst _ _ _ _ _ _ [] _ _ _ _ AltsNil = AltsNil
altsSubst sig c g g' k0 e0 (alt : alts) (MkCon slots : cs) ts r sub (AltsCons d ds) =
    case substGAltTy c (cohRepl k0 e0) slots ts r of
        Refl -> AltsCons (tySubst sig c g g' k0 e0 alt sub d) (altsSubst sig c g g' k0 e0 alts cs ts r sub ds)
altsSubst _ _ _ _ _ _ (_ : _) [] _ _ _ ok = case ok of {}

-- | 'tySubst' on the alternatives of a retained match.
altsRSubst ::
    forall h cs d j fl.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) ->
    foreach (alts :: List Expr) (i :: Ty) (r :: Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    IdxCons sig fl cs ->
    AltsROk sig g alts cs i d j r ->
    AltsROk sig g' (substEs c (cohRepl k0 e0) alts) cs (substTy c (cohRepl k0 e0) i) d j (substTy c (cohRepl k0 e0) r)
altsRSubst _ _ _ _ _ _ [] _ _ _ _ AltsRNil = AltsRNil
altsRSubst sig c g g' k0 e0 (alt : alts) i r sub (IdxConsCons foI ifs ic) (AltsRCons fo d ds) =
    case fieldsOfUnique foI fo of
        Refl -> case substAltTy @d @j c (cohRepl k0 e0) ifs i r [] of
            Refl -> AltsRCons fo (tySubst sig c g g' k0 e0 alt sub d) (altsRSubst sig c g g' k0 e0 alts i r sub ic ds)
altsRSubst _ _ _ _ _ _ (_ : _) _ _ _ IdxConsNil ok = case ok of {}

-- | Substitution on the arguments of a construction.
slotsOkSubst ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) ->
    foreach (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    SlotsOk sig g slots xs kos es env ->
    SlotsOk sig g' slots (substTys c (cohRepl k0 e0) xs) (substCos c (cohRepl k0 e0) kos) (substEs c (cohRepl k0 e0) es) (substTys c (cohRepl k0 e0) env)
slotsOkSubst _ _ _ _ _ _ [] [] [] [] _ _ SlotsNil = SlotsNil
slotsOkSubst _ _ _ _ _ _ [] (_ : _) _ _ _ _ ok = case ok of {}
slotsOkSubst _ _ _ _ _ _ [] [] (_ : _) _ _ _ ok = case ok of {}
slotsOkSubst _ _ _ _ _ _ [] [] [] (_ : _) _ _ ok = case ok of {}
slotsOkSubst sig c g g' k0 e0 (s0 : slots) xs kos es env sub ok = case s0 of
    SEx k0' -> slotsSubstEx sig c g g' k0 e0 k0' slots xs kos es env sub ok
    SEq (MkEqn l0 rt0) -> slotsSubstEq sig c g g' k0 e0 l0 rt0 slots xs kos es env sub ok
    SField f0 -> slotsSubstField sig c g g' k0 e0 f0 slots xs kos es env sub ok
    SRField f0 -> slotsSubstFieldR sig c g g' k0 e0 f0 slots xs kos es env sub ok

-- | 'slotsOkSubst' at an existential slot.
slotsSubstEx ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) ->
    foreach (k :: Kind) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    SlotsOk sig g (SEx k : slots) xs kos es env ->
    SlotsOk sig g' (SEx k : slots) (substTys c (cohRepl k0 e0) xs) (substCos c (cohRepl k0 e0) kos) (substEs c (cohRepl k0 e0) es) (substTys c (cohRepl k0 e0) env)
slotsSubstEx sig c g g' k0 e0 _ slots (x : xs) kos es env sub (SlotsEx kx rest) =
    case substTysSnoc c (cohRepl k0 e0) env x of
        Refl -> SlotsEx (kindSubst sig c g g' k0 e0 x sub kx) (slotsOkSubst sig c g g' k0 e0 slots xs kos es (snocTy env x) sub rest)

-- | 'slotsOkSubst' at an equation slot.
slotsSubstEq ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) ->
    foreach (l :: Ty) (rt :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    SlotsOk sig g (SEq (MkEqn l rt) : slots) xs kos es env ->
    SlotsOk sig g' (SEq (MkEqn l rt) : slots) (substTys c (cohRepl k0 e0) xs) (substCos c (cohRepl k0 e0) kos) (substEs c (cohRepl k0 e0) es) (substTys c (cohRepl k0 e0) env)
slotsSubstEq sig c g g' k0 e0 l rt slots xs (k : kos) es env sub (SlotsEq dk rest) =
    case substParamsU c (cohRepl k0 e0) env l of
        Refl -> case substParamsU c (cohRepl k0 e0) env rt of
            Refl -> SlotsEq (coSubst sig c g g' k0 e0 k sub dk) (slotsOkSubst sig c g g' k0 e0 slots xs kos es env sub rest)

-- | 'slotsOkSubst' at a field slot.
slotsSubstField ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) ->
    foreach (f :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    SlotsOk sig g (SField f : slots) xs kos es env ->
    SlotsOk sig g' (SField f : slots) (substTys c (cohRepl k0 e0) xs) (substCos c (cohRepl k0 e0) kos) (substEs c (cohRepl k0 e0) es) (substTys c (cohRepl k0 e0) env)
slotsSubstField sig c g g' k0 e0 f slots xs kos (e : es) env sub (SlotsField de rest) =
    case substParamsU c (cohRepl k0 e0) env f of
        Refl -> SlotsField (tySubst sig c g g' k0 e0 e sub de) (slotsOkSubst sig c g g' k0 e0 slots xs kos es env sub rest)

-- | 'slotsOkSubst' at a retained field slot.
slotsSubstFieldR ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: Co) (e0 :: Expr) ->
    foreach (f :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    SlotsOk sig g (SRField f : slots) xs kos es env ->
    SlotsOk sig g' (SRField f : slots) (substTys c (cohRepl k0 e0) xs) (substCos c (cohRepl k0 e0) kos) (substEs c (cohRepl k0 e0) es) (substTys c (cohRepl k0 e0) env)
slotsSubstFieldR sig c g g' k0 e0 _ slots xs kos (e : es) env sub (SlotsFieldR de rest) =
    case substTysSnoc c (cohRepl k0 e0) env (reflect e) of
        Refl -> case substReflect c k0 e0 e of
            Refl -> SlotsFieldR (tySubst sig c g g' k0 e0 e sub de) (slotsOkSubst sig c g g' k0 e0 slots xs kos es (snocTy env (reflect e)) sub rest)

-- | A substitution keeps two types with different heads apart.
apartSubst :: foreach (c :: Nat) (s :: Repl) -> Apart t1 t2 -> Apart (substTy c s t1) (substTy c s t2)
apartSubst _ _ (ApartPro n) = ApartPro n
