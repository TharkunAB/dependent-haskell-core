{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | Lemmas about the judgments of "DHCore.Dep.Typing" that the substitution
and preservation proofs use: the kind of the type form of an expression,
and the types of the alternatives of a retained match.
-}
module DHCore.Dep.Meta (
    reflectKind (..),
    kindedCanon (..),
    unreflectTyping (..),
    typedCanon (..),
    substTysSnoc (..),
    appendNil (..),
    appendSnoc (..),
    substAltTy (..),
    applyAlt (..),
    arrowsSubst (..),
    substGAltTy (..),
    applyArgsTyping (..),
    applyGAlt (..),
) where

import DHCore.Arith (Le (..))
import DHCore.Dep.Context (IdxConsOf (..), idxConsOf, idxFieldsAt, lookupRel)
import DHCore.Dep.Lemmas
import DHCore.Dep.Rel (relWk)
import DHCore.Dep.Sig (galtTy)
import DHCore.Dep.StepLemmas (substParamsListU, substParamsU)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- | The type form of an expression of an index datatype is well kinded. A
constructor tree needs the index evidence of its fields at every depth (Note
[Index datatypes] in "DHCore.Dep.Typing").
-}
reflectKind ::
    forall d.
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    HasType sig g e (TCon d []) ->
    IdxDecl sig d ->
    HasKind sig g (reflect e) (KIdx d)
reflectKind _ _ (EVar _) (TyVar l) idx = KVarO l idx
reflectKind _ _ (EVar _) (TyVarR l) idx = KVarR l idx
reflectKind _ _ (EVar _) (TyVarTR l) _ = KVarTR l
reflectKind sig g (ECon _ _ [] [] [] es) (TyCon ld lc KArgsNil KArgsNil EqArgsNil args) idx = case idxConsOf idx ld of
    IdxConsOf flags ic -> KPro ld lc (reflectsKind sig g es flags (idxFieldsAt ic lc) args)
reflectKind _ g (ECon _ _ (_ : _) _ _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ECon _ _ [] (_ : _) _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ECon _ _ [] [] (_ : _) _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (EAbsurd _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ELam _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ELamR _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (EApp _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ETLam _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ETApp _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ECoLam _ _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ECoApp _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ECast _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ECase _ _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ECaseR _ _ _ _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ELet _ _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (EFix _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ _ (ETy _) de _ = case de of {}

{- | A kinded type is canonical: it is the type form of its canonical
expression. See Note [Type variables in expressions] in "DHCore.Dep.Syntax".
-}
kindedCanon :: foreach (t :: Ty) -> HasKind sig g t k -> reflect (unreflect t) :~: t
kindedCanon (TVar _) _ = Refl
kindedCanon (TPro _ _ ts) (KPro _ _ kfs) = case kindedCanons ts kfs of
    Refl -> Refl
kindedCanon (TTm _) (KTm _ _ eq) = eq
kindedCanon (TArr _ _) _ = Refl
kindedCanon (TAll _ _) _ = Refl
kindedCanon (TPi _ _) _ = Refl
kindedCanon (TCoArr _ _ _) _ = Refl
kindedCanon (TCon _ _) _ = Refl

-- | 'kindedCanon' on the index terms of a promoted constructor.
kindedCanons :: foreach (ts :: List Ty) -> KFields sig g ts fs -> reflects (unreflects ts) :~: ts
kindedCanons [] KFieldsNil = Refl
kindedCanons (t : ts) (KFieldsCons k kfs) = case kindedCanon t k of
    Refl -> case kindedCanons ts kfs of
        Refl -> Refl

{- | The canonical expression of a type of an index kind has the datatype as
its type, in @Rel(Γ)@: a type variable is then relevant. See Note [Relevance
in types] in "DHCore.Dep.Typing".
-}
unreflectTyping :: foreach (g :: List Entry) (t :: Ty) -> HasKind sig g t (KIdx d) -> HasType sig (relCtx g) (unreflect t) (TCon d [])
unreflectTyping g (TVar _) (KVarT l) = TyVarTR (lookupRel g l)
unreflectTyping g (TVar _) (KVarTR l) = TyVarTR (lookupRel g l)
unreflectTyping g (TVar _) (KVarR l _) = TyVarR (lookupRel g l)
unreflectTyping g (TVar _) (KVarO l _) = TyVar (lookupRel g l)
unreflectTyping g (TPro _ _ ts) (KPro ld lc kfs) = TyCon ld lc KArgsNil KArgsNil EqArgsNil (unreflectsTyping g ts kfs)
unreflectTyping _ (TTm _) (KTm de _ _) = de
unreflectTyping _ (TArr _ _) k = case k of {}
unreflectTyping _ (TAll _ _) k = case k of {}
unreflectTyping _ (TPi _ _) k = case k of {}
unreflectTyping _ (TCoArr _ _ _) k = case k of {}
unreflectTyping _ (TCon _ _) k = case k of {}

-- | 'unreflectTyping' on the index terms of a promoted constructor.
unreflectsTyping ::
    foreach (g :: List Entry) (ts :: List Ty) ->
    KFields sig g ts fs ->
    ArgsOk sig (relCtx g) (unreflects ts) (substParamsList [] fs)
unreflectsTyping _ [] KFieldsNil = ArgsNil
unreflectsTyping g (t : ts) (KFieldsCons k ks) = ArgsCons (unreflectTyping g t k) (unreflectsTyping g ts ks)

{- | A typed expression is the canonical expression of its type form: it is
not 'ETy', and neither is a field of a vanilla constructor.
-}
typedCanon :: foreach (e :: Expr) -> HasType sig g e a -> unreflect (reflect e) :~: e
typedCanon (EVar _) _ = Refl
typedCanon (ECon d i ts xs kos es) (TyCon _ _ _ _ _ args) = typedCanonCon d i ts xs kos es args
typedCanon (ELam _ _) _ = Refl
typedCanon (ELamR _ _) _ = Refl
typedCanon (EApp _ _) _ = Refl
typedCanon (ETLam _ _) _ = Refl
typedCanon (ETApp _ _) _ = Refl
typedCanon (ECoLam _ _ _) _ = Refl
typedCanon (ECoApp _ _) _ = Refl
typedCanon (ECast _ _) _ = Refl
typedCanon (ECase _ _ _) _ = Refl
typedCanon (ECaseR _ _ _ _ _) _ = Refl
typedCanon (ELet _ _ _) _ = Refl
typedCanon (EFix _ _) _ = Refl
typedCanon (ETy _) d = case d of {}
typedCanon (EAbsurd _ _) _ = Refl

-- | 'typedCanon' for a constructor.
typedCanonCon ::
    foreach (d :: Nat) (i :: Nat) (ts :: List Ty) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    ArgsOk sig g es fs ->
    unreflect (reflectCon d i ts xs kos es) :~: ECon d i ts xs kos es
typedCanonCon _ _ [] [] [] es args = case typedCanons es args of
    Refl -> Refl
typedCanonCon _ _ (_ : _) _ _ _ _ = Refl
typedCanonCon _ _ [] (_ : _) _ _ _ = Refl
typedCanonCon _ _ [] [] (_ : _) _ _ = Refl

-- | 'typedCanon' on the fields of a constructor.
typedCanons :: foreach (es :: List Expr) -> ArgsOk sig g es fs -> unreflects (reflects es) :~: es
typedCanons [] ArgsNil = Refl
typedCanons (e : es) (ArgsCons d ds) = case typedCanon e d of
    Refl -> case typedCanons es ds of
        Refl -> Refl

-- | 'reflectKind' on the fields of a constructor of an index datatype.
reflectsKind ::
    forall fl fs.
    foreach (sig :: Sig) (g :: List Entry) (es :: List Expr) ->
    IdxFlags sig fl sig fl ->
    IdxFields sig fl fs ->
    ArgsOk sig g es (substParamsList [] fs) ->
    KFields sig g (reflects es) fs
reflectsKind _ _ [] _ IdxFieldsNil ArgsNil = KFieldsNil
reflectsKind sig g (e : es) flags (IdxFieldsCons _ lfl rest) (ArgsCons de ds) =
    KFieldsCons (reflectKind sig g e de (MkIdxDecl flags lfl)) (reflectsKind sig g es flags rest ds)
reflectsKind _ _ [] _ (IdxFieldsCons _ _ _) ds = case ds of {}
reflectsKind _ _ (_ : _) _ IdxFieldsNil ds = case ds of {}

-- | A substitution moves into a list with an added type.
substTysSnoc ::
    foreach (c :: Nat) (s :: Repl) (us :: List Ty) (t :: Ty) ->
    substTys c s (snocTy us t) :~: snocTy (substTys c s us) (substTy c s t)
substTysSnoc _ _ [] _ = Refl
substTysSnoc c s (_ : us) t = case substTysSnoc c s us t of
    Refl -> Refl

-- | The empty list is a right unit of 'appendTys'.
appendNil :: foreach (us :: List Ty) -> appendTys us [] :~: us
appendNil [] = Refl
appendNil (_ : us) = case appendNil us of
    Refl -> Refl

-- | An added type at the end moves to the front of the second list.
appendSnoc ::
    foreach (us :: List Ty) (t :: Ty) (ts :: List Ty) ->
    appendTys (snocTy us t) ts :~: appendTys us (t : ts)
appendSnoc [] _ _ = Refl
appendSnoc (_ : us) t ts = case appendSnoc us t ts of
    Refl -> Refl

{- | A substitution moves into the type of an alternative of a retained
match. The fields are closed (index datatypes), so they do not change.
-}
substAltTy ::
    forall d j sig fl fs.
    foreach (c :: Nat) (s :: Repl) ->
    IdxFields sig fl fs ->
    foreach (i :: Ty) (r :: Ty) (acc :: List Ty) ->
    substTy c s (altTy fs i d j r acc) :~: altTy fs (substTy c s i) d j (substTy c s r) (substTys c s acc)
substAltTy c s IdxFieldsNil _ r _ = case shiftSubstTy Zero c LeZero s r of
    Refl -> Refl
substAltTy c s (IdxFieldsCons _ _ fs) i r acc =
    case substAltTy @d @j
        (Succ c)
        (shiftRepl Zero s)
        fs
        (shiftTy Zero i)
        (shiftTy Zero r)
        (snocTy (shiftTys Zero acc) (TVar Zero)) of
        Refl -> case shiftSubstTy Zero c LeZero s i of
            Refl -> case shiftSubstTy Zero c LeZero s r of
                Refl -> case substTysSnoc (Succ c) (shiftRepl Zero s) (shiftTys Zero acc) (TVar Zero) of
                    Refl -> case shiftSubstTys Zero c LeZero s acc of
                        Refl -> Refl

{- | An alternative of a retained match, applied to the fields of a
constructor, has the type of a function of the refinement coercion. The
retained match step uses this lemma with an empty @acc@.
-}
applyAlt ::
    forall sig g fl fs es.
    IdxFields sig fl fs ->
    foreach (alt :: Expr) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) (acc :: List Ty) ->
    HasType sig g alt (altTy fs i d j r acc) ->
    ArgsOk sig g es (substParamsList [] fs) ->
    foreach (es' :: List Expr) ->
    es :~: es' ->
    HasType sig g (applyArgs alt es) (TCoArr i (TPro d j (appendTys acc (reflects es))) (shiftTy Zero r))
applyAlt IdxFieldsNil _ _ _ _ _ acc dalt ArgsNil _ Refl = case appendNil acc of
    Refl -> dalt
applyAlt (IdxFieldsCons _ _ _) _ _ _ _ _ _ _ (ArgsCons _ _) [] eq = case eq of {}
applyAlt (IdxFieldsCons _ _ fs) alt i d j r acc dalt (ArgsCons de des) (e : es) Refl =
    case substAltTy @d @j
        Zero
        (termRepl e)
        fs
        (shiftTy Zero i)
        (shiftTy Zero r)
        (snocTy (shiftTys Zero acc) (TVar Zero)) of
        Refl -> case substShiftTy Zero (termRepl e) i of
            Refl -> case substShiftTy Zero (termRepl e) r of
                Refl -> case substTysSnoc Zero (termRepl e) (shiftTys Zero acc) (TVar Zero) of
                    Refl -> case substShiftTys Zero (termRepl e) acc of
                        Refl -> case appendSnoc acc (reflect e) (reflects es) of
                            Refl ->
                                applyAlt
                                    fs
                                    (EApp alt e)
                                    i
                                    d
                                    j
                                    r
                                    (snocTy acc (reflect e))
                                    (TyAppR dalt de)
                                    des
                                    es
                                    Refl

-- | A substitution moves into a function type with many arguments.
arrowsSubst :: foreach (c :: Nat) (s :: Repl) (us :: List Ty) (r :: Ty) -> substTy c s (arrows us r) :~: arrows (substTys c s us) (substTy c s r)
arrowsSubst _ _ [] _ = Refl
arrowsSubst c s (_ : us) r = case arrowsSubst c s us r of
    Refl -> Refl

-- | A substitution moves into the type of an alternative of an ordinary match.
substGAltTy ::
    foreach (c :: Nat) (s :: Repl) (xks :: List Kind) (eqs :: List Eqn) (fs :: List Ty) (env :: List Ty) (r :: Ty) ->
    substTy c s (galtTy xks eqs fs env r) :~: galtTy xks eqs fs (substTys c s env) (substTy c s r)
substGAltTy c s (_ : xks) eqs fs env r =
    case substGAltTy (Succ c) (shiftRepl Zero s) xks eqs fs (snocTy (shiftTys Zero env) (TVar Zero)) (shiftTy Zero r) of
        Refl -> case substTysSnoc (Succ c) (shiftRepl Zero s) (shiftTys Zero env) (TVar Zero) of
            Refl -> case shiftSubstTys Zero c LeZero s env of
                Refl -> case shiftSubstTy Zero c LeZero s r of
                    Refl -> Refl
substGAltTy c s [] (MkEqn l rt : eqs) fs env r =
    case substGAltTy (Succ c) (shiftRepl Zero s) [] eqs fs (shiftTys Zero env) (shiftTy Zero r) of
        Refl -> case shiftSubstTys Zero c LeZero s env of
            Refl -> case shiftSubstTy Zero c LeZero s r of
                Refl -> case substParamsU c s env l of
                    Refl -> case substParamsU c s env rt of
                        Refl -> Refl
substGAltTy c s [] [] fs env r = case arrowsSubst c s (substParamsList env fs) r of
    Refl -> case substParamsListU c s env fs of
        Refl -> Refl

-- | An application to the arguments of a function type with many arguments.
applyArgsTyping :: HasType sig g f (arrows ts r) -> ArgsOk sig g es ts -> HasType sig g (applyArgs f es) r
applyArgsTyping d ArgsNil = d
applyArgsTyping d (ArgsCons a as) = applyArgsTyping (TyApp d a) as

-- | An alternative applied to the equation coercions and the fields.
applyEqs ::
    forall sig g es.
    foreach (alt :: Expr) (kos :: List Co) (eqs :: List Eqn) (fs :: List Ty) (env :: List Ty) (r :: Ty) ->
    HasType sig g alt (galtTy [] eqs fs env r) ->
    EqArgs sig g kos eqs env ->
    ArgsOk sig g es (substParamsList env fs) ->
    HasType sig g (applyArgs (applyCos alt kos) es) r
applyEqs _ [] [] _ _ _ dalt EqArgsNil args = applyArgsTyping dalt args
applyEqs alt (k : kos) (MkEqn _ _ : eqs) fs env r dalt (EqArgsCons dk dks) args =
    case substGAltTy Zero (coerRepl k) [] eqs fs (shiftTys Zero env) (shiftTy Zero r) of
        Refl -> case substShiftTys Zero (coerRepl k) env of
            Refl -> case substShiftTy Zero (coerRepl k) r of
                Refl -> applyEqs (ECoApp alt k) kos eqs fs env r (TyCoApp dalt dk) dks args
applyEqs _ [] (_ : _) _ _ _ _ dks _ = case dks of {}
applyEqs _ (_ : _) [] _ _ _ _ dks _ = case dks of {}

{- | An alternative of an ordinary match, applied to the existential types,
the equation coercions and the fields of a constructor, has the result type
of the match. See Note [Constructor telescopes] in "DHCore.Dep.Sig".
-}
applyGAlt ::
    forall sig g kos es.
    foreach (alt :: Expr) (xs :: List Ty) (xks :: List Kind) (eqs :: List Eqn) (fs :: List Ty) (env :: List Ty) (r :: Ty) ->
    HasType sig g alt (galtTy xks eqs fs env r) ->
    KArgs sig g xs xks ->
    foreach (kos' :: List Co) ->
    kos :~: kos' ->
    EqArgs sig g kos eqs (appendTys env xs) ->
    ArgsOk sig g es (substParamsList (appendTys env xs) fs) ->
    HasType sig g (applyArgs (applyCos (applyTys alt xs) kos) es) r
applyGAlt alt [] [] eqs fs env r dalt KArgsNil kos' Refl dks args = case appendNil env of
    Refl -> applyEqs alt kos' eqs fs env r dalt dks args
applyGAlt alt (x : xs) (_ : xks) eqs fs env r dalt (KArgsCons kx kxs) kos' Refl dks args = case kindedCanon x kx of
    Refl ->
        case substGAltTy Zero (typeRepl x) xks eqs fs (snocTy (shiftTys Zero env) (TVar Zero)) (shiftTy Zero r) of
            Refl -> case substTysSnoc Zero (typeRepl x) (shiftTys Zero env) (TVar Zero) of
                Refl -> case substShiftTys Zero (typeRepl x) env of
                    Refl -> case substShiftTy Zero (typeRepl x) r of
                        Refl -> case appendSnoc env x xs of
                            Refl -> applyGAlt (ETApp alt x) xs xks eqs fs (snocTy env x) r (TyTApp dalt kx) kxs kos' Refl dks args
applyGAlt _ [] (_ : _) _ _ _ _ _ ka _ _ _ _ = case ka of {}
applyGAlt _ (_ : _) [] _ _ _ _ _ ka _ _ _ _ = case ka of {}
