{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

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
    envTysFromAppend (..),
    substAltTy (..),
    applyAlt (..),
    substGAltTy (..),
    applyGAlt (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (IdxConsOf (..), IdxFieldsOf (..), idxConsOf, idxFieldsOfAt, lookupRel, reflectFieldsOk)
import DHCore.Dep.Lemmas
import DHCore.Dep.Rel (relWk)
import DHCore.Dep.Sig (envTys (..), envTysFrom (..), galtTy (..), slotOrder (..))
import DHCore.Dep.Step (applySlots (..))
import DHCore.Dep.StepLemmas (substParamsU)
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
reflectKind sig g (ECon _ _ [] _ [] [] es) (TyCon ld lc KArgsNil slotsOk) idx =
    case idxConsOf idx ld of
        IdxConsOf flags ic -> case idxFieldsOfAt ic lc of
            IdxFieldsOf fo ifs -> case reflectFieldsOk slotsOk of
                Refl -> KPro idx ld lc fo (reflectsKind sig g es flags fo ifs slotsOk)
reflectKind _ g (ECon _ _ (_ : _) _ _ _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ECon _ _ [] _ (_ : _) _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ECon _ _ [] _ [] (_ : _) _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (EAbsurd _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ELam _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ELamR _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (EApp _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ETLam _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ETApp _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ECoLam _ _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ECoApp _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ECast _ _) de idx = KTm (relWk g de) idx Refl
reflectKind _ g (ECastR _ _) de idx = KTm (relWk g de) idx Refl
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
kindedCanon (TPro _ _ ts) (KPro _ _ _ _ kfs) = case reflectFieldsTagsTm ts kfs of
    Refl -> Refl
kindedCanon (TTm _) (KTm _ _ eq) = eq
kindedCanon (TArr _ _) _ = Refl
kindedCanon (TAll _ _) _ = Refl
kindedCanon (TPi _ _) _ = Refl
kindedCanon (TCoArr _ _ _) _ = Refl
kindedCanon (TCon _ _) _ = Refl

{- | The forms at the field tags of the canonical expressions of the index
terms of a promoted constructor are the index terms.
-}
reflectFieldsTagsTm ::
    foreach (ts :: List Ty) ->
    KFields sig g ts fs ->
    reflectFields (tagsTmTys ts) (unreflects ts) :~: ts
reflectFieldsTagsTm [] KFieldsNil = Refl
reflectFieldsTagsTm (t : ts) (KFieldsCons k kfs) = case kindedCanon t k of
    Refl -> case reflectFieldsTagsTm ts kfs of
        Refl -> Refl

-- | The tags of an all-fields telescope at the index terms of a promoted constructor.
fieldsOfTagsT ::
    FieldsOf slots fs ->
    KFields sig g ts fs ->
    slotOrder slots :~: tagsTmTys ts
fieldsOfTagsT FieldsOfNil KFieldsNil = Refl
fieldsOfTagsT (FieldsOfCons fo) (KFieldsCons _ kfs) =
    case fieldsOfTagsT fo kfs of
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
unreflectTyping g (TPro _ _ ts) (KPro _ ld lc fo kfs) = case fieldsOfTagsT fo kfs of
    Refl -> TyCon ld lc KArgsNil (unreflectsTyping g ts fo kfs)
unreflectTyping _ (TTm _) (KTm de _ _) = de

-- | 'unreflectTyping' on the index terms of a promoted constructor.
unreflectsTyping ::
    foreach (g :: List Entry) (ts :: List Ty) ->
    FieldsOf slots fs ->
    KFields sig g ts fs ->
    SlotsOk sig (relCtx g) slots [] [] (unreflects ts) []
unreflectsTyping _ [] FieldsOfNil KFieldsNil = SlotsNil
unreflectsTyping g (t : ts) (FieldsOfCons fo) (KFieldsCons k ks) =
    SlotsField (unreflectTyping g t k) (unreflectsTyping g ts fo ks)

{- | A typed expression is the canonical expression of its type form: it is
not 'ETy', and neither is a field of a vanilla constructor.
-}
typedCanon :: foreach (sig :: Sig) (e :: Expr) -> HasType sig g e a -> unreflect (reflect e) :~: e
typedCanon _ (EVar _) _ = Refl
typedCanon sig (ECon d i ts _ xs kos es) (TyCon _ _ _ slotsOk) = typedCanonCon sig d i ts xs kos es slotsOk
typedCanon _ (ELam _ _) _ = Refl
typedCanon _ (ELamR _ _) _ = Refl
typedCanon _ (EApp _ _) _ = Refl
typedCanon _ (ETLam _ _) _ = Refl
typedCanon _ (ETApp _ _) _ = Refl
typedCanon _ (ECoLam _ _ _) _ = Refl
typedCanon _ (ECoApp _ _) _ = Refl
typedCanon _ (ECast _ _) _ = Refl
typedCanon _ (ECastR _ _) _ = Refl
typedCanon _ (ECase _ _ _) _ = Refl
typedCanon _ (ECaseR _ _ _ _ _) _ = Refl
typedCanon _ (ELet _ _ _) _ = Refl
typedCanon _ (EFix _ _) _ = Refl
typedCanon _ (ETy _) d = case d of {}
typedCanon _ (EAbsurd _ _) _ = Refl

-- | 'typedCanon' for a constructor.
typedCanonCon ::
    forall slots g.
    foreach (sig :: Sig) (d :: Nat) (i :: Nat) (ts :: List Ty) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es ts ->
    unreflect (reflectCon d i ts (slotOrder slots) xs kos es) :~: ECon d i ts (slotOrder slots) xs kos es
typedCanonCon sig _ _ [] [] [] es slotsOk = case reflectFieldsOk slotsOk of
    Refl -> case slotsCanons sig es slotsOk of
        Refl -> case slotsOkTags slotsOk of
            Refl -> Refl
typedCanonCon _ _ _ (_ : _) _ _ _ _ = Refl
typedCanonCon _ _ _ [] (_ : _) _ _ _ = Refl
typedCanonCon _ _ _ [] [] (_ : _) _ _ = Refl

-- | 'typedCanon' on the fields of a vanilla constructor.
slotsCanons :: foreach (sig :: Sig) (es :: List Expr) -> SlotsOk sig g slots [] [] es env -> unreflects (reflects es) :~: es
slotsCanons _ [] SlotsNil = Refl
slotsCanons sig (e : es) (SlotsField d ds) = case typedCanon sig e d of
    Refl -> case slotsCanons sig es ds of
        Refl -> Refl
slotsCanons sig (e : es) (SlotsFieldR d ds) = case typedCanon sig e d of
    Refl -> case slotsCanons sig es ds of
        Refl -> Refl

-- | 'reflectKind' on the fields of a constructor of an index datatype.
reflectsKind ::
    forall fl fs slots.
    foreach (sig :: Sig) (g :: List Entry) (es :: List Expr) ->
    IdxFlags sig fl sig fl ->
    FieldsOf slots fs ->
    IdxFields sig fl fs ->
    SlotsOk sig g slots [] [] es [] ->
    KFields sig g (reflects es) fs
reflectsKind _ _ [] _ FieldsOfNil IdxFieldsNil SlotsNil = KFieldsNil
reflectsKind sig g (e : es) flags (FieldsOfCons fo) (IdxFieldsCons _ lfl rest) (SlotsField de ds) =
    KFieldsCons (reflectKind sig g e de (MkIdxDecl flags lfl)) (reflectsKind sig g es flags fo rest ds)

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

{- | The entries that a telescope adds at the end of a list, as an append.
See 'envTysFrom' in "DHCore.Dep.Sig".
-}
envTysFromAppend ::
    foreach (env :: List Ty) (slots :: List Slot) (xs :: List Ty) (es :: List Expr) ->
    envTysFrom env slots xs es :~: appendTys env (envTys slots xs es)
envTysFromAppend env [] _ _ = case appendNil env of
    Refl -> Refl
envTysFromAppend env (SEx _ : slots) (x : xs) es = case envTysFromAppend (snocTy env x) slots xs es of
    Refl -> case appendSnoc env x (envTys slots xs es) of
        Refl -> Refl
envTysFromAppend env (SEx _ : _) [] _ = case appendNil env of
    Refl -> Refl
envTysFromAppend env (SEq _ : slots) xs es = envTysFromAppend env slots xs es
envTysFromAppend env (SRField _ : slots) xs (e : es) = case envTysFromAppend (snocTy env (reflect e)) slots xs es of
    Refl -> case appendSnoc env (reflect e) (envTys slots xs es) of
        Refl -> Refl
envTysFromAppend env (SRField _ : _) _ [] = case appendNil env of
    Refl -> Refl
envTysFromAppend env (SField _ : slots) xs (_ : es) = envTysFromAppend env slots xs es
envTysFromAppend env (SField _ : _) _ [] = case appendNil env of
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
substAltTy c s IdxFieldsNil _ r _ = case shiftSubstTy Zero c LEZero s r of
    Refl -> Refl
substAltTy c s (IdxFieldsCons _ _ fs) i r acc =
    case substAltTy @d @j
        (Succ c)
        (shiftRepl Zero s)
        fs
        (shiftTy Zero i)
        (shiftTy Zero r)
        (snocTy (shiftTys Zero acc) (TVar Zero)) of
        Refl -> case shiftSubstTy Zero c LEZero s i of
            Refl -> case shiftSubstTy Zero c LEZero s r of
                Refl -> case substTysSnoc (Succ c) (shiftRepl Zero s) (shiftTys Zero acc) (TVar Zero) of
                    Refl -> case shiftSubstTys Zero c LEZero s acc of
                        Refl -> Refl

{- | An alternative of a retained match, applied to the fields of a
constructor, has the type of a function of the refinement coercion. The
retained match step uses this lemma with an empty @acc@.
-}
applyAlt ::
    forall sig g fl fs slots.
    FieldsOf slots fs ->
    IdxFields sig fl fs ->
    foreach (alt :: Expr) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) (acc :: List Ty) (es :: List Expr) ->
    HasType sig g alt (altTy fs i d j r acc) ->
    SlotsOk sig g slots [] [] es [] ->
    HasType sig g (applyArgs alt es) (TCoArr i (TPro d j (appendTys acc (reflects es))) (shiftTy Zero r))
applyAlt FieldsOfNil IdxFieldsNil _ _ _ _ _ acc [] dalt SlotsNil = case appendNil acc of
    Refl -> dalt
applyAlt (FieldsOfCons fo) (IdxFieldsCons _ _ fs) alt i d j r acc (e : es) dalt (SlotsField de des) =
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
                                    fo
                                    fs
                                    (EApp alt e)
                                    i
                                    d
                                    j
                                    r
                                    (snocTy acc (reflect e))
                                    es
                                    (TyAppR dalt de)
                                    des

-- | A substitution moves into the type of an alternative of an ordinary match.
substGAltTy ::
    foreach (c :: Nat) (s :: Repl) (slots :: List Slot) (env :: List Ty) (r :: Ty) ->
    substTy c s (galtTy slots env r) :~: galtTy slots (substTys c s env) (substTy c s r)
substGAltTy _ _ [] _ _ = Refl
substGAltTy c s (SEx _ : slots) env r =
    case substGAltTy (Succ c) (shiftRepl Zero s) slots (snocTy (shiftTys Zero env) (TVar Zero)) (shiftTy Zero r) of
        Refl -> case substTysSnoc (Succ c) (shiftRepl Zero s) (shiftTys Zero env) (TVar Zero) of
            Refl -> case shiftSubstTys Zero c LEZero s env of
                Refl -> case shiftSubstTy Zero c LEZero s r of
                    Refl -> Refl
substGAltTy c s (SEq (MkEqn l rt) : slots) env r =
    case substGAltTy (Succ c) (shiftRepl Zero s) slots (shiftTys Zero env) (shiftTy Zero r) of
        Refl -> case shiftSubstTys Zero c LEZero s env of
            Refl -> case shiftSubstTy Zero c LEZero s r of
                Refl -> case substParamsU c s env l of
                    Refl -> case substParamsU c s env rt of
                        Refl -> Refl
substGAltTy c s (SField f : slots) env r =
    case substGAltTy c s slots env r of
        Refl -> case substParamsU c s env f of
            Refl -> Refl
substGAltTy c s (SRField f : slots) env r =
    case substGAltTy (Succ c) (shiftRepl Zero s) slots (snocTy (shiftTys Zero env) (TVar Zero)) (shiftTy Zero r) of
        Refl -> case substTysSnoc (Succ c) (shiftRepl Zero s) (shiftTys Zero env) (TVar Zero) of
            Refl -> case shiftSubstTys Zero c LEZero s env of
                Refl -> case shiftSubstTy Zero c LEZero s r of
                    Refl -> case substParamsU c s env f of
                        Refl -> Refl

-- | The tags of the slots of a construction with no existential types and no coercions.
slotsOkTags ::
    SlotsOk sig g slots [] [] es env ->
    slotOrder slots :~: tagsTmTys (reflects es)
slotsOkTags SlotsNil = Refl
slotsOkTags (SlotsField _ rest) = case slotsOkTags rest of
    Refl -> Refl
slotsOkTags (SlotsFieldR _ rest) = case slotsOkTags rest of
    Refl -> Refl

{- | An alternative of an ordinary match, applied to the arguments of a
construction in telescope order, has the result type of the match. See
Note [Constructor telescopes] in "DHCore.Dep.Sig".
-}
applyGAlt ::
    forall sig g.
    foreach (alt :: Expr) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (r :: Ty) ->
    HasType sig g alt (galtTy slots env r) ->
    SlotsOk sig g slots xs kos es env ->
    HasType sig g (applySlots slots alt xs kos es) r
applyGAlt _ [] [] [] [] _ _ dalt SlotsNil = dalt
applyGAlt alt (SEx _ : slots) (x : xs) kos es env r dalt (SlotsEx kx rest) = case kindedCanon x kx of
    Refl ->
        case substGAltTy Zero (typeRepl x) slots (snocTy (shiftTys Zero env) (TVar Zero)) (shiftTy Zero r) of
            Refl -> case substTysSnoc Zero (typeRepl x) (shiftTys Zero env) (TVar Zero) of
                Refl -> case substShiftTys Zero (typeRepl x) env of
                    Refl -> case substShiftTy Zero (typeRepl x) r of
                        Refl -> applyGAlt (ETApp alt x) slots xs kos es (snocTy env x) r (TyTApp dalt kx) rest
applyGAlt alt (SEq _ : slots) xs (k : kos) es env r dalt (SlotsEq dk rest) =
    case substGAltTy Zero (coerRepl k) slots (shiftTys Zero env) (shiftTy Zero r) of
        Refl -> case substShiftTys Zero (coerRepl k) env of
            Refl -> case substShiftTy Zero (coerRepl k) r of
                Refl -> applyGAlt (ECoApp alt k) slots xs kos es env r (TyCoApp dalt dk) rest
applyGAlt alt (SField _ : slots) xs kos (e : es) env r dalt (SlotsField de rest) =
    applyGAlt (EApp alt e) slots xs kos es env r (TyApp dalt de) rest
applyGAlt alt (SRField _ : slots) xs kos (e : es) env r dalt (SlotsFieldR de rest) =
    case substGAltTy Zero (termRepl e) slots (snocTy (shiftTys Zero env) (TVar Zero)) (shiftTy Zero r) of
        Refl -> case substTysSnoc Zero (termRepl e) (shiftTys Zero env) (TVar Zero) of
            Refl -> case substShiftTys Zero (termRepl e) env of
                Refl -> case substShiftTy Zero (termRepl e) r of
                    Refl -> applyGAlt (EApp alt e) slots xs kos es (snocTy env (reflect e)) r (TyAppR dalt de) rest
