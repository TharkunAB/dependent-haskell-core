{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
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
    slotsOkArgs (..),
    argsSlotsOk (..),
) where

import DHCore.Arith (Le (..))
import DHCore.Dep.Context (Got (..), IdxConsOf (..), IdxFieldsOf (..), idxConsOf, idxFieldsOfAt, lookupRel, lookupVal, reflectFieldsOk)
import DHCore.Dep.Lemmas
import DHCore.Dep.Rel (relWk)
import DHCore.Dep.Sig (galtTy (..), slotOrder (..))
import DHCore.Dep.Step (applySlots)
import DHCore.Dep.StepLemmas (substParamsU)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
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
reflectKind sig g (ECon d i [] ord [] [] es) (TyCon ld lc KArgsNil slotsOk) idx = case lookupVal sig ld of
    Got decl Refl -> case decl of
        MkDecl _ cs -> case lookupVal cs lc of
            Got con Refl -> case con of
                MkCon slots -> case idxConsOf idx ld of
                    IdxConsOf flags ic -> case idxFieldsOfAt ic lc of
                        IdxFieldsOf fo ifs -> case reflectFieldsOk ord es slotsOk Refl of
                            Refl -> KPro ld lc fo (reflectsKind sig g es flags ifs (slotsOkArgs es fo slotsOk))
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
kindedCanon (TPro _ _ ts) (KPro _ _ _ kfs) = case reflectFieldsTagsTm ts kfs of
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
    forall slots fs sig g.
    foreach (ts :: List Ty) ->
    FieldsOf slots fs ->
    KFields sig g ts fs ->
    slotOrder slots :~: tagsTmTys ts
fieldsOfTagsT [] FieldsOfNil KFieldsNil = Refl
fieldsOfTagsT (_ : ts) (FieldsOfCons fo) (KFieldsCons _ kfs) =
    case fieldsOfTagsT ts fo kfs of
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
unreflectTyping g (TPro _ _ ts) (KPro ld lc fo kfs) = case fieldsOfTagsT ts fo kfs of
    Refl -> TyCon ld lc KArgsNil (argsSlotsOk (unreflects ts) fo (unreflectsTyping g ts kfs))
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
typedCanon :: foreach (sig :: Sig) (e :: Expr) -> HasType sig g e a -> unreflect (reflect e) :~: e
typedCanon _ (EVar _) _ = Refl
typedCanon sig (ECon d i ts ord xs kos es) (TyCon ld lc _ slotsOk) = case lookupVal sig ld of
    Got decl Refl -> case decl of
        MkDecl _ cs -> case lookupVal cs lc of
            Got con Refl -> case con of
                MkCon slots -> typedCanonCon sig d i ts ord slots xs kos es slotsOk Refl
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
    foreach (sig :: Sig) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es ts ->
    ord :~: slotOrder slots ->
    unreflect (reflectCon d i ts ord xs kos es) :~: ECon d i ts ord xs kos es
typedCanonCon sig d i [] ord slots [] [] es slotsOk Refl = case reflectFieldsOk ord es slotsOk Refl of
    Refl -> case slotsCanons sig es slotsOk of
        Refl -> case slotsOkTags es slotsOk of
            Refl -> Refl
typedCanonCon _ _ _ (_ : _) _ _ _ _ _ _ _ = Refl
typedCanonCon _ _ _ [] _ _ (_ : _) _ _ _ _ = Refl
typedCanonCon _ _ _ [] _ _ [] (_ : _) _ _ _ = Refl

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
    foreach (c :: Nat) (s :: Repl) (slots :: List Slot) (env :: List Ty) (r :: Ty) ->
    substTy c s (galtTy slots env r) :~: galtTy slots (substTys c s env) (substTy c s r)
substGAltTy _ _ [] _ _ = Refl
substGAltTy c s (SEx _ : slots) env r =
    case substGAltTy (Succ c) (shiftRepl Zero s) slots (snocTy (shiftTys Zero env) (TVar Zero)) (shiftTy Zero r) of
        Refl -> case substTysSnoc (Succ c) (shiftRepl Zero s) (shiftTys Zero env) (TVar Zero) of
            Refl -> case shiftSubstTys Zero c LeZero s env of
                Refl -> case shiftSubstTy Zero c LeZero s r of
                    Refl -> Refl
substGAltTy c s (SEq (MkEqn l rt) : slots) env r =
    case substGAltTy (Succ c) (shiftRepl Zero s) slots (shiftTys Zero env) (shiftTy Zero r) of
        Refl -> case shiftSubstTys Zero c LeZero s env of
            Refl -> case shiftSubstTy Zero c LeZero s r of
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
            Refl -> case shiftSubstTys Zero c LeZero s env of
                Refl -> case shiftSubstTy Zero c LeZero s r of
                    Refl -> case substParamsU c s env f of
                        Refl -> Refl

-- | An application to the arguments of a function type with many arguments.
applyArgsTyping :: HasType sig g f (arrows ts r) -> ArgsOk sig g es ts -> HasType sig g (applyArgs f es) r
applyArgsTyping d ArgsNil = d
applyArgsTyping d (ArgsCons a as) = applyArgsTyping (TyApp d a) as

{- | The fields of a construction at an all-fields telescope, as an
'ArgsOk'. The other slots have no arguments, so a 'FieldsOf' telescope
takes no existential types and no coercions.
-}
slotsOkArgs ::
    foreach (es :: List Expr) ->
    FieldsOf slots fs ->
    SlotsOk sig g slots [] [] es env ->
    ArgsOk sig g es (substParamsList env fs)
slotsOkArgs [] FieldsOfNil SlotsNil = ArgsNil
slotsOkArgs (_ : es) (FieldsOfCons fo) (SlotsField de rest) =
    ArgsCons de (slotsOkArgs es fo rest)

-- | 'slotsOkArgs' from right to left.
argsSlotsOk ::
    foreach (es :: List Expr) ->
    FieldsOf slots fs ->
    ArgsOk sig g es (substParamsList env fs) ->
    SlotsOk sig g slots [] [] es env
argsSlotsOk [] FieldsOfNil ArgsNil = SlotsNil
argsSlotsOk (_ : es) (FieldsOfCons fo) (ArgsCons de rest) =
    SlotsField de (argsSlotsOk es fo rest)

-- | The tags of the slots of a construction with no existential types and no coercions.
slotsOkTags ::
    foreach (es :: List Expr) ->
    SlotsOk sig g slots [] [] es env ->
    slotOrder slots :~: tagsTmTys (reflects es)
slotsOkTags [] SlotsNil = Refl
slotsOkTags (_ : es) (SlotsField _ rest) = case slotsOkTags es rest of
    Refl -> Refl
slotsOkTags (_ : es) (SlotsFieldR _ rest) = case slotsOkTags es rest of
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
applyGAlt _ [] [] [] [] _ _ dalt ok = case ok of
    SlotsNil -> dalt
applyGAlt _ [] (_ : _) _ _ _ _ _ ok = case ok of {}
applyGAlt _ [] [] (_ : _) _ _ _ _ ok = case ok of {}
applyGAlt _ [] [] [] (_ : _) _ _ _ ok = case ok of {}
applyGAlt alt (s0 : slots) xs kos es env r dalt ok = case s0 of
    SEx k0 -> applyGAltEx alt k0 slots xs kos es env r dalt ok
    SEq (MkEqn l0 rt0) -> applyGAltEq alt l0 rt0 slots xs kos es env r dalt ok
    SField f0 -> applyGAltField alt f0 slots xs kos es env r dalt ok
    SRField f0 -> applyGAltRField alt f0 slots xs kos es env r dalt ok

-- | 'applyGAlt' at an existential slot.
applyGAltEx ::
    forall sig g.
    foreach (alt :: Expr) (k :: Kind) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (r :: Ty) ->
    HasType sig g alt (galtTy (SEx k : slots) env r) ->
    SlotsOk sig g (SEx k : slots) xs kos es env ->
    HasType sig g (applySlots (SEx k : slots) alt xs kos es) r
applyGAltEx alt _ slots (x : xs) kos es env r dalt (SlotsEx kx rest) = case kindedCanon x kx of
    Refl ->
        case substGAltTy Zero (typeRepl x) slots (snocTy (shiftTys Zero env) (TVar Zero)) (shiftTy Zero r) of
            Refl -> case substTysSnoc Zero (typeRepl x) (shiftTys Zero env) (TVar Zero) of
                Refl -> case substShiftTys Zero (typeRepl x) env of
                    Refl -> case substShiftTy Zero (typeRepl x) r of
                        Refl -> applyGAlt (ETApp alt x) slots xs kos es (snocTy env x) r (TyTApp dalt kx) rest

-- | 'applyGAlt' at an equation slot.
applyGAltEq ::
    forall sig g.
    foreach (alt :: Expr) (l :: Ty) (rt :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (r :: Ty) ->
    HasType sig g alt (galtTy (SEq (MkEqn l rt) : slots) env r) ->
    SlotsOk sig g (SEq (MkEqn l rt) : slots) xs kos es env ->
    HasType sig g (applySlots (SEq (MkEqn l rt) : slots) alt xs kos es) r
applyGAltEq alt _ _ slots xs (k : kos) es env r dalt (SlotsEq dk rest) =
    case substGAltTy Zero (coerRepl k) slots (shiftTys Zero env) (shiftTy Zero r) of
        Refl -> case substShiftTys Zero (coerRepl k) env of
            Refl -> case substShiftTy Zero (coerRepl k) r of
                Refl -> applyGAlt (ECoApp alt k) slots xs kos es env r (TyCoApp dalt dk) rest

-- | 'applyGAlt' at a field slot.
applyGAltField ::
    forall sig g.
    foreach (alt :: Expr) (f :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (r :: Ty) ->
    HasType sig g alt (galtTy (SField f : slots) env r) ->
    SlotsOk sig g (SField f : slots) xs kos es env ->
    HasType sig g (applySlots (SField f : slots) alt xs kos es) r
applyGAltField alt _ slots xs kos (e : es) env r dalt (SlotsField de rest) =
    applyGAlt (EApp alt e) slots xs kos es env r (TyApp dalt de) rest

-- | 'applyGAlt' at a retained field slot.
applyGAltRField ::
    forall sig g.
    foreach (alt :: Expr) (f :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (r :: Ty) ->
    HasType sig g alt (galtTy (SRField f : slots) env r) ->
    SlotsOk sig g (SRField f : slots) xs kos es env ->
    HasType sig g (applySlots (SRField f : slots) alt xs kos es) r
applyGAltRField alt _ slots xs kos (e : es) env r dalt (SlotsFieldR de rest) =
    case substGAltTy Zero (termRepl e) slots (snocTy (shiftTys Zero env) (TVar Zero)) (shiftTy Zero r) of
        Refl -> case substTysSnoc Zero (termRepl e) (shiftTys Zero env) (TVar Zero) of
            Refl -> case substShiftTys Zero (termRepl e) env of
                Refl -> case substShiftTy Zero (termRepl e) r of
                    Refl -> applyGAlt (EApp alt e) slots xs kos es (snocTy env (reflect e)) r (TyAppR dalt de) rest
