{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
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
    substTysSnoc (..),
    appendNil (..),
    appendSnoc (..),
    substAltTy (..),
    applyAlt (..),
) where

import DHCore.Arith (Le (..))
import DHCore.Dep.Context (IdxConsOf (..), idxConsOf, idxFieldsAt)
import DHCore.Dep.Lemmas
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
reflectKind sig g (ECon _ _ [] es) (TyCon ld lc KArgsNil args) idx = case idxConsOf idx ld of
    IdxConsOf flags ic -> KPro ld lc (reflectsKind sig g es flags (idxFieldsAt ic lc) args)
reflectKind _ _ (ECon _ _ (_ : _) _) de idx = KTm de idx
reflectKind _ _ (ELam _ _) de idx = KTm de idx
reflectKind _ _ (ELamR _ _) de idx = KTm de idx
reflectKind _ _ (EApp _ _) de idx = KTm de idx
reflectKind _ _ (ETLam _ _) de idx = KTm de idx
reflectKind _ _ (ETApp _ _) de idx = KTm de idx
reflectKind _ _ (ECoLam _ _ _) de idx = KTm de idx
reflectKind _ _ (ECoApp _ _) de idx = KTm de idx
reflectKind _ _ (ECast _ _) de idx = KTm de idx
reflectKind _ _ (ECase _ _ _) de idx = KTm de idx
reflectKind _ _ (ECaseR _ _ _ _ _) de idx = KTm de idx
reflectKind _ _ (ELet _ _ _) de idx = KTm de idx
reflectKind _ _ (EFix _ _) de idx = KTm de idx
reflectKind _ _ (ETy _) de _ = case de of {}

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
