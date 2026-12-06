{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Context-level Appendix C lemmas for the second kernel:

  * Lemma C.5 ('relIdem'): idempotence of @Rel(G)@;
  * Lemma C.6 part 6 ('rxWfCtx'): 'WfCtx' under arbitrary partial 'Relax';
  * Lemma C.10 part 6 ('wfCtxWk'): 'WfCtx' weakening under arbitrary 'Insert';
  * Lemmas C.35 and C.36 part 6 ('wfCtxSubst'): 'WfCtx' substitution under
    arbitrary 'SubstAt' (covering both type and coercion hits).
-}
module DHCore.Dep.AppendixC.ContextLemmas (
    relIdem (..),
    rxWfKind (..),
    rxRuntime (..),
    rxWfEntry (..),
    rxWfCtx (..),
    dropCtx (..),
    wfEntryWk (..),
    wfCtxWk (..),
    wfEntrySubst (..),
    wfCtxSubst (..),
) where

import DHCore.Dep.Context (Insert (..), Is (..), Relax (..), relaxAll, relaxRel)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..), indexRuntime)
import DHCore.Dep.Rel (rxKind)
import DHCore.Dep.Subst (Hit (..), SubstAt (..), hitOf, kindSubst, runtimeSubst, wfKindSubst)
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), Ty (..), cohEvidence (..), unreflect (..))
import DHCore.Dep.Typing (Entry (..), RuntimeType (..), Sig, WfKind (..), relCtx (..), shiftEntry (..), substEntry (..))
import DHCore.Dep.Weaken (kindWk, runtimeWk, wfKindWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Lemma C.5 (@Rel@ is idempotent): @Rel(Rel(G)) = Rel(G)@.
relIdem :: foreach (g :: List Entry) -> relCtx (relCtx g) :~: relCtx g
relIdem g = case relaxRel (relaxAll g) of
    Refl -> Refl

-- | Kind well-formedness is preserved under partial context relaxation.
rxWfKind :: Relax g g' -> WfKind sig g k -> WfKind sig g' k
rxWfKind _ WfKType = WfKType
rxWfKind _ WfKPrimIndex = WfKPrimIndex
rxWfKind r (WfKTy ka) = WfKTy (rxKind r ka)
rxWfKind r (WfKFun km wk1 wk2 trk) = WfKFun (rxKind r km) (rxWfKind r wk1) (rxWfKind (RSame r) wk2) trk

-- | Runtime sorts are preserved under partial context relaxation.
rxRuntime :: Relax g g' -> RuntimeType sig g t -> RuntimeType sig g' t
rxRuntime r (LiftedResult ka) = LiftedResult (rxKind r ka)
rxRuntime _ PrimitiveResult = PrimitiveResult

-- | An entry well-formedness proof transfers across partial context relaxation.
rxWfEntry :: Relax g g' -> WfEntry sig g en -> WfEntry sig g' en
rxWfEntry r (TypeEntry wk) = TypeEntry (rxWfKind r wk)
rxWfEntry r (TermEntry ka) = TermEntry (rxRuntime r ka)
rxWfEntry r (RetEntry ka) = RetEntry (rxRuntime r ka)
rxWfEntry r (RelevantEntry ka) = RelevantEntry (rxRuntime r ka)
rxWfEntry r (NomEntry ka kb) = NomEntry (rxKind r ka) (rxKind r kb)
rxWfEntry r (RepEntry ka kb) = RepEntry (rxKind r ka) (rxKind r kb)
rxWfEntry _ (RepPrimEntry eq) = RepPrimEntry eq

-- | Lemma C.6 part 6: 'WfCtx' is preserved under arbitrary partial 'Relax'.
rxWfCtx :: Relax g g' -> WfCtx sig g -> WfCtx sig g'
rxWfCtx RNil EmptyCtx = EmptyCtx
rxWfCtx (RSame r) (ExtendCtx we wg) = ExtendCtx (rxWfEntry r we) (rxWfCtx r wg)
rxWfCtx (RRel r) (ExtendCtx (TypeEntry wk) wg) = ExtendCtx (RelevantEntry (rxRuntime r (indexRuntime wk))) (rxWfCtx r wg)

{- | Drop the @c@ most recent entries of a context, exposing the prefix
context at insertion position @c@.
-}
dropCtx :: Nat -> List Entry -> List Entry
dropCtx Zero g = g
dropCtx (Succ _) [] = []
dropCtx (Succ c) (_ : g) = dropCtx c g

-- | Entry well-formedness weakens past an arbitrary inserted entry.
wfEntryWk ::
    forall h g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (en :: Entry) ->
    Insert c h g g' ->
    WfEntry sig g en ->
    WfEntry sig g' (shiftEntry c en)
wfEntryWk sig c g (EType k) ins (TypeEntry wk) = TypeEntry (wfKindWk sig c g k ins wk)
wfEntryWk sig c g (ETerm a) ins (TermEntry ka) = TermEntry (runtimeWk sig c g a ins ka)
wfEntryWk sig c g (ERet a) ins (RetEntry ka) = RetEntry (runtimeWk sig c g a ins ka)
wfEntryWk sig c g (ETypeR a) ins (RelevantEntry ka) = RelevantEntry (runtimeWk sig c g a ins ka)
wfEntryWk sig c g (ECoer a b) ins (NomEntry ka kb) = NomEntry (kindWk sig c g a ins ka) (kindWk sig c g b ins kb)
wfEntryWk sig c g (ECoerR a b) ins (RepEntry ka kb) = RepEntry (kindWk sig c g a ins ka) (kindWk sig c g b ins kb)
wfEntryWk _ _ _ (ECoerR (TPrim _) (TPrim _)) _ (RepPrimEntry eq) = RepPrimEntry eq

-- | Lemma C.10 part 6: 'WfCtx' weakens under an arbitrary 'Insert'.
wfCtxWk ::
    forall h g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) ->
    Insert c h g g' ->
    WfEntry sig (dropCtx c g) h ->
    WfCtx sig g ->
    WfCtx sig g'
wfCtxWk _ Zero _ InsZ wh wg = ExtendCtx wh wg
wfCtxWk sig (Succ c) (b : g) (InsS ins) wh (ExtendCtx wb wg) =
    ExtendCtx (wfEntryWk sig c g b ins wb) (wfCtxWk sig c g ins wh wg)

-- | Entry well-formedness is preserved under an arbitrary coherent substitution.
wfEntrySubst ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (en :: Entry) ->
    SubstAt sig c g g' k0 e0 h ->
    WfEntry sig g en ->
    WfEntry sig g' (substEntry c (cohEvidence k0 e0) en)
wfEntrySubst sig c g g' k0 e0 (EType k) sub (TypeEntry wk) = TypeEntry (wfKindSubst sig c g g' k0 e0 k sub wk)
wfEntrySubst sig c g g' k0 e0 (ETerm a) sub (TermEntry ka) = TermEntry (runtimeSubst sig c g g' k0 e0 a sub ka)
wfEntrySubst sig c g g' k0 e0 (ERet a) sub (RetEntry ka) = RetEntry (runtimeSubst sig c g g' k0 e0 a sub ka)
wfEntrySubst sig c g g' k0 e0 (ETypeR a) sub (RelevantEntry ka) = RelevantEntry (runtimeSubst sig c g g' k0 e0 a sub ka)
wfEntrySubst sig c g g' k0 e0 (ECoer a b) sub (NomEntry ka kb) =
    NomEntry (kindSubst sig c g g' k0 e0 a sub ka) (kindSubst sig c g g' k0 e0 b sub kb)
wfEntrySubst sig c g g' k0 e0 (ECoerR a b) sub (RepEntry ka kb) =
    RepEntry (kindSubst sig c g g' k0 e0 a sub ka) (kindSubst sig c g g' k0 e0 b sub kb)
wfEntrySubst _ _ _ _ _ _ (ECoerR (TPrim _) (TPrim _)) _ (RepPrimEntry eq) = RepPrimEntry eq

-- | Retained copies of the coherent replacement components of a 'Hit'.
type IsKE :: RArg -> Expr -> Type
data IsKE k0 e0 where
    IsKE :: foreach (k :: RArg) (e :: Expr) -> IsKE k e

-- | Recover the retained coherent replacement components from a 'Hit'.
hitKE :: Hit sig g k0 e0 en -> IsKE k0 e0
hitKE (HitType (Is t) _) =
    IsKE
        (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))))
        (unreflect t)
hitKE (HitTerm (Is e) _) =
    IsKE (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) e
hitKE (HitRet (Is e) _) =
    IsKE (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) e
hitKE (HitRep (Is k) _) =
    IsKE (RARep k) (ETy (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))
hitKE (HitCoer (Is k) _) =
    IsKE (RANom k) (ETy (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))
hitKE (HitTypeR (Is t) _ _) =
    IsKE
        (RANom (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))))
        (unreflect t)

{- | Lemmas C.35 part 6 and C.36 part 6: 'WfCtx' is preserved under an
arbitrary coherent substitution 'SubstAt' (covering type, term, retained,
relevant type, nominal coercion, and representational coercion hits).
-}
wfCtxSubst ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) ->
    SubstAt sig c g g' k0 e0 h ->
    WfCtx sig g ->
    WfCtx sig g'
wfCtxSubst _ Zero (_ : _) _ _ _ (SZ _ _) (ExtendCtx _ wg) = wg
wfCtxSubst sig (Succ c) (b : g) (_ : g') _ _ (SS _ _ sub) (ExtendCtx wb wg) =
    case hitKE (hitOf sub) of
        IsKE k1 e1 -> ExtendCtx (wfEntrySubst sig c g g' k1 e1 b sub wb) (wfCtxSubst sig c g g' k1 e1 sub wg)
