{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [The KernelSorted record]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'KernelSorted' states that the subject of a typed kernel judgment is sorted.
See Note [Sortedness of typed syntax] in "DHCore.Dep.Logical.SortedComb". It
has one field for each judgment that the logical judgments embed into:

* 'HasKind': the type is sorted in the context.
* 'HasType': the expression is sorted in the context.
* 'WfKind': the kind is sorted in the context.

The fold in "DHCore.Dep.Logical.SortedKernel" proves these fields from
'SortedHyp'. The logical results in "DHCore.Dep.Logical.SortedLogical" take
'KernelSorted' as an argument, so they do not depend on the fold.

Note [The SortedHyp record]
~~~~~~~~~~~~~~~~~~~~~~~~~~~
'SortedHyp' is the hypothesis of the fold. It is not a new restriction. It
states two known gaps of the kernel.

1. Coercions ('coHas', 'rcoHas', 'kcoHas'). The rule 'CStep' types the target
   of a reduction step. It does not type the source. The rule 'CCall' does
   not type the head function. So a coercion that the rules accept can
   contain a variable at the wrong sort. This is the known gap of
   proposition regularity (Pico, Lemma C.44; the NOTES table has "missing,
   tracked in 11c"). PLAN 11c adds the kinding premises that close it:
   "Co_Step (CStep types its redex at one kind)" and "Co_AppRel (CCall)".
   When 11c lands, the coercion folds become theorems. Then 'SortedHyp'
   loses these three fields.

2. Result types ('typeOf'). The rules 'TyUnpack' and 'TyUnpackPack' mention
   the result type @r@ in the subject. A premise types @r@ only through the
   body, in the form @shiftTy Zero (shiftTy Zero r)@. The sortedness of
   result types is the next step of slice 3 of 13b-4b. Then 'typeOf' becomes
   a theorem, proved in the same fold.
-}
module DHCore.Dep.Logical.SortedKernelSpec (
    SortedHyp (..),
    KernelSorted (..),
) where

import DHCore.Dep.Logical.SortedComb (SortedIn)
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Syntax
import DHCore.Dep.Syntax.Desc (toDescCo, toDescE, toDescK, toDescKCo, toDescRCo, toDescTy)
import DHCore.Dep.Typing (CoHas, Entry, HasKind, HasType, KCoHas, RCoHas, WfKind)
import GHC.List (List)

-- | The hypotheses of the fold. See Note [The SortedHyp record].
data SortedHyp where
    SortedHyp ::
        (forall sig g co t1 t2. CoHas sig g co t1 t2 -> SortedIn g (toDescCo co)) ->
        (forall sig g r t1 t2. RCoHas sig g r t1 t2 -> SortedIn g (toDescRCo r)) ->
        (forall sig g kco k1 k2. KCoHas sig g kco k1 k2 -> SortedIn g (toDescKCo kco)) ->
        (forall sig g e a. HasType sig g e a -> SortedIn g (toDescTy a)) ->
        SortedHyp

-- | Typed kernel subjects are sorted. See Note [The KernelSorted record].
data KernelSorted where
    KernelSorted ::
        (forall k. foreach (sig :: Sig) (g :: List Entry) (t :: Ty) -> HasKind sig g t k -> SortedIn g (toDescTy t)) ->
        (forall a. foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> HasType sig g e a -> SortedIn g (toDescE e)) ->
        (foreach (sig :: Sig) (g :: List Entry) (k :: Kind) -> WfKind sig g k -> SortedIn g (toDescK k)) ->
        KernelSorted
