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
* 'HasType', result: the type of the expression is sorted in the context.
  It is the type part of 'tyS' (the result-type theorem).

The fold in "DHCore.Dep.Logical.SortedKernel" proves these fields.
Each field takes the sorted context. The fold uses it for the result
types of variables and the contexts of binders. The logical results in
"DHCore.Dep.Logical.SortedLogical" take 'KernelSorted' as an argument.
-}
module DHCore.Dep.Logical.SortedKernelSpec (
    KernelSorted (..),
) where

import DHCore.Dep.Logical.SortedComb (SortedIn)
import DHCore.Dep.Logical.SortedIdEntry (SortedCtx)
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Syntax
import DHCore.Dep.Syntax.Desc (toDescE, toDescK, toDescTy)
import DHCore.Dep.Typing (Entry, HasKind, HasType, WfKind)
import GHC.List (List)

-- | Typed kernel subjects are sorted. See Note [The KernelSorted record].
data KernelSorted where
    KernelSorted ::
        (forall k. foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (t :: Ty) -> HasKind sig g t k -> SortedIn g (toDescTy t)) ->
        (forall a. foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (e :: Expr) -> HasType sig g e a -> SortedIn g (toDescE e)) ->
        (foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (k :: Kind) -> WfKind sig g k -> SortedIn g (toDescK k)) ->
        (forall a. foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (e :: Expr) -> HasType sig g e a -> SortedIn g (toDescTy a)) ->
        KernelSorted
