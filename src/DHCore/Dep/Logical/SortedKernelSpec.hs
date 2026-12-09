{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [The KernelSorted record]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'KernelSorted' states that typed kernel syntax is sorted. See Note
[Sortedness of typed syntax] in "DHCore.Dep.Logical.SortedComb". It has one
field for each kernel judgment that the logical judgments use as a premise or
embed into:

* 'HasKind': the type and the kind are sorted in the context.
* 'HasType': the expression and its type are sorted in the context.
* 'CoHas': the coercion and the two types are sorted in the context.
* 'RCoHas': the same for a representational coercion.
* 'WfKind': the kind is sorted in the context.

The record is a hypothesis until the kernel folds exist (13b-4b, slice 3). The
logical results in "DHCore.Dep.Logical.SortedLogical" take it as an argument.
The kernel folds will build it, and no logical result will change.

The sortedness is the sort condition of Pico: a variable occurs at the sort of
its entry. A caller that needs the identity law of the list action
("DHCore.Dep.Logical.SortedIdKernel") takes these results.
-}
module DHCore.Dep.Logical.SortedKernelSpec (
    KindSorted (..),
    TypeSorted (..),
    CoSorted (..),
    RCoSorted (..),
    WfKindSorted (..),
    KernelSorted (..),
) where

import DHCore.Dep.Logical.SortedComb (SortedIn)
import DHCore.Dep.Syntax
import DHCore.Dep.Syntax.Desc (toDescCo, toDescE, toDescK, toDescRCo, toDescTy)
import DHCore.Dep.Typing (
    CoHas,
    Entry,
    HasKind,
    HasType,
    RCoHas,
    WfKind,
 )
import Data.Kind (Type)
import GHC.List (List)

-- | The type and the kind of a kinding judgment are sorted.
type KindSorted :: List Entry -> Ty -> Kind -> Type
data KindSorted g t k = KindSorted (SortedIn g (toDescTy t)) (SortedIn g (toDescK k))

-- | The expression and the type of a typing judgment are sorted.
type TypeSorted :: List Entry -> Expr -> Ty -> Type
data TypeSorted g e a = TypeSorted (SortedIn g (toDescE e)) (SortedIn g (toDescTy a))

-- | The coercion and the two types of a coercion judgment are sorted.
type CoSorted :: List Entry -> Co -> Ty -> Ty -> Type
data CoSorted g co t1 t2 = CoSorted (SortedIn g (toDescCo co)) (SortedIn g (toDescTy t1)) (SortedIn g (toDescTy t2))

-- | The representational coercion and the two types are sorted.
type RCoSorted :: List Entry -> RCo -> Ty -> Ty -> Type
data RCoSorted g r t1 t2 = RCoSorted (SortedIn g (toDescRCo r)) (SortedIn g (toDescTy t1)) (SortedIn g (toDescTy t2))

-- | The kind of a well-formed kind is sorted.
type WfKindSorted :: List Entry -> Kind -> Type
data WfKindSorted g k = WfKindSorted (SortedIn g (toDescK k))

-- | Typed kernel syntax is sorted. See Note [The KernelSorted record].
data KernelSorted where
    KernelSorted ::
        (forall sig g t k. HasKind sig g t k -> KindSorted g t k) ->
        (forall sig g e a. HasType sig g e a -> TypeSorted g e a) ->
        (forall sig g co t1 t2. CoHas sig g co t1 t2 -> CoSorted g co t1 t2) ->
        (forall sig g r t1 t2. RCoHas sig g r t1 t2 -> RCoSorted g r t1 t2) ->
        (forall sig g k. WfKind sig g k -> WfKindSorted g k) ->
        KernelSorted
