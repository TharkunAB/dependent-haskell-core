{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Sortedness of logical judgments]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each logical judgment embeds into a kernel judgment ('logicalToHasKind',
'logicalToHasType'). So its sortedness is the sortedness of the embedding.
These results take 'KernelSorted' as an argument. See Note [The KernelSorted
record] in "DHCore.Dep.Logical.SortedKernelSpec".

'sortedLogicalWfCtx' gives 'SortedCtx' for a 'LogicalWfCtx'. This is the
hypothesis of 'DHCore.Dep.Logical.SortedIdEntry.idFixes'. Each entry of the
context is typed in the tail of the context. So its contents are sorted for
the classes of the tail, as 'SortedEntry' states.
-}
module DHCore.Dep.Logical.SortedLogical (
    sortedLogicalKind (..),
    sortedLogicalHasType (..),
    sortedLogicalType (..),
    sortedLogicalIdxKind (..),
    sortedLogicalWfCtx (..),
) where

import DHCore.Dep.Logical.SortedComb (SortedIn, argsNil (..), sCon (..))
import DHCore.Dep.Logical.SortedIdEntry (SortedCtx (..), SortedEntry (..))
import DHCore.Dep.Logical.SortedIdKernel (clsList (..))
import DHCore.Dep.Logical.SortedKernelSpec
import DHCore.Dep.Logical.Typing
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Syntax (Expr, Kind (..), Ty)
import DHCore.Dep.Syntax.Desc (toDescE (..), toDescK (..), toDescTy (..))
import DHCore.Dep.Typing (Entry (..))
import GHC.List (List)

-- | A logical kinding judgment is sorted.
sortedLogicalKind :: forall lvl k. KernelSorted -> foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (t :: Ty) -> LogicalKind sig g lvl t k -> SortedIn g (toDescTy t)
sortedLogicalKind (KernelSorted hk _ _ _) sig g cx t d = hk sig g cx t (logicalToHasKind sig d)

-- | A logical typing judgment is sorted.
sortedLogicalHasType :: forall lvl a. KernelSorted -> foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (e :: Expr) -> LogicalHasType sig g lvl e a -> SortedIn g (toDescE e)
sortedLogicalHasType (KernelSorted _ ht _ _) sig g cx e d = ht sig g cx e (logicalToHasType sig d)

-- | The type of a logical typing judgment is sorted, at any level.
sortedLogicalType :: forall lvl a. KernelSorted -> foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (e :: Expr) -> LogicalHasType sig g lvl e a -> SortedIn g (toDescTy a)
sortedLogicalType (KernelSorted _ _ _ ty) sig g cx e d = ty sig g cx e (logicalToHasType sig d)

-- | A logical index kind is sorted.
sortedLogicalIdxKind :: KernelSorted -> foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (k :: Kind) -> LogicalWfIdxKind sig g k -> SortedIn g (toDescK k)
sortedLogicalIdxKind (KernelSorted _ _ wk _) sig g cx k w = wk sig g cx k (logicalIdxToWfKind sig w)

-- | A logical context is sorted.
sortedLogicalWfCtx :: KernelSorted -> foreach (sig :: Sig) (g :: List Entry) -> LogicalWfCtx sig g -> SortedCtx g
sortedLogicalWfCtx _ _ [] LWCNil = SCNil
sortedLogicalWfCtx ks sig (EType KType : g) (LWCType w) =
    SCCons (SEType (sCon (argsNil (clsList g)))) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks sig (EType k : g) (LWCTypeIdx wk w) =
    let cx = sortedLogicalWfCtx ks sig g w
     in SCCons (SEType (sortedLogicalIdxKind ks sig g cx k wk)) cx
sortedLogicalWfCtx ks sig (ETerm a : g) (LWCTerm kt w) =
    let cx = sortedLogicalWfCtx ks sig g w
     in SCCons (SETerm (sortedLogicalKind ks sig g cx a kt)) cx
sortedLogicalWfCtx ks sig (ETerm _ : g) (LWCTermPrim w) =
    SCCons (SETerm (sCon (argsNil (clsList g)))) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks sig (ERet a : g) (LWCRet kt w) =
    let cx = sortedLogicalWfCtx ks sig g w
     in SCCons (SERet (sortedLogicalKind ks sig g cx a kt)) cx
sortedLogicalWfCtx ks sig (ETypeR a : g) (LWCTypeR kt w) =
    let cx = sortedLogicalWfCtx ks sig g w
     in SCCons (SETypeR (sortedLogicalKind ks sig g cx a kt)) cx
sortedLogicalWfCtx ks@(KernelSorted hk _ _ _) sig (ECoer t1 t2 : g) (LWCCoer k1 k2 w) =
    let cx = sortedLogicalWfCtx ks sig g w
     in SCCons (SECoer (hk sig g cx t1 k1) (hk sig g cx t2 k2)) cx
sortedLogicalWfCtx ks@(KernelSorted hk _ _ _) sig (ECoerR t1 t2 : g) (LWCCoerR k1 k2 w) =
    let cx = sortedLogicalWfCtx ks sig g w
     in SCCons (SECoerR (hk sig g cx t1 k1) (hk sig g cx t2 k2)) cx
