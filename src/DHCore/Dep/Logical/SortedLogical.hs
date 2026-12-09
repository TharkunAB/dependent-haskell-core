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
    sortedLogicalIdxKind (..),
    sortedLogicalWfCtx (..),
) where

import DHCore.Dep.Logical.SortedComb (SortedIn, argsNil (..), sCon (..))
import DHCore.Dep.Logical.SortedIdEntry (SortedCtx (..), SortedEntry (..))
import DHCore.Dep.Logical.SortedIdKernel (clsList (..))
import DHCore.Dep.Logical.SortedKernelSpec
import DHCore.Dep.Logical.Typing
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Typing (Entry (..))
import GHC.List (List)

-- | A logical kinding judgment is sorted.
sortedLogicalKind :: KernelSorted -> foreach (sig :: Sig) -> LogicalKind sig g lvl t k -> KindSorted g t k
sortedLogicalKind (KernelSorted hk _ _ _ _) sig d = hk (logicalToHasKind sig d)

-- | A logical typing judgment is sorted.
sortedLogicalHasType :: KernelSorted -> foreach (sig :: Sig) -> LogicalHasType sig g lvl e a -> TypeSorted g e a
sortedLogicalHasType (KernelSorted _ ht _ _ _) sig d = ht (logicalToHasType sig d)

-- | A logical index kind is sorted.
sortedLogicalIdxKind :: KernelSorted -> foreach (sig :: Sig) -> LogicalWfIdxKind sig g k -> WfKindSorted g k
sortedLogicalIdxKind (KernelSorted _ _ _ _ wk) sig w = wk (logicalIdxToWfKind sig w)

-- | A logical context is sorted.
sortedLogicalWfCtx :: KernelSorted -> foreach (sig :: Sig) (g :: List Entry) -> LogicalWfCtx sig g -> SortedCtx g
sortedLogicalWfCtx _ _ [] LWCNil = SCNil
sortedLogicalWfCtx ks sig (_ : g) (LWCType w) =
    SCCons (SEType (sCon (argsNil (clsList g)))) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks sig (_ : g) (LWCTypeIdx wk w) = case sortedLogicalIdxKind ks sig wk of
    WfKindSorted s -> SCCons (SEType s) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks sig (_ : g) (LWCTerm kt w) = case sortedLogicalKind ks sig kt of
    KindSorted s _ -> SCCons (SETerm s) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks sig (_ : g) (LWCTermPrim w) =
    SCCons (SETerm (sCon (argsNil (clsList g)))) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks sig (_ : g) (LWCRet kt w) = case sortedLogicalKind ks sig kt of
    KindSorted s _ -> SCCons (SERet s) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks sig (_ : g) (LWCTypeR kt w) = case sortedLogicalKind ks sig kt of
    KindSorted s _ -> SCCons (SETypeR s) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks@(KernelSorted hk _ _ _ _) sig (_ : g) (LWCCoer k1 k2 w) = case hk k1 of
    KindSorted s1 _ -> case hk k2 of
        KindSorted s2 _ -> SCCons (SECoer s1 s2) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks@(KernelSorted hk _ _ _ _) sig (_ : g) (LWCCoerR k1 k2 w) = case hk k1 of
    KindSorted s1 _ -> case hk k2 of
        KindSorted s2 _ -> SCCons (SECoerR s1 s2) (sortedLogicalWfCtx ks sig g w)
