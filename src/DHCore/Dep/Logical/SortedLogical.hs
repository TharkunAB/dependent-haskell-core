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
import DHCore.Dep.Syntax (Expr, Kind (..), Ty)
import DHCore.Dep.Syntax.Desc (toDescE (..), toDescK (..), toDescTy (..))
import DHCore.Dep.Typing (Entry (..))
import GHC.List (List)

-- | A logical kinding judgment is sorted.
sortedLogicalKind :: forall lvl k. KernelSorted -> foreach (sig :: Sig) (g :: List Entry) (t :: Ty) -> LogicalKind sig g lvl t k -> SortedIn g (toDescTy t)
sortedLogicalKind (KernelSorted hk _ _) sig g t d = hk sig g t (logicalToHasKind sig d)

-- | A logical typing judgment is sorted.
sortedLogicalHasType :: forall lvl a. KernelSorted -> foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> LogicalHasType sig g lvl e a -> SortedIn g (toDescE e)
sortedLogicalHasType (KernelSorted _ ht _) sig g e d = ht sig g e (logicalToHasType sig d)

-- | A logical index kind is sorted.
sortedLogicalIdxKind :: KernelSorted -> foreach (sig :: Sig) (g :: List Entry) (k :: Kind) -> LogicalWfIdxKind sig g k -> SortedIn g (toDescK k)
sortedLogicalIdxKind (KernelSorted _ _ wk) sig g k w = wk sig g k (logicalIdxToWfKind sig w)

-- | A logical context is sorted.
sortedLogicalWfCtx :: KernelSorted -> foreach (sig :: Sig) (g :: List Entry) -> LogicalWfCtx sig g -> SortedCtx g
sortedLogicalWfCtx _ _ [] LWCNil = SCNil
sortedLogicalWfCtx ks sig (EType KType : g) (LWCType w) =
    SCCons (SEType (sCon (argsNil (clsList g)))) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks sig (EType k : g) (LWCTypeIdx wk w) =
    SCCons (SEType (sortedLogicalIdxKind ks sig g k wk)) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks sig (ETerm a : g) (LWCTerm kt w) =
    SCCons (SETerm (sortedLogicalKind ks sig g a kt)) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks sig (ETerm _ : g) (LWCTermPrim w) =
    SCCons (SETerm (sCon (argsNil (clsList g)))) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks sig (ERet a : g) (LWCRet kt w) =
    SCCons (SERet (sortedLogicalKind ks sig g a kt)) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks sig (ETypeR a : g) (LWCTypeR kt w) =
    SCCons (SETypeR (sortedLogicalKind ks sig g a kt)) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks@(KernelSorted hk _ _) sig (ECoer t1 t2 : g) (LWCCoer k1 k2 w) =
    SCCons (SECoer (hk sig g t1 k1) (hk sig g t2 k2)) (sortedLogicalWfCtx ks sig g w)
sortedLogicalWfCtx ks@(KernelSorted hk _ _) sig (ECoerR t1 t2 : g) (LWCCoerR k1 k2 w) =
    SCCons (SECoerR (hk sig g t1 k1) (hk sig g t2 k2)) (sortedLogicalWfCtx ks sig g w)
