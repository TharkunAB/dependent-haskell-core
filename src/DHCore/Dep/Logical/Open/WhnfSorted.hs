{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Weak head normalization with the identity hypotheses discharged by
sortedness (step 13b-3e, part e8). See Note [Sorted weak head
normalization].
-}
module DHCore.Dep.Logical.Open.WhnfSorted (
    logicalWhnfSorted,
) where

import DHCore.Dep.Context
import DHCore.Dep.Logical.Neutral (Whnf)
import DHCore.Dep.Logical.Open.Fundamental (logicalWhnf)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..))
import DHCore.Dep.Logical.SortedIdEntry (idFixes (..))
import DHCore.Dep.Logical.SortedIdKernel (idLawE (..), idLawTy (..))
import DHCore.Dep.Logical.SortedKernelSpec (KernelSorted (..))
import DHCore.Dep.Logical.SortedLogical (sortedLogicalHasType (..), sortedLogicalType (..), sortedLogicalWfCtx (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalWfCtx (..), LogicalWfSig (..))
import DHCore.Dep.Sig
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import GHC.List (List)

{- Note [Sorted weak head normalization]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'logicalWhnf' in "DHCore.Dep.Logical.Open.Fundamental" takes 'IdFixes' and
the identity equations of the action on the term and on its type as
hypotheses. See Note [Open weak head normalization] there.
'logicalWhnfSorted' discharges them:

* 'sortedLogicalWfCtx' gives the sorted context from 'LogicalWfCtx'.
* 'idFixes' gives 'IdFixes' from 'LogicalWfCtx' and the sorted context.
* 'sortedLogicalHasType' and 'sortedLogicalType' give the sortedness of
  the term and of its type. 'idLawE' and 'idLawTy' then give the two
  identity equations.

The only hypothesis left is 'KernelSorted'. The fold in
"DHCore.Dep.Logical.SortedKernel" proves it from 'SortedHyp'. See Note
[The KernelSorted record] in "DHCore.Dep.Logical.SortedKernelSpec".
-}

-- | 'logicalWhnf' without the identity hypotheses. See Note [Sorted weak head normalization].
logicalWhnfSorted ::
    KernelSorted ->
    foreach (sig :: Sig) (g :: List Entry) (lvl :: Level) (e :: Expr) (a :: Ty) ->
    LogicalWfSig sig ->
    NoTypeVarCtx g ->
    LogicalWfCtx sig g ->
    NoCoer g ->
    LogicalHasType sig g lvl e a ->
    Whnf sig g e
logicalWhnfSorted ks sig g lvl e a lws ntv wf nc der =
    logicalWhnf
        sig
        g
        lvl
        e
        a
        lws
        ntv
        wf
        nc
        (idFixes g wf (sortedLogicalWfCtx ks sig g wf))
        (idLawE g e wf (sortedLogicalHasType ks sig g (sortedLogicalWfCtx ks sig g wf) e der))
        (idLawTy g a wf (sortedLogicalType ks sig g (sortedLogicalWfCtx ks sig g wf) e der))
        der
