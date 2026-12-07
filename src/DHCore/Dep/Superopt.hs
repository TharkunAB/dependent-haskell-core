{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Public facade for contextual, proof-carrying superoptimization in the
Dependent Core kernel.

Composes:

  * Core-to-Core typing-preserving passes ("DHCore.Dep.Superopt.Core"):
    Pass A ('Apart'-refuted GADT branch pruning), Pass B1 (known-constructor
    case reduction), Pass B2 (contextual case reuse soundness), Pass B3
    (phantom-index single-constructor rebox elimination via 'RolesSig'),
    Pass B4 (non-duplicating case-of-case fusion), Pass C1/C2
    (termination-guarded proof and branch-invariant case elimination with
    explicit divergence counterexamples), and Pass D3 (bounded closed
    'StepsTo' constant folding).
  * Type-directed lowering and BLC superoptimization
    ("DHCore.Dep.Superopt.Lower"): Pass A scoped dead-branch lowering,
    Pass D1 retained-match refinement-coercion stripping ('stripCaseR'),
    and Pass D2 arbitrary-scope verified CSE hoisting ('applyHoistPlan',
    'verifySuperoptBLCWithPlan').
-}
module DHCore.Dep.Superopt (
    -- * Re-exported syntax, Core passes, and lowering proofs
    module DHCore.Dep.Superopt.Syntax,
    module DHCore.Dep.Superopt.Core,
    module DHCore.Dep.Superopt.Lower,

    -- * Unified end-to-end entry points
    SuperoptBLCResult (..),
    superoptToBLCWithPlan,
    superoptToBLC,
) where

import DHCore.Dep.Comb.Lambda (LTerm)
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Superopt.Core
import DHCore.Dep.Superopt.Lower
import DHCore.Dep.Superopt.Syntax
import DHCore.Dep.Syntax (Expr, Ty)
import DHCore.Dep.Typing (HasType, WfSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))

{- | End-to-end result of proof-carrying superoptimization from a closed
'HasType' derivation: the optimized Core expression, its preserved 'HasType'
derivation (exportable to @.lfdag@), the type-directed lowered 'LTerm', and
the machine-checked 'VerifiedSuperoptBLC' certificate.
-}
type SuperoptBLCResult :: Sig -> Ty -> Type
data SuperoptBLCResult sig ty where
    MkSuperoptBLCResult ::
        foreach (eOpt :: Expr) ->
        HasType sig [] eOpt ty ->
        foreach (lowered :: LTerm) ->
        VerifiedSuperoptBLC lowered ->
        SuperoptBLCResult sig ty

{- | Run Core-to-Core superoptimization, type-directed lowering ('superLowerVerified'),
and kernel-verified BLC superoptimization ('verifySuperoptBLCWithPlan') using an
externally mined 'HoistPlan'.
-}
superoptToBLCWithPlan ::
    forall ty.
    foreach (sig :: Sig) ->
    WfSig sig ->
    Nat ->
    HoistPlan ->
    foreach (e :: Expr) ->
    HasType sig [] e ty ->
    SuperoptBLCResult sig ty
superoptToBLCWithPlan sig ws foldFuel plan e d =
    case superoptClosedCore sig ws foldFuel e d of
        MkSuperoptCore eOpt dOpt ->
            case superLowerVerified sig [] Zero eOpt dOpt of
                MkLoweredTerm (Is lowered) np ->
                    MkSuperoptBLCResult eOpt dOpt lowered (verifySuperoptBLCWithPlan plan lowered np)

-- | Run end-to-end proof-carrying superoptimization using the built-in kernel 'autoHoistPlan'.
superoptToBLC ::
    forall ty.
    foreach (sig :: Sig) ->
    WfSig sig ->
    Nat ->
    foreach (e :: Expr) ->
    HasType sig [] e ty ->
    SuperoptBLCResult sig ty
superoptToBLC sig ws foldFuel e d =
    case superoptClosedCore sig ws foldFuel e d of
        MkSuperoptCore eOpt dOpt ->
            case superLowerVerified sig [] Zero eOpt dOpt of
                MkLoweredTerm (Is lowered) np ->
                    let plan = autoHoistPlan (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) lowered
                     in MkSuperoptBLCResult eOpt dOpt lowered (verifySuperoptBLCWithPlan plan lowered np)
