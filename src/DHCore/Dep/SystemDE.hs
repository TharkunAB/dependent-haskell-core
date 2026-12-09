{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -freduction-depth=2000 #-}

{- | Public facade for the Slice 10b System DE logical soundness development.

Re-exports the first-order syntax, erasure, Takahashi-confluent parallel
reduction, stratified System DE typing and scoped equality reflection
(@%L@/@%P@ + Variant A @L0@/@L1@ universe stratification), first-order
normalization/canonical-forms/consistency theorems, progress, erasure
simulation, call-by-need adequacy, executable fail-closed Variant A
@-XLogicalTypes@ checker, flagship verified terms, and formal necessity
counterexamples.

Also certifies by cross-module type-level evaluation ('Refl') that
'checkLogicalSigDE' / 'checkLogicalTy' accept the standard positive signature
and reject all four @SystemDELogicalSoundnessBypasses@ plus @TRUSTED@,
@TERMINATING@, and direct negative recursion.

Design authority: Yiyun Liu and Stephanie Weirich, "Dependently-Typed
Programming with Logical Equality Reflection" (ICFP 2023) and Variant A
@-XLogicalTypes@ universe stratification.
-}
module DHCore.Dep.SystemDE (
    module DHCore.Dep.SystemDE.Syntax,
    module DHCore.Dep.SystemDE.Par,
    module DHCore.Dep.SystemDE.Typing,
    module DHCore.Dep.SystemDE.LogicalRel,
    module DHCore.Dep.SystemDE.Soundness,

    -- * Certified Variant A checker evaluations
    sigNatTreeListVecOk,
    bypass1Rejected,
    bypass2Rejected,
    bypass3Rejected,
    bypass4aRejected,
    bypass4bRejected,
    trustedBypassRejected,
    terminatingBypassRejected,
    directNegRejected,
) where

import DHCore.Dep.SystemDE.LogicalRel
import DHCore.Dep.SystemDE.Par
import DHCore.Dep.SystemDE.Soundness
import DHCore.Dep.SystemDE.Syntax
import DHCore.Dep.SystemDE.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | Certified proof that the standard positive signature passes.
sigNatTreeListVecOk :: checkLogicalSigDE sigNatTreeListVec :~: CheckOk
sigNatTreeListVecOk = Refl

-- | Certified proof that Bypass 1 (@Op@ + @Bad@) is rejected.
bypass1Rejected :: checkLogicalSigDE sigBypass1OpBad :~: CheckFail ErrNonPositiveWrapper
bypass1Rejected = Refl

-- | Certified proof that Bypass 2 (@BadTheta@) is rejected.
bypass2Rejected :: checkLogicalSigDE sigBypass2BadTheta :~: CheckFail ErrNonPositiveTheta
bypass2Rejected = Refl

-- | Certified proof that Bypass 3 (@ImpredTheta@) is rejected.
bypass3Rejected :: checkLogicalSigDE sigBypass3ImpredTheta :~: CheckFail ErrImpredicativeTheta
bypass3Rejected = Refl

-- | Certified proof that Bypass 4a (@BadOpenFam@) is rejected.
bypass4aRejected :: checkLogicalSigDE sigBypass4BadOpenFam :~: CheckFail ErrOpenTypeFamily
bypass4aRejected = Refl

-- | Certified proof that Bypass 4b (@OpenF ()@) is rejected.
bypass4bRejected ::
    checkLogicalTy
        sigOpenFOnly
        (LTCon (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) [LTCon (Succ Zero) []])
        :~: CheckFail ErrOpenTypeFamily
bypass4bRejected = Refl

-- | Certified proof that @TRUSTED@ datatypes are rejected.
trustedBypassRejected :: checkLogicalSigDE sigTrustedBypass :~: CheckFail ErrTrustedOrTerminating
trustedBypassRejected = Refl

-- | Certified proof that @TERMINATING@ datatypes are rejected.
terminatingBypassRejected :: checkLogicalSigDE sigTerminatingBypass :~: CheckFail ErrTrustedOrTerminating
terminatingBypassRejected = Refl

-- | Certified proof that direct negative recursion @Mu = MkMu (Mu -> Void)@ is rejected.
directNegRejected :: checkLogicalSigDE sigDirectNegMu :~: CheckFail ErrNonPositiveDirect
directNegRejected = Refl
