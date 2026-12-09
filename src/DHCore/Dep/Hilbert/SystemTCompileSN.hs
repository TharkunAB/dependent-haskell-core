{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Re-export of "Data.Logic.SystemT.StrongNormalization.Dependent", which holds the definitions.
module DHCore.Dep.Hilbert.SystemTCompileSN (
    -- * Full non-deterministic one-step reduction for System T
    FullTStep (..),
    FullTSteps,
    fullStepTarget,
    fullStepsAppL,
    fullStepsAppR,
    whnfStepToFullSteps,
    whnfStepsToFullSteps,

    -- * Accessibility-based strong normalization
    SNT,
    snStep,
    snSteps,
    snAppL,
    snAppR,
    snZ,
    snSucc,

    -- * Girard-Tait reducibility candidates (CR1-CR3) and Urciuoli's recursor lemma
    NeutralT (..),
    NeutralAppStep (..),
    neutralAppStepInv,
    RedSN,
    RedInhab (..),
    CRProps (..),
    crProps,
    redToSN,
    redStep,
    cr3Neutral,
    StepOrUnSucc (..),
    accSOUFromSteps,
    snToAccSOU,
    accSOUToSN,
    redSucc,
    redK,
    redS,
    redRec,

    -- * Closed strong normalization theorem
    sysTRed,
    sysTStronglyNormalizes,

    -- * Open combinator strong normalization via simultaneous substitution
    FullTOpenStep (..),
    SNTOpen,
    EnvRedSN (..),
    SomeEnvRedSN (..),
    lookupEnvRedSN,
    mkCanonEnv,
    fundRedSNOpen,
    substTOFullStep,
    snPullbackSubstTO,
    openSysTStronglyNormalizes,
) where

import Data.Logic.SystemT.StrongNormalization.Dependent
