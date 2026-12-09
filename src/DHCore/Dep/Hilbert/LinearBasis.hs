{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Re-export of "Data.Logic.Hilbert.OnePoint.LinearBasis.Dependent", which holds the definitions.
module DHCore.Dep.Hilbert.LinearBasis (
    -- * Pure-beta reduction on PTerm and bridge into DHCore.Dep.Comb.Iota
    PBetaStep (..),
    PBetaStepsTo (..),
    pBetaStepsTrans,
    pBetaStepsAppL,
    pBetaStepsAppR,
    pBetaStepsApp,
    pBetaStepsLam,
    ptermToLTermShift,
    ptermToLTermSubst,
    pBetaStepToCombBeta,
    pBetaStepsToCombBeta,

    -- * Path-directed pure-beta reduction tactic
    stepAtSound,
    stepsAtSound,
    reduceByPath,

    -- * Exact pure-beta normal-form derivations for the 4-corner bases (zeta, kappa, rho)
    zetaBRed,
    zetaCRed,
    zetaIRed,
    kappaIRed,
    kappaKRed,
    kappaCRed,
    kappaBRed,
    rhoTRed,
    rhoQRed,
    rhoIRed,
    rhoJRed,
    rhoRRed,
    rhoCRed,
    rhoBRed,
    rhoWRed,

    -- * Simple typability of zeta and kappa, plus Hindley inference soundness
    substNDBCI,
    shiftNDBCI,
    substNDBCK,
    shiftNDBCK,
    condensedDetachNDBCI,
    condensedDetachNDBCK,
    zetaTyped,
    zetaSchemeTyped,
    kappaTyped,
    kappaSchemeTyped,
    inferZetaTreeSound,
    inferKappaTreeSound,
    zetaBTyped,
    kappaITyped,

    -- * Untypability contrast for Barker's Iota (BCIWK / SK)
    iotaIotaUntypable,

    -- * Bit-code round-trip and Hilbert-to-one-point compilation simulations
    betaBitsRoundTrip,
    compileZetaSim,
    compileKappaSim,
    compileRhoSim,
) where

import Data.Logic.Hilbert.OnePoint.LinearBasis.Dependent
