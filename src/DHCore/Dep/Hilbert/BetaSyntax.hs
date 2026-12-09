{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Re-export of "Data.Logic.Hilbert.OnePoint.Dependent", which holds the definitions.
module DHCore.Dep.Hilbert.BetaSyntax (
    -- * Bits and binary one-point combinator trees
    Bit (..),
    BetaTree (..),
    sizeTree (..),
    encodeBetaAcc (..),
    encodeBetaBits (..),
    decodeBetaStep (..),
    decodeBetaApp (..),
    decodeBetaAt (..),
    decodeBetaFinish (..),
    lenBits (..),
    decodeBetaBits (..),
    expandBetaTree (..),

    -- * Path-directed pure-beta reducer and compositional normal-form table
    RedexPath (..),
    stepAt (..),
    stepsAt (..),
    InterComb (..),
    interPTerm (..),

    -- * One-point combinator bases across the 4-corner square (zeta, kappa, rho, iota)
    BasisKind (..),
    CombName (..),
    RhoPrim (..),
    RhoR (..),
    RhoCB (..),
    rhoPrimTree (..),
    rhoRTree (..),
    rhoCBTree (..),
    BasisComb (..),
    basisLeaf (..),
    combPTerm (..),
    basisCombTree (..),
    basisScheme (..),
    zetaLam,
    zetaB,
    zetaC,
    zetaI,
    zetaScheme,
    compileBCIToZeta (..),
    kappaLam,
    kappaI,
    kappaK,
    kappaC,
    kappaB,
    kappaScheme,
    compileBCKToKappa (..),
    rhoLam,
    rhoT,
    rhoQ,
    rhoI,
    rhoJ,
    rhoR,
    rhoC,
    rhoB,
    rhoW,
    compileBCIWToRho (..),
    iotaLam,

    -- * Hindley (1989) Condensed Detachment type inference on BetaTree
    inferBetaApp (..),
    inferBetaTree (..),
    substMaybeForm (..),
    substLinCtx (..),
    shiftMaybeForm (..),
    shiftLinCtx (..),

    -- * Typed System T combinators and stratified certificate tiers
    TTy (..),
    TTerm (..),
    natToTTerm (..),
    isZeroTag (..),
    formToTTy (..),
    htermToTTerm (..),
    eraseTTermToLam (..),
    natToScottBoolLam (..),
    CertTier (..),
    tierJoin (..),
    classifyHTerm (..),
) where

import Data.Logic.Hilbert.OnePoint.Dependent
