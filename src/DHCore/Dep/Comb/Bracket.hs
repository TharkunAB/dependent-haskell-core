{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Re-export of "Data.Combinator.Bracket.Dependent", which holds the definitions.
module DHCore.Dep.Comb.Bracket (
    -- * Substitution and bracket-abstraction soundness in SKIBCY
    psubstCombNil,
    aBSound,
    aCSound,
    aSSound,
    abstract0App,
    improveTSound,

    -- * Strictly-positive closure simulation
    Sim (..),
    SimProbeAppResult (..),
    simLamInv,
    simYInv,
    simProbe,
    simProbeApp,
    simCompileOpt,
    lamStepTarget,
    simStep,
    simSteps,
    simAppProbes,

    -- * Stage 2 end-to-end theorems across every combinator layer
    lamProbeToSKIBCY,
    lamProbeToMhs,
    lamProbeToSKIY,
    lamProbeToSKI,
    lamProbeToSK,
) where

import Data.Combinator.Bracket.Dependent
