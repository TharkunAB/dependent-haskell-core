{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Re-export of "Data.Logic.Hilbert.Detachment.Dependent", which holds the definitions.
module DHCore.Dep.Hilbert.Detachment (
    -- * Equality and substitution algebra
    eqNatTrue,
    eqNatFalseNeq,
    eqFormSound,
    eqFormRefl,
    applyFSNil,
    lookupCompFSubst,
    applyCompFSubst,
    applyNoOccurs,
    occursShiftAbove,
    applyCombLeft,
    applyCombRight,

    -- * Unification soundness, idempotent MGU principality, and completeness
    unifyFormSound,
    unifyMGUSound,
    unifyFormMGU,
    unifyMGUPrincipal,
    occursNotUnifiable,
    UnifyResult (..),
    unifyFormComplete,
    unifyMGUComplete,

    -- * Hindley-Meredith Condensed Detachment (Rule D)
    hilbertApp,
    condensedDetachSound,
    DetachResult (..),
    condensedDetachPrincipal,
) where

import Data.Logic.Hilbert.Detachment.Dependent
