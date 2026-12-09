{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Re-export of "Data.Logic.SystemT.Dependent", which holds the definitions.
module DHCore.Dep.Hilbert.SystemT (
    -- * System T typing and weak-head operational semantics
    HasSysT (..),
    tApp,
    TWhnfStep (..),
    TWhnfStepsTo (..),
    tWhnfStepsTrans,
    tWhnfStepsAppL,
    IsNumeral (..),
    HaltsNat (..),

    -- * Gödel (1958) hereditary functional model and certified operational evaluation
    Sem,
    natRec,
    evalSysT,
    evalSysTAdd,
    evalSysTMul,
    EvalWhnfRes (..),
    evalWhnfCert,
    evalNumeralCert,

    -- * Derived System T combinators and verified arithmetic (tAdd, tMul)
    tI,
    tB,
    tC,
    TAddTerm,
    tAddTerm,
    tAddTyped,
    TMulTerm,
    tMulTerm,
    tMulTyped,
    natToTTermTyped,

    -- * Verified inclusion homomorphisms across the stratified certificate lattice
    embedBCItoBCK,
    embedBCItoBCIW,
    embedBCKtoSK,
    embedBCIWtoSK,
    closedEraseTTerm,
    eraseWhnfStep,
    eraseWhnfSteps,
    SystemTProbeResult (..),
    embedSystemTtoLam,
    embedSystemTtoMhs,
    embedSystemTtoSK,
    embedSystemTtoIota,
) where

import Data.Logic.SystemT.Dependent
