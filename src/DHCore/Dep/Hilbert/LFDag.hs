{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Re-export of "Data.Logic.LF.Dag.Properties.Dependent", which holds the definitions.
module DHCore.Dep.Hilbert.LFDag (
    -- * Acyclicity and specification unfolding lemmas
    LEInc (..),
    DRefsBelow (..),
    FamRefsBelow (..),
    TapeAcyclic (..),
    weakenDRB,
    weakenFRB,
    substDRBObj,
    substDRBFam,
    liftFamZeroRefs,
    lookupDagLT,
    substDRefAboveObj,
    substDRefAboveFam,
    substDRefAboveObjInc,
    substDRefAboveFamInc,
    unfoldLiftObj,
    unfoldLiftFam,
    unfoldObjCon,
    unfoldObjVar,
    unfoldObjApp,
    unfoldFamCon,
    unfoldFamPi,
    unfoldFamApp,
    unfoldLookupObj,
    unfoldSubstDagObj,
    unfoldSubstDagFam,
    ltNotEq,
    eqDagObjSound,
    eqDagFamSound,
    eqNatRefl,

    -- * Verified DAG tape and soundness into declarative Edinburgh LF
    ValidDagTape (..),
    lookupValidDag,
    checkDagArgsSound,
    checkDagEntrySound,
    checkLFDagStepsSound,
    checkLFDagToLF,

    -- * Bijective-base-2 prefix bit codec exact length and round-trip
    divMod2Sound,
    divMod2LE,
    lenEncodeBinNatAt,
    lenEncodeNatListAcc,
    lenEncodeDagEntryAcc,
    lenEncodeLFDagAcc,
    lfDagBitLenExact,
    decodeBinNatAtFuel,
    decodeNatListAtFuel,
    decodeDagEntryAtFuel,
    decodeLFDagAtFuel,
    lfDagBitsRoundTrip,

    -- * Example flat DAG LF certificate in sigHilbertLF
    dagHilbertExample,
    dagHilbertExampleTy,
) where

import Data.Logic.LF.Dag.Properties.Dependent
