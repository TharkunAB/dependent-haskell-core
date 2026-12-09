{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Re-export of "Data.Logic.Hilbert.Certificate.Properties.Dependent", which holds the definitions.
module DHCore.Dep.Hilbert.Cert (
    -- * Existential closed Hilbert witness and verified proof tape
    SomeClosedHilbert (..),
    ProvedTape (..),
    lookupTapeSound,
    checkMPArgsSound,
    checkMPSound,
    checkCDArgsSound,
    checkCDSound,
    checkSubstArgSound,
    checkStepSound,
    checkHilbertNextSound,
    checkHilbertStepsSound,
    checkHilbertCertSound,

    -- * Exact prefix bit-length and lossless codec round-trip
    lenEncodeNatAcc,
    lenEncodeFormAcc,
    lenEncodeFSubstAcc,
    lenEncodeStepAcc,
    lenEncodeCertAcc,
    certBitLenExact,
    decodeNatAtFuel,
    decodeFormAtFuel,
    decodeFSubstAtFuel,
    decodeStepAtFuel,
    decodeCertAtFuel,
    certBitsRoundTrip,

    -- * Canonical compact Hilbert certificates
    certIdentityBCI,
    certIdentitySK,
    certComposeBB_BCI,
) where

import Data.Logic.Hilbert.Certificate.Properties.Dependent
