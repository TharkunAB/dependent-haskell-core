{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Re-export of "Data.Logic.LF.Properties.Dependent", which holds the definitions.
module DHCore.Dep.Hilbert.LF (
    -- * Structural equality soundness
    eqObjSound,
    eqFamSound,
    eqKindSound,

    -- * Declarative signature/context lookup and conversion judgments
    LookupKind (..),
    LookupFam (..),
    LookupCtx (..),
    LookupRule (..),
    ObjConv (..),
    FamConv (..),
    WfLFKind (..),
    HasLFKind (..),
    HasLFType (..),

    -- * Lookup and conversion-certificate soundness
    lookupKindSound,
    lookupFamSound,
    lookupCtxSound,
    lookupRuleSound,
    checkLOEqSound,
    checkLFEqSound,

    -- * Bidirectional checker soundness (100% total)
    wfLFKindAtSound,
    synthLFFamAtSound,
    synthLFObjAtSound,
    wfLFKindSound,
    synthLFFamSound,
    synthLFObjSound,
    checkLFObjSound,

    -- * Canonical LF signature for implicational logic and proof examples
    sigHilbertLF,
    formToLFObj,
    lfProofIdObj,
    lfProofIdTy,
    lfBetaCastObj,
    lfBetaCastTy,
) where

import Data.Logic.LF.Properties.Dependent
