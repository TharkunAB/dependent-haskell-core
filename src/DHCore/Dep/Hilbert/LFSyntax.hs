{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Re-export of "Data.Logic.LF.Dependent", which holds the definitions.
module DHCore.Dep.Hilbert.LFSyntax (
    -- * Compact LF / lambda-Pi-modulo syntax
    LFKind (..),
    LFFam (..),
    LFObj (..),
    LOEq (..),
    LFEq (..),
    LFSig (..),
    LFCtx,

    -- * Structural sizes (fuel bounds)
    lfFamSize (..),
    lfKindSize (..),
    lfObjSize (..),

    -- * De Bruijn shifting and substitution
    shiftObj (..),
    shiftFam (..),
    shiftKind (..),
    shiftLOEq (..),
    shiftLFEq (..),
    substObjVar (..),
    substObj (..),
    substFam (..),
    substKind (..),
    substLOEq (..),
    substLFEq (..),

    -- * Structural boolean equality
    eqObj (..),
    eqFam (..),
    eqKind (..),

    -- * Signature and context lookup
    sigFamDecls (..),
    sigObjDecls (..),
    sigRules (..),
    lookupKind (..),
    lookupFam (..),
    shiftMaybeFam (..),
    lookupCtx (..),
    lookupRule (..),

    -- * Conversion-certificate checking (beta + signature rewrite rules)
    checkLOEqSym (..),
    checkLOEqTransArgs (..),
    checkLOEqTrans2 (..),
    checkLOEqTrans1 (..),
    checkLOEqLam (..),
    checkLOEqApp2 (..),
    checkLOEqApp1 (..),
    checkLOEq (..),
    checkLFEqSym (..),
    checkLFEqTransArgs (..),
    checkLFEqTrans2 (..),
    checkLFEqTrans1 (..),
    checkLFEqPi2 (..),
    checkLFEqPi1 (..),
    checkLFEqApp2 (..),
    checkLFEqApp1 (..),
    checkLFEqRuleArgs (..),
    checkLFEqRule (..),
    checkLFEq (..),

    -- * Fuel-bounded total LF checker and top-level API
    eqFamCheck (..),
    wfLFKindPi (..),
    wfLFKindAt (..),
    synthLFFamPi (..),
    synthLFFamAppCheck (..),
    synthLFFamApp2 (..),
    synthLFFamApp1 (..),
    synthLFFamAt (..),
    synthLFObjLam2 (..),
    synthLFObjLam1 (..),
    synthLFObjAppCheck (..),
    synthLFObjApp2 (..),
    synthLFObjApp1 (..),
    synthLFObjCastCheck (..),
    synthLFObjCast2 (..),
    synthLFObjCast1 (..),
    synthLFObjAt (..),
    wfLFKind (..),
    synthLFFam (..),
    synthLFObj (..),
    checkLFObjRes (..),
    checkLFObj (..),
) where

import Data.Logic.LF.Dependent
