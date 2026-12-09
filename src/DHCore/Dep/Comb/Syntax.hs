{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Re-export of "Data.Combinator.Dependent", which holds the definitions.
module DHCore.Dep.Comb.Syntax (
    -- * MicroHs combinator basis and terms
    CombOp (..),
    CombTerm (..),
    opTag (..),
    tagToOp (..),
    eqNat (..),
    eqCombOp (..),
    orBool (..),
    andBool (..),
    memCombOp (..),
    chooseComb (..),
    chooseMaybe (..),
    fromMaybeComb (..),
    isComb (..),
    matchOpAppHead (..),
    matchOpApp (..),
    isOpOp (..),
    matchOpOpApp (..),
    elimOp (..),
    mapElimOp (..),
    appSpine (..),
    appSpineRev (..),
    probeListC (..),
    appProbesC (..),

    -- * Parallel substitution for open combinator terms
    lookupTailC (..),
    psubstComb (..),

    -- * Turner / MicroHs bracket abstraction
    aK (..),
    aS' (..),
    aC' (..),
    aB (..),
    aBAfterO (..),
    aBAfterY (..),
    aC (..),
    aCApp (..),
    aS (..),
    aSAfterK (..),
    aSK (..),
    aSNonK1 (..),
    aSCheckB (..),
    abstract0 (..),
    compileOpen (..),
    improveTApp (..),
    improveTOp (..),
    improveTKApp (..),
    improveTKApp2 (..),
    improveTKApp3 (..),
    improveT (..),
    compileOpt (..),

    -- * CakeML-style one-by-one combinator elimination
    defOf (..),
    elimK4 (..),
    elimK3 (..),
    elimK2 (..),
    elimO (..),
    elimJ (..),
    elimR (..),
    elimP (..),
    elimZ (..),
    elimU (..),
    elimA (..),
    elimC'B (..),
    elimC' (..),
    elimB' (..),
    elimS' (..),
    elimC (..),
    elimB (..),
    lowerToSKIBCY (..),
    lowerToSKIY (..),
    elimY (..),
    lowerToSKI (..),
    elimI (..),
    lowerToSK (..),

    -- * Complete development for Takahashi confluence
    devComb (..),
) where

import Data.Combinator.Dependent
