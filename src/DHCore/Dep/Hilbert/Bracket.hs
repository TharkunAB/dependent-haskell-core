{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Re-export of "Data.Logic.Hilbert.Bracket.Dependent", which holds the definitions.
module DHCore.Dep.Hilbert.Bracket (
    -- * Resource-indexed contexts and basis aliases
    LinCtx,
    IntCtx,
    BasisBCI,
    BasisBCK,
    BasisBCIW,
    AllEmpty (..),
    LinShape (..),
    SplitLin (..),
    SplitRel (..),
    EmptySplit (..),
    EmptySplitRel (..),
    mkEmptySplitL,
    mkEmptySplitShape,
    splitShape,
    SingleVar (..),
    AffineVar (..),
    LookupInt (..),

    -- * Hilbert derivations across the 4-corner lattice (BCI, BCK, BCIW, SK)
    HilbertBCI (..),
    HilbertBCK (..),
    HilbertBCIW (..),
    HilbertSK (..),
    Hilbert (..),
    SomeHilbertBCI (..),
    SomeHilbertBCK (..),
    SomeHilbertBCIW (..),
    SomeHilbertSK (..),
    HI_BCK,
    HI_SK,
    HB_SK,
    HC_SK,
    HW_SK,
    hIBCK,
    hISK,
    hBSK,
    hCSK,
    hWSK,

    -- * Natural deduction across BCI, BCK, BCIW, and SK
    HasNDBCI (..),
    HasNDBCK (..),
    HasNDBCIW (..),
    HasNDSK (..),

    -- * Unshifting unused slots and constructive Deduction Theorems (typed bracket abstraction)
    unshiftHilbertBCI,
    unshiftHilbertBCK,
    unshiftHilbertBCIW,
    deductionBCI,
    deductionBCK,
    deductionBCIW,
    deductionSK,
    ndToHilbertBCI,
    ndToHilbertBCK,
    ndToHilbertBCIW,
    ndToHilbertSK,

    -- * Converse Hilbert-to-ND soundness and diamond tier embeddings
    hilbertToNDBCI,
    hilbertToNDBCK,
    hilbertToNDBCIW,
    hilbertToNDSK,
    bciToBCK,
    bciToBCIW,
    bckToSK,
    bciwToSK,

    -- * Sound erasure into DHCore.Dep.Comb.Elim.InBasis
    eraseHilbertBCI,
    eraseHilbertBCK,
    eraseHilbertBCIW,
    eraseHilbertSK,

    -- * Substitution and shifting admissibility
    substHilbertBCI,
    substHilbertBCK,
    substHilbertBCIW,
    substHilbertSK,
    substHilbert,
    shiftHilbertBCI,
    shiftHilbertBCK,
    shiftHilbertBCIW,
    shiftHilbertSK,
    shiftHilbert,
) where

import Data.Logic.Hilbert.Bracket.Dependent
