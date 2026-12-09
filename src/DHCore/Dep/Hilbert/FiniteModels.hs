{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Re-export of "Data.Logic.Hilbert.FiniteModels.Dependent", which holds the definitions.
module DHCore.Dep.Hilbert.FiniteModels (
    -- * Model 1: BCI
    AtomBCI,
    SemBCI,
    bciSound (..),
    noBCIDerivK (..),
    noBCIDerivW (..),

    -- * Model 2: BCK
    AtomBCK,
    SemBCK,
    bckSound (..),
    noBCKDerivW (..),

    -- * Model 3: BCIW
    AtomBCIW,
    SemBCIW,
    bciwSound (..),
    noBCIWDerivK (..),

    -- * Model 4: SK
    AtomSK,
    SemSK,
    skSound (..),
    noPeirceSK (..),
) where

import Data.Logic.Hilbert.FiniteModels.Dependent
