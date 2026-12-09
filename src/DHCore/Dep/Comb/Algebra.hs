{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Re-export of "Data.Algebra.Combinatory.Term.Dependent", which holds the definitions.
module DHCore.Dep.Comb.Algebra (
    -- * Combinatory algebras up to an equivalence
    IsCombinatoryAlgebra (..),

    -- * The term model
    combTermIsCombinatoryAlgebra,
) where

import Data.Algebra.Combinatory.Term.Dependent
