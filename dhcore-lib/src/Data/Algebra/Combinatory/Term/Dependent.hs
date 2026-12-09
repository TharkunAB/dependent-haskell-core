{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The term model of the unified combinator calculus as a combinatory
algebra up to 'CombConv' ('combTermIsCombinatoryAlgebra'). The law record
'IsCombinatoryAlgebra' is in "Data.Algebra.Combinatory.Dependent";
this module re-exports it.

See Note [The combinator term model].
-}
module Data.Algebra.Combinatory.Term.Dependent (
    -- * Combinatory algebras up to an equivalence
    IsCombinatoryAlgebra (..),

    -- * The term model
    combTermIsCombinatoryAlgebra,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Combinator.Confluence.Dependent (
    CombConv (..),
    CombStep (..),
    combConvAppL,
    combConvAppR,
    combConvSym,
    combConvTrans,
 )
import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))

{- Note [The combinator term model]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The carrier is the syntax 'CombTerm', the application is the constructor
'CApp', and the equivalence is convertibility 'CombConv'. The K and S laws
hold by one forward step each ('CStepK', 'CStepS'). The evaluator
'caApply' returns the term @CApp x y@ and 'Refl'. The laws hold only up
to 'CombConv', because @CApp (CApp (CComb CK) x) y@ is a different term
from @x@. See Note [Combinatory algebra up to an equivalence] in
"Data.Algebra.Combinatory.Dependent" for the record and for the choice of
retained arguments: 'CCFwd' and 'CCBwd' store the intermediate terms but
not the source, so symmetry ('combConvSym') keeps the left endpoint.

Non-triviality (@K@ and @S@ are not convertible) comes from
"Data.Combinator.Nontrivial.Dependent" (Slice 13a).
-}

-- | The term model: combinator terms under 'CApp' with 'CComb' 'CK' and 'CComb' 'CS', up to 'CombConv'.
combTermIsCombinatoryAlgebra :: IsCombinatoryAlgebra CombTerm CApp (CComb CK) (CComb CS) CombConv
combTermIsCombinatoryAlgebra =
    MkIsCombinatoryAlgebra
        { caApply = \x y -> Reveal (CApp x y) Refl
        , caRefl = \_ -> CCRefl
        , caSym = combConvSym
        , caTrans = combConvTrans
        , caAppL = combConvAppL
        , caAppR = combConvAppR
        , caK = \x -> CCFwd x CStepK CCRefl
        , caS = \x y z -> CCFwd (CApp (CApp x z) (CApp y z)) CStepS CCRefl
        }
