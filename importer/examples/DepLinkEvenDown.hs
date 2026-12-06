{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

{- | Downstream Dependent Haskell module for multi-module @.ohs@ linking
tests. Its types need reductions of the upstream group 'evenN' and 'oddN',
and of the local group 'evenAgain' and 'oddAgain', which calls 'evenN'.
-}
module DepLinkEvenDown (
    evenTwo,
    oddThree,
    stepTwo,
    evenAgain (..),
    oddAgain (..),
    againTwo,
    againUp,
    againOdd,
) where

import DepLinkEven (IsTrue (..), Nat (..), evenN (..), oddN (..))

-- | A closed reduction of 'evenN'.
evenTwo :: IsTrue (evenN (S (S Z)))
evenTwo = Yes

-- | A closed reduction of 'oddN'.
oddThree :: IsTrue (oddN (S (S (S Z))))
oddThree = Yes

-- | An open reduction: two steps through the group give 'evenN' again.
stepTwo :: foreach (n :: Nat) -> IsTrue (evenN n) -> IsTrue (evenN (S (S n)))
stepTwo _ p = p

{- | 'True' after an even number of steps. With 'False', the upstream
function 'evenN' gives the result.
-}
evenAgain :: Bool -> Nat -> Bool
evenAgain False k = evenN k
evenAgain True Z = True
evenAgain True (S k) = oddAgain k
{- The pragmas keep the group: GHC can otherwise inline one member into
the other, and the group splits.
-}
{-# NOINLINE evenAgain #-}

{-# NOINLINE oddAgain #-}

-- | 'True' after an odd number of steps.
oddAgain :: Nat -> Bool
oddAgain Z = False
oddAgain (S k) = evenAgain True k

-- | A reduction of the local group.
againTwo :: IsTrue (evenAgain True (S (S Z)))
againTwo = Yes

-- | A reduction of the local group, then of the upstream group.
againUp :: IsTrue (evenAgain False (S (S Z)))
againUp = Yes

-- | A reduction of the second member of the local group.
againOdd :: IsTrue (oddAgain (S Z))
againOdd = Yes
