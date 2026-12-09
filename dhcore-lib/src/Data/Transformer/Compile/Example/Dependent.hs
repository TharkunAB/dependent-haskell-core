{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
{-# OPTIONS_GHC -freduction-depth=30000 #-}

{- | Checks by reduction for the compiled lag selector: the exactness of the
head and the agreement with the term, for three sizes. The theorems
'lagLinkSound' and 'lagModelSound' turn each pair of checks into the
agreement of the compiled model.

See Note [Compile the lag selector] in "Data.Transformer.Compile.Dependent".
-}
module Data.Transformer.Compile.Example.Dependent (
    exact341,
    agree341,
    exact342,
    agree342,
    wrongLag,
    rightLag,
    exact451,
    agree451,
) where

import Data.Nat.Dependent
import Data.Transformer.Agree.Dependent
import Data.Transformer.Classes.Dependent
import Data.Transformer.Compile.Dependent
import Data.Transformer.Example.Dependent ()
import Data.Transformer.Forward.Dependent ()
import Data.Transformer.Number.Dependent ()

import Data.Type.Equality ((:~:) (Refl))
import Prelude (Bool (..))

-- | Vocabulary 3, 4 positions, lag 1: the head is exact for its table.
exact341 :: checkLens (lagCheck (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ Zero)))) (Succ Zero)) :~: True
exact341 = Refl

-- | Vocabulary 3, 4 positions, lag 1: the model agrees with the term. The bounds are 2 and 3.
agree341 :: agreeLens (lagSpec (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ Zero)))) (Succ Zero)) (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) :~: True
agree341 = Refl

-- | Vocabulary 3, 4 positions, lag 2: the head is exact for its table.
exact342 :: checkLens (lagCheck (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ Zero)))) (Succ (Succ Zero))) :~: True
exact342 = Refl

-- | Vocabulary 3, 4 positions, lag 2: the model agrees with the term.
agree342 :: agreeLens (lagSpec (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ Zero)))) (Succ (Succ Zero))) (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) :~: True
agree342 = Refl

-- | Negative control: on the list 0 1 1, the model of lag 1 does not agree with the term of lag 2.
wrongLag :: agreeOn (lagSpecVs (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ Zero)))) (Succ Zero) (Succ (Succ Zero))) (Zero : Succ Zero : Succ Zero : []) :~: False
wrongLag = Refl

-- | The same list agrees with the term of lag 1.
rightLag :: agreeOn (lagSpec (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ Zero)))) (Succ Zero)) (Zero : Succ Zero : Succ Zero : []) :~: True
rightLag = Refl

-- | Vocabulary 4, 5 positions, lag 1: the head is exact for its table.
exact451 :: checkLens (lagCheck (Succ (Succ (Succ (Succ Zero)))) (Succ (Succ (Succ (Succ (Succ Zero))))) (Succ Zero)) :~: True
exact451 = Refl

-- | Vocabulary 4, 5 positions, lag 1: the model agrees with the term. The bounds are 3 and 4.
agree451 :: agreeLens (lagSpec (Succ (Succ (Succ (Succ Zero)))) (Succ (Succ (Succ (Succ (Succ Zero))))) (Succ Zero)) (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ Zero)))) :~: True
agree451 = Refl
