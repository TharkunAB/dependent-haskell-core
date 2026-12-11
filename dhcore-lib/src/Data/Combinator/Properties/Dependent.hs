{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Proofs for operations in "Data.Combinator.Dependent".
module Data.Combinator.Properties.Dependent (andBoolSound (..)) where

import Data.Combinator.Dependent (andBool (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.Tuple (Tuple2)

-- | Prove each operand true from a true conjunction.
andBoolSound :: foreach (a :: Bool) (b :: Bool) -> andBool a b :~: True -> Tuple2 (a :~: True) (b :~: True)
andBoolSound True True _ = (Refl, Refl)
andBoolSound True False eq = case eq of {}
andBoolSound False _ eq = case eq of {}
