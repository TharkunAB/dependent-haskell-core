{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | A dependent case on the head of a retained application, under a GADT
match that fixes the head. GHC reports the alternatives V and A as
inaccessible code (-Winaccessible-code), and in the same alternatives it
reports the empty case on @p@ as non-exhaustive (GHC-62161), so the module
does not compile with -Werror=incomplete-patterns. Without the two
impossible alternatives, the module compiles without warnings.
-}
module DepMatchApp where

import Data.Kind (Type)

data T = V | L T | A T T

type R :: T -> Type
data R t where
    RBeta :: R b -> R (A (L b) a)
    RApp :: R (A f a)

-- | The retained head is matched by a dependent case: rejected.
viaCase :: foreach (t :: T) -> R t -> Bool
viaCase (A f _) (RBeta p) = case f of
    L _ -> True
    V -> case p of {}
    A _ _ -> case p of {}
viaCase (A _ _) RApp = False
viaCase V r = case r of {}
viaCase (L _) r = case r of {}
