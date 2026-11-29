{-# LANGUAGE DependentTypes #-}

-- EXPECT-ERROR: GHC-05617
-- A false lemma: a shift is not the identity.
module NegBogusLemma where

import DHCore.Type
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

bogus :: foreach (c :: Nat) (x :: Nat) -> shiftVar c x :~: x
bogus Zero _ = Refl
bogus (Succ _) Zero = Refl
bogus (Succ c) (Succ x) = case bogus c x of
    Refl -> Refl
