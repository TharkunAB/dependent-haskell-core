{-# LANGUAGE DependentTypes #-}
-- A Given equality between two retained variables does not rewrite under a
-- term function in a type. With one retained and one erased variable it
-- does, and the same proof with two erased variables is standard GHC. The
-- same proof with an ordinary closed type family, a type constructor or a
-- promoted constructor in place of 'isZ' also compiles.
--
-- The same holds for the Given of a GADT match on a retained index:
-- 'badGadt' gets 'x ~ S m' from 'MkIsSucc' and cannot use it under 'isZ'.
-- This is the usual pattern of a match on evidence for a retained index.
--
-- Expected: all five signatures compile.
-- Actual:   'okErased', 'okMixed' and 'okGadtErased' compile. 'badRetained'
--           and 'badGadt' fail with GHC-05617: "Could not deduce
--           'isZ x ~ isZ c' from the context: c ~ x" and "Could not deduce
--           'isZ x ~ False'".
module RetainedGivenCongruence where

import Data.Type.Equality ((:~:) (Refl))

data Nat = Z | S Nat

isZ :: Nat -> Bool
isZ Z = True
isZ (S _) = False

data Same (x :: Nat) (c :: Nat) where
  SameP :: Same c c

okErased :: forall (x :: Nat) (c :: Nat). Same x c -> isZ x :~: isZ c
okErased SameP = Refl

okMixed :: forall (c :: Nat). foreach (x :: Nat) -> Same x c -> isZ x :~: isZ c
okMixed _ SameP = Refl

badRetained :: foreach (x :: Nat) (c :: Nat) -> Same x c -> isZ x :~: isZ c
badRetained _ _ SameP = Refl

data IsSucc (n :: Nat) where
  MkIsSucc :: IsSucc (S m)

okGadtErased :: forall (x :: Nat). IsSucc x -> isZ x :~: False
okGadtErased MkIsSucc = Refl

badGadt :: foreach (x :: Nat) -> IsSucc x -> isZ x :~: False
badGadt _ MkIsSucc = Refl
