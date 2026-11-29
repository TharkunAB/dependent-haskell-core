{-# LANGUAGE DependentTypes #-}
-- A Given equality between two retained variables does not rewrite under a
-- term function in a type. With one retained and one erased variable it
-- does, and the same proof with two erased variables is standard GHC. The
-- same proof with an ordinary closed type family, a type constructor or a
-- promoted constructor in place of 'isZ' also compiles.
--
-- Expected: 'okErased', 'okMixed' and 'badRetained' compile.
-- Actual:   'okErased' and 'okMixed' compile. 'badRetained' fails with
--           GHC-05617: "Could not deduce 'isZ x ~ isZ c' from the context:
--           c ~ x".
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
