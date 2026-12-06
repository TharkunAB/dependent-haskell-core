{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Wno-exported-body-uses-withheld #-}

{- | Source-table functions with withheld and published bodies, plus a
duplicate body (@plusV@) that -O2 top-level CSE turns into an alias of
@plusW@.
-}
module DepWithheldUp (
    Nat (..),
    Tag (..),
    plusW,
    plusV (..),
    dbl (..),
    viaHid (..),
    ownUse,
    ownUseV,
) where

-- | Peano natural numbers.
data Nat = Z | S Nat

-- | A phantom tag indexed by a natural number.
data Tag (n :: Nat) = MkTag

-- | Addition whose body is withheld by the export list (keeps @D:T:plusW@).
plusW :: Nat -> Nat -> Nat
plusW Z m = m
plusW (S n) m = S (plusW n m)

-- | Addition whose body is exported; identical to 'plusW' so -O2 CSE aliases @plusV = plusW@.
plusV :: Nat -> Nat -> Nat
plusV Z m = m
plusV (S n) m = S (plusV n m)

-- | Published function that calls the withheld function 'plusW'.
dbl :: Nat -> Nat
dbl n = plusW n n

-- | Unexported source-table helper.
hid :: Nat -> Nat
hid Z = Z
hid (S n) = S (hid n)

-- | Published function that calls the unexported helper 'hid'.
viaHid :: Nat -> Nat
viaHid n = S (hid n)

-- | Uses @D:T:plusW@ inside the defining module; -O2 inlines the cast into clients.
ownUse :: Tag (plusW (S Z) Z) -> Tag (S Z)
ownUse t = t

-- | Uses @D:T:plusV@ inside the defining module, exercising CSE alias unfolding at -O2.
ownUseV :: Tag (plusV (S Z) Z) -> Tag (S Z)
ownUseV t = t
