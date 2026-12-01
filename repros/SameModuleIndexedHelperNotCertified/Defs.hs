{-# LANGUAGE DependentTypes #-}

-- A recursive function on an indexed GADT (SNat n -> Nat) that calls a
-- certified helper defined in the same module (addSSame) gets no source
-- table, whereas the identical function calling the same helper imported
-- from another module (addSImp) gets a source table.
--
-- Expected: Client.hs compiles (both okImp and badSame succeed).
-- Actual:   okImp compiles; badSame fails with GHC-83865 because gSame has
--           no source table in Defs.hi.
module Defs (
    Nat (..),
    SNat (..),
    addSSame (..),
    gImp (..),
    gSame (..),
) where

import Helper (Nat (..), addSImp (..))

data SNat (n :: Nat) where
    SZ :: SNat Z
    SS :: SNat n -> SNat (S n)

addSSame :: Nat -> Nat
addSSame x = S x

-- Control: calls imported addSImp (certified).
gImp :: SNat n -> Nat
gImp SZ = Z
gImp (SS n) = addSImp (gImp n)

-- Bug: calls identical same-module addSSame (not certified).
gSame :: SNat n -> Nat
gSame SZ = Z
gSame (SS n) = addSSame (gSame n)
