{-# LANGUAGE DependentTypes, NoListTuplePuns #-}

-- A recursive function with a genuinely dependent retained parameter
-- (foreach (n :: Nat) -> Fin (S n) -> Nat) gets no source table, whereas
-- the identical function taking a singleton (SNat n -> Fin (S n) -> Nat)
-- gets a source table.
--
-- Expected: Client.hs compiles (both okSNat and badRet succeed).
-- Actual:   okSNat compiles; badRet fails with GHC-70565 ("Expected 0 value
--           arguments, but got 2") because useFinRet has no source table in
--           Defs.hi.
module Defs (
    Nat (..),
    Fin (..),
    SNat (..),
    useFinSNat (..),
    useFinRet (..),
) where

data Nat = Z | S Nat

data Fin (n :: Nat) where
    FZ :: Fin (S n)
    FS :: Fin n -> Fin (S n)

data SNat (n :: Nat) where
    SZ :: SNat Z
    SS :: SNat n -> SNat (S n)

-- Control: singleton parameter (certified).
useFinSNat :: SNat n -> Fin (S n) -> Nat
useFinSNat SZ _ = Z
useFinSNat (SS _) FZ = Z
useFinSNat (SS n) (FS x) = S (useFinSNat n x)

-- Bug: retained Nat parameter (not certified).
useFinRet :: foreach (n :: Nat) -> Fin (S n) -> Nat
useFinRet Z _ = Z
useFinRet (S _) FZ = Z
useFinRet (S n) (FS x) = S (useFinRet n x)
