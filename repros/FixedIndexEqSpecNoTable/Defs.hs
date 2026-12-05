{-# LANGUAGE DependentTypes, NoListTuplePuns #-}

-- A function whose result type has a fixed index gets no source table when
-- its body applies a GADT constructor with an equality on that index
-- (`TVar :: Nat -> Tm STy`). The function is total, but other modules
-- cannot reduce it in types. The same constructor gives a table when the
-- index comes from a pattern match (`ren`), and a constructor without an
-- equality gives a table at a fixed index (`mkT`).
--
-- Expected: Client.hs compiles (okRen, okT and badMk succeed).
-- Actual:   okRen and okT compile; badMk fails with GHC-83865.
module Defs (
    Nat (..),
    Sort (..),
    Tm (..),
    T (..),
    mkTVar (..),
    ren (..),
    mkT (..),
) where

data Nat = Z | S Nat

data Sort = STy | SE

data Tm (s :: Sort) where
    TVar :: Nat -> Tm STy
    EVar :: Nat -> Tm SE

data T (s :: Sort) where
    MkT :: Nat -> T s

mkTVar :: Nat -> Tm STy
mkTVar y = TVar y

ren :: forall {s :: Sort}. Tm s -> Nat -> Tm s
ren (TVar _) y = TVar y
ren (EVar _) y = EVar y

mkT :: Nat -> T STy
mkT y = MkT y
