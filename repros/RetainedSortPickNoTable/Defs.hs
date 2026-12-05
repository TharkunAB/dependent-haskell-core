{-# LANGUAGE DependentTypes, NoListTuplePuns #-}

-- A function with a retained argument that is the index of its result
-- (`pick :: foreach (s :: Sort) -> Repl -> Tm s`) gets no source table when
-- an equation returns a fixed-index field of a plain record. The function
-- is total, but other modules cannot reduce it in types. The same function
-- with an ordinary sort argument and a plain result gets a table (`pickT`).
-- No constructor here has a retained field.
--
-- Expected: Client.hs compiles (okT and badPick succeed).
-- Actual:   okT compiles; badPick fails with GHC-83865.
module Defs (
    Nat (..),
    Sort (..),
    Tm (..),
    Repl (..),
    pick (..),
    T (..),
    ReplT (..),
    pickT (..),
) where

data Nat = Z | S Nat

data Sort = STy | SE

data Tm (s :: Sort) where
    Leaf :: Nat -> Tm s

data Repl = Repl (Tm STy) (Tm SE)

pick :: foreach (s :: Sort) -> Repl -> Tm s
pick STy (Repl a _) = a
pick SE (Repl _ e) = e

data T = TA Nat | TB Nat

data ReplT = ReplT T T

pickT :: Sort -> ReplT -> T
pickT STy (ReplT a _) = a
pickT SE (ReplT _ e) = e
