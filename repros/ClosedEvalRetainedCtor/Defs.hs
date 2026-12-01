{-# LANGUAGE DependentTypes, NoListTuplePuns #-}

-- GHC's closed compile-time evaluator (-dynamic-too) evaluates calls on an
-- indexed GADT (Expr Z), but fails to evaluate calls whose argument contains
-- a constructor with a foreach retained field (MkDecl).
--
-- Expected: Client.hs compiles (both okE and badD succeed).
-- Actual:   okE compiles; badD fails with GHC-83865 (acceptsD does not
--           reduce in the closed evaluator).
module Defs (
    Nat (..),
    Fin (..),
    Expr (..),
    Decl (..),
    acceptsE (..),
    acceptsD (..),
) where

data Nat = Z | S Nat

data Fin (n :: Nat) where
    FZ :: Fin (S n)
    FS :: Fin n -> Fin (S n)

data Expr (n :: Nat) where
    EVar :: Fin n -> Expr n
    ELam :: Expr (S n) -> Expr n

data Decl where
    MkDecl :: foreach (k :: Nat) -> Expr k -> Decl

acceptsE :: Expr Z -> Bool
acceptsE (ELam (EVar FZ)) = True
acceptsE _ = False

acceptsD :: Decl -> Bool
acceptsD (MkDecl _ _) = True
