{-# LANGUAGE DependentTypes #-}
-- Equations that match nested constructors on a retained argument give
-- -Winaccessible-code warnings for case alternatives that GHC generates.
-- Every equation is reachable.
--
-- Compile with: ghc -fno-code GeneratedInaccessible.hs
--
-- Expected: no warnings.
-- Actual:   8 warnings [GHC-40564] at the first equation (line 23), for the
--           patterns TVar, TLam and TApp in generated alternatives such as
--           "TVar -> case __aCM of AppL s -> 1 + steps __aCN __aCU s".
--
-- Status:   fixed in 06c5df8c9a. Verified 2026-11-30 on the promoted
--           flip-6 compiler: compiles with no warnings.
module GeneratedInaccessible where

import Data.Kind (Type)

data E = Var | Lam E | App E E

type Ty :: E -> Type
data Ty e where
  TVar :: Ty Var
  TLam :: Ty (Lam b)
  TApp :: Ty f -> Ty (App f a)

type Step :: E -> E -> Type
data Step e e' where
  Beta :: Step (App (Lam b) a) b
  AppL :: Step f f' -> Step (App f a) (App f' a)

steps :: foreach (e :: E) -> Ty e -> Step e e' -> Int
steps (App (Lam _) _) (TApp TLam) Beta = 0
steps (App f _) (TApp d) (AppL s) = 1 + steps f d s
steps Var _ s = case s of {}
steps (Lam _) _ s = case s of {}
