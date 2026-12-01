{-# LANGUAGE DependentTypes #-}

-- Promoting a constructor with a retained field (MkDecl) inside a GADT
-- constructor index (PMk) fails Typeable binding generation with GHC-45510
-- ("Term variable '...$tc'MkDecl' cannot be used here (term variables
-- cannot be promoted)"). With -dno-typeable-binds the module compiles.
--
-- Expected: compiles with -O0 -c (no -dno-typeable-binds needed).
-- Actual:   GHC-45510 on the compiler-generated $tc'MkDecl binding.
module PromotedRetainedGadtTypeable where

import Data.Kind (Type)

data Nat = Z | S Nat

data Ty (n :: Nat) where
    TVar :: Ty (S n)

data Decl where
    MkDecl :: foreach (k :: Nat) -> Ty k -> Decl

type P :: Decl -> Type
data P d where
    PMk :: P (MkDecl k t)
