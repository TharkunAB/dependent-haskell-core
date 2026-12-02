{-# LANGUAGE DependentTypes #-}

-- EXPECT-ERROR: GHC-83865
-- A derivation that gives the identity function a wrong type.
module NegWrongType where

import DHCore.Expr (Expr (..))
import DHCore.Type (Ty (..))
import DHCore.Typing

wrong :: HasType sig 0 [] (ETLam (ELam (TVar 0) (EVar 0))) (TAll (TArr (TVar 0) (TAll (TVar 0))))
wrong = TyTLam (TyLam (WfVar ltZeroSucc) (TyVar LHere))
