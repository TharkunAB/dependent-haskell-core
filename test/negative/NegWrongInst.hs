{-# LANGUAGE DependentTypes #-}

-- EXPECT-ERROR: GHC-83865
-- A type application whose claimed result is not the instantiated body.
module NegWrongInst where

import DHCore.Expr (Expr (..))
import DHCore.Type (Ty (..))
import DHCore.Typing

idDeriv :: HasType sig 0 [] (ETLam (ELam (TVar 0) (EVar 0))) (TAll (TArr (TVar 0) (TVar 0)))
idDeriv = TyTLam (TyLam (WfVar ltZeroSucc) (TyVar LHere))

wrong ::
    HasType
        sig
        0
        []
        (ETApp (ETLam (ELam (TVar 0) (EVar 0))) (TAll (TVar 0)))
        (TArr (TAll (TVar 0)) (TVar 0))
wrong = TyTApp (WfAll (WfVar ltZeroSucc)) idDeriv
