{-# LANGUAGE DependentTypes #-}

-- EXPECT-ERROR: GHC-83865
-- A case on Bool with the alternatives in the wrong order: the alternative
-- for False claims the field list of a constructor with one field.
module NegWrongAlts where

import DHCore.Expr (Expr (..))
import DHCore.Type (Ty (..))
import DHCore.Typing

type MaybeBoolSig = [MkDecl 0 [[], []], MkDecl 0 [[TCon 0 []], []]]

wrong ::
    HasType
        MaybeBoolSig
        0
        [TCon 1 []]
        (ECase (EVar 0) (TCon 0 []) [ECon 0 0 [] [], ELam (TCon 0 []) (EVar 0)])
        (TCon 0 [])
wrong =
    TyCase
        (TyVar LHere)
        (LThere LHere)
        WfNil
        (WfCon LHere WfNil)
        (AltsCons (TyCon LHere LHere WfNil ArgsNil) (AltsCons (TyLam (WfCon LHere WfNil) (TyVar LHere)) AltsNil))
