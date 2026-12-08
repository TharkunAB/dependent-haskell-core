{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- EXPECT-ERROR: GHC-83865
-- A second-kernel derivation that gives @/\(a :: Type). \(x :: a). x@ a wrong type.
module NegDepWrongType where

import DHCore.Dep.Fresh (Neq (..), fTyVar)
import DHCore.Dep.Syntax (Expr (..), Kind (..), MatchFlag (..), TermMode (..), Ty (..))
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (ltZeroSucc)
import Data.Type.Equality ((:~:) (Refl))

wrong ::
    HasType
        sig
        []
        (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero)))
        (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TAll ModeP (TTm (EMatch Unmatchable)) KType (TVar Zero))))
wrong =
    TyTLam
        WfKType
        (KArr (KTm TyMatch Refl) KMultMany (KVarT EHere) (KVarT EHere))
        ( TyLam
            KMultMany
            (KVarT EHere)
            (TyVar EHere :: HasType sig [ETerm (TVar Zero), EType KType] (EVar Zero) (TVar (Succ Zero)))
            (fTyVar (Succ Zero) (NeqLt ltZeroSucc))
        )
