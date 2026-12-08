{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- EXPECT-ERROR: GHC-83865
-- A representational newtype coercion ('RCoNew') cannot feed 'TyAbsurd'.
module NegDepNewtypeAbsurd where

import DHCore.Dep.Fresh (Neq (..))
import DHCore.Dep.Syntax (Expr (..), RCo (..), TermMode (..), Ty (..))
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (ltZeroSucc)

type AgeSig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]
    , MkNewDecl [] (TCon Zero)
    ]

wrong ::
    HasType
        AgeSig
        []
        (EAbsurd (TCon Zero) (RCoNew (Succ Zero) []))
        (TCon Zero)
wrong =
    TyAbsurd
        (RCNew (LThere LHere) KArgsNil)
        (ApartCon (NeqGt ltZeroSucc))
        (KCon LHere)
