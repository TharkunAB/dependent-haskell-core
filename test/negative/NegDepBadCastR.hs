{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- EXPECT-ERROR: GHC-83865
-- A representational cast cannot supply a nominal coercion to 'TyCast'.
module NegDepBadCastR where

import DHCore.Dep.Syntax (Expr (..), RCo (..), TermMode (..), Ty (..))
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))

type AgeSig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]
    , MkNewDecl [] (TCon Zero)
    ]

wrong ::
    HasType
        AgeSig
        []
        (ECast (ECon Zero Zero [] [] [] [] []) (RCoSym (RCoNew (Succ Zero) [])))
        (TCon (Succ Zero))
wrong =
    TyCast
        (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil)
        (RCSym (RCNew (LThere LHere) KArgsNil))
        (KCon (LThere LHere))
