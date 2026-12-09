{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- EXPECT-ERROR: GHC-83865
-- A representational coercion cannot use 'RCoArgsRep' at a nominal ('RNom') parameter.
module NegDepBadRole where

import DHCore.Dep.Syntax (RArg (..), RCo (..), TermMode (..), Ty (..))
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))

wrong ::
    HasKind sig [] (TCon Zero) k ->
    RCoArgs
        sig
        []
        [RARep (RCoRefl (TCon Zero))]
        [RNom]
        [TCon Zero]
        [TCon Zero]
wrong hk = RCoArgsRep (RCRefl hk) RCoArgsNil
