{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- EXPECT-ERROR: GHC-83865
-- A representational newtype coercion cannot convert nominal matchability metadata.
module NegDepForAllFlagRole where

import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))

wrong :: CoHas sig g (CoAllD ModeP (CoRefl (TTm (EMatch Unmatchable))) (KCoFunK (RCoNew Zero []) (KCoRefl KType) (KCoRefl KType)) (CoRefl TMatchability)) a b -> Bool
wrong _ = False
