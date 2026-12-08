{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- EXPECT-ERROR: GHC-83865
-- A retained domain conversion requires a nominal proof at either result role.
module NegDepRetainedDomainRole where

import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))

wrong :: RCoHas sig g (RCoPiD ModeP Required Required (CoRefl TMultMany) (RCoNew Zero []) (RCoRefl TMatchability)) a b -> Bool
wrong _ = False
