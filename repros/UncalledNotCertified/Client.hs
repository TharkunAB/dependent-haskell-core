{-# LANGUAGE DependentTypes #-}
-- Compile with: ghc --make -O0 Client.hs
--
-- Expected: all five signatures compile.
-- Actual:   'okFirst', 'okCalled' and 'okTwo' compile. 'badPick' and
--           'badSecond' fail with GHC-70565 ("Cannot evaluate ... in a
--           type"). The interface of Provider has source tables for
--           'pick'', 'callPick'', 'pickFirst' and 'pickTwo', and none for
--           'pick' and 'pickSecond'. Four arguments with a match on the
--           third or the fourth behave like 'pick'.
module Client where

import Data.Type.Equality ((:~:) (Refl))
import Provider

okFirst :: forall (a :: Nat) (b :: Nat). pickFirst (S Z) a b :~: a
okFirst = Refl

okCalled :: forall (a :: Nat) (b :: Nat). pick' a b (S Z) :~: a
okCalled = Refl

okTwo :: forall (a :: Nat). pickTwo a (S Z) :~: a
okTwo = Refl

badPick :: forall (a :: Nat) (b :: Nat). pick a b (S Z) :~: a
badPick = Refl

badSecond :: forall (a :: Nat) (b :: Nat). pickSecond a (S Z) b :~: a
badSecond = Refl
