{-# LANGUAGE DependentTypes #-}
-- Compile with: ghc --make -O0 Client.hs
--
-- Expected: both signatures compile.
-- Actual:   'okWrittenOut' compiles. 'badConstant' fails with GHC-70565
--           ("Cannot evaluate 'viaConstant' in a type"). The interface of
--           Provider has a source table for 'writtenOut' and none for
--           'viaConstant'.
module Client where

import Data.Type.Equality ((:~:) (Refl))
import Provider

okWrittenOut :: writtenOut (writtenOut B) :~: B
okWrittenOut = Refl

badConstant :: viaConstant B :~: B
badConstant = Refl
