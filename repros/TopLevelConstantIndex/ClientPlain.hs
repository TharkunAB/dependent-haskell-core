-- Compile with: ghc --make -fno-code ClientPlain.hs (also fails at -O1)
--
-- The client is an ordinary module.
--
-- Expected: 'okInt', 'okLocal' and 'badIndexed' compile.
-- Actual:   'okInt' and 'okLocal' compile. 'badIndexed' fails with
--           GHC-83605 ("GHC cannot use this expression as a retained
--           index"). A function with a result type that does not mention
--           the argument ('count') accepts the constant.
module ClientPlain where

import Provider

okInt :: Int
okInt = count two

okLocal :: Nat -> Bool
okLocal n = case index n of
  Res -> True

badIndexed :: Bool
badIndexed = case index two of
  Res -> True
