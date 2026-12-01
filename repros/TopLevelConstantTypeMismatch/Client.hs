{-# LANGUAGE DependentTypes #-}
-- Compile with: ghc --make -fno-code Client.hs
--
-- Expected: compiles. 'Def.c' is an imported top-level constant of type 'B'.
--   Passing 'Def.c' to the retained argument 'foreach (b :: B)' should unify
--   the type-level index 'b' with 'Def.c', matching 'b :~: Def.c' via 'Refl'.
-- Actual (rev 86a68b2fbc, flip 8b): fails with GHC-83865:
--   Couldn't match type 'Def.c' with 'Def.c'
--   Expected: Def.c :~: Def.c
--   Actual: Def.c :~: Def.c
--   (Occurs whether or not 'Def' exports 'c (..)' and whether 'Def.c' is
--   qualified or unqualified. Additionally, 0-ary 'c' gets no 'T:c' source
--   table in 'Def.hi', so functions applied to 'Def.c' in types do not reduce.)
module Client where

import Data.Type.Equality ((:~:) (..))
import qualified Def

useB :: foreach (b :: Def.B) -> b :~: Def.c -> Def.B
useB _ Refl = Def.X

bad :: Def.B
bad = useB Def.c Refl
