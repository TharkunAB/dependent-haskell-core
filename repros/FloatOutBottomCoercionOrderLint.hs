{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- At -O2 with -dcore-lint, FloatOut floats a bottoming expression (`absurd x p`)
-- inside a GADT match (`IsB x` binding `co :: b ~# x`) to the top level.
-- The floated lambda places the coercion binder `(co :: b ~# x)` before the
-- retained term binder `(x :: B)` that its type mentions, producing an
-- out-of-scope runtime index in Core Lint ("Invalid runtime index: x :: B").
--
-- Compile with: ghc -O2 -dcore-lint -c FloatOutBottomCoercionOrderLint.hs
--
-- Expected: compiles without Core Lint errors (passes at -O0).
-- Actual:   fails Core Lint in the result of Float out.
module FloatOutBottomCoercionOrderLint (f) where

data B = T | F

data P (b :: B) where
    PT :: P T
    PF :: P F

data IsB (b :: B) where
    IsB :: foreach (x :: B) -> IsB x

{-# NOINLINE absurd #-}
absurd :: foreach (x :: B) -> P x -> r
absurd _ p = absurdLoop p
  where
    absurdLoop :: P x -> r
    absurdLoop q = absurdLoop q

f :: forall (b :: B) r. IsB b -> P b -> r
f (IsB x) p = absurd x p
