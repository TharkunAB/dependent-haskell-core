{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- At -O2 with -dcore-lint, the Simplifier floats a non-trivial retained
-- argument (`flipB b`) into a `let arg = flipB b` binding before a case split
-- produced by inlining `mkP q`, and passes `arg` to `use :: foreach (x :: B)
-- -> P x -> P x`. The second argument still has type `P (T:flipB b)` rather
-- than `P arg`, causing a Core Lint application error.
--
-- Compile with: ghc -O2 -dcore-lint -c SimplifierFloatRetainedArgLint.hs
--
-- Expected: compiles without Core Lint errors (passes at -O0).
-- Actual:   fails Core Lint in the result of the Simplifier.
module SimplifierFloatRetainedArgLint (f) where

data B = T | F

data P (b :: B) where
    PT :: P T
    PF :: P F

data Q (b :: B) where
    QT :: Q T
    QF :: Q F

flipB :: B -> B
flipB T = F
flipB F = T

{-# NOINLINE use #-}
use :: foreach (x :: B) -> P x -> P x
use _ PT = PT
use _ PF = PF

mkP :: Q b -> P (flipB b)
mkP QT = PF
mkP QF = PT

f :: foreach (b :: B) -> Q b -> P (flipB b)
f b q = use (flipB b) (mkP q)
