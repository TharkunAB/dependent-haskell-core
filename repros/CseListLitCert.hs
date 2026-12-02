{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

{- | Minimal repro for CseFinalCoreListLitWithdrawal (-O2 only):
a recursive function @f@ whose RHS contains a 2-element list literal
@[V Z, V Z]@ identical to an unrelated exported 0-ary constant @c@ in the
same module compiles clean at -O0 and -O2 -fno-cse, and compiles clean at
-O2 when written with explicit @(:)@, but fails at -O2 with GHC-68947
("No checked equations are available for 'f' in a type") because CSE shares
@c@ and post-Simplifier @finalCoreSourceFamilies@ withdraws @f@'s source
table.

Expected: compiles at -O2.
Actual (Wave 12, 0f45ea860f): fails at -O2 with GHC-68947.
-}
module CseListLitCert where

import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

data N = Z | S N

data U = V N | Node (List U)

c :: U
c = Node [V Z, V Z]

f :: List U -> N -> U
f [] _ = Node [V Z, V Z]
f (x : _) Z = x
f (_ : xs) (S n) = f xs n

g :: U -> U
g (V n) = V n
g (Node xs) = Node (gs xs)

gs :: List U -> List U
gs [] = []
gs (x : xs) = g x : gs xs

lem :: foreach (xs :: List U) (n :: N) -> g (f xs n) :~: f (gs xs) n
lem [] _ = Refl
lem (_ : _) Z = Refl
lem (_ : xs) (S n) = lem xs n
