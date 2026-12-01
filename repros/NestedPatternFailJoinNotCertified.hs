{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Repro for NestedPatternFailJoinNotCertified.

A total, exhaustive function that matches a multi-constructor datatype
nested inside a list in argument 1 alongside @Z@ in argument 2, followed
by a wildcard in argument 1 alongside @S n@ in argument 2, desugars with
a @fail@ join point whose @__DEFAULT@ branch calls @patError@. The
source-table certifier then drops the source table of the function, so
using it in a retained argument fails with GHC-83605.

Factoring the inner match into a helper (so column 1 matches @d : _@
with no nested constructor match) avoids the @fail@ join point and gets
a source table.

Expected: compiles (the function is total and exhaustive).
Actual (rev 79e8d2325e): GHC-83605 ("No checked source equations are
available for 'lookupDecl' in this retained argument").

Run: ghc -fno-code NestedPatternFailJoinNotCertified.hs
-}
module NestedPatternFailJoinNotCertified where

import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

data N = Z | S N

data D = D1 Bool | D2

lookupDecl :: List D -> N -> Bool
lookupDecl [] _ = False
lookupDecl (D1 b : _) Z = b
lookupDecl (D2 : _) Z = False
lookupDecl (_ : ds) (S n) = lookupDecl ds n

useRet :: foreach (ds :: List D) (n :: N) (r :: Bool) -> r :~: lookupDecl ds n -> Bool
useRet _ _ r _ = r

callUse :: foreach (ds :: List D) (n :: N) -> Bool
callUse ds n = useRet ds n (lookupDecl ds n) Refl
