{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- A list literal in a recursive function body: the equations of the
-- function reduce in types at -O0, but not at -O1 (GHC-83865). The same
-- body with (:) reduces at every level.
--
-- Status: fixed in e2901780fa. Verified 2026-11-30 on the promoted
-- compiler: this module compiles at -O0, -O1 and -O2.
module ListLitCert where

import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

data N = Z | S N

data T = Leaf N | Node T T

data R = RLeaf N | RNode (List R)

conv :: T -> R
conv (Leaf n) = RLeaf n
conv (Node a b) = RNode [conv a, conv b]

convLemma :: foreach (a :: T) (b :: T) -> conv (Node a b) :~: RNode (conv a : conv b : [])
convLemma _ _ = Refl
