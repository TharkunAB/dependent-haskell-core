{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

{- | A case on a retained variable 'q' cannot refine the result type when
'q' occurs there under a promoted constructor ('R (MkObj (Rev q Refl))')
and 'q' has type 'Pt Z' (an indexed type whose constructor has a
retained field).

Expected: the module compiles.
Actual:   GHC-83605 "Retained constructor refinement does not support
          this type yet: R (MkObj (Rev q Refl))".
The same case compiles when 'q' has type 'N' (fields without 'foreach').
-}
module RetainedRefinementUnderCtor where

import Data.Type.Equality ((:~:) (Refl))

data N = Z | S N

data Pt (b :: N) where
    MkPt :: foreach (b :: N) -> Pt b

data Insp (x :: k) where
    Rev :: foreach (y :: k) -> x :~: y -> Insp x

data Obj where
    MkObj :: forall (p :: Pt Z). Insp p -> Obj

data R (o :: Obj) where
    MkR :: R o

viaCase :: foreach (o :: Obj) -> R o
viaCase (MkObj (Rev q Refl)) = case q of
    MkPt _ -> MkR
