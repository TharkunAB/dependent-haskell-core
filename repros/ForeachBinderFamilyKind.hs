{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}

{- | The kind of a 'foreach' binder is not reduced when two 'foreach'
types are compared. The field of 'MkBox' has the binder kind
@Carrier Tag@, and @Carrier Tag@ reduces to 'N'. The function 'mk' has
the binder kind 'N'.

Expected: 'box' compiles.
Actual:   GHC-83865 "Couldn't match expected type: foreach (x :: Carrier
          Tag) -> P x with actual type: foreach (n :: N) -> P n".
The same module compiles when the signature of 'mk' has the binder kind
@Carrier Tag@. Workaround: write the binder kind as the family application
that the expected type uses (for example @SCarrier s@ in an argument of
'MkSetoidOp' of dependent-math).
-}
module ForeachBinderFamilyKind where

import Data.Kind (Type)

data N = Z | S N

type family Carrier (t :: Type) :: Type

data Tag

type instance Carrier Tag = N

data P (n :: N) = MkP

data Box where
    MkBox :: (foreach (x :: Carrier Tag) -> P x) -> Box

mk :: foreach (n :: N) -> P n
mk _ = MkP

box :: Box
box = MkBox mk
