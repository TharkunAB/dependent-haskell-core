{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}

{- | Dependent Core outside the subset of the second kernel (slice 8c):
a closed type family and a representational equality class ('Coercible').
-}
module DepOutside where

import Data.Coerce (Coercible, coerce)
import Data.Kind (Type)

data Nat = Z | S Nat

data Tag (n :: Nat) = MkTag Bool

tag :: foreach (n :: Nat) -> Tag n
tag Z = MkTag True
tag (S _) = MkTag False

type family F a :: Type where
    F Bool = Nat
    F Nat = Bool

-- | Outside the subset: closed type family.
useTypeFam :: F Bool -> Nat
useTypeFam n = n

-- | Outside the subset: representational equality class (non-nominal ~R# constraint).
useCoercible :: forall (a :: Type) (b :: Type). (Coercible a b) => a -> b
useCoercible = coerce
