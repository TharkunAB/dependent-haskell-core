{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}

-- | Compare a closed type family with checked representational evidence.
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

-- | The first closed family equation gives the result type.
useTypeFam :: F Bool -> Nat
useTypeFam n = n

-- | The kernel checks the primitive representational witness inside Coercible.
useCoercible :: forall (a :: Type) (b :: Type). (Coercible a b) => a -> b
useCoercible = coerce
