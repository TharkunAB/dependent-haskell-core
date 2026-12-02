{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}

{- | Dependent Core outside the subset of the second kernel (slice 7):
an expression ('TTm') in a constructor field type, a closed type family,
and a type-class constraint.
-}
module DepOutside where

import Data.Kind (Type)

data Nat = Z | S Nat

data Tag (n :: Nat) = MkTag Bool

tag :: foreach (n :: Nat) -> Tag n
tag Z = MkTag True
tag (S _) = MkTag False

plus :: Nat -> Nat -> Nat
plus Z y = y
plus (S x) y = S (plus x y)

data TmBox (n :: Nat) = MkTmBox (Tag (plus n Z))

-- | Outside the subset: expression ('TTm') in constructor field type (violates 'NoTmTy').
useTmBox :: forall (n :: Nat). TmBox n -> Bool
useTmBox (MkTmBox (MkTag b)) = b

type family F a :: Type where
    F Bool = Nat
    F Nat = Bool

-- | Outside the subset: closed type family.
useTypeFam :: F Bool -> Nat
useTypeFam n = n

class Flag a where
    flagOf :: a -> Bool

-- | Outside the subset: type-class dictionary constraint.
useFlag :: forall (a :: Type). (Flag a) => a -> Bool
useFlag = flagOf
