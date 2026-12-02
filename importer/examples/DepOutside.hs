{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeOperators #-}

{- | Dependent Core outside the subset of the second kernel (slice 6a):
a dependent declaration parameter kind (slice 6b), an expression ('TTm')
in a constructor field type, and a retained constructor field with an open
type (slice 6b).
-}
module DepOutside where

import Data.Kind (Type)

data Nat = Z | S Nat

data Tag (n :: Nat) = MkTag Bool

tag :: foreach (n :: Nat) -> Tag n
tag Z = MkTag True
tag (S _) = MkTag False

data DepParam (a :: Type) (x :: a) = MkDepParam

-- | Outside the subset: dependent declaration parameter kind @x :: a@ (slice 6b).
useDepParam :: forall (a :: Type) (x :: a). DepParam a x -> Bool
useDepParam MkDepParam = True

plus :: Nat -> Nat -> Nat
plus Z y = y
plus (S x) y = S (plus x y)

data TmBox (n :: Nat) = MkTmBox (Tag (plus n Z))

-- | Outside the subset: expression ('TTm') in constructor field type (violates 'NoTmTy').
useTmBox :: forall (n :: Nat). TmBox n -> Bool
useTmBox (MkTmBox (MkTag b)) = b

data OpenRet (a :: Type) where
    MkOpenRet :: foreach (x :: a) -> OpenRet a

-- | Outside the subset: open retained constructor field @x :: a@ (slice 6b).
useOpenRet :: forall (a :: Type). OpenRet a -> Bool
useOpenRet (MkOpenRet _) = True
