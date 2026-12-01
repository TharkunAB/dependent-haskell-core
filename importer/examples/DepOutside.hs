{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeOperators #-}

{- | Dependent Core outside the subset of the second kernel: a retained
value of a type that is not an index datatype, and a GADT with an
equation at kind 'Type'.
-}
module DepOutside where

import Data.Kind (Type)
import Data.Type.Equality ((:~:))

data Nat = Z | S Nat

data Tag (n :: Nat) = MkTag Bool

tag :: foreach (n :: Nat) -> Tag n
tag Z = MkTag True
tag (S _) = MkTag False

data M = MkM (Maybe Nat)

data P (m :: M) = MkP

-- | Outside the subset: 'M' has a field with a parameter.
notIndex :: foreach (m :: M) -> P m
notIndex _ = MkP

data TB (a :: Type) where
    MkTB :: TB Bool

-- | Outside the subset: the equation of 'MkTB' is at kind 'Type'.
useTB :: TB Bool -> Bool
useTB MkTB = True

plus :: Nat -> Nat -> Nat
plus Z y = y
plus (S x) y = S (plus x y)

data TmBox (n :: Nat) = MkTmBox (Tag (plus n Z))

-- | Outside the subset: expression ('TTm') in constructor field type (violates 'NoTmTy').
useTmBox :: forall (n :: Nat). TmBox n -> Bool
useTmBox (MkTmBox (MkTag b)) = b

data BadRet where
    MkBadRet :: foreach (m :: M) -> BadRet

-- | Outside the subset: retained constructor field of non-index datatype 'M'.
useBadRet :: BadRet -> Bool
useBadRet (MkBadRet _) = True

-- | Outside the subset: '(:~:)' at kind 'Type' has an equation at kind 'Type'.
eqAtType :: Bool :~: Bool -> Bool
eqAtType _ = True

-- | Outside the subset: boxed equality @(~)@ at kind 'Type'.
boxedEqAtType :: (Bool ~ Bool) => Bool
boxedEqAtType = True
