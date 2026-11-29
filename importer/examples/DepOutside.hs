{-# LANGUAGE DependentTypes #-}

{- | Dependent Core outside the subset of the second kernel: a retained
value of a type that is not an index datatype, the cast between the two
visibilities of a retained function ('DepFunCo'), and a GADT with an
equation at kind 'Type'.
-}
module DepOutside where

import Data.Kind (Type)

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

{- | Outside the subset: GHC casts the visible function to the invisible
type.
-}
tagHidden :: forall. foreach (n :: Nat). Tag n
tagHidden @Z = MkTag True
tagHidden @(S _) = MkTag False

data TB (a :: Type) where
    MkTB :: TB Bool

-- | Outside the subset: the equation of 'MkTB' is at kind 'Type'.
useTB :: TB Bool -> Bool
useTB MkTB = True
