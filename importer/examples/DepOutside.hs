{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeOperators #-}

{- | Dependent Core outside the subset of the second kernel: a retained
value of a type that is not an index datatype, an expression ('TTm') in a
constructor field type, and a retained constructor field of a non-index
datatype.
-}
module DepOutside where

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
