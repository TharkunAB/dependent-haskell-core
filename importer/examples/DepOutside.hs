{-# LANGUAGE DependentTypes #-}

{- | Dependent Core outside the subset of the second kernel: a call of a
retained function with a computed argument gives a call in a type
('TermAppTy'), and a GADT match binds equality coercions.
-}
module DepOutside where

data Nat = Z | S Nat

data Tag (n :: Nat) = MkTag Bool

tag :: foreach (n :: Nat) -> Tag n
tag Z = MkTag True
tag (S _) = MkTag False

double :: Nat -> Nat
double Z = Z
double (S n) = S (S (double n))

-- | Outside the subset: a computed argument of a retained function.
tagDouble :: Nat -> Bool
tagDouble n = case tag (double n) of
    MkTag b -> b

data Vec (n :: Nat) where
    VNil :: Vec Z
    VCons :: Bool -> Vec n -> Vec (S n)

-- | Outside the subset: a GADT.
vhead :: Vec (S n) -> Bool
vhead (VCons b _) = b
