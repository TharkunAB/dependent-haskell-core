{-# LANGUAGE DependentTypes #-}
-- A non-recursive function that matches on a datatype with a 'Nat' index
-- gets no source table in the interface file. This holds for a nested type,
-- a regular indexed type and a GADT. A non-recursive function on a plain
-- parameterised type gets a table. See Client.hs.
module Provider where

data Nat = Z | S Nat

-- A nested datatype.
data Ty (n :: Nat) where
  Var :: Ty n
  Arr :: Ty n -> Ty n -> Ty n
  All :: Ty (S n) -> Ty n

-- A regular indexed datatype: the index is the same everywhere.
data L (n :: Nat) where
  LNil :: L n
  LCons :: Nat -> L n -> L n

-- A GADT.
data Fin (n :: Nat) where
  FZ :: Fin (S n)
  FS :: Fin n -> Fin (S n)

-- A plain parameterised datatype.
data Box a = MkBox a | NoBox

nrNested :: Ty n -> Ty n
nrNested (Arr a b) = Arr b a
nrNested t = t

nrRegular :: L n -> L n
nrRegular (LCons x xs) = LCons (S x) xs
nrRegular t = t

nrGadt :: Fin n -> Fin (S n)
nrGadt FZ = FS FZ
nrGadt (FS x) = FS (FS x)

nrParam :: Box a -> Box a
nrParam (MkBox x) = MkBox x
nrParam NoBox = NoBox
