{-# LANGUAGE DependentTypes #-}
-- Closed functions for Client.hs. 'eqCase' and 'eqRec' are the same test.
-- 'eqCase' uses a case on an Ordering. 'eqRec' recurses on the numbers.
module Provider where

data Nat = Z | S Nat
data P = MkP Nat Nat

plus :: Nat -> Nat -> Nat
plus Z n = n
plus (S m) n = S (plus m n)

mul :: Nat -> Nat -> Nat
mul Z _ = Z
mul (S m) n = plus n (mul m n)

cmp :: Nat -> Nat -> Ordering
cmp Z Z = EQ
cmp Z (S _) = LT
cmp (S _) Z = GT
cmp (S m) (S n) = cmp m n

eqN :: Nat -> Nat -> Bool
eqN Z Z = True
eqN Z (S _) = False
eqN (S _) Z = False
eqN (S m) (S n) = eqN m n

eqCase :: P -> P -> Bool
eqCase (MkP a b) (MkP c d) = case cmp (plus a d) (plus b c) of
  EQ -> True
  LT -> False
  GT -> False

eqRec :: P -> P -> Bool
eqRec (MkP a b) (MkP c d) = eqN (plus a d) (plus b c)

mulP :: P -> P -> P
mulP (MkP a b) (MkP c d) = MkP (plus (mul a c) (mul b d)) (plus (mul a d) (mul b c))
