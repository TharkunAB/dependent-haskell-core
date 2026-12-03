{-# LANGUAGE DependentTypes #-}

module LocalGroups (N (..), a (..), b (..), p (..), q (..)) where

data N = Z | S N

a, b, p, q :: N -> Bool
a Z = True
a (S n) = b n
b Z = False
b (S n) = a n
p Z = a Z
p (S n) = q n
q Z = b Z
q (S n) = p n
