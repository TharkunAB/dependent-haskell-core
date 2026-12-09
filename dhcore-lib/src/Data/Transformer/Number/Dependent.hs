{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Integers as differences of two 'Nat' values, with the vector
operations and the hard-attention primitive of a small transformer.

See Note [Integers as differences].
-}
module Data.Transformer.Number.Dependent (
    -- * Integers as differences
    Z (..),
    zeroZ (..),
    fromNatZ (..),
    addZ (..),
    mulZ (..),
    negZ (..),
    leZ (..),
    eqZ (..),
    reluZ (..),

    -- * Vectors and matrices
    dotZ (..),
    matVecZ (..),

    -- * Unique hard attention
    argmaxFirst (..),

    -- * Checks by reduction
    argmaxFirstCheck,
    leZCheck,
) where

import Data.Nat.Dependent (Nat (..), compareNat, minus, mul, plus)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import Prelude (Bool (..), Maybe (..), Ordering (..))

{- Note [Integers as differences]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A transformer with rational weights can use integer weights instead. We
multiply all weights by a common denominator. This scales each score by the
same positive factor. So it does not change the result of hard attention,
which picks the largest score. It does not change ReLU, because ReLU
commutes with a positive scale. It does not change a comparison of counts.

An integer needs a sign, and 'Nat' has no negative numbers. So 'Z' is a
pair (@p@, @n@) that stands for @p - n@. We never compute this difference.
Addition, multiplication and negation use only 'plus', 'mul' and a swap of
the pair. The order test @(a, b) <= (c, d)@ compares @a + d@ with @b + c@.
There is no normal form: many pairs stand for one integer. So the code
compares with 'leZ' and 'eqZ', and never with the derived equality of 'Z'.

The later code takes an ordered-semiring record for the numbers. A faster
carrier can then replace 'Nat'. This module is the reference carrier.
-}

-- | An integer as a difference: the positive part and the negative part.
data Z = MkZ Nat Nat

-- | The integer zero.
zeroZ :: Z
zeroZ = MkZ Zero Zero

-- | Embed a natural number as an integer.
fromNatZ :: Nat -> Z
fromNatZ n = MkZ n Zero

-- | Add two integers.
addZ :: Z -> Z -> Z
addZ (MkZ a b) (MkZ c d) = MkZ (plus a c) (plus b d)

-- | Multiply two integers: @(a, b) * (c, d) = (a c + b d, a d + b c)@.
mulZ :: Z -> Z -> Z
mulZ (MkZ a b) (MkZ c d) = MkZ (plus (mul a c) (mul b d)) (plus (mul a d) (mul b c))

-- | Negate an integer by swapping its two parts.
negZ :: Z -> Z
negZ (MkZ a b) = MkZ b a

-- | Test @x <= y@ by comparing @a + d@ with @b + c@. No subtraction is used.
leZ :: Z -> Z -> Bool
leZ (MkZ a b) (MkZ c d) = case compareNat (plus a d) (plus b c) of
    GT -> False
    EQ -> True
    LT -> True

-- | Test whether two integers are equal, by comparing @a + d@ with @b + c@.
eqZ :: Z -> Z -> Bool
eqZ (MkZ a b) (MkZ c d) = case compareNat (plus a d) (plus b c) of
    EQ -> True
    LT -> False
    GT -> False

-- | The rectifier: @relu (a, b) = (a - b, 0)@, with truncated subtraction.
reluZ :: Z -> Z
reluZ (MkZ a b) = MkZ (minus a b) Zero

-- | The dot product of two lists. The extra elements of the longer list are ignored.
dotZ :: List Z -> List Z -> Z
dotZ [] _ = zeroZ
dotZ (_ : _) [] = zeroZ
dotZ (x : xs) (y : ys) = addZ (mulZ x y) (dotZ xs ys)

-- | Multiply a matrix (a list of rows) by a vector. The extra elements of a row are ignored.
matVecZ :: List (List Z) -> List Z -> List Z
matVecZ [] _ = []
matVecZ (r : rs) v = dotZ r v : matVecZ rs v

{- | The index of the largest element. On a tie, it is the leftmost one.
The empty list gives 'Nothing'. This is unique hard attention.
-}
argmaxFirst :: List Z -> Maybe Nat
argmaxFirst [] = Nothing
argmaxFirst (x : xs) = Just (argmaxFrom Zero x (Succ Zero) xs)

-- | Scan a list. Keep the best index and the best value, and the index of the next element.
argmaxFrom :: Nat -> Z -> Nat -> List Z -> Nat
argmaxFrom best _ _ [] = best
argmaxFrom best bv i (y : ys) = case leZ y bv of
    True -> argmaxFrom best bv (Succ i) ys
    False -> argmaxFrom i y (Succ i) ys

-- | The leftmost largest element of a list with a tie has index 1.
argmaxFirstCheck :: argmaxFirst [MkZ 1 0, MkZ 3 0, MkZ 3 0] :~: Just (Succ Zero)
argmaxFirstCheck = Refl

-- | The comparison does not need a normal form.
leZCheck :: leZ (MkZ 2 5) (MkZ 0 1) :~: True
leZCheck = Refl
