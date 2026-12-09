{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Integers as differences of two 'Nat' values, rationals as integer
fractions, and the vector operations and hard-attention primitives of a
small transformer.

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

    -- * Rationals
    Q (..),
    zeroQ (..),
    fromZQ (..),
    addQ (..),
    mulQ (..),
    leQ (..),
    eqQ (..),

    -- * Vectors and matrices
    dotZ (..),
    matVecZ (..),

    -- * Hard attention
    argmaxFirst (..),
    averageHard (..),

    -- * Checks by reduction
    argmaxFirstCheck,
    leZCheck,
    averageHardCheck,
) where

import Data.Nat.Dependent (Nat (..), eqNat, minus, mul, plus)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import Prelude (Bool (..), Maybe (..))

{- Note [Integers as differences]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The attention of the model is average-hard attention over the rationals
(Perez et al.; Merrill and Sabharwal, saturated attention; the aggregate of
RASP). A head puts the weight @1/r@ on each of its @r@ positions of maximal
score. Unique hard attention ('argmaxFirst') picks one position. It is
strictly weaker. For a head with a unique maximum, both agree. Softmax is a
separate step and it is lossy: this module does not model it.

A transformer with rational weights can use integer weights instead. We
multiply all weights by a common denominator. This scales each score by the
same positive factor. So it does not change which positions are maximal. It
does not change ReLU, because ReLU commutes with a positive scale. It does
not change a comparison of counts.

An integer needs a sign, and 'Nat' has no negative numbers. So 'Z' is a
pair (@p@, @n@) that stands for @p - n@. A rational needs a division. So 'Q'
is a pair of a numerator and a denominator, and the stored 'Nat' @n@ stands
for the denominator @n + 1@, which is never zero. We never compute the
difference or the quotient. Addition, multiplication and negation use only
'plus', 'mul' and a swap of the pair. The order test @(a, b) <= (c, d)@
compares @a + d@ with @b + c@. The order test on 'Q' cross-multiplies.
There is no normal form: many pairs stand for one number. So the code
compares with 'leZ', 'eqZ', 'leQ' and 'eqQ', and never with a derived
equality.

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
leZ (MkZ a b) (MkZ c d) = leNat (plus a d) (plus b c)

-- | Test whether two integers are equal, by comparing @a + d@ with @b + c@.
eqZ :: Z -> Z -> Bool
eqZ (MkZ a b) (MkZ c d) = eqNat (plus a d) (plus b c)

-- | Test @m <= n@ by structural recursion.
leNat :: Nat -> Nat -> Bool
leNat Zero _ = True
leNat (Succ _) Zero = False
leNat (Succ m) (Succ n) = leNat m n

-- | The rectifier: @relu (a, b) = (a - b, 0)@, with truncated subtraction.
reluZ :: Z -> Z
reluZ (MkZ a b) = MkZ (minus a b) Zero

-- | A rational: the numerator, and the denominator minus one.
data Q = MkQ Z Nat

-- | The rational zero.
zeroQ :: Q
zeroQ = MkQ zeroZ Zero

-- | Embed an integer as a rational with denominator one.
fromZQ :: Z -> Q
fromZQ z = MkQ z Zero

-- | Add two rationals by cross-multiplication.
addQ :: Q -> Q -> Q
addQ (MkQ a m) (MkQ b n) =
    MkQ (addZ (mulZ a (fromNatZ (Succ n))) (mulZ b (fromNatZ (Succ m)))) (denMinusOne m n)

-- | Multiply two rationals.
mulQ :: Q -> Q -> Q
mulQ (MkQ a m) (MkQ b n) = MkQ (mulZ a b) (denMinusOne m n)

-- | The product of two denominators, minus one: @(m + 1) (n + 1) - 1 = m n + m + n@.
denMinusOne :: Nat -> Nat -> Nat
denMinusOne m n = plus (mul m n) (plus m n)

-- | Test @x <= y@ by cross-multiplying the numerators with the denominators.
leQ :: Q -> Q -> Bool
leQ (MkQ a m) (MkQ b n) = leZ (mulZ a (fromNatZ (Succ n))) (mulZ b (fromNatZ (Succ m)))

-- | Test whether two rationals are equal, by cross-multiplication.
eqQ :: Q -> Q -> Bool
eqQ (MkQ a m) (MkQ b n) = eqZ (mulZ a (fromNatZ (Succ n))) (mulZ b (fromNatZ (Succ m)))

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

-- | The best score so far, the count of maximal positions minus one, and the sum of their values.
data Acc = MkAcc Z Nat Q

{- | The mean of the values at all positions of maximal score. This is
average-hard attention. Extra elements of the longer list are ignored. The
empty list has no positions, and it gives the zero rational. The later
forward pass has a BOS position, so the empty case does not occur there.
-}
averageHard :: List Z -> List Q -> Q
averageHard [] _ = zeroQ
averageHard (_ : _) [] = zeroQ
averageHard (s : ss) (v : vs) = finishAcc (scanAcc (MkAcc s Zero v) ss vs)

-- | Scan the scores and the values. A larger score restarts the sum. An equal score adds to it.
scanAcc :: Acc -> List Z -> List Q -> Acc
scanAcc acc [] _ = acc
scanAcc acc (_ : _) [] = acc
scanAcc (MkAcc b c t) (s : ss) (v : vs) = scanAcc next ss vs
  where
    next = case leZ s b of
        False -> MkAcc s Zero v
        True -> case leZ b s of
            True -> MkAcc b (Succ c) (addQ t v)
            False -> MkAcc b c t

-- | Divide the sum by the count of maximal positions.
finishAcc :: Acc -> Q
finishAcc (MkAcc _ c t) = mulQ t (MkQ (MkZ (Succ Zero) Zero) c)

-- | The leftmost largest element of a list with a tie has index 1.
argmaxFirstCheck :: argmaxFirst [MkZ 1 0, MkZ 3 0, MkZ 3 0] :~: Just (Succ Zero)
argmaxFirstCheck = Refl

-- | The comparison does not need a normal form.
leZCheck :: leZ (MkZ 2 5) (MkZ 0 1) :~: True
leZCheck = Refl

-- | The average of the values 1, 3 and 5 at the scores 2, 7 and 7 is 4.
averageHardCheck ::
    eqQ
        (averageHard [MkZ 2 0, MkZ 7 0, MkZ 7 0] [MkQ (MkZ 1 0) 0, MkQ (MkZ 3 0) 0, MkQ (MkZ 5 0) 0])
        (MkQ (MkZ 4 0) 0)
        :~: True
averageHardCheck = Refl
