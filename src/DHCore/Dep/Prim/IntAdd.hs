{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Signed machine addition on the kernel's binary literal representation.
module DHCore.Dep.Prim.IntAdd (
    IntWidth (..),
    eqIntWidth,
    addMachineInt (..),
) where

import DHCore.Dep.Prim (Binary (..), Signed (..))
import Data.Nat.Dependent (Nat (..), plus)
import Data.Type.Equality ((:~:) (Refl))

-- | The signed Int# widths supported by the native compiler.
data IntWidth = Int32Bits | Int64Bits
    deriving (Eq, Show)

-- | Decide equality of target widths.
eqIntWidth :: foreach (a :: IntWidth) (b :: IntWidth) -> Maybe (a :~: b)
eqIntWidth Int32Bits Int32Bits = Just Refl
eqIntWidth Int64Bits Int64Bits = Just Refl
eqIntWidth _ _ = Nothing

{- Note [Signed machine addition]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Read each magnitude from its low end. A B2 digit supplies a zero bit
and carries one into the next digit. Keep that carry in the reader.
Negative n reads the complement of n, since it represents -(n+1).

The full adder keeps the low bit and carries into the next position.
After exactly the target width, discard the carry out of the sign bit.
The sign bit selects zero or minus one as the signed high part. On
return from recursion, prepend each low bit. For a negative high part
whose magnitude is m, prepending bit b gives -(2*m + 1 - b + 1).
Thus the stored magnitude uses the complement of b.

The width counter takes at most 64 steps. It does not depend on the
size of either input or on the machine that runs the kernel.
-}

-- | An input magnitude with its pending carry and sign complement.
data SignedBits = SignedBits Bool Bool Binary

-- | Start at the low bit of a signed literal.
signedBits :: Signed -> SignedBits
signedBits (Nonnegative n) = SignedBits False False n
signedBits (Negative n) = SignedBits True False n

-- | Read the low bit, including the pending carry and sign complement.
lowBit :: SignedBits -> Bool
lowBit (SignedBits invert carry BZero) = xor invert carry
lowBit (SignedBits invert carry (B1 _)) = xor invert (not carry)
lowBit (SignedBits invert carry (B2 _)) = xor invert carry

-- | Carry into the remaining bijective digits.
remainingBits :: SignedBits -> SignedBits
remainingBits (SignedBits invert _ BZero) = SignedBits invert False BZero
remainingBits (SignedBits invert carry (B1 n)) = SignedBits invert carry n
remainingBits (SignedBits invert _ (B2 n)) = SignedBits invert True n

-- | Add two signed literals modulo the width, with a signed result.
addMachineInt :: IntWidth -> Signed -> Signed -> Signed
addMachineInt width left right =
    addBits (bitsBelowSign width) (signedBits left) (signedBits right) False

-- | The number of bits below the sign bit.
bitsBelowSign :: IntWidth -> Nat
bitsBelowSign Int32Bits = doubleWidth (doubleWidth (doubleWidth (doubleWidth (doubleWidth Zero))))
bitsBelowSign Int64Bits = doubleWidth (doubleWidth (doubleWidth (doubleWidth (doubleWidth (doubleWidth Zero)))))

-- | Double the word width while still excluding one sign bit.
doubleWidth :: Nat -> Nat
doubleWidth n = Succ (plus n n)

-- | Add the remaining low bits and the sign bit.
addBits :: Nat -> SignedBits -> SignedBits -> Bool -> Signed
addBits Zero left right carry = extendSign (addBit (lowBit left) (lowBit right) carry)
addBits (Succ below) left right carry =
    prependBit
        (addBit (lowBit left) (lowBit right) carry)
        (addBits below (remainingBits left) (remainingBits right) (carryBit (lowBit left) (lowBit right) carry))

-- | The low bit of a full adder.
addBit :: Bool -> Bool -> Bool -> Bool
addBit a b carry = xor (xor a b) carry

-- | The carry out of a full adder.
carryBit :: Bool -> Bool -> Bool -> Bool
carryBit False False _ = False
carryBit True True _ = True
carryBit _ _ carry = carry

-- | Interpret the highest bit as a signed one-bit value.
extendSign :: Bool -> Signed
extendSign False = Nonnegative BZero
extendSign True = Negative BZero

-- | Exclusive or on two bits.
xor :: Bool -> Bool -> Bool
xor False b = b
xor True b = not b

-- | Double a signed high part and add its low bit.
prependBit :: Bool -> Signed -> Signed
prependBit b (Nonnegative n) = Nonnegative (prependMagnitudeBit b n)
prependBit b (Negative n) = Negative (prependMagnitudeBit (not b) n)

-- | Double an unsigned high part and add its low bit.
prependMagnitudeBit :: Bool -> Binary -> Binary
prependMagnitudeBit False n = twiceMagnitude n
prependMagnitudeBit True n = B1 n

-- | Double a bijective magnitude without expanding it into unary.
twiceMagnitude :: Binary -> Binary
twiceMagnitude BZero = BZero
twiceMagnitude (B1 n) = B2 (twiceMagnitude n)
twiceMagnitude (B2 n) = B2 (B1 n)
