{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Convert between host numbers and the algebraic Core literal representation.
module DHCoreHost.Prim (bigNatLit, intLit, charLit, wordLit, litInteger, floatBits, doubleBits) where

import DHCore.Dep.Prim (Binary (..), PrimLit (..), Signed (..))
import DHCore.Dep.Prim.Internal (Bits32 (..), Bits64 (..), CodePoint (..))
import Data.Char (ord)
import Data.Word (Word32, Word64)
import Numeric.Natural (Natural)

-- | Encode a nonnegative host magnitude.
binary :: Natural -> Binary
binary n
    | n == 0 = BZero
    | otherwise = case (n - 1) `quotRem` 2 of
        (q, 0) -> B1 (binary q)
        (q, _) -> B2 (binary q)

-- | Encode a host integer before target-width checking.
intLit :: Integer -> PrimLit
intLit n
    | n < 0 = LInt (Negative (binary (fromInteger (negate n - 1))))
    | otherwise = LInt (Nonnegative (binary (fromInteger n)))

-- | Encode the numeric value stored by a Core character literal.
charLit :: Char -> PrimLit
charLit c = LChar (CodePoint (binary (fromIntegral (ord c))))

-- | Encode an unsigned magnitude after the importer checks the target width.
wordLit :: Natural -> PrimLit
wordLit n = LWord (binary n)

-- | Preserve the complete magnitude of a Core BigNat# literal.
bigNatLit :: Natural -> PrimLit
bigNatLit n = LBigNat (binary n)

-- | Decode a binary magnitude.
binaryInteger :: Binary -> Integer
binaryInteger BZero = 0
binaryInteger (B1 n) = 2 * binaryInteger n + 1
binaryInteger (B2 n) = 2 * binaryInteger n + 2

-- | Read the integer, code point or IEEE bit pattern of a numeric literal.
litInteger :: PrimLit -> Maybe Integer
litInteger (LInt (Nonnegative n)) = Just (binaryInteger n)
litInteger (LInt (Negative n)) = Just (negate (binaryInteger n + 1))
litInteger (LChar (CodePoint n)) = Just (binaryInteger n)
litInteger (LWord n) = Just (binaryInteger n)
litInteger (LBigNat n) = Just (binaryInteger n)
litInteger (LFloat (Bits32 a)) = Just (binaryInteger a)
litInteger (LDouble (Bits64 a)) = Just (binaryInteger a)
litInteger LUnit = Nothing

-- | Preserve the complete IEEE binary32 encoding of a literal.
floatBits :: Word32 -> PrimLit
floatBits w = LFloat (Bits32 (binary (fromIntegral w)))

-- | Preserve the complete IEEE binary64 encoding of a literal.
doubleBits :: Word64 -> PrimLit
doubleBits w = LDouble (Bits64 (binary (fromIntegral w)))
