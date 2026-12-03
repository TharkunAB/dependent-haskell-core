{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Primitive literal types, runtime representations, and case keys.
module DHCore.Dep.Prim (
    PrimTy (..),
    UnliftedRep (..),
    primRep (..),
    PrimLit (..),
    Binary (..),
    Signed (..),
    CodePoint,
    codePointBits (..),
    litType (..),
    eqPrimTy (..),
    eqUnliftedRep (..),
    eqPrimLit (..),
    litLT (..),
    litLTIrrefl (..),
    intLit,
    charLit,
    wordLit,
    floatBits,
    doubleBits,
    litInteger,
) where

import Data.Char (ord)
import Data.Type.Equality ((:~:) (Refl))
import Data.Word (Word32, Word64)
import Numeric.Natural (Natural)

-- | The unboxed primitive types that have literal syntax in this fragment.
data PrimTy = PInt | PChar | PWord | PFloat | PDouble
    deriving (Eq, Show)

-- | The machine representations of the supported primitive types.
data UnliftedRep = IntRep | WordRep | FloatRep | DoubleRep
    deriving (Eq, Show)

-- | The runtime representation of each primitive type.
primRep :: PrimTy -> UnliftedRep
primRep PInt = IntRep
primRep PChar = WordRep
primRep PWord = WordRep
primRep PFloat = FloatRep
primRep PDouble = DoubleRep

{- Note [Canonical binary literals]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Use bijective base two. BZero represents zero. B1 n represents 2n+1.
B2 n represents 2n+2. Each positive integer determines its outer digit
and a smaller quotient. This gives one representation per magnitude.
Negative n represents -(n+1), so zero has one sign.

The conversion from Char is the only public way to construct a CodePoint.
It preserves the full Haskell Char range, including surrogate code points.
Integer literals retain their value until the importer checks the target width.
-}

-- | A nonnegative magnitude with one constructor per binary digit.
data Binary = BZero | B1 Binary | B2 Binary
    deriving (Eq, Show)

-- | A signed integer. See Note [Canonical binary literals].
data Signed = Nonnegative Binary | Negative Binary
    deriving (Eq, Show)

-- | The numeric value of a Haskell Char, bounded by 0x10ffff.
data CodePoint = CodePoint Binary
    deriving (Eq, Show)

-- | The binary digits of a code point.
codePointBits :: CodePoint -> Binary
codePointBits (CodePoint n) = n

-- | The bits of an IEEE binary32 value. The constructor is private.
data Bits32 = Bits32 Binary deriving (Eq, Show)

-- | The bits of an IEEE binary64 value. The constructor is private.
data Bits64 = Bits64 Binary deriving (Eq, Show)

-- | A primitive literal in its native representation.
data PrimLit = LInt Signed | LChar CodePoint | LWord Binary | LFloat Bits32 | LDouble Bits64
    deriving (Eq, Show)

-- | The exact primitive type of a literal.
litType :: PrimLit -> PrimTy
litType (LInt _) = PInt
litType (LChar _) = PChar
litType (LWord _) = PWord
litType (LFloat _) = PFloat
litType (LDouble _) = PDouble

-- | Decide equality of primitive types.
eqPrimTy :: foreach (a :: PrimTy) (b :: PrimTy) -> Maybe (a :~: b)
eqPrimTy PInt PInt = Just Refl
eqPrimTy PChar PChar = Just Refl
eqPrimTy PWord PWord = Just Refl
eqPrimTy PFloat PFloat = Just Refl
eqPrimTy PDouble PDouble = Just Refl
eqPrimTy _ _ = Nothing

-- | Decide equality of unlifted representations.
eqUnliftedRep :: foreach (a :: UnliftedRep) (b :: UnliftedRep) -> Maybe (a :~: b)
eqUnliftedRep IntRep IntRep = Just Refl
eqUnliftedRep WordRep WordRep = Just Refl
eqUnliftedRep FloatRep FloatRep = Just Refl
eqUnliftedRep DoubleRep DoubleRep = Just Refl
eqUnliftedRep _ _ = Nothing

-- | Decide equality of binary magnitudes.
eqBinary :: foreach (a :: Binary) (b :: Binary) -> Maybe (a :~: b)
eqBinary BZero BZero = Just Refl
eqBinary (B1 a) (B1 b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqBinary (B2 a) (B2 b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqBinary _ _ = Nothing

-- | Decide equality of signed integers.
eqSigned :: foreach (a :: Signed) (b :: Signed) -> Maybe (a :~: b)
eqSigned (Nonnegative a) (Nonnegative b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqSigned (Negative a) (Negative b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqSigned _ _ = Nothing

-- | Decide equality of literals, including their primitive types.
eqPrimLit :: foreach (a :: PrimLit) (b :: PrimLit) -> Maybe (a :~: b)
eqPrimLit (LInt a) (LInt b) = case eqSigned a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LChar (CodePoint a)) (LChar (CodePoint b)) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LWord a) (LWord b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LFloat (Bits32 a)) (LFloat (Bits32 b)) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit (LDouble (Bits64 a)) (LDouble (Bits64 b)) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit _ _ = Nothing

-- | Strict numeric order of two magnitudes.
binaryLT :: Binary -> Binary -> Bool
binaryLT BZero BZero = False
binaryLT BZero _ = True
binaryLT _ BZero = False
binaryLT (B1 a) (B1 b) = binaryLT a b
binaryLT (B1 a) (B2 b) = not (binaryLT b a)
binaryLT (B2 a) (B1 b) = binaryLT a b
binaryLT (B2 a) (B2 b) = binaryLT a b

{- | Strict order for indices of one primitive type. Floating indices use their IEEE bits.
Keys of different types cannot occur in the same case.
-}
litLT :: PrimLit -> PrimLit -> Bool
litLT (LInt (Nonnegative a)) (LInt (Nonnegative b)) = binaryLT a b
litLT (LInt (Negative a)) (LInt (Negative b)) = binaryLT b a
litLT (LInt (Negative _)) (LInt (Nonnegative _)) = True
litLT (LChar (CodePoint a)) (LChar (CodePoint b)) = binaryLT a b
litLT (LWord a) (LWord b) = binaryLT a b
litLT (LFloat (Bits32 a)) (LFloat (Bits32 b)) = binaryLT a b
litLT (LDouble (Bits64 a)) (LDouble (Bits64 b)) = binaryLT a b
litLT _ _ = False

-- | No magnitude is less than itself in the binary literal order.
binaryLTIrrefl :: foreach (a :: Binary) -> binaryLT a a :~: False
binaryLTIrrefl BZero = Refl
binaryLTIrrefl (B1 a) = binaryLTIrrefl a
binaryLTIrrefl (B2 a) = binaryLTIrrefl a

-- | Two ordered literals cannot be the same literal.
litLTIrrefl :: foreach (a :: PrimLit) -> litLT a a :~: False
litLTIrrefl (LInt (Nonnegative a)) = binaryLTIrrefl a
litLTIrrefl (LInt (Negative a)) = binaryLTIrrefl a
litLTIrrefl (LChar (CodePoint a)) = binaryLTIrrefl a
litLTIrrefl (LWord a) = binaryLTIrrefl a
litLTIrrefl (LFloat (Bits32 a)) = binaryLTIrrefl a
litLTIrrefl (LDouble (Bits64 a)) = binaryLTIrrefl a

-- | Encode a nonnegative host magnitude.
binary :: Integer -> Binary
binary n
    | n <= 0 = BZero
    | otherwise = case (n - 1) `quotRem` 2 of
        (q, 0) -> B1 (binary q)
        (q, _) -> B2 (binary q)

-- | Encode a host integer before target-width checking.
intLit :: Integer -> PrimLit
intLit n
    | n < 0 = LInt (Negative (binary (negate n - 1)))
    | otherwise = LInt (Nonnegative (binary n))

-- | Encode the numeric value stored by a Core character literal.
charLit :: Char -> PrimLit
charLit c = LChar (CodePoint (binary (toInteger (ord c))))

-- | Encode an unsigned magnitude after the importer checks the target width.
wordLit :: Natural -> PrimLit
wordLit n = LWord (binary (toInteger n))

-- | Decode a binary magnitude.
binaryInteger :: Binary -> Integer
binaryInteger BZero = 0
binaryInteger (B1 n) = 2 * binaryInteger n + 1
binaryInteger (B2 n) = 2 * binaryInteger n + 2

-- | Read the integer, code point or IEEE bit pattern carried by a literal.
litInteger :: PrimLit -> Integer
litInteger (LInt (Nonnegative n)) = binaryInteger n
litInteger (LInt (Negative n)) = negate (binaryInteger n + 1)
litInteger (LChar (CodePoint n)) = binaryInteger n
litInteger (LWord n) = binaryInteger n
litInteger (LFloat (Bits32 a)) = binaryInteger a
litInteger (LDouble (Bits64 a)) = binaryInteger a

-- | Preserve the complete IEEE binary32 encoding of a literal.
floatBits :: Word32 -> PrimLit
floatBits w = LFloat (Bits32 (binary (toInteger w)))

-- | Preserve the complete IEEE binary64 encoding of a literal.
doubleBits :: Word64 -> PrimLit
doubleBits w = LDouble (Bits64 (binary (toInteger w)))
