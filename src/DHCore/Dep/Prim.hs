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
) where

import DHCore.Dep.Prim.Internal (Binary (..), Bits32 (..), Bits64 (..), CodePoint (..))
import Data.Type.Equality ((:~:) (Refl))

-- | The unboxed primitive types that have literal syntax in this fragment.
data PrimTy = PInt | PChar | PWord | PFloat | PDouble | PByteArray | PUnit
    deriving (Eq, Show)

-- | Fixed runtime representations of unboxed values and zero-bit evidence.
data UnliftedRep = IntRep | WordRep | FloatRep | DoubleRep | BoxedUnliftedRep | ZeroBitRep | LiftedSoloRep
    deriving (Eq, Show)

-- | The runtime representation of each primitive type.
primRep :: PrimTy -> UnliftedRep
primRep PInt = IntRep
primRep PChar = WordRep
primRep PWord = WordRep
primRep PFloat = FloatRep
primRep PDouble = DoubleRep
primRep PByteArray = BoxedUnliftedRep
primRep PUnit = ZeroBitRep

{- Note [Canonical binary literals]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Use bijective base two. BZero represents zero. B1 n represents 2n+1.
B2 n represents 2n+2. Each positive integer determines its outer digit
and a smaller quotient. This gives one representation per magnitude.
Negative n represents -(n+1), so zero has one sign.

The conversion from Char is the only public way to construct a CodePoint.
It preserves the full Haskell Char range, including surrogate code points.
The importer checks Int# and Word# against the target width.
A BigNat# literal retains its entire unsigned magnitude. Its Core
type is ByteArray# at the boxed-unlifted pointer representation.
Only a default alternative can scrutinize a value of this type.
-}

-- | A signed integer. See Note [Canonical binary literals].
data Signed = Nonnegative Binary | Negative Binary
    deriving (Eq, Show)

-- | The binary digits of a code point.
codePointBits :: CodePoint -> Binary
codePointBits (CodePoint n) = n

-- | A primitive literal in its native representation.
data PrimLit = LInt Signed | LChar CodePoint | LWord Binary | LFloat Bits32 | LDouble Bits64 | LBigNat Binary | LUnit
    deriving (Eq, Show)

-- | The exact primitive type of a literal.
litType :: PrimLit -> PrimTy
litType (LInt _) = PInt
litType (LChar _) = PChar
litType (LWord _) = PWord
litType (LFloat _) = PFloat
litType (LDouble _) = PDouble
litType (LBigNat _) = PByteArray
litType LUnit = PUnit

-- | Decide equality of primitive types.
eqPrimTy :: foreach (a :: PrimTy) (b :: PrimTy) -> Maybe (a :~: b)
eqPrimTy PInt PInt = Just Refl
eqPrimTy PChar PChar = Just Refl
eqPrimTy PWord PWord = Just Refl
eqPrimTy PFloat PFloat = Just Refl
eqPrimTy PDouble PDouble = Just Refl
eqPrimTy PByteArray PByteArray = Just Refl
eqPrimTy PUnit PUnit = Just Refl
eqPrimTy _ _ = Nothing

-- | Decide equality of unlifted representations.
eqUnliftedRep :: foreach (a :: UnliftedRep) (b :: UnliftedRep) -> Maybe (a :~: b)
eqUnliftedRep IntRep IntRep = Just Refl
eqUnliftedRep WordRep WordRep = Just Refl
eqUnliftedRep FloatRep FloatRep = Just Refl
eqUnliftedRep DoubleRep DoubleRep = Just Refl
eqUnliftedRep BoxedUnliftedRep BoxedUnliftedRep = Just Refl
eqUnliftedRep ZeroBitRep ZeroBitRep = Just Refl
eqUnliftedRep LiftedSoloRep LiftedSoloRep = Just Refl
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
eqPrimLit (LBigNat a) (LBigNat b) = case eqBinary a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqPrimLit LUnit LUnit = Just Refl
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
litLT (LBigNat a) (LBigNat b) = binaryLT a b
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
litLTIrrefl (LBigNat a) = binaryLTIrrefl a
litLTIrrefl LUnit = Refl
