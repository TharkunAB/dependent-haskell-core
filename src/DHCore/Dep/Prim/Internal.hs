-- | Internal encodings shared by the pure literal rules and their host conversions.
module DHCore.Dep.Prim.Internal (Binary (..), CodePoint (..), Bits32 (..), Bits64 (..)) where

-- | A nonnegative magnitude with one constructor per binary digit.
data Binary = BZero | B1 Binary | B2 Binary
    deriving (Eq, Show)

-- | The numeric value of a Haskell Char, bounded by 0x10ffff.
data CodePoint = CodePoint Binary
    deriving (Eq, Show)

-- | The bits of an IEEE binary32 value. The constructor is private.
data Bits32 = Bits32 Binary deriving (Eq, Show)

-- | The bits of an IEEE binary64 value. The constructor is private.
data Bits64 = Bits64 Binary deriving (Eq, Show)
