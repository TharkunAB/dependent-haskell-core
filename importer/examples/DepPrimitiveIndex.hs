{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE NegativeLiterals #-}

-- | Closed and erased indices of the two supported primitive types.
module DepPrimitiveIndex where

import Data.Kind (Type)
import GHC.Exts (Char#, Int#)

data SignedTag :: Int# -> Type where
    ZeroTag :: SignedTag 0#
    AnyTag :: forall (n :: Int#). SignedTag n

data CharTag :: Char# -> Type where
    LambdaTag :: CharTag 'λ'#
    AnyCharTag :: forall (c :: Char#). CharTag c

-- | The zero alternative has a false equality at index minus seven.
negativeOnly :: SignedTag (-7#) -> Bool
negativeOnly AnyTag = True

-- | The lambda alternative has a false equality at index A.
otherChar :: CharTag 'A'# -> Bool
otherChar AnyCharTag = True

-- | Equal indices keep both alternatives reachable.
atZero :: SignedTag 0# -> Bool
atZero ZeroTag = True
atZero AnyTag = False

atLambda :: CharTag 'λ'# -> Bool
atLambda LambdaTag = True
atLambda AnyCharTag = False

observations :: [Bool]
observations = [negativeOnly AnyTag, otherChar AnyCharTag, atZero ZeroTag, atZero AnyTag, atLambda LambdaTag, atLambda AnyCharTag]
