{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

-- | Uses 'Defs.f' in a type (creating @U:f@) and passes @f n@ to a @foreach@ argument.
module Mid (G (..), mk) where

import Data.Type.Equality ((:~:) (Refl))
import Defs (Nat (..), f (..))

-- | GADT indexed by the uninterpreted family @U:f@.
data G (n :: Nat) where
    MkG :: f n :~: True -> G n

-- | Retain a Boolean value and its equality to an index.
isTrue :: foreach (b :: Bool) -> b :~: ok -> Maybe (ok :~: True)
isTrue True Refl = Just Refl
isTrue False _ = Nothing

-- | Monadic bind on 'Maybe'.
bindM :: Maybe a -> (a -> Maybe b) -> Maybe b
bindM Nothing _ = Nothing
bindM (Just a) k = k a

-- | Writes an unfolding that applies 'isTrue' to @(f n)@ at type @U:f n@.
mk :: foreach (n :: Nat) -> Maybe (G n)
mk n = bindM (isTrue (f n) Refl) (\v -> Just (MkG v))
