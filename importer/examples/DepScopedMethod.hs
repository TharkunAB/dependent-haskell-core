{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Direct, curried and superclass selector indices with local dictionaries.
module DepScopedMethod where

class Choice a where
    choose :: a -> Bool
    combine :: a -> a -> Bool

instance Choice Bool where
    choose x = x
    combine x _ = x

class (Choice a) => Parent a where
    marker :: a -> Bool

instance Parent Bool where
    marker x = x

data Tag (b :: Bool) where
    Tag :: Bool -> Tag b

tag :: foreach (b :: Bool) -> Tag b
tag b = Tag @b b

direct :: forall a. (Choice a) => foreach (x :: a) -> Tag (choose x)
direct x = tag (choose x)

curried :: forall a. (Choice a) => foreach (x :: a) -> foreach (y :: a) -> Tag (combine x y)
curried x y = tag (combine x y)

inherited :: forall a. (Parent a) => foreach (x :: a) -> Tag (choose x)
inherited x = tag (choose x)

both :: forall a b. (Choice a, Choice b) => foreach (x :: a) -> foreach (y :: b) -> (Tag (choose x), Tag (choose y))
both x y = (direct x, direct y)

-- | Evaluate the method passed through its lexical superclass.
observed :: Bool
observed = case inherited True of Tag b -> b
