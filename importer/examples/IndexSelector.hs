{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE RequiredTypeArguments #-}
{-# LANGUAGE ScopedTypeVariables #-}

module IndexSelector where

import qualified GHC.Exists as G

data N = Z | S N
data Vec (n :: N) where
    Nil :: Vec 'Z
    Cons :: Bool -> Vec n -> Vec ('S n)
type Hidden = exists (n :: N) | Vec n

{-# NOINLINE bad #-}
bad :: Hidden
bad = bad

{-# NOINLINE prepend #-}
prepend :: Bool -> Hidden -> Hidden
prepend b p = case p of
    G.Pack (type n) xs -> G.Pack (type ('S n)) (Cons b xs)

{-# NOINLINE outerTag #-}
outerTag :: Hidden -> Bool
outerTag p = case p of
    G.Pack (type _) v -> case v of Nil -> False; Cons b _ -> b

{-# NOINLINE directSelector #-}
directSelector :: Bool -> Hidden -> Bool
directSelector b p = case p of
    G.Pack (type n) xs -> outerTag (G.Pack (type ('S n)) (Cons b xs))

{-# NOINLINE capture #-}
capture :: Hidden -> Bool -> Bool
capture p = case p of
    G.Pack (type _) row -> case row of
        Nil -> \_ -> False
        Cons x xs -> \pick ->
            if pick
                then x
                else case xs of
                    Nil -> False
                    Cons y _ -> y

-- | The result lambda still contains the original tail.
escapingSelector :: Bool -> Hidden -> Bool -> Bool
escapingSelector b p = case p of
    G.Pack (type n) xs -> capture (G.Pack (type ('S n)) (Cons b xs))

-- | An arbitrary callback has no exposed selector body.
opaqueSelector :: (Hidden -> Bool) -> Bool -> Hidden -> Bool
opaqueSelector callback b p = case p of
    G.Pack (type n) xs -> callback (G.Pack (type ('S n)) (Cons b xs))

-- | The call site uses both independently named functions.
{-# NOINLINE composedSelector #-}
composedSelector :: Bool -> Hidden -> Bool
composedSelector b p = outerTag (prepend b p)

-- | This binding observes the head of the transformed cyclic package.
composedCyclic :: Bool
composedCyclic = outerTag (prepend True bad)
