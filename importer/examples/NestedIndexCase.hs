{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE RequiredTypeArguments #-}
{-# LANGUAGE ScopedTypeVariables #-}

module NestedIndexCase where

import qualified GHC.Exists as G

data Label (a :: Bool) = Label Bool
data Row (a :: Bool) (b :: Bool) = Row (Label a) (Label b)

type Nested = exists (a :: Bool) (b :: Bool) | Row a b
type Inner a = exists (b :: Bool) | Row a b

{-# NOINLINE bad #-}
bad :: Nested
bad = bad

{-# NOINLINE leftFlag #-}
leftFlag :: Nested -> Bool
leftFlag pkg = case pkg of
    G.Pack (type a) inner -> case inner of
        G.Pack (type b) row -> case row of
            Row (Label x :: Label a) (_ :: Label b) -> x

{-# NOINLINE delay #-}
delay :: Nested -> Bool -> Bool
delay p = \_ -> leftFlag p

-- | Returning a captured occurrence is outside the single-demand body.
repeatPayload :: Nested -> (Bool, Nested)
repeatPayload p = case p of
    G.Pack (type a) inner -> case inner of
        G.Pack (type b) row -> case row of
            Row (Label x) _ -> (x, G.Pack (type a) (G.Pack (type b) row))
