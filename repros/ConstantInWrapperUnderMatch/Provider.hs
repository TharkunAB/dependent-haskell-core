{-# LANGUAGE DependentTypes #-}
-- The definitions of Local.hs, without the checks. See Client.hs.
module Provider (T (..), c (..), pick (..), wrapA (..), wrapC (..)) where

data T = A | B T

c :: T
c = B A

pick :: T -> T -> T
pick _ A = A
pick x (B t) = B (pick x t)

wrapA :: T -> T
wrapA t = pick A t

wrapC :: T -> T
wrapC t = pick c t
