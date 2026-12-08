{-# LANGUAGE DependentTypes #-}
-- A certified recursive function. See Local.hs.
module Lib (T (..), pick (..)) where

data T = A | B T

pick :: T -> T -> T
pick _ A = A
pick x (B t) = B (pick x t)
