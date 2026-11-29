{-# LANGUAGE DependentTypes #-}
-- A Given from a 'Refl' between a retained variable and a constructor term
-- is not used, also without a term function. 'useRetained' gets
-- 'k ~ KB b' from the view, and cannot use it to give 'bx' the type
-- 'Box (KB b)'. With an erased 'k', the same match compiles
-- ('useErased'). A match on the retained value itself also works
-- ('useMatch').
--
-- Expected: the module compiles.
-- Actual:   'useRetained' fails with GHC-05617: "Could not deduce
--           'k ~ KB b0'".
module RetainedReflGiven where

import Data.Type.Equality ((:~:) (Refl))

data B = T | F

data K = KA | KB B

data Box (k :: K) where
  Box :: Box k

needsKB :: Box (KB b) -> Int
needsKB Box = 0

-- | A view of 'KB b', with an equality.
data ViewKB (k :: K) where
  ViewKB :: foreach (b :: B) -> k :~: KB b -> ViewKB k

viewKB :: foreach (k :: K) -> Maybe (ViewKB k)
viewKB (KB b) = Just (ViewKB b Refl)
viewKB KA = Nothing

useRetained :: foreach (k :: K) -> Box k -> Int
useRetained k bx = case viewKB k of
  Just (ViewKB _ Refl) -> needsKB bx
  Nothing -> 1

useErased :: forall (k :: K). ViewKB k -> Box k -> Int
useErased (ViewKB _ Refl) bx = needsKB bx

useMatch :: foreach (k :: K) -> Box k -> Int
useMatch (KB _) bx = needsKB bx
useMatch KA _ = 1
