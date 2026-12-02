{-# LANGUAGE DependentTypes #-}

{- | Minimal repro: CorePrep Core Lint failure ("Invalid nominal index alias
evidence") at -O0 and -O1 when CorePrep ANF-lifts the nested call @sh (S c) x@
out of the retained case scrutinee @th c (sh (S c) x)@ while keeping
@co :: call_index ~# T:th c (T:sh (S c) x)@ on the DEFAULT alias.
-}
module B (lem) where

import A
import Data.Type.Equality ((:~:) (Refl))

lem :: foreach (c :: N) (x :: N) -> sv (V c) (th c (sh (S c) x)) :~: V x
lem Z Z = Refl
lem Z (S _) = Refl
lem (S _) Z = Refl
lem (S c) (S x) = case th c (sh (S c) x) of
    Nop -> case lem c x of
        Refl -> Refl
    Val _ -> case lem c x of
        Refl -> Refl
