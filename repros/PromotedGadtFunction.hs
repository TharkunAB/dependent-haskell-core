{-# LANGUAGE DependentTypes, NoListTuplePuns #-}

{- | A function on a GADT witness does not reduce in a type, not even on
a known constructor. 'Ext' has a constructor with a fixed index ('ExtId')
and a constructor with a retained field ('ExtStep'). The match in 'idLaw'
gives @e ~ ExtId@. Expected: 'idLaw' compiles by 'Refl'. Actual:
GHC-05617, "Could not deduce steps ExtId _ ~ _".
-}
module PromotedGadtFunction where

import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

data N = Z | S N

data W = WId | WStep W

data Ext w xs ys where
    ExtId :: Ext WId ys ys
    ExtStep :: forall ys w xs. foreach (x :: N) -> Ext w xs ys -> Ext (WStep w) (x : xs) ys

steps :: Ext w xs ys -> N -> N
steps ExtId n = n
steps (ExtStep _ e) n = S (steps e n)

idLaw :: foreach (e :: Ext WId xs ys) (n :: N) -> steps e n :~: n
idLaw ExtId _ = Refl
