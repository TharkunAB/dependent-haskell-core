{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeFamilies #-}

-- | Reduce two classifier specializations through a hidden provider.
module ClassifierClient (keepNat, keepFlip, keepType) where

import ClassifierProvider (FlipH, LiftH, Nat (Zero), NatH, Obj)

keepNat :: Int -> Obj NatH 'Zero
keepNat n = n

keepFlip :: Int -> Obj (FlipH NatH) 'Zero
keepFlip n = n

keepType :: Bool -> Obj LiftH Int
keepType b = b
