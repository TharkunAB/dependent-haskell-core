{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeFamilies #-}

-- Use only the exported type constructors from the hidden provider.
module CacheFamilyClient (keepNat, keepFlip) where

import CacheFamily (FlipH, Nat (Zero), NatH, Obj)

{-# NOINLINE keepNat #-}
keepNat :: [Obj NatH 'Zero] -> [Obj NatH 'Zero]
keepNat xs = xs

{-# NOINLINE keepFlip #-}
keepFlip :: [Obj (FlipH NatH) 'Zero] -> [Obj (FlipH NatH) 'Zero]
keepFlip xs = xs
