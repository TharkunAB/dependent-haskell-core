{-# LANGUAGE DependentTypes #-}

{- | Compiling with @-fwrite-interface -fwrite-totality@ panics in
@GHC.Iface.Recomp@ (@urk! lookup local fingerprint@) when an exported
function is classified as not total because it calls an unexported helper.

The totality record written to the interface names @priv@, which is not in
the interface fingerprint environment because it is not exported.

Compiler: dependent-haskell 79e8d2325e (GHC 10.1.20261115.1).
Command: ghc -O0 -fno-code -fwrite-interface -fwrite-totality WriteTotalityUnexportedPanic.hs
-}
module WriteTotalityUnexportedPanic (pub (..)) where

data N = Z | S N

priv :: N -> N
priv n = priv n

pub :: N -> N
pub n = priv n
