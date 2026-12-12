{-# LANGUAGE DataKinds #-}

-- EXPECT-ERROR: GHC-83865
module NegEchoTrace where

import DHCore.Dep.Prim.SequentialIO (EchoTrace, Event (..), echoRun, echoTrace)
import Data.Proxy (Proxy (..))

bad :: EchoTrace '[ 'Input 'a', 'Output 'b']
bad = echoTrace (echoRun (Proxy :: Proxy 'a'))
