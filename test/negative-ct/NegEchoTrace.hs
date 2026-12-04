{-# LANGUAGE DataKinds #-}

-- EXPECT-ERROR: GHC-83865
module NegEchoTrace where

import Data.Proxy (Proxy (..))
import DepIOTrace (EchoTrace, Event (..), echoRun, echoTrace)

bad :: EchoTrace '[ 'Input 'a', 'Output 'b']
bad = echoTrace (echoRun (Proxy :: Proxy 'a'))
