{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

{- | Third module of the @DepLinkUp -> DepLinkDown -> DepLinkTop@ chain for
pinned multi-module @.ohs@ imports. It uses bindings of both upstream modules.
-}
module DepLinkTop (
    twoViaId,
    topBoxHead,
    topAppendHead,
    topEval,
) where

import DepLinkDown (Box (..), Switch (..), boxAppend, boxHead, evalCrossModule, succViaId, switchToBool)
import DepLinkUp (Nat (..), Vec (..))

-- | Apply 'succViaId' of "DepLinkDown" twice.
twoViaId :: Nat
twoViaId = succViaId (succViaId Z)

-- | Read the head of a box that holds a vector of "DepLinkUp".
topBoxHead :: Bool
topBoxHead = boxHead (MkBox (VCons True VNil))

-- | Append two boxes and read the head of the result.
topAppendHead :: Bool
topAppendHead = boxHead (boxAppend (MkBox (VCons (switchToBool On) VNil)) (MkBox VNil))

-- | Read the closed value 'evalCrossModule' of "DepLinkDown".
topEval :: Bool
topEval = case evalCrossModule of
    True -> topBoxHead
    False -> False
