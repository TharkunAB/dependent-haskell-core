{-# LANGUAGE DependentTypes #-}

-- EXPECT-ERROR: GHC-83865
-- A scope derivation for a type variable that is not in scope.
module NegBadScope where

import DHCore.Type (Ty (..))
import DHCore.Typing

wrong :: WfTy sig 1 (TVar 1)
wrong = WfVar ltZeroSucc
