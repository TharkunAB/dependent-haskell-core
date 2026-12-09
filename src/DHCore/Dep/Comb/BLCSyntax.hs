{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The end-to-end BLC compilers from Dependent Core, and a re-export of
"Data.Lambda.Binary.Dependent", which holds the BLC syntax.
-}
module DHCore.Dep.Comb.BLCSyntax (
    -- * BLC prefix bit-encoding and decoding (Tromp 2006/2008)
    encodeVarAcc (..),
    encodeBLCAcc (..),
    encodeBLC (..),
    blcBitLen (..),
    decodeBLCVar (..),
    decodeBLCLam (..),
    decodeBLCApp2 (..),
    decodeBLCApp (..),
    decodeBLCAt (..),
    decodeBLCFinish (..),
    decodeBLC (..),

    -- * 25-bit Tromp fixed-point combinator and LY elimination
    yTromp (..),
    elimYLam (..),

    -- * Semantics-preserving BLC optimization (dead/linear contraction + duplicate hoisting)
    eqLTerm (..),
    boolToNat (..),
    countFreeL (..),
    optApp (..),
    optLamApp (..),
    optLam (..),
    optLamIter (..),
    hoistDupApp (..),
    hoistDupCheck (..),
    hoistDupApp1 (..),
    hoistDup (..),

    -- * End-to-end BLC compilers from Dependent Core
    compileBLC (..),
    compileBLCOpt (..),
) where

import DHCore.Dep.Comb.Lambda (rtermToLam (..))
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Syntax (Expr)
import Data.Codec.PrefixBit.Dependent (Bit (..))
import Data.Lambda.Binary.Dependent
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | End-to-end verified Tromp BLC compiler from Dependent Core 'Expr' (unoptimized).
compileBLC :: Sig -> Expr -> List Bit
compileBLC sig e = encodeBLC (elimYLam (rtermToLam sig (eraseTerm e)))

-- | End-to-end verified Tromp BLC compiler with dead/linear contraction and duplicate hoisting.
compileBLCOpt :: Sig -> Expr -> List Bit
compileBLCOpt sig e =
    encodeBLC (hoistDup (optLamIter (Succ (Succ (Succ (Succ Zero)))) (elimYLam (rtermToLam sig (eraseTerm e)))))
