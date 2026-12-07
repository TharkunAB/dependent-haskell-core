{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Self-bootstrapping entrypoints for compiling the logic-agnostic flat DAG
Edinburgh LF checker ('checkLFDag' and 'decodeLFDagBits') into verified
standalone @.blc@ (@BLC-opt@), @.iota@, and MicroHs @.comb@ executables.

This module imports only "DHCore.Dep.Hilbert.LFDagSyntax",
"DHCore.Dep.Hilbert.LFSyntax", and "DHCore.Dep.Hilbert.BetaSyntax" (zero
Dependent Core syntax, typing, or checker dependencies). Bundling any exported
entrypoint with @dhcore-check --bundle --entry NAME@ produces a zero-assumption
@.ohs@ closure accepted by @dhcore-comb --verified@.
-}
module DepLFDagBoot (
    checkLFDagBoot (..),
    checkLFDagBits (..),
    bootHilbertOk (..),
    bootHilbertBitsOk (..),
    bootHilbertTamperRule (..),
    bootHilbertTamperTrunc (..),
    bootHilbertTamperTarget (..),
    bootHilbertTamperBits (..),
) where

import DHCore.Dep.Hilbert.BetaSyntax (Bit (..))
import DHCore.Dep.Hilbert.LFDagSyntax (
    LFDag,
    LFDagEntry (..),
    checkLFDag (..),
    decodeLFDagBits (..),
    encodeLFDagBits (..),
 )
import DHCore.Dep.Hilbert.LFSyntax (
    LFFam (..),
    LFKind (..),
    LFObj (..),
    LFSig (..),
 )
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | Standalone flat DAG LF checker entrypoint (alias of 'checkLFDag').
checkLFDagBoot :: LFSig -> LFDag -> LFFam -> Bool
checkLFDagBoot = checkLFDag

-- | Decode a bijective-base-2 prefix bit list into an 'LFDag' and check it.
checkLFDagBits :: LFSig -> List Bit -> LFFam -> Bool
checkLFDagBits sig bits target = case decodeLFDagBits bits of
    Nothing -> False
    Just dag -> checkLFDag sig dag target

n0, n1, n2, n8 :: Nat
n0 = Zero
n1 = Succ n0
n2 = Succ n1
n8 = Succ (Succ (Succ (Succ (Succ (Succ n2)))))

sigHilbertAtom :: LFSig
sigHilbertAtom =
    let o = LFCon n0
        pf x = LFApp (LFCon n1) x
        arr x y = LOApp (LOApp (LOCon n0) x) y
        v0 = LOVar n0
        v1 = LOVar n1
        v2 = LOVar n2
     in MkLFSig
            [ LKType
            , LKPi o LKType
            ]
            [ LFPi o (LFPi o o)
            , LFPi o (LFPi o (LFPi (pf (arr v1 v0)) (LFPi (pf v2) (pf v2))))
            , LFPi o (pf (arr v0 v0))
            , LFPi o (LFPi o (pf (arr v1 (arr v0 v1))))
            , LFPi o (LFPi o (LFPi o (pf (arr (arr v1 v0) (arr (arr v2 v1) (arr v2 v0))))))
            , LFPi o (LFPi o (LFPi o (pf (arr (arr v2 (arr v1 v0)) (arr v1 (arr v2 v0))))))
            , LFPi o (LFPi o (pf (arr (arr v1 (arr v1 v0)) (arr v1 v0))))
            , LFPi o (LFPi o (LFPi o (pf (arr (arr v2 (arr v1 v0)) (arr (arr v2 v1) (arr v2 v0))))))
            , o
            ]
            []

dagHilbertOk :: LFDag
dagHilbertOk =
    [ DagApp n8 []
    , DagApp n2 [n0]
    ]

dagHilbertTy :: LFFam
dagHilbertTy =
    let p0 = LOCon n8
     in LFApp (LFCon n1) (LOApp (LOApp (LOCon n0) p0) p0)

-- | Positive control: valid 2-node Hilbert flat DAG certificate (@True@).
bootHilbertOk :: Bool
bootHilbertOk = checkLFDagBoot sigHilbertAtom dagHilbertOk dagHilbertTy

-- | Positive control: decode and check bijective-base-2 encoded certificate (@True@).
bootHilbertBitsOk :: Bool
bootHilbertBitsOk = checkLFDagBits sigHilbertAtom (encodeLFDagBits dagHilbertOk) dagHilbertTy

-- | Negative control: mutated rule ID rejected (@False@).
bootHilbertTamperRule :: Bool
bootHilbertTamperRule =
    checkLFDagBoot
        sigHilbertAtom
        [ DagApp n8 []
        , DagApp (Succ n2) [n0]
        ]
        dagHilbertTy

-- | Negative control: truncated DAG rejected (@False@).
bootHilbertTamperTrunc :: Bool
bootHilbertTamperTrunc = checkLFDagBoot sigHilbertAtom [DagApp n8 []] dagHilbertTy

-- | Negative control: wrong target family rejected (@False@).
bootHilbertTamperTarget :: Bool
bootHilbertTamperTarget = checkLFDagBoot sigHilbertAtom dagHilbertOk (LFCon n0)

-- | Negative control: truncated bijective-base-2 bitstring rejected (@False@).
bootHilbertTamperBits :: Bool
bootHilbertTamperBits =
    case encodeLFDagBits dagHilbertOk of
        [] -> False
        (_ : rest) -> checkLFDagBits sigHilbertAtom rest dagHilbertTy
