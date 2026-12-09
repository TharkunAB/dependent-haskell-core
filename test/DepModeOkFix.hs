{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Known gap in 'ModeOk' (FINDINGS, 2026-12-09 13:16 AMBIGUITY): this module
compiles, so 'ModeOk' accepts an 'EFix' inside a case alternative of a 'ModeL'
term.

A case alternative with a field is a retained lambda at 'ModeP' ('galtTy'
binds fields at 'ModeP'). 'MO_LamR' checks its body at the binder mode, so
'MO_FixP' applies to the body, whatever the mode of the case. The guard
'noFixInLogicalMode' only covers the top node of a derivation.

The derivation below is a witness of the gap. It is kept as a test of the
current behaviour. 'ModeOk' is not changed here. When the gap is closed, this
module must stop compiling, and the derivation must become a negative control.
-}
module DepModeOkFix (modeOkFixInCase) where

import DHCore.Dep.Logical.ModeCheck (
    AltsModeOk (..),
    LookupMode (..),
    ModeOk (..),
    SlotsModeOk (..),
 )
import DHCore.Dep.Sig (
    Con (..),
    Decl (..),
    Lookup (..),
    MultProd (..),
    Sig,
    Slot (..),
    lookupAlgInd,
 )
import DHCore.Dep.Syntax (Expr (..), RetVis (..), TermMode (..), Ty (..), tConApp)
import DHCore.Dep.Typing (
    HasKind (..),
    KArgs (..),
    LookupEntry (..),
    RuntimeType (..),
    SlotMultsOk (..),
 )
import Data.Nat.Dependent (Nat (..))

n0 :: Nat
n0 = Zero

natSig :: Sig
natSig = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]] : []

-- | The closed term @case Z of { Z -> Z; S (x :: Nat) -> fix y. y }@ at 'ModeL'.
modeOkFixInCase ::
    ModeOk
        natSig
        []
        []
        ModeL
        ( ECase
            TMultMany
            (ECon n0 n0 [] [] [] [] [])
            (TCon n0)
            [ ECon n0 n0 [] [] [] [] []
            , ELamR ModeP Required TMultMany (TCon n0) (EFix (TCon n0) (EVar n0))
            ]
        )
        (TCon n0)
modeOkFixInCase =
    MO_Case
        KMultMany
        (MO_ConInd LHere LHere KArgsNil SMNil)
        (lookupAlgInd LHere)
        KArgsNil
        (LiftedResult (KCon LHere))
        ( AMCons
            SlotMultsNil
            (MO_ConInd LHere LHere KArgsNil SMNil)
            ( AMCons
                (SlotMultsField MPManyL SlotMultsNil)
                (MO_LamR KMultMany (KCon LHere) (KCon LHere) (MO_FixP (KCon LHere) (MO_VarP EHere)))
                AMNil
            )
        )
