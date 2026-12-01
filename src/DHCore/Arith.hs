{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Order facts on natural numbers, and the behaviour of 'thick' and
'shiftVar' on each side of a cutoff, re-exported from @dependent-math@.

See Note [Variable lemmas by comparison].
-}
module DHCore.Arith (
    LE (..),
    LTNat,
    ltZeroSucc,
    ltSuccR,
    leSuccR,
    leTrans,
    ltLeTrans,
    leToLtSucc,
    invLTSucc,
    leShiftVar,
    Tri (..),
    tri,
    Dich (..),
    dich,
    thickLt,
    thickEq,
    thickGt,
    thickShiftVar,
    shiftVarLt,
    shiftVarGe,
    shiftVarShiftVarE,
) where

import Data.List.Thinning.Dependent (
    leShiftVar,
    shiftVarGe,
    shiftVarLt,
    shiftVarShiftVarE,
    thickEq,
    thickGt,
    thickLt,
    thickShiftVar,
 )
import Data.Nat.Order.Dependent (
    Dich (..),
    LE (..),
    LTNat,
    Tri (..),
    dich,
    invLTSucc,
    leSuccR,
    leToLtSucc,
    leTrans,
    ltLeTrans,
    ltSuccR,
    ltZeroSucc,
    tri,
 )

{- Note [Variable lemmas by comparison]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The lemmas about 'DHCore.Type.shiftTy' and 'DHCore.Type.substTy' reduce, at
a type variable, to facts about 'thick' and 'shiftVar'. A direct induction on
the variable and the cutoff does not work well, because the results are
wrapped in 'maybeSucc' at each step. Instead, each variable case compares the
variable with the cutoffs ('tri' and 'dich'), and rewrites 'thick' and
'shiftVar' with one lemma for each side of a cutoff ('thickLt', 'thickEq',
'thickGt', 'shiftVarLt' and 'shiftVarGe'). This is the usual proof by cases
of the de Bruijn lemmas in TAPL, chapter 6.
-}
