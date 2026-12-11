{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The ordinary case syntax used by first-order structural recursion.
module DHCore.Dep.Logical.FixDataSyntax (
    DataFixAlt (..),
    applyDirectCalls (..),
    dataFixAlts (..),
    dataFix (..),
) where

import DHCore.Dep.Logical.FixNatSyntax (LamB, lamsE (..), lamsLen (..), shiftLamBs (..))
import DHCore.Dep.Syntax (Expr (..), TermMode, Ty, shiftE (..), substE (..), termRepl (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import GHC.List (List)

{- Note [Structural case alternatives]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The branch premise has one induction hypothesis for each direct recursive
field. Those hypotheses are the first variables in the body, in field
order. Below them are the field binders, any arguments after the
scrutinee, the scrutinee itself, and the outer context. The fixed-point
binder is absent from the premise.

The reconstruction inserts the fixed-point binder immediately below the
scrutinee. It substitutes the call on each field for the corresponding
induction hypothesis. The alternatives use ordinary field lambdas.
-}

-- | The field binders, direct recursive field indices, and premise body.
data DataFixAlt = MkDataFixAlt (List LamB) (List Nat) Expr

{- | Replace the induction hypotheses from cutoff @c@. The fixed-point
binder has index @self@ and each field has its index after the hypotheses
are removed. See Note [Structural case alternatives].
-}
applyDirectCalls :: Nat -> Nat -> List Nat -> Expr -> Expr
applyDirectCalls c self [] e = shiftE (plus c self) e
applyDirectCalls c self (p : ps) e =
    substE
        c
        (termRepl (EApp (EVar (plus c self)) (EVar (plus c p))))
        (applyDirectCalls (Succ c) self ps e)

-- | Reconstruct the alternatives under @n@ trailing arguments.
dataFixAlts :: Nat -> List DataFixAlt -> List Expr
dataFixAlts _ [] = []
dataFixAlts n (MkDataFixAlt fields recs body : alts) =
    lamsE (shiftLamBs (Succ n) fields) (applyDirectCalls Zero (lamsLen (Succ n) fields) recs body)
        : dataFixAlts n alts

-- | Reconstruct the fixed point with an ordinary case on its first argument.
dataFix :: Ty -> Ty -> TermMode -> Ty -> List LamB -> Ty -> Ty -> List DataFixAlt -> Expr
dataFix a d tm mp bs q r alts =
    EFix a (ELam tm mp d (lamsE (shiftLamBs (Succ Zero) bs) (ECase q (EVar (lamsLen Zero bs)) r (dataFixAlts (lamsLen Zero bs) alts))))
