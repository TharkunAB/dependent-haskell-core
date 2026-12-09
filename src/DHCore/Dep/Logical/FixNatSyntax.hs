{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The syntax of the recursor-shaped fixed points of PLAN Slice 15 D1.

This module is below "DHCore.Dep.Logical.Typing", so that the logical
typing rule for these fixed points can name the syntax.
"DHCore.Dep.Logical.FixNat" re-exports it.
-}
module DHCore.Dep.Logical.FixNatSyntax (
    NatDecl,
    natStepBody (..),
    natCase (..),
    natLam (..),
    natFix (..),
    LamB (..),
    lamsE (..),
    shiftLamBs (..),
    lamsLen (..),
    natCaseN (..),
    natFixN (..),
) where

import DHCore.Dep.Sig (Con (..), Decl (..), Slot (..))
import DHCore.Dep.Syntax (Expr (..), TermMode, Ty (..), shiftE (..), shiftTy (..), substE (..), termRepl (..))
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | A Peano declaration: no parameters, a nullary constructor, and a constructor with one field of type @TCon d@.
type NatDecl m d = MkDecl [] [MkCon [], MkCon [SField m (TCon d)]]

{- | The step branch body: the step body @s@ with the recursive call @rec pred@
for the hypothesis @ih@. See Note [Recursor-shaped fixed points over Peano data] in "DHCore.Dep.Logical.FixNat".

In its own module, a call of 'natStepBody' on an open @s@ does not reduce
in types: the result of the call is a stuck call, not a constructor. Thus
'natCase' and 'natStepEq' in "DHCore.Dep.Logical.FixNat" write the body out.
-}
natStepBody :: Expr -> Expr
natStepBody s = substE Zero (termRepl (EApp (EVar (Succ (Succ Zero))) (EVar Zero))) (shiftE (Succ (Succ (Succ Zero))) s)

-- | The case on the scrutinee @x@, in the scope of @x@ and @rec@.
natCase :: Ty -> Ty -> Expr -> TermMode -> Ty -> Ty -> Expr -> Expr
natCase q r z tm2 mp2 a2 s = ECase q (EVar Zero) r [shiftE (Succ Zero) z, ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ Zero))) (EVar Zero))) (shiftE (Succ (Succ (Succ Zero))) s))]

-- | The lambda under the fixed point, in the scope of @rec@.
natLam :: Nat -> TermMode -> Ty -> Ty -> Ty -> Expr -> TermMode -> Ty -> Ty -> Expr -> Expr
natLam d tm mp q r z tm2 mp2 a2 s = ELam tm mp (TCon d) (natCase q r z tm2 mp2 a2 s)

-- | The fixed point of recursor shape. See Note [Recursor-shaped fixed points over Peano data] in "DHCore.Dep.Logical.FixNat".
natFix :: Nat -> Ty -> TermMode -> Ty -> Ty -> Ty -> Expr -> TermMode -> Ty -> Ty -> Expr -> Expr
natFix d a tm mp q r z tm2 mp2 a2 s = EFix a (natLam d tm mp q r z tm2 mp2 a2 s)

-- | A lambda binder of a telescope: the mode, the multiplicity and the annotation.
data LamB = MkLamB TermMode Ty Ty

-- | The lambdas of a telescope around a body.
lamsE :: List LamB -> Expr -> Expr
lamsE [] b = b
lamsE (MkLamB tm mp a : bs) b = ELam tm mp a (lamsE bs b)

-- | Shift the annotations of a telescope at cutoff @c@ for the first binder, and one more for each later binder.
shiftLamBs :: Nat -> List LamB -> List LamB
shiftLamBs _ [] = []
shiftLamBs c (MkLamB tm mp a : bs) = MkLamB tm (shiftTy c mp) (shiftTy c a) : shiftLamBs (Succ c) bs

-- | @n@ plus the length of a telescope.
lamsLen :: Nat -> List LamB -> Nat
lamsLen n [] = n
lamsLen n (_ : bs) = lamsLen (Succ n) bs

{- | The case on the scrutinee @x@ under @n@ more binders: 'natCase' with
@x@ at index @n@ and @rec@ at index @n + 1@.
-}
natCaseN :: Nat -> Ty -> Ty -> Expr -> TermMode -> Ty -> Ty -> Expr -> Expr
natCaseN n q r z tm2 mp2 a2 s =
    ECase q (EVar n) r [shiftE (Succ n) z, ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ n))) (EVar Zero))) (shiftE (Succ (Succ (Succ n))) s))]

{- | A fixed point of recursor shape with the telescope @bs@ between the
scrutinee binder and the case. The annotations of @bs@ do not mention
@rec@. See Note [Recursor-shaped fixed points with more lambdas] in "DHCore.Dep.Logical.FixNat".
-}
natFixN :: Nat -> Ty -> TermMode -> Ty -> List LamB -> Ty -> Ty -> Expr -> TermMode -> Ty -> Ty -> Expr -> Expr
natFixN d a tm mp bs q r z tm2 mp2 a2 s =
    EFix a (ELam tm mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s)))
