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
    natStepBodyR (..),
    natCaseR (..),
    natFixR (..),
    RetIhTy,
    shiftIhTy (..),
    RetNatCtx,
    RetZeroCtx,
    RetSuccCtx,
    retZeroCtx (..),
    retSuccCtx (..),
    substLamBs (..),
    telLift (..),
    arrsTy (..),
    telCtx (..),
    shiftCbs (..),
    substCbs (..),
    telK (..),
    telE (..),
    telH (..),
) where

import DHCore.Dep.Sig (Con (..), Decl (..), Slot (..))
import DHCore.Dep.Syntax (
    Co,
    Expr (..),
    MatchFlag (..),
    RArg,
    Repl,
    RetVis,
    TermMode,
    Ty (..),
    instTm (..),
    shiftE (..),
    shiftRArg (..),
    shiftRepl (..),
    shiftTy (..),
    shiftTyN (..),
    substE (..),
    substTy (..),
    termRepl (..),
 )
import DHCore.Dep.Typing (Entry (..), shiftEntry (..))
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

{- | Insert the recursive call into the successor body. At the head of
the result, the equation is at 0, the predecessor at 1, and the original
scrutinee at @n + 2@. The call replaces the induction hypothesis from the
premise. The original expression contains no free occurrence of @rec@.
-}
natStepBodyR :: Nat -> Expr -> Expr
natStepBodyR n s =
    substE
        Zero
        (termRepl (EApp (EVar (Succ (Succ (Succ n)))) (EVar (Succ Zero))))
        (shiftE (Succ (Succ (Succ (Succ n)))) s)

{- | The retained case below the extra @n@ lambdas. The case index @i@
comes from the scope without @rec@. The case equation @co@ and the
annotations are in the scope of the whole case.
-}
natCaseR :: Nat -> Nat -> Ty -> Ty -> Co -> Ty -> Expr -> TermMode -> RetVis -> Ty -> Ty -> Expr -> Expr
natCaseR d n q i co r z tm2 vis2 mp2 a2 s =
    ECaseR
        q
        (shiftTy (Succ n) i)
        (EVar n)
        co
        r
        [ ECoLam (shiftTy (Succ n) i) (TPro d Zero [] []) (shiftE (Succ (Succ n)) z)
        , ELamR
            tm2
            vis2
            mp2
            a2
            (ECoLam (shiftTy Zero (shiftTy (Succ n) i)) (TPro d (Succ Zero) [] [TVar Zero]) (natStepBodyR n s))
        ]

{- | A recursor-shaped fixed point with a retained scrutinee and a case
equation in each branch. The extra binders do not refer to @rec@.
-}
natFixR :: Nat -> Ty -> TermMode -> RetVis -> Ty -> List LamB -> Ty -> Ty -> Co -> Ty -> Expr -> TermMode -> RetVis -> Ty -> Ty -> Expr -> Expr
natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s =
    EFix
        a
        ( ELamR
            tm
            vis
            mp
            (TCon d)
            (lamsE (shiftLamBs (Succ Zero) bs) (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s))
        )

{- | Substitute in a telescope: binder @j@ at cutoff @c + j@, with the
replacement shifted once under each earlier binder.
-}
substLamBs :: Nat -> Repl -> List LamB -> List LamB
substLamBs _ _ [] = []
substLamBs c s (MkLamB tm mp a : bs) = MkLamB tm (substTy c s mp) (substTy c s a) : substLamBs (Succ c) (shiftRepl Zero s) bs

{- | Lift a list of binder types of the outer scope under @k@ new binders:
binder @j@ is shifted by @k + j@. See Note [Syntax operations on
recursor-shaped fixed points] in "DHCore.Dep.Logical.FixNat".
-}
telLift :: Nat -> List LamB -> List LamB
telLift _ [] = []
telLift k (MkLamB tm mp a : bs) = MkLamB tm (shiftTyN k mp) (shiftTyN k a) : telLift (Succ k) bs

-- | The non-dependent arrows over a list of binder types, ending in @r@.
arrsTy :: List LamB -> Ty -> Ty
arrsTy [] r = r
arrsTy (MkLamB tm mp a : bs) r = TArr tm (TTm (EMatch Unmatchable)) mp a (arrsTy bs r)

-- | Push the binders of a telescope onto a context. The first binder is the deepest entry.
telCtx :: List LamB -> List Entry -> List Entry
telCtx [] g = g
telCtx (MkLamB _ _ a : bs) g = telCtx bs (ETerm a : g)

-- | Shift each binder type of a list of outer-scope binder types at the same cutoff @c@.
shiftCbs :: Nat -> List LamB -> List LamB
shiftCbs _ [] = []
shiftCbs c (MkLamB tm mp a : bs) = MkLamB tm (shiftTy c mp) (shiftTy c a) : shiftCbs c bs

-- | Substitute in each binder type of a list of outer-scope binder types at the same cutoff @c@.
substCbs :: Nat -> Repl -> List LamB -> List LamB
substCbs _ _ [] = []
substCbs c s (MkLamB tm mp a : bs) = MkLamB tm (substTy c s mp) (substTy c s a) : substCbs c s bs

{- | The 'RArg' of a substitution under the binders of a telescope: one shift
at zero for each binder. See Note [Syntax operations on recursor-shaped
fixed points] in "DHCore.Dep.Logical.FixNat".
-}
telK :: List LamB -> RArg -> RArg
telK [] k = k
telK (_ : bs) k = telK bs (shiftRArg Zero k)

-- | The expression of a substitution under the binders of a telescope.
telE :: List LamB -> Expr -> Expr
telE [] e = e
telE (_ : bs) e = telE bs (shiftE Zero e)

-- | The entry of a substitution under the binders of a telescope.
telH :: List LamB -> Entry -> Entry
telH [] h = h
telH (_ : bs) h = telH bs (shiftEntry Zero h)

{- | Shift the free variables of the codomain under a binder. Keep the
codomain's bound index at zero during all the shifts.
-}
shiftIhTy :: Nat -> Ty -> Ty
shiftIhTy Zero t = t
shiftIhTy (Succ n) t = shiftTy (Succ Zero) (shiftIhTy n t)

{- | The codomain of the retained fixed point at its predecessor. The
substitution starts with the equation, the predecessor, @n@ trailing
arguments and the original scrutinee. Keep the bound variable at zero
until the predecessor replaces it.
-}
type RetIhTy n b = shiftTy Zero (instTm (shiftIhTy (Succ (Succ n)) b) (EVar Zero))

-- | The branch context before the constructor fields and equation.
type RetNatCtx d cbs g = telCtx (telLift Zero cbs) (ERet (TCon d) : g)

-- | The zero branch has the equation from the retained scrutinee.
type RetZeroCtx d cbs i g = ECoer i (TPro d Zero [] []) : RetNatCtx d cbs g

-- | The successor branch also has the predecessor and the recursive result.
type RetSuccCtx d cbs i rB g =
    ETerm (RetIhTy (lamsLen Zero cbs) (arrsTy cbs rB))
        : ECoer (shiftTy Zero i) (TPro d (Succ Zero) [] [TVar Zero])
        : ERet (TCon d)
        : RetNatCtx d cbs g

-- | The context used to check the zero branch.
retZeroCtx :: Nat -> List LamB -> Ty -> List Entry -> List Entry
retZeroCtx d cbs i g = ECoer i (TPro d Zero [] []) : telCtx (telLift Zero cbs) (ERet (TCon d) : g)

-- | The context used to check the successor branch.
retSuccCtx :: Nat -> List LamB -> Ty -> Ty -> List Entry -> List Entry
retSuccCtx d cbs i rB g =
    ETerm (shiftTy Zero (instTm (shiftIhTy (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) (EVar Zero)))
        : ECoer (shiftTy Zero i) (TPro d (Succ Zero) [] [TVar Zero])
        : ERet (TCon d)
        : telCtx (telLift Zero cbs) (ERet (TCon d) : g)
