{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Preservation and erasure obligations for the two staged package openings.
module DepOpen (openVisible (..), eraseOpenPack (..), discardOpenSubst (..), eraseOpenDiscard (..)) where

import DHCore.Arith (LE (..))
import DHCore.Dep.EraseThm.Step (RStep (RSLet), RTerm (RAbsurd, RLet), eraseOpenPack (..), eraseSubst, eraseTerm (..), substRTerm (..))
import DHCore.Dep.Lemmas (shiftSubstE, substShiftE)
import DHCore.Dep.Preserve.Open (openVisible (..))
import DHCore.Dep.Syntax
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | Removing the unused witness leaves only the shift for the payload binder.
discardWitness ::
    foreach (w :: Repl) (body :: Expr) ->
    substE (Succ Zero) (shiftRepl Zero w) (shiftE Zero (shiftE Zero body)) :~: shiftE Zero body
discardWitness w body =
    case shiftSubstE Zero Zero LEZero w (shiftE Zero body) of
        Refl -> case substShiftE Zero w body of
            Refl -> Refl

-- | Any replacements for the two unused binders recover the original body.
discardOpenSubst ::
    foreach (w :: Repl) (p :: Repl) (body :: Expr) ->
    substE Zero p (substE (Succ Zero) (shiftRepl Zero w) (shiftE Zero (shiftE Zero body))) :~: body
discardOpenSubst w p body =
    case discardWitness w body of
        Refl -> substShiftE Zero p body

{- | One lazy let step discards any package when the body uses neither binder.
An erased type expression supplies the runtime witness placeholder 'RAbsurd'.
-}
eraseOpenDiscard ::
    foreach (pkg :: Expr) (body :: Expr) ->
    RStep
        (RLet (eraseTerm pkg) (substRTerm (Succ Zero) RAbsurd (eraseTerm (shiftE Zero (shiftE Zero body)))))
        (eraseTerm body)
eraseOpenDiscard pkg body =
    case eraseSubst (Succ Zero) (shiftRepl Zero (termRepl (ETy unitBody))) (shiftE Zero (shiftE Zero body)) of
        Refl -> case discardWitness (termRepl (ETy unitBody)) body of
            Refl -> case eraseSubst Zero (termRepl pkg) (shiftE Zero body) of
                Refl -> case substShiftE Zero (termRepl pkg) body of
                    Refl -> RSLet
