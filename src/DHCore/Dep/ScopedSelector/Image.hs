{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Consistency of local steps and closure of a binder-independent result.
module DHCore.Dep.ScopedSelector.Image (enter, localStep, leave) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Erase (eraseE (..), eraseShiftE)
import DHCore.Dep.EraseThm.Step (RStep (..), RTerm (..), eraseTerm (..), substRTerm (..))
import DHCore.Dep.Par (ParNom, parNomRefl, parNomSubst, stepParNom)
import DHCore.Dep.ScopedSelector.Scope (ClosedR)
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Step (Step)
import DHCore.Dep.Syntax
import DHCore.Dep.Untyped
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | Enter the lexical body with the ordinary lazy-let step.
enter :: foreach (p :: Expr) (e :: Expr) -> RStep (RLet (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm e))) (ClosedR p e)
enter _ _ = RSLet

-- | Lift a typed local step through both fixed lexical projections.
localStep ::
    foreach (sig :: Sig) (w :: U) (x :: U) (e :: Expr) ->
    Step sig g e e' ->
    ParNom sig (openU w x (eraseE e)) (openU w x (eraseE e'))
localStep sig w x e st =
    let first = parNomSubst (Succ Zero) (shiftU Zero w) (parNomRefl (shiftU Zero w)) (eraseE e) (stepParNom sig e st)
     in parNomSubst Zero x (parNomRefl x) (substU (Succ Zero) (shiftU Zero w) (eraseE e)) first

-- | Discard both projections after checking that the body is the raised outer result.
leave :: foreach (w :: U) (x :: U) (e :: Expr) -> openU w x (eraseE (shiftE Zero (shiftE Zero e))) :~: eraseE e
leave w x e = case eraseShiftE Zero (shiftE Zero e) of
    Refl -> case eraseShiftE Zero e of
        Refl -> case shiftShiftU @Zero @Zero LEZero (eraseE e) of
            Refl -> case substShiftU (Succ Zero) (shiftU Zero w) (shiftU Zero (eraseE e)) of
                Refl -> substShiftU Zero x (eraseE e)
