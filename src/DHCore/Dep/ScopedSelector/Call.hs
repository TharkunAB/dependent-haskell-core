{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Enter an ordinary selector whose package argument is produced by a lexical unpack.
module DHCore.Dep.ScopedSelector.Call (Prefixes (..), prefixes) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Eq (eqEs)
import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.EraseThm.RuntimeLemmas (substShiftRTerms, substSubstRTerms)
import DHCore.Dep.EraseThm.Step
import DHCore.Dep.Par (ParNom (..), parNomRefl)
import DHCore.Dep.ScopedSelector.Consistency (plugConsistency)
import DHCore.Dep.ScopedSelector.Runtime (plugErasure)
import DHCore.Dep.ScopedSelector.Scope (ClosedR, Plug)
import DHCore.Dep.Syntax
import DHCore.Dep.Untyped
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

type LazyProducer p e = RLet (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm e))
type W p = UOpen (eraseE p) (UVar (Succ Zero))
type X p = UOpen (eraseE p) (UVar Zero)

-- | Both prefixes reach the same private body used by the typed selector certificate.
data Prefixes sig p e f where
    Prefixes ::
        RStepsTo (RApp (RLam (eraseTerm f)) (LazyProducer p e)) (ClosedR p (Plug e f)) ->
        ParNom sig (UApp (ULam (eraseE f)) (openU (W p) (X p) (eraseE e))) (openU (W p) (X p) (eraseE (Plug e f))) ->
        Prefixes sig p e f

-- | A selector uses its argument once in the case scrutinee. Its alternatives are independent.
armsOutside ::
    foreach (arg :: RTerm) (arms :: List Expr) ->
    substRTerms Zero arg (substRTerms Zero RAbsurd (eraseTerms (shiftEs (Succ Zero) arms))) :~: substRTerms Zero RAbsurd (eraseTerms arms)
armsOutside arg arms = case eraseShiftEs (Succ Zero) arms of
    Refl -> case substSubstRTerms Zero Zero LEZero arg RAbsurd (shiftRTerms (Succ Zero) (eraseTerms arms)) of
        Refl -> case substShiftRTerms (Succ Zero) (shiftRTerm Zero arg) (eraseTerms arms) of
            Refl -> Refl

-- | Check the absence of the observer argument under each branch's private witness.
prefixes :: foreach (p :: Expr) (e :: Expr) (f :: Expr) -> Maybe (Prefixes sig p e f)
prefixes p e f@(EUnpackCase _ (EVar Zero) _ arms) =
    let outside = substEs (Succ Zero) (termRepl (ETy TMatchability)) arms
        producer = RLet (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm e))
        closed = substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm e))
        w = UOpen (eraseE p) (UVar (Succ Zero))
        x = UOpen (eraseE p) (UVar Zero)
     in case eqEs arms (shiftEs (Succ Zero) outside) of
            Nothing -> Nothing
            Just Refl -> case plugErasure p e f of
                Refl -> case armsOutside producer outside of
                    Refl -> case armsOutside closed outside of
                        Refl -> case plugConsistency w x e f of
                            Refl -> Just (Prefixes (StarStep RSBeta (StarStep (RSCaseScrut RSLet) StarRefl)) (PNBeta (parNomRefl (eraseE f)) (parNomRefl (openU w x (eraseE e)))))
prefixes _ _ _ = Nothing
