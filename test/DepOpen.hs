{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Preservation and erasure obligations for the two staged package openings.
module DepOpen (openVisible (..), eraseOpenPack (..), discardOpenSubst (..), eraseOpenDiscard (..), packagePeak (..), independentFields (..)) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.EraseThm.Step (RStep (RSLet), RTerm (RAbsurd, RLet), eraseOpenPack (..), eraseSubst, eraseTerm (..), substRTerm (..))
import DHCore.Dep.Lemmas (shiftSubstE, substShiftE)
import DHCore.Dep.Par (JoinNom, ParNom (..), ParsNom (..), confluenceNom, parNomRefl, stepParNom)
import DHCore.Dep.Preserve.Open (openVisible (..))
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Step (Step)
import DHCore.Dep.Syntax
import DHCore.Dep.Untyped (U (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (starSingle)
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

{- | Opening immediately and reducing both package fields first have a common reduct.
The witness and payload contain distinct free variables outside the opening.
-}
packagePeak ::
    foreach (sig :: Sig) ->
    JoinNom
        sig
        (UApp (UApp (ULam (UVar Zero)) (UVar Zero)) (UApp (ULam (UVar Zero)) (UVar (Succ Zero))))
        (UOpen (UPack (UVar Zero) (UVar (Succ Zero))) (UApp (UVar (Succ Zero)) (UVar Zero)))
packagePeak sig =
    let w = UApp (ULam (UVar Zero)) (UVar Zero)
        payload = UApp (ULam (UVar Zero)) (UVar (Succ Zero))
        body = UApp (UVar (Succ Zero)) (UVar Zero)
     in confluenceNom
            sig
            (UOpen (UPack w payload) body)
            (starSingle (PNUnpack (parNomRefl w) (parNomRefl payload) (parNomRefl body)))
            (starSingle (PNOpen (PNPack (PNBeta PNVar PNVar) (PNBeta PNVar PNVar)) (parNomRefl body)))

-- | A step of one suspended field preserves the other occurrence's original computation.
independentFields ::
    foreach (sig :: Sig) (schema :: Ty) (original :: Expr) (current :: Expr) ->
    Step sig g current next ->
    ParNom
        sig
        (UCon (Succ Zero) Zero [eraseE (EPrivateField schema original current), eraseE (EPrivateField schema original original)])
        (UCon (Succ Zero) Zero [eraseE (EPrivateField schema original next), eraseE (EPrivateField schema original original)])
independentFields sig _ original current step =
    PNCon
        ( PNCons
            (PNOpen (stepParNom sig current step) PNVar)
            (PNCons (PNOpen (parNomRefl (eraseE original)) PNVar) PNNil)
        )
