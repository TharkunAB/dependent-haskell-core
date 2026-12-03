{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Preservation and erasure obligations for the two staged package openings.
module DepOpen (openVisible (..), eraseOpenPack (..), discardOpenSubst (..), eraseOpenDiscard (..)) where

import DHCore.Arith (LE (..))
import DHCore.Dep.EraseThm.Step (AtIrrel (AtIrrelType), RStep (RSLet), RTerm (RAbsurd, RLet), eraseSubst, eraseTerm (..), irrelSubst, substRTerm (..))
import DHCore.Dep.Lemmas (shiftSubstE, shiftSubstTy, substShiftE, substShiftTy)
import DHCore.Dep.Params (shiftCohRepl)
import DHCore.Dep.Subst (Hit (..), SubstAt (..), tySubst, under)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Entry (..), HasKind, HasType, Is (..), LookupEntry (EHere, EThere), Sig)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- | Substitute a type witness under the payload binder, then substitute
the payload. The body returns a type from the outer context.
-}
openVisible ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) (schema :: Ty) (w :: Ty) (payload :: Expr) (body :: Expr) (r :: Ty) ->
    HasKind sig g w k ->
    HasType sig g payload (instTy schema w) ->
    HasType sig (ETerm schema : EType k : g) body (shiftTy Zero (shiftTy Zero r)) ->
    HasType sig g (substE Zero (termRepl payload) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) body)) r
openVisible sig g k schema w payload body r kw dp db =
    case shiftCohRepl Zero (CoRefl unitBody) (unreflect w) of
        Refl -> case shiftSubstTy Zero Zero LEZero (typeRepl w) (shiftTy Zero r) of
            Refl -> case substShiftTy Zero (typeRepl w) r of
                Refl -> case substShiftTy Zero (termRepl payload) r of
                    Refl ->
                        tySubst
                            sig
                            Zero
                            (ETerm (instTy schema w) : g)
                            g
                            (CoRefl unitBody)
                            payload
                            (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) body)
                            (SZ (Is (ETerm (instTy schema w))) (HitTerm (Is payload) dp))
                            ( tySubst
                                sig
                                (Succ Zero)
                                (ETerm schema : EType k : g)
                                (ETerm (instTy schema w) : g)
                                (shiftCo Zero (CoRefl unitBody))
                                (shiftE Zero (unreflect w))
                                body
                                (under @(ETerm schema) sig Zero g (SZ (Is (EType k)) (HitType (Is w) kw)))
                                db
                            )

{- | The payload binder is at index zero. Substitute the witness under that
binder first. The witness is irrelevant at runtime, so opening takes one lazy
let step for every payload.
-}
eraseOpenPack ::
    forall sig g k a t.
    foreach (w :: Ty) (payload :: Expr) (body :: Expr) ->
    HasType sig (ETerm a : EType k : g) body t ->
    RStep
        (RLet (eraseTerm payload) (substRTerm (Succ Zero) RAbsurd (eraseTerm body)))
        (eraseTerm (substE Zero (termRepl payload) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) body)))
eraseOpenPack w payload body d =
    case eraseSubst Zero (termRepl payload) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) body) of
        Refl -> case eraseSubst (Succ Zero) (shiftRepl Zero (typeRepl w)) body of
            Refl -> case irrelSubst (Succ Zero) (eraseTerm (replE (shiftRepl Zero (typeRepl w)))) body (AtIrrelType (EThere EHere)) d of
                Refl -> RSLet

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
