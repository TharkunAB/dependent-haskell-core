{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Preservation of visible existential opening in an arbitrary context.
module DHCore.Dep.Preserve.Open (openVisible (..)) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Lemmas (shiftSubstTy, substShiftTy)
import DHCore.Dep.Reflect (shiftCohRepl)
import DHCore.Dep.Subst (Hit (..), SubstAt (..), tySubst, under)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Entry (..), HasKind, HasType, Is (..), Sig)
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
                            (RANom (CoRefl unitBody))
                            payload
                            (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) body)
                            (SZ (Is (ETerm (instTy schema w))) (HitTerm (Is payload) dp))
                            ( tySubst
                                sig
                                (Succ Zero)
                                (ETerm schema : EType k : g)
                                (ETerm (instTy schema w) : g)
                                (RANom (shiftCo Zero (CoRefl unitBody)))
                                (shiftE Zero (unreflect w))
                                body
                                (under @(ETerm schema) sig Zero g (SZ (Is (EType k)) (HitType (Is w) kw)))
                                db
                            )
