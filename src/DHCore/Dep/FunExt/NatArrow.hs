{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The Nat-to-Nat case of the bridge from semantic function application to observations.
module DHCore.Dep.FunExt.NatArrow (
    NatSettlement (..),
    NatRelatedApplications,
    NatArrowObservations,
    natArrowObservations,
) where

import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.FunExt.Nat (natValue, natValueHasType, natValueTree)
import DHCore.Dep.FunExt.Tree (AllObservations, SameTree (..), sameTreeObservations)
import DHCore.Dep.Logical.FixNatSyntax (NatDecl)
import DHCore.Dep.Par (ParNomStar)
import DHCore.Dep.Sig (Lookup, Sig)
import DHCore.Dep.Syntax (Expr (..), Ty (..))
import DHCore.Dep.Typing (HasType)
import DHCore.Dep.Untyped (U (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))

-- | Both terms reduce to the same numeral of the specified Nat declaration.
type NatSettlement :: Sig -> Nat -> U -> U -> Type
data NatSettlement sig d a b where
    NatSettlement ::
        foreach (n :: Nat) ->
        ParNomStar sig a (eraseE (natValue d n)) ->
        ParNomStar sig b (eraseE (natValue d n)) ->
        NatSettlement sig d a b

{- | The application clause of the semantic function relation at Nat to Nat
in the empty world. The inputs can be different closed terms that settle to
one numeral. The outputs must settle to one numeral of the same declaration.
The full semantic function relation also requires both heads to reach a lambda.
-}
type NatRelatedApplications :: Sig -> Nat -> Expr -> Expr -> Type
type NatRelatedApplications sig d f g =
    foreach (a :: Expr) (b :: Expr) ->
    HasType sig [] a (TCon d) ->
    HasType sig [] b (TCon d) ->
    NatSettlement sig d (eraseE a) (eraseE b) ->
    NatSettlement sig d (eraseE (EApp f a)) (eraseE (EApp g b))

-- | Pointwise agreement of erased applications at every canonical Nat input.
type NatArrowObservations :: Sig -> Nat -> U -> U -> Type
type NatArrowObservations sig d f g =
    foreach (n :: Nat) ->
    AllObservations sig (UApp f (eraseE (natValue d n))) (UApp g (eraseE (natValue d n)))

{- | The Nat-to-Nat case of the arrow clause of Lemma 6(i).
Each diagonal input is a closed typed numeral with reflexive settlement.
-}
natArrowObservations ::
    foreach (sig :: Sig) (d :: Nat) (f :: Expr) (g :: Expr) ->
    Lookup sig d (NatDecl TMultMany d) ->
    NatRelatedApplications sig d f g ->
    NatArrowObservations sig d (eraseE f) (eraseE g)
natArrowObservations sig d f g declaration related n =
    let typedNumeral = natValueHasType n declaration
     in case related (natValue d n) (natValue d n) typedNumeral typedNumeral (NatSettlement n StarRefl StarRefl) of
            NatSettlement result left right ->
                sameTreeObservations
                    sig
                    (UApp (eraseE f) (eraseE (natValue d n)))
                    (UApp (eraseE g) (eraseE (natValue d n)))
                    (SameTree (Succ result) (eraseE (natValue d result)) (natValueTree d result) left right)
