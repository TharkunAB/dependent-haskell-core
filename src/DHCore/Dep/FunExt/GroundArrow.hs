{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Canonical values and the arrow observation bridge for the closed ground fragment.
module DHCore.Dep.FunExt.GroundArrow (
    GroundDatatype (..),
    GroundDecl (..),
    GroundValue (..),
    groundValueHasType,
    groundValueHasKind,
    GroundSettlement (..),
    GroundRelatedApplications,
    GroundArrowObservations,
    groundArrowObservations,
    groundApplicationObservations,
) where

import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.FunExt.Nat (natValue, natValueHasKind, natValueHasType, natValueTree)
import DHCore.Dep.FunExt.Tree (AllObservations, ConstructorTree (..), SameTree (..), sameTreeObservations)
import DHCore.Dep.Logical.FixNatSyntax (NatDecl)
import DHCore.Dep.Par (ParNomStar)
import DHCore.Dep.Sig (Con (..), Decl (..), FieldsOf (..), Lookup (..), Sig, lookupAlgInd)
import DHCore.Dep.Syntax (Expr (..), Kind (..), Ty (..), reflect (..))
import DHCore.Dep.Typing (HasKind (..), HasType (..), KArgs (..), KFields (..), SlotsOk (..))
import DHCore.Dep.Untyped (U (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))

-- | The three ground datatypes of the initial funext fragment.
data GroundDatatype = NatDatatype | BoolDatatype | EmptyDatatype

-- | The signature contains the exact declaration of the designated datatype.
type GroundDecl :: Sig -> GroundDatatype -> Nat -> Type
data GroundDecl sig datatype d where
    GroundNatDecl :: Lookup sig d (NatDecl TMultMany d) -> GroundDecl sig NatDatatype d
    GroundBoolDecl :: Lookup sig d (MkDecl [] [MkCon [], MkCon []]) -> GroundDecl sig BoolDatatype d
    GroundEmptyDecl :: Lookup sig d (MkDecl [] []) -> GroundDecl sig EmptyDatatype d

-- | Canonical source values of a ground datatype. Empty has no values.
type GroundValue :: GroundDatatype -> Nat -> Expr -> Type
data GroundValue datatype d e where
    NatValue :: foreach (n :: Nat) -> GroundValue NatDatatype d (natValue d n)
    BoolFalse :: GroundValue BoolDatatype d (ECon d Zero [] [] [] [] [])
    BoolTrue :: GroundValue BoolDatatype d (ECon d (Succ Zero) [] [] [] [] [])

-- | A canonical value has its declared datatype in the empty context.
groundValueHasType :: GroundDecl sig datatype d -> GroundValue datatype d e -> HasType sig [] e (TCon d)
groundValueHasType (GroundNatDecl decl) (NatValue n) = natValueHasType n decl
groundValueHasType (GroundBoolDecl decl) BoolFalse = TyCon (lookupAlgInd decl) LHere KArgsNil SlotsNil
groundValueHasType (GroundBoolDecl decl) BoolTrue = TyCon (lookupAlgInd decl) (LThere LHere) KArgsNil SlotsNil
groundValueHasType (GroundEmptyDecl _) value = case value of {}

-- | The reflected value has its declared index kind in the empty context.
groundValueHasKind :: GroundDecl sig datatype d -> GroundValue datatype d e -> HasKind sig [] (reflect e) (KTy (TCon d))
groundValueHasKind (GroundNatDecl decl) (NatValue n) = natValueHasKind n decl
groundValueHasKind (GroundBoolDecl decl) BoolFalse = KPro (lookupAlgInd decl) KArgsNil LHere FieldsOfNil KFieldsNil
groundValueHasKind (GroundBoolDecl decl) BoolTrue = KPro (lookupAlgInd decl) KArgsNil (LThere LHere) FieldsOfNil KFieldsNil
groundValueHasKind (GroundEmptyDecl _) value = case value of {}

-- | Two erased terms reduce to the same canonical value of a valid declaration.
type GroundSettlement :: Sig -> GroundDatatype -> Nat -> U -> U -> Type
data GroundSettlement sig datatype d a b where
    GroundSettlement ::
        foreach (value :: Expr) ->
        GroundDecl sig datatype d ->
        GroundValue datatype d value ->
        ParNomStar sig a (eraseE value) ->
        ParNomStar sig b (eraseE value) ->
        GroundSettlement sig datatype d a b

-- | The common canonical value supplies a shared finite constructor tree.
groundSettlementTree :: foreach (d :: Nat) -> GroundSettlement sig datatype d a b -> SameTree sig a b
groundSettlementTree d (GroundSettlement value _ (NatValue n) left right) =
    SameTree (Succ n) (eraseE value) (natValueTree d n) left right
groundSettlementTree d (GroundSettlement value _ BoolFalse left right) =
    SameTree (Succ Zero) (eraseE value) (TreeCon (Succ d) Zero [] AllNil) left right
groundSettlementTree d (GroundSettlement value _ BoolTrue left right) =
    SameTree (Succ Zero) (eraseE value) (TreeCon (Succ d) (Succ Zero) [] AllNil) left right

{- | The application clause of the semantic function relation in the empty
world. The applications take two closed typed arguments that settle to one
canonical input. The results settle to a common canonical output. The full
semantic relation also requires both function heads to reach a lambda.
-}
type GroundRelatedApplications :: Sig -> GroundDatatype -> Nat -> GroundDatatype -> Nat -> Expr -> Expr -> Type
type GroundRelatedApplications sig domain d codomain c f g =
    foreach (a :: Expr) (b :: Expr) ->
    HasType sig [] a (TCon d) ->
    HasType sig [] b (TCon d) ->
    GroundSettlement sig domain d (eraseE a) (eraseE b) ->
    GroundSettlement sig codomain c (eraseE (EApp f a)) (eraseE (EApp g b))

-- | Agreement of erased applications at every canonical input.
type GroundArrowObservations :: Sig -> GroundDatatype -> Nat -> U -> U -> Type
type GroundArrowObservations sig domain d f g =
    foreach (arg :: Expr) ->
    GroundValue domain d arg ->
    AllObservations sig (UApp f (eraseE arg)) (UApp g (eraseE arg))

-- | The arrow clause of Lemma 6(i) for the closed ground fragment.
groundArrowObservations ::
    foreach (sig :: Sig) (c :: Nat) (f :: Expr) (g :: Expr) ->
    GroundDecl sig domain d ->
    GroundRelatedApplications sig domain d codomain c f g ->
    GroundArrowObservations sig domain d (eraseE f) (eraseE g)
groundArrowObservations sig c f g declaration related arg value =
    groundApplicationObservations
        sig
        c
        f
        g
        arg
        (groundValueHasType declaration value)
        (GroundSettlement arg declaration value StarRefl StarRefl)
        related

-- | Observe both applications at the original closed argument that settles.
groundApplicationObservations ::
    foreach (sig :: Sig) (c :: Nat) (f :: Expr) (g :: Expr) (arg :: Expr) ->
    HasType sig [] arg (TCon d) ->
    GroundSettlement sig domain d (eraseE arg) (eraseE arg) ->
    GroundRelatedApplications sig domain d codomain c f g ->
    AllObservations sig (eraseE (EApp f arg)) (eraseE (EApp g arg))
groundApplicationObservations sig c f g arg typed settled related =
    sameTreeObservations
        sig
        (UApp (eraseE f) (eraseE arg))
        (UApp (eraseE g) (eraseE arg))
        (groundSettlementTree c (related arg arg typed typed settled))
