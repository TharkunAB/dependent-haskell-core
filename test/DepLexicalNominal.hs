{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Nominal reduction at an existential package with neutral fields.
module DepLexicalNominal (cannotCommuteCase, cannotDistributeOpen) where

import DHCore.Dep.Par (ParNom (..), ParsNom (..))
import DHCore.Dep.Untyped (U (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)

type Field = UVar Zero
type Witness = UVar (Succ Zero)

-- | A term that only steps to itself has no other reduct.
fixed :: (forall t. r a t -> t :~: a) -> Star r a z -> z :~: a
fixed _ StarRefl = Refl
fixed one (StarStep p ps) = case one p of Refl -> fixed one ps

type PackCase = UPack Witness (UCase Field [Field])
type CasePack = UCase Field [UPack Witness Field]

packCaseStep :: ParNom sig PackCase t -> t :~: PackCase
packCaseStep (PNPack PNVar (PNCase PNVar (PNCons PNVar PNNil))) = Refl

casePackStep :: ParNom sig CasePack t -> t :~: CasePack
casePackStep (PNCase PNVar (PNCons (PNPack PNVar PNVar) PNNil)) = Refl

-- | Moving a package into a case on a neutral scrutinee changes the nominal term.
cannotCommuteCase :: Join (ParNom sig) PackCase CasePack -> Void
cannotCommuteCase (MkJoin l r) = case fixed packCaseStep l of
    Refl -> case fixed casePackStep r of {}

type OpenPack = UOpen Field (UPack Witness Field)
type PackProjections = UPack (UOpen Field Witness) (UOpen Field Field)

openPackStep :: ParNom sig OpenPack t -> t :~: OpenPack
openPackStep (PNOpen PNVar (PNPack PNVar PNVar)) = Refl

packProjectionsStep :: ParNom sig PackProjections t -> t :~: PackProjections
packProjectionsStep (PNPack (PNOpen PNVar PNVar) (PNOpen PNVar PNVar)) = Refl

-- | Opening a neutral package around a body differs from opening each field independently.
cannotDistributeOpen :: Join (ParNom sig) OpenPack PackProjections -> Void
cannotDistributeOpen (MkJoin l r) = case fixed openPackStep l of
    Refl -> case fixed packProjectionsStep r of {}
