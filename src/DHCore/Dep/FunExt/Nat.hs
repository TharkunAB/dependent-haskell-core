{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Canonical values at a Peano declaration and their constructor trees.
module DHCore.Dep.FunExt.Nat (
    natValue (..),
    natValueHasType,
    natValueHasKind,
    natValueTree,
) where

import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.FunExt.Tree (ConstructorTree (..))
import DHCore.Dep.Logical.FixNatSyntax (NatDecl)
import DHCore.Dep.Sig (FieldsOf (..), Lookup (..), lookupAlgInd)
import DHCore.Dep.Syntax (Expr (..), Kind (..), SlotTag (..), Ty (..), reflect (..))
import DHCore.Dep.Typing (HasKind (..), HasType (..), KArgs (..), KFields (..), SlotsOk (..))
import Data.List.Dependent.All (All (..))
import Data.Nat.Dependent (Nat (..))

-- | A numeral in source syntax for the datatype at the given signature index.
natValue :: Nat -> Nat -> Expr
natValue d Zero = ECon d Zero [] [] [] [] []
natValue d (Succ n) = ECon d (Succ Zero) [] [TagTm] [] [] [natValue d n]

-- | The Peano declaration types each numeral in the empty context.
natValueHasType ::
    foreach (n :: Nat) ->
    Lookup sig d (NatDecl TMultMany d) ->
    HasType sig [] (natValue d n) (TCon d)
natValueHasType Zero decl = TyCon (lookupAlgInd decl) LHere KArgsNil SlotsNil
natValueHasType (Succ n) decl =
    TyCon (lookupAlgInd decl) (LThere LHere) KArgsNil (SlotsField (natValueHasType n decl) SlotsNil)

-- | The reflected numeral has the declared index kind in the empty context.
natValueHasKind ::
    foreach (n :: Nat) ->
    Lookup sig d (NatDecl TMultMany d) ->
    HasKind sig [] (reflect (natValue d n)) (KTy (TCon d))
natValueHasKind Zero decl = KPro (lookupAlgInd decl) KArgsNil LHere FieldsOfNil KFieldsNil
natValueHasKind (Succ n) decl =
    KPro (lookupAlgInd decl) KArgsNil (LThere LHere) (FieldsOfCons FieldsOfNil) (KFieldsCons (natValueHasKind n decl) KFieldsNil)

-- | The numeral's erasure has one constructor level for zero and one for each successor.
natValueTree :: foreach (d :: Nat) (n :: Nat) -> ConstructorTree (Succ n) (eraseE (natValue d n))
natValueTree d Zero = TreeCon (Succ d) Zero [] AllNil
natValueTree d (Succ n) =
    TreeCon (Succ d) (Succ Zero) [eraseE (natValue d n)] (AllCons (natValueTree d n) AllNil)
