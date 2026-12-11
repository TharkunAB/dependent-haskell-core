{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Structural induction on the datatype relations of the logical models.
module DHCore.Dep.Logical.FixDataInduction (
    DirectSelf,
    DirectIH (..),
    inductData,
    inductDataO,
) where

import DHCore.Dep.Logical.NbE (ConVal, InterpFields (..), InterpPos (..), MuData (..))
import DHCore.Dep.Logical.Neutral (NeVal)
import qualified DHCore.Dep.Logical.Open.Relation as O
import DHCore.Dep.Logical.Skeleton (PosCode (..))
import DHCore.Dep.Sig (Lookup, RoleTable, Sig)
import DHCore.Dep.Syntax (Expr, RArg, SlotTag, Ty)
import DHCore.Dep.Typing (Entry)
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (Nat)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Direct recursive fields]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The datatype relation stores a subderivation in each PCSelf field.
Induction visits each of these subderivations in field order. A base
field or a field that contains a recursive value under another type
constructor supplies no induction hypothesis. For the open relation a
neutral term goes to its own case with no induction hypotheses.

The constructor case keeps the original field evidence. This lets a
caller use a field both as an argument and for its induction hypothesis.
-}

-- | Whether a field stores direct evidence for the same datatype.
type family DirectSelf (c :: PosCode) :: Bool where
    DirectSelf PCSelf = True
    DirectSelf _ = False

-- | An induction hypothesis at a direct recursive field.
type DirectIH :: (Expr -> Type) -> PosCode -> Expr -> Type
data DirectIH p c e where
    AtSelf :: p e -> DirectIH p PCSelf e
    AtOther :: DirectSelf c :~: False -> DirectIH p c e

-- | The constructor case of the closed induction principle.
type ConCase :: Sig -> RoleTable -> Nat -> List (Expr -> Type) -> List (List PosCode) -> (Expr -> Type) -> Type
type ConCase sig rt d env codes p =
    forall (e :: Expr).
    foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (cs :: List PosCode) ->
    Lookup codes j cs ->
    ConVal sig d e j ts ord xs kos es ->
    InterpFields sig env (MuData sig rt d env codes) cs es ->
    All2 (DirectIH p) cs es ->
    p e

-- | Induct on the direct recursive fields of a closed reducible datatype.
inductData :: ConCase sig rt d env codes p -> MuData sig rt d env codes e -> p e
inductData con (MkMuData j ts ord xs kos es cs at cv fields) =
    con j ts ord xs kos es cs at cv fields (inductFields con fields)

-- | Collect the closed induction hypotheses in field order.
inductFields ::
    ConCase sig rt d env codes p ->
    InterpFields sig env (MuData sig rt d env codes) cs es ->
    All2 (DirectIH p) cs es
inductFields _ IFNil = ANil2
inductFields con (IFCons field fields) =
    ACons2 (inductField con field) (inductFields con fields)

-- | Recurse only into a direct recursive field of the closed evidence.
inductField ::
    ConCase sig rt d env codes p ->
    InterpPos sig env (MuData sig rt d env codes) c e ->
    DirectIH p c e
inductField con (IPSelf child) = AtSelf (inductData con child)
inductField _ (IPBase _ _) = AtOther Refl
inductField _ (IPArr _) = AtOther Refl
inductField _ (IPBox _) = AtOther Refl
inductField _ (IPCoArr _) = AtOther Refl
inductField _ (IPCoArrR _) = AtOther Refl

-- | The constructor case of the induction principle in world @g@.
type ConCaseO :: Sig -> RoleTable -> Nat -> List (List Entry -> Expr -> Type) -> List (List PosCode) -> List Entry -> (Expr -> Type) -> Type
type ConCaseO sig rt d env codes g p =
    forall (e :: Expr).
    foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (cs :: List PosCode) ->
    Lookup codes j cs ->
    O.ConValO sig d g e j ts ord xs kos es ->
    O.InterpFieldsO sig env (O.MuDataO sig rt d env codes) cs g es ->
    All2 (DirectIH p) cs es ->
    p e

-- | Induct on the direct recursive fields at one world, with a neutral case.
inductDataO ::
    ConCaseO sig rt d env codes g p ->
    (forall x. NeVal sig g x -> p x) ->
    O.MuDataO sig rt d env codes g e ->
    p e
inductDataO con ne (O.MkMuData j ts ord xs kos es cs at cv fields) =
    con j ts ord xs kos es cs at cv fields (inductFieldsO con ne fields)
inductDataO _ ne (O.MuNe nv) = ne nv

-- | Collect the open induction hypotheses in field order.
inductFieldsO ::
    ConCaseO sig rt d env codes g p ->
    (forall x. NeVal sig g x -> p x) ->
    O.InterpFieldsO sig env (O.MuDataO sig rt d env codes) cs g es ->
    All2 (DirectIH p) cs es
inductFieldsO _ _ O.IFNil = ANil2
inductFieldsO con ne (O.IFCons field fields) =
    ACons2 (inductFieldO con ne field) (inductFieldsO con ne fields)

-- | Recurse only into a direct recursive field of the open evidence.
inductFieldO ::
    ConCaseO sig rt d env codes g p ->
    (forall x. NeVal sig g x -> p x) ->
    O.InterpPosO sig env (O.MuDataO sig rt d env codes) c g e ->
    DirectIH p c e
inductFieldO con ne (O.IPSelf child) = AtSelf (inductDataO con ne child)
inductFieldO _ _ (O.IPBase _ _) = AtOther Refl
inductFieldO _ _ (O.IPArr _) = AtOther Refl
inductFieldO _ _ (O.IPBox _) = AtOther Refl
inductFieldO _ _ (O.IPCoArr _) = AtOther Refl
inductFieldO _ _ (O.IPCoArrR _) = AtOther Refl
