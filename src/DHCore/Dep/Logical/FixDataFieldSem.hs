{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Interpretation of the ordinary fields of a selected constructor.
module DHCore.Dep.Logical.FixDataFieldSem (OrdinarySlots (..), SlotValues (..), ClosedRelation (..), OpenRelation (..), FieldAt (..), ordinarySlots, closedSlotValues, openSlotValues) where

import DHCore.Dep.Logical.FixDataFields (FieldChoice (..))
import DHCore.Dep.Logical.NbE (InterpFields (..), Red0, Red0List, fromInterpPos)
import qualified DHCore.Dep.Logical.Open.Relation as O
import DHCore.Dep.Logical.Skeleton (SkelTy (..), SlotsCodeMatch (..), declBases (..), instOpenSkels (..), skel0 (..))
import DHCore.Dep.Sig (RoleTable, Sig, Slot (..))
import DHCore.Dep.Syntax (Arg (..), Expr, Ty, reflect (..), substParamsD (..))
import DHCore.Dep.Typing (HasType, SlotsOk (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | All slots in this constructor are ordinary fields.
type OrdinarySlots :: List Slot -> Type
data OrdinarySlots slots where
    OSEnd :: OrdinarySlots []
    OSField :: OrdinarySlots slots -> OrdinarySlots (SField m f : slots)

-- | A per-field typing and reducibility witness at its instantiated type.
type SlotValues :: (Ty -> Expr -> Type) -> (Ty -> Expr -> Type) -> List Slot -> List Expr -> List Arg -> Type
data SlotValues h red slots es env where
    SVEnd :: SlotValues h red [] [] env
    SVField ::
        h (substParamsD Zero env f) e ->
        red (substParamsD Zero env f) e ->
        SlotValues h red slots es (ArgTy (reflect e) : env) ->
        SlotValues h red (SField m f : slots) (e : es) env

-- | A boxed closed reducibility witness at the skeleton of a given type.
newtype ClosedRelation sig rt t e = ClosedRelation (Red0 sig rt (skel0 sig rt t) e)

-- | A boxed open reducibility witness at the skeleton of a given type.
newtype OpenRelation sig rt g t e = OpenRelation (O.Red0O sig rt (skel0 sig rt t) g e)

-- | Reorder the arguments of the kernel typing judgment for the field telescope.
newtype FieldAt sig g t e = FieldAt (HasType sig g e t)

-- | Interpret every field at its constructor-instantiated type in the closed model.
closedSlotValues ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (kept :: List SkelTy) ->
    OrdinarySlots slots ->
    SlotsOk sig [] slots [] [] es env ->
    SlotsCodeMatch sig rt d kept slots [] [] es env codes ->
    InterpFields sig (Red0List sig rt (instOpenSkels kept (declBases sig rt d))) (Red0 sig rt (SKCon d kept)) codes es ->
    SlotValues (FieldAt sig []) (ClosedRelation sig rt) slots es env
closedSlotValues _ _ _ _ OSEnd SlotsNil SCMNil IFNil = SVEnd
closedSlotValues sig rt d kept (OSField fields) (SlotsField de ds) (SCMField db Refl match) (IFCons re rds) =
    SVField (FieldAt de) (ClosedRelation (fromInterpPos sig rt d kept db re)) (closedSlotValues sig rt d kept fields ds match rds)

-- | Interpret every field at its constructor-instantiated type in an open world.
openSlotValues ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (kept :: List SkelTy) ->
    OrdinarySlots slots ->
    SlotsOk sig g slots [] [] es env ->
    SlotsCodeMatch sig rt d kept slots [] [] es env codes ->
    O.InterpFieldsO sig (O.Red0ListO sig rt (instOpenSkels kept (declBases sig rt d))) (O.Red0O sig rt (SKCon d kept)) codes g es ->
    SlotValues (FieldAt sig g) (OpenRelation sig rt g) slots es env
openSlotValues _ _ _ _ OSEnd SlotsNil SCMNil O.IFNil = SVEnd
openSlotValues sig rt d kept (OSField fields) (SlotsField de ds) (SCMField db Refl match) (O.IFCons re rds) =
    SVField (FieldAt de) (OpenRelation (O.fromInterpPos sig rt d kept db re)) (openSlotValues sig rt d kept fields ds match rds)

-- | The field-selection witness also excludes every nonordinary slot.
ordinarySlots :: FieldChoice d slots mask -> OrdinarySlots slots
ordinarySlots NoFields = OSEnd
ordinarySlots (SkipField fs) = OSField (ordinarySlots fs)
ordinarySlots (TakeField _ _ fs) = OSField (ordinarySlots fs)
