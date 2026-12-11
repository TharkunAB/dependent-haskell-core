{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Demand of a worker result with one lazy lifted field.
module DHCore.Dep.Logical.SoloWorker (
    SoloValue,
    soloReady,
    selectSolo,
    ignoreSoloField,
    divergingSoloProducer,
) where

import DHCore.Dep.EraseThm.Step (Absurd, RStep (..), RStepsTo, RTerm (..), RValue (..))
import DHCore.Dep.Logical.MobileEnum (enumSingletonBottomNoValue)
import DHCore.Dep.Sig (Lookup (LHere))
import DHCore.Dep.Step (Star (..))
import DHCore.Dep.StrictFields (FieldsReady (ReadyEnd, ReadyLazy), LazySlot (LazyTm))
import DHCore.Dep.Syntax (SlotTag (TagTm))
import Data.Nat.Dependent (Nat (..))

-- | The erased ordinary constructor with one lazy term slot.
type SoloValue d field = RCon d Zero [TagTm] [field]

-- | The singleton is ready without a value proof for its field.
soloReady :: RValue (SoloValue d field)
soloReady = RVCon (ReadyLazy LazyTm ReadyEnd)

-- | Demand the producer before passing the original field to the alternative.
selectSolo :: RStepsTo producer (SoloValue d field) -> RStepsTo (RCase producer [arm]) (RApp arm field)
selectSolo StarRefl = StarStep (RSCase (ReadyLazy LazyTm ReadyEnd) LHere) StarRefl
selectSolo (StarStep step rest) = StarStep (RSCaseScrut step) (selectSolo rest)

-- | A constant alternative ignores the field even when the field is bottom.
ignoreSoloField ::
    RStepsTo producer (SoloValue d (RFix (RVar Zero))) ->
    RStepsTo
        (RCase producer [RLam (RCon result Zero [] [])])
        (RCon result Zero [] [])
ignoreSoloField StarRefl =
    StarStep (RSCase (ReadyLazy LazyTm ReadyEnd) LHere) (StarStep RSBeta StarRefl)
ignoreSoloField (StarStep step rest) = StarStep (RSCaseScrut step) (ignoreSoloField rest)

-- | A looping producer prevents the same constant alternative from returning.
divergingSoloProducer ::
    RStepsTo (RCase (RFix (RVar Zero)) [RLam (RCon result Zero [] [])]) v ->
    RValue v ->
    Absurd
divergingSoloProducer = enumSingletonBottomNoValue
