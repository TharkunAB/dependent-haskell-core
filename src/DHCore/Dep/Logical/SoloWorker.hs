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
    eraseNativeSolo (..),
    selectNativeSolo,
    ignoreNativeSoloField,
    readNativeSoloField,
    divergingNativeSoloProducer,
    divergingNativeSoloField,
    discardNativeSoloCall,
) where

import DHCore.Dep.EraseThm.RuntimeLemmas (substShiftRTerm)
import DHCore.Dep.EraseThm.Step (Absurd, RStep (..), RStepsTo, RTerm (..), RValue (..), rStepUnique, rValueNoStep, shiftRTerm (..))
import DHCore.Dep.Sig (Lookup (LHere))
import DHCore.Dep.Step (Star (..))
import DHCore.Dep.StrictFields (FieldsReady (ReadyEnd, ReadyLazy), LazySlot (LazyTm))
import DHCore.Dep.Syntax (SlotTag (TagTm))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))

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
divergingSoloProducer = soloLoopNoValue (RSCaseScrut RSFix)

{- Note [Erasure of a native singleton]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A native singleton with a lifted component can erase to a lambda
that passes the component to an alternative. Its strict elimination
can erase to an application. The operator must reach the lambda
before beta reduction can pass the component. The component remains
lazy until the alternative uses it.

This interpretation uses one runtime beta step for a typed case
step that releases the ordinary alternative application. It needs no
new erased term or evaluation rule. The native representation and
its typed constructor and eliminator remain separate obligations.
-}

-- | Interpretation of a ready native singleton in the erased calculus.
eraseNativeSolo :: RTerm -> RTerm
eraseNativeSolo field = RLam (RApp (RVar Zero) (shiftRTerm Zero field))

-- | Demand the producer, then pass the original component to the arm.
selectNativeSolo ::
    foreach (field :: RTerm) (arm :: RTerm) ->
    RStepsTo producer (eraseNativeSolo field) ->
    RStepsTo (RApp producer arm) (RApp arm field)
selectNativeSolo field arm StarRefl = case substShiftRTerm Zero arm field of
    Refl -> starSingle RSBeta
selectNativeSolo field arm (StarStep step rest) = StarStep (RSAppL step) (selectNativeSolo field arm rest)

-- | Read the component after observing the singleton.
readNativeSoloField ::
    foreach (field :: RTerm) ->
    RStepsTo producer (eraseNativeSolo field) ->
    RStepsTo (RApp producer (RLam (RVar Zero))) field
readNativeSoloField field trace = starTrans (selectNativeSolo field (RLam (RVar Zero)) trace) (starSingle RSBeta)

-- | A constant arm can complete without evaluating a looping component.
ignoreNativeSoloField ::
    foreach (result :: Nat) ->
    RStepsTo producer (eraseNativeSolo (RFix (RVar Zero))) ->
    RStepsTo (RApp producer (RLam (RCon result Zero [] []))) (RCon result Zero [] [])
ignoreNativeSoloField result trace =
    starTrans (selectNativeSolo (RFix (RVar Zero)) (RLam (RCon result Zero [] [])) trace) (starSingle RSBeta)

-- | A self-step cannot start a finite trace to a value.
soloLoopNoValue :: RStep e e -> RStepsTo e v -> RValue v -> Absurd
soloLoopNoValue self StarRefl value = rValueNoStep value self
soloLoopNoValue self (StarStep step rest) value = case rStepUnique step self of
    Refl -> soloLoopNoValue self rest value

-- | A looping producer blocks the reached elimination for every arm.
divergingNativeSoloProducer :: RStepsTo (RApp (RFix (RVar Zero)) arm) v -> RValue v -> Absurd
divergingNativeSoloProducer = soloLoopNoValue (RSAppL RSFix)

-- | The field reader observes a loop after extracting a ready singleton.
divergingNativeSoloField ::
    RStepsTo (RApp (eraseNativeSolo (RFix (RVar Zero))) (RLam (RVar Zero))) v ->
    RValue v ->
    Absurd
divergingNativeSoloField StarRefl value = rValueNoStep value RSBeta
divergingNativeSoloField (StarStep first rest) value = case rStepUnique first RSBeta of
    Refl -> case rest of
        StarRefl -> rValueNoStep value RSBeta
        StarStep second after -> case rStepUnique second RSBeta of
            Refl -> soloLoopNoValue RSFix after value

-- | Discarding the entire elimination does not reach either producer or arm.
discardNativeSoloCall ::
    foreach (producer :: RTerm) (arm :: RTerm) (result :: RTerm) ->
    RStep (RApp (RLam (shiftRTerm Zero result)) (RApp producer arm)) result
discardNativeSoloCall producer arm result = case substShiftRTerm Zero (RApp producer arm) result of
    Refl -> RSBeta
