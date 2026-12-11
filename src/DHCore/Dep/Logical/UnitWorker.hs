{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The erased reduction for a fully applied worker on literal unboxed unit.
module DHCore.Dep.Logical.UnitWorker (
    unitCase,
    selectUnitArm,
    selectAfterFlag,
    demandFlag,
) where

import DHCore.Dep.EraseThm.Step (Absurd, RStep (..), RStepsTo, RTerm (..), RValue)
import DHCore.Dep.Logical.MobileEnum (enumSingletonBottomNoValue)
import DHCore.Dep.Sig (Lookup (LHere))
import DHCore.Dep.Step (Star (..))
import DHCore.Dep.StrictFields (FieldsReady (ReadyEnd))
import Data.Nat.Dependent (Nat (..))

-- | A nullary value in the runtime model.
literal :: Nat -> RTerm
literal d = RCon d Zero [] []

-- | The constant worker receives an erased type argument and a literal value.
unitCase :: Nat -> RTerm -> RTerm
unitCase d arm = RCase (RApp (RUnbox (RBox (RLam (literal d)))) (literal d)) [arm]

-- | The two applications leave the literal unchanged. The case selects its arm.
selectUnitArm :: RStepsTo (unitCase d arm) arm
selectUnitArm =
    StarStep (RSCaseScrut (RSAppL RSUnbox))
        $ StarStep (RSCaseScrut RSBeta)
        $ StarStep (RSCase ReadyEnd LHere) StarRefl

-- | Once the lifted flag is available, both forms take its case step first.
selectAfterFlag :: RStepsTo (RCase (literal flag) [unitCase d arm]) arm
selectAfterFlag = StarStep (RSCase ReadyEnd LHere) selectUnitArm

-- | A divergent flag prevents selection after the inner unit case is removed.
demandFlag :: RStepsTo (RCase (RFix (RVar Zero)) [arm]) out -> RValue out -> Absurd
demandFlag = enumSingletonBottomNoValue
