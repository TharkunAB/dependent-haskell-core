{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Erased reductions for strict cases on native unboxed unit.
module DHCore.Dep.Logical.UnitWorker (
    unitCase,
    selectUnitArm,
    selectAfterFlag,
    demandFlag,
    monomorphicUnitCase (..),
    selectMonomorphicUnitArm,
    selectMonomorphicAfterFlag,
    selectBoolDemand,
) where

import DHCore.Dep.EraseThm.Step (Absurd, RStep (..), RStepsTo, RTerm (..), RValue)
import DHCore.Dep.Logical.MobileEnum (enumSingletonBottomNoValue)
import DHCore.Dep.Sig (Lookup (LHere))
import DHCore.Dep.Step (Star (..))
import DHCore.Dep.StrictFields (FieldsReady (ReadyEnd))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (starSingle)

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

-- | The monomorphic worker ignores its only argument and returns literal unit.
monomorphicUnitCase :: Nat -> RTerm -> RTerm
monomorphicUnitCase d arm = RCase (RApp (RLam (literal d)) (literal d)) [arm]

-- | The literal argument gives one beta step before the unit case selects.
selectMonomorphicUnitArm :: RStepsTo (monomorphicUnitCase d arm) arm
selectMonomorphicUnitArm = StarStep (RSCaseScrut RSBeta) (starSingle (RSCase ReadyEnd LHere))

-- | The outer flag case still selects before the monomorphic worker runs.
selectMonomorphicAfterFlag :: RStepsTo (RCase (literal flag) [monomorphicUnitCase d arm]) arm
selectMonomorphicAfterFlag = StarStep (RSCase ReadyEnd LHere) selectMonomorphicUnitArm

{- | A marked Bool call first evaluates its argument, then uses the chosen arm.
Each arm supplies the corresponding constructor to the original worker slot.
-}
selectBoolDemand ::
    RStepsTo arg (RCon d tag [] []) ->
    Lookup [falseArm, trueArm] tag arm ->
    RStepsTo (RCase arg [falseArm, trueArm]) arm
selectBoolDemand StarRefl chosen = starSingle (RSCase ReadyEnd chosen)
selectBoolDemand (StarStep s rest) chosen = StarStep (RSCaseScrut s) (selectBoolDemand rest chosen)
