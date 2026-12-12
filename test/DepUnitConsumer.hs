-- | Demand checks for eliminating literal unit worker calls.
module DepUnitConsumer (unitConsumerTests) where

import DHCore.Dep.EraseThm.Step (RTerm (..), evalRTerm)
import DHCore.Dep.Logical.UnitWorker (monomorphicUnitCase)
import Data.Nat.Dependent (Nat (..))

-- | The literal elimination retains enclosing matches and CBV entry demand.
unitConsumerTests :: [(String, Bool)]
unitConsumerTests =
    [ ("monomorphic literal unit selects its existing arm", evaluate (monomorphicUnitCase Zero true) == Just true)
    , ("the flag case still demands its scrutinee", evaluate (RCase bottom [monomorphicUnitCase Zero true]) == Nothing)
    , ("the explicit marked Bool case demands the argument before either arm", evaluate (RCase bottom [true, true]) == Nothing)
    , ("the explicit marked Bool case selects the corresponding arm", markedValues)
    ]
  where
    evaluate = evalRTerm (foldr (const Succ) Zero ([1 .. 24] :: [Int]))
    bottom = RFix (RVar Zero)
    false = RCon (Succ Zero) Zero [] []
    true = RCon (Succ Zero) (Succ Zero) [] []
    markedValues = evaluate (RCase false [true, false]) == Just true && evaluate (RCase true [true, false]) == Just false
