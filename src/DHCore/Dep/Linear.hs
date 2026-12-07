{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

{- | Graded linearity and call-by-need single-use guarantees for Dependent Core
(Slice 9f).

Re-exports the multiplicity semiring and usage lattice ("DHCore.Dep.Linear.Mult"),
the layered graded usage side-judgment and sound-by-construction checker
("DHCore.Dep.Linear.Usage"), call-by-name usage preservation
("DHCore.Dep.Linear.Preserve"), call-by-need usage preservation and single-use
guarantee ("DHCore.Dep.Linear.CallByNeed"), scoped existential selector
linearity ("DHCore.Dep.Linear.ScopedSelector"), and refutation/consistency
theorems ("DHCore.Dep.Linear.Consistency").
-}
module DHCore.Dep.Linear (
    module DHCore.Dep.Linear.Mult,
    module DHCore.Dep.Linear.Usage,
    module DHCore.Dep.Linear.Preserve,
    module DHCore.Dep.Linear.CallByNeed,
    module DHCore.Dep.Linear.ScopedSelector,
    module DHCore.Dep.Linear.Consistency,
    module DHCore.Dep.Linear.Bridge,
    module DHCore.Dep.Linear.TypedUsage,
) where

import DHCore.Dep.Linear.Bridge
import DHCore.Dep.Linear.CallByNeed
import DHCore.Dep.Linear.Consistency
import DHCore.Dep.Linear.Mult
import DHCore.Dep.Linear.Preserve
import DHCore.Dep.Linear.ScopedSelector
import DHCore.Dep.Linear.TypedUsage
import DHCore.Dep.Linear.Usage
