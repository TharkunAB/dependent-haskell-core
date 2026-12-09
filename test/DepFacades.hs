{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

{- | Compile-time check that the public facades "DHCore.Dep.Logical",
"DHCore.Dep.SystemDE", "DHCore.Dep.Sized" and "DHCore.Dep.Linear" export no
name twice. GHC rejects a module that re-exports two different entities under
one name, so this module compiles only when the facades do not collide.
-}
module DepFacades (
    module DHCore.Dep.Linear,
    module DHCore.Dep.Logical,
    module DHCore.Dep.Sized,
    module DHCore.Dep.SystemDE,
) where

import DHCore.Dep.Linear
import DHCore.Dep.Logical
import DHCore.Dep.Sized
import DHCore.Dep.SystemDE
