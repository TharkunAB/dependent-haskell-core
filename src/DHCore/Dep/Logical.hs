{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Public facade for Slice 10a-1: strict positivity and guardedness,
standalone 'EFix'-free logical typing over 'DHCore.Dep.Syntax', AVW17-aligned
type-shape normalization, and logical consistency with necessity
counterexamples.

See Note [Standalone logical sub-judgment without System DE] in
"DHCore.Dep.Logical.Typing" and Note [Slice 10a-1 vs 10a-2 vs 10b boundary]
in "DHCore.Dep.Logical.Consistency".
-}
module DHCore.Dep.Logical (
    module DHCore.Dep.Logical.Positivity,
    module DHCore.Dep.Logical.Typing,
    module DHCore.Dep.Logical.Skeleton,
    module DHCore.Dep.Logical.NbE,
    module DHCore.Dep.Logical.Consistency,
) where

import DHCore.Dep.Logical.Consistency
import DHCore.Dep.Logical.NbE
import DHCore.Dep.Logical.Positivity
import DHCore.Dep.Logical.Skeleton
import DHCore.Dep.Logical.Typing
