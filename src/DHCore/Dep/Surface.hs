{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Facade for the Surface Dependent Haskell frontend.

Re-exports the named-binder surface AST ("DHCore.Dep.Surface.AST"),
in-kernel total LL(1) @.dhs@ parser ("DHCore.Dep.Surface.Parse"),
named-to-de-Bruijn resolver ("DHCore.Dep.Surface.Resolve"),
sound-by-construction elaborator ("DHCore.Dep.Surface.Elaborate"),
direct named operational semantics and simulation proof
("DHCore.Dep.Surface.Semantics"), metatheory and erasure bridge
("DHCore.Dep.Surface.Bridge"), end-to-end MicroHs and Barker Iota bridge
("DHCore.Dep.Surface.Comb"), and verified demonstration programs
("DHCore.Dep.Surface.Demo").
-}
module DHCore.Dep.Surface (
    module DHCore.Dep.Surface.AST,
    module DHCore.Dep.Surface.Parse,
    module DHCore.Dep.Surface.Resolve,
    module DHCore.Dep.Surface.Elaborate,
    module DHCore.Dep.Surface.Semantics,
    module DHCore.Dep.Surface.Bridge,
    module DHCore.Dep.Surface.Comb,
    module DHCore.Dep.Surface.Demo,
) where

import DHCore.Dep.Surface.AST
import DHCore.Dep.Surface.Bridge
import DHCore.Dep.Surface.Comb
import DHCore.Dep.Surface.Demo
import DHCore.Dep.Surface.Elaborate
import DHCore.Dep.Surface.Parse
import DHCore.Dep.Surface.Resolve
import DHCore.Dep.Surface.Semantics
