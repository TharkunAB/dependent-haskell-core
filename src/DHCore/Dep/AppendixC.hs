{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Facade re-exporting the Appendix C metatheory modules for the second
kernel:

  * "DHCore.Dep.AppendixC.C83Counterexample": machine-checked disproof of the
    untyped statement of Theorem C.83.
  * "DHCore.Dep.AppendixC.ContextLemmas": context relevance idempotence
    (C.5), partial relevance on 'DHCore.Dep.LocalContext.WfCtx' (C.6(6)),
    context weakening (C.10(6)), and context substitution (C.35(6), C.36(6)).
  * "DHCore.Dep.AppendixC.ParExt": two-sided multi-step parallel reduction
    substitution (C.52).
  * "DHCore.Dep.AppendixC.Strengthen": unconditional structural strengthening
    across all seven judgments (C.11).
  * "DHCore.Dep.AppendixC.Scoping": erased scoping extraction, raw signature
    scoping, and the pre-11c raw coercion counterexample (C.12).
  * "DHCore.Dep.AppendixC.Determinacy": unconditional syntactic determinacy
    of kinding, typing, and nominal and representational coercions (C.20).
  * "DHCore.Dep.AppendixC.OpenEval": standalone canonical forms (C.75), open
    progress in irrelevant-only contexts (C.78), and open forward and
    converse type erasure (C.86).
-}
module DHCore.Dep.AppendixC (
    module DHCore.Dep.AppendixC.C83Counterexample,
    module DHCore.Dep.AppendixC.ContextLemmas,
    module DHCore.Dep.AppendixC.Determinacy,
    module DHCore.Dep.AppendixC.OpenEval,
    module DHCore.Dep.AppendixC.ParExt,
    module DHCore.Dep.AppendixC.Scoping,
    module DHCore.Dep.AppendixC.Strengthen,
) where

import DHCore.Dep.AppendixC.C83Counterexample
import DHCore.Dep.AppendixC.ContextLemmas
import DHCore.Dep.AppendixC.Determinacy
import DHCore.Dep.AppendixC.OpenEval
import DHCore.Dep.AppendixC.ParExt
import DHCore.Dep.AppendixC.Scoping
import DHCore.Dep.AppendixC.Strengthen
