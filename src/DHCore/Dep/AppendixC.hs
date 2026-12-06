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
  * "DHCore.Dep.AppendixC.SubcontextLookup": subcontext-returning variable
    and coercion lookup lemmas (C.7, C.8).
  * "DHCore.Dep.AppendixC.ParExt": two-sided multi-step parallel reduction
    substitution (C.52).
  * "DHCore.Dep.AppendixC.Strengthen": unconditional structural strengthening
    across all seven judgments (C.11).
  * "DHCore.Dep.AppendixC.Scoping": erased scoping extraction, raw signature
    scoping, and the pre-11c raw coercion counterexample (C.12).
  * "DHCore.Dep.AppendixC.Determinacy": unconditional syntactic determinacy
    of kinding, typing, and nominal and representational coercions (C.20).
  * "DHCore.Dep.AppendixC.Telescopes": heterogeneous vector right-extension
    (C.24–C.26), telescope coercion instantiation (C.32), and identity
    telescopes (C.39).
  * "DHCore.Dep.AppendixC.Telescopes.Cev": snoc-ordered telescope vectors
    (C.21–C.23), Vec/Cev equivalence (C.27), and vector lengths (C.28).
  * "DHCore.Dep.AppendixC.AppSpine": mixed expression-application spines,
    unified telescope application (C.31), sound application inversion (C.30),
    and the machine-checked counterexample to unrestricted Lemma C.30.
  * "DHCore.Dep.AppendixC.VecSubst": iterated vector substitution across all
    seven judgments (C.37) with bridges from 'TeleVecOk' and 'ExprTeleVecOk'.
  * "DHCore.Dep.AppendixC.OpenEval": standalone canonical forms (C.75), open
    progress in irrelevant-only contexts (C.78), and open forward and
    converse type erasure (C.86).
  * "DHCore.Dep.AppendixC.ValueTypes": bare value types, cast-value
    classification, and head consistency (C.76).
  * "DHCore.Dep.AppendixC.Congruence": nominal congruence lifting across the
    supported type fragment (C.90).
-}
module DHCore.Dep.AppendixC (
    module DHCore.Dep.AppendixC.AppSpine,
    module DHCore.Dep.AppendixC.C83Counterexample,
    module DHCore.Dep.AppendixC.Congruence,
    module DHCore.Dep.AppendixC.ContextLemmas,
    module DHCore.Dep.AppendixC.Determinacy,
    module DHCore.Dep.AppendixC.OpenEval,
    module DHCore.Dep.AppendixC.ParExt,
    module DHCore.Dep.AppendixC.Scoping,
    module DHCore.Dep.AppendixC.Strengthen,
    module DHCore.Dep.AppendixC.SubcontextLookup,
    module DHCore.Dep.AppendixC.Telescopes,
    module DHCore.Dep.AppendixC.Telescopes.Cev,
    module DHCore.Dep.AppendixC.ValueTypes,
    module DHCore.Dep.AppendixC.VecSubst,
) where

import DHCore.Dep.AppendixC.AppSpine
import DHCore.Dep.AppendixC.C83Counterexample
import DHCore.Dep.AppendixC.Congruence
import DHCore.Dep.AppendixC.ContextLemmas
import DHCore.Dep.AppendixC.Determinacy
import DHCore.Dep.AppendixC.OpenEval
import DHCore.Dep.AppendixC.ParExt
import DHCore.Dep.AppendixC.Scoping
import DHCore.Dep.AppendixC.Strengthen
import DHCore.Dep.AppendixC.SubcontextLookup
import DHCore.Dep.AppendixC.Telescopes
import DHCore.Dep.AppendixC.Telescopes.Cev
import DHCore.Dep.AppendixC.ValueTypes
import DHCore.Dep.AppendixC.VecSubst
