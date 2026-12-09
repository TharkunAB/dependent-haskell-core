{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Public facade for Slice 10a-1: standalone logical soundness over
'DHCore.Dep.Syntax' without changes to the core kernel or importer.

== Provenance and scope

Slice 10a-1 is not derived from the System DE Coq mechanization.
It is an original mechanization in Dependent Haskell over this Pico and
System DR kernel, using the AVW17 type-shape and logical-relations NbE method.

Slice 10 proceeds in three stages:

  * __Slice 10a-1 (this module):__ the non-recursive core of current
    "DHCore.Dep.Syntax", guarded by strict positivity, acyclic newtypes,
    'EFix'-freedom, and invisible two-level predicative stratification
    ('L0' / 'L1').
  * __Slice 10a-2 (separate development under @DHCore.Dep.Sized@):__
    standalone Agda/AVW17 sized inductive and coinductive types with guarded
    recursion and corecursion (orthogonal sibling of @DHCore.Dep.Logical@ and
    @DHCore.Dep.Linear@).
  * __Slice 10b (future compiler integration):__ connecting GHC Core's
    @%L@/@%P@ termination modality and @GHC.Size@ primitives once GHC's
    @logical-types@ / @system-de@ and @sized-types@ branches land.

The invisible predicative stratification used here ('L0' / 'L1', generalizing
to inferred finite levels) also matches the planned design for GHC's
@logical-types@ branch: it closes @Type :: Type@ (Hurkens 1995) inside the
logical fragment while leaving @Type :: Type@ and ordinary programmatic
Haskell syntax unchanged outside the extension.

== Reader glossary

  * 'LogicalSig': proves that every algebraic datatype in a signature is
    strictly positive, every newtype is acyclic, and no type families or
    impredicative existential slots appear.
  * 'LogicalWfSig': bundles a kernel well-formed signature ('WfSig'), a
    'LogicalSig' witness, and the inferred least sound role table
    ('LeastRoles').
  * 'Level' ('L0' / 'L1'): stratifies logical types into small types ('L0')
    and predicative Rank-1 polymorphism over small types ('L1') to stay below
    the metatheory's universe strength.
  * 'LogicalHasType': proves that a term is well typed in the stratified
    logical fragment over unchanged "DHCore.Dep.Syntax". The only 'EFix'
    in the fragment is the recursor-shaped fixed point of 'LTyFixNat'.
  * 'logicalToHasType': embeds every 'LogicalHasType' derivation directly into
    the full kernel typing judgment 'HasType'.
  * 'logicalNormalize', 'logicalNormalizeRuntime', 'logicalNormalizeNeed':
    prove that every closed logical term terminates under typed small-step
    evaluation, erased call-by-name evaluation, and erased call-by-need
    evaluation.
  * 'logicalConsistent', 'logicalConsistentApp': prove that no closed logical
    term inhabits an empty algebraic datatype (@MkDecl ks []@).
  * 'efixInhabitsVoid', 'negNewtypeInhabitsVoid', 'negDataInhabitsVoid':
    construct closed 'HasType' terms of type @Void@ in the unconstrained
    kernel to show that 'EFix'-freedom, acyclic newtypes, and strict
    positivity are each necessary.

== Primary references

  * Richard A. Eisenberg, /Dependent Types in Haskell: Theory and Practice/,
    PhD thesis, University of Pennsylvania, 2016 (Pico).
  * Stephanie Weirich, Pritam Choudhury, Antoine Voizard, and Richard A.
    Eisenberg, /"A Role for Dependent Types in Haskell"/, ICFP 2019
    (System DR).
  * Andreas Abel, Andrea Vezzosi, and Théo Winterhalter, /"Normalization by
    Evaluation for Sized Dependent Types"/, ICFP 2017 (AVW17).
  * Yiyun Liu and Stephanie Weirich, /"Dependently-Typed Programming with
    Logical Equality Reflection"/, ICFP 2023 (System DE).
  * Antonius J. C. Hurkens, /"A Simplification of Girard's Paradox"/,
    TLCA 1995 (Hurkens' paradox).

See Note [Standalone logical sub-judgment without System DE] and
Note [Universe stratification and Godel's incompleteness boundary] in
"DHCore.Dep.Logical.Typing", and Note [Slice 10a-1 vs 10a-2 vs 10b boundary]
in "DHCore.Dep.Logical.Consistency".
-}
module DHCore.Dep.Logical (
    module DHCore.Dep.Logical.Positivity,
    module DHCore.Dep.Logical.Typing,
    module DHCore.Dep.Logical.Skeleton,
    module DHCore.Dep.Logical.NbE,
    module DHCore.Dep.Logical.Fundamental,
    module DHCore.Dep.Logical.Consistency,
) where

import DHCore.Dep.Logical.Consistency
import DHCore.Dep.Logical.Fundamental
import DHCore.Dep.Logical.NbE hiding (skelUWithBounded)
import DHCore.Dep.Logical.Positivity
import DHCore.Dep.Logical.Skeleton
import DHCore.Dep.Logical.Typing
