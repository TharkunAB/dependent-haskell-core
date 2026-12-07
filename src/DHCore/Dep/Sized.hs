{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

{- | Public facade for Slice 10a-2: AVW17 two-kind sized types, polarized
variance, well-founded sized recursion, guarded coinduction, ordinal-stratified
NbE, exact call-by-need erasure, logical consistency, and formal necessity
counterexamples.

Primary design authority: Andreas Abel (LMCS 2008, MiniAgda 2010, FICS 2012),
Andreas Abel and Brigitte Pientka (ICFP 2013; JFP 2016), Andreas Abel, Andrea
Vezzosi, and Theo Winterhalter (ICFP 2017, AVW17), and Agda #1201, #1946,
#2820, and #3026.

All higher-order semantic predicates remain private to
"DHCore.Dep.Sized.NbE"; this facade exports only first-order syntax,
judgments, operational witnesses, and theorems.
-}
module DHCore.Dep.Sized (
    module DHCore.Dep.Sized.Algebra,
    module DHCore.Dep.Sized.Variance,
    module DHCore.Dep.Sized.Typing,
    module DHCore.Dep.Sized.NbE,
    module DHCore.Dep.Sized.Consistency,
) where

import DHCore.Dep.Sized.Algebra
import DHCore.Dep.Sized.Consistency
import DHCore.Dep.Sized.NbE
import DHCore.Dep.Sized.Typing
import DHCore.Dep.Sized.Variance
