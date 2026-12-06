{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Marked parallel-reduction trees and de Vrijer finite-development weights
for call-by-name standardization of 'ParR'.

Kept in a dedicated plain-ADT module so every weight, shift, and substitution
helper exports compiled source tables before
"DHCore.Dep.EraseThm.CallByNeed.Standardize" uses them in types.
-}
module DHCore.Dep.EraseThm.CallByNeed.Mark (
    RMark (..),
    envAt (..),
    insEnv (..),
    shiftMark (..),
    shiftMarks (..),
    substMarkVar (..),
    substMark (..),
    substMarks (..),
    applyOrdMark (..),
    markWeight (..),
    markWeights (..),
) where

import DHCore.Dep.Syntax (SlotTag (..))
import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import GHC.List (List)

{- Note [De Vrijer weights on plain mark trees]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
To factor a single 'ParR' step into @RStepsTo@ followed by internal parallel
reduction 'ParRInt' without assuming termination of developments, we follow
Roel de Vrijer (1985, JSL 50(2):339-343) and assign each marked parallel
derivation a natural-number weight in a variable-weight environment @ws :: List Nat@.

Because GHC source tables operate on plain ADTs rather than indexed GADTs,
'RMark' records only the redex-contraction marks of a 'ParR' derivation as a
plain ADT. Every operation ('shiftMark', 'substMark', 'applyOrdMark',
'markWeight') is structurally recursive on 'RMark' and reduces directly in
types.
-}

-- | Plain-ADT skeleton of a 'ParR' derivation recording which redexes contract.
data RMark
    = MLeaf Nat
    | MConst
    | MUnary RMark
    | MBind RMark
    | MBin RMark RMark
    | MLet RMark RMark
    | MList (List RMark)
    | MCase RMark (List RMark)
    | MCaseLit RMark (List RMark) RMark
    | MRedBin RMark RMark
    | MRedConst RMark
    | MRedFix RMark
    | MRedCase RMark (List RMark)

-- | Look up a variable's weight in a weight environment (defaulting to 1).
envAt :: List Nat -> Nat -> Nat
envAt [] _ = Succ Zero
envAt (w : _) Zero = w
envAt (_ : ws) (Succ n) = envAt ws n

-- | Insert weight @u@ at index @c@ of a weight environment (padding with 1).
insEnv :: Nat -> Nat -> List Nat -> List Nat
insEnv Zero u ws = u : ws
insEnv (Succ c) u [] = Succ Zero : insEnv c u []
insEnv (Succ c) u (w : ws) = w : insEnv c u ws

-- | Shift free variable indices in a mark tree at or above cutoff @c@.
shiftMark :: Nat -> RMark -> RMark
shiftMark c (MLeaf x) = MLeaf (shiftVar c x)
shiftMark _ MConst = MConst
shiftMark c (MUnary m) = MUnary (shiftMark c m)
shiftMark c (MBind m) = MBind (shiftMark (Succ c) m)
shiftMark c (MBin m1 m2) = MBin (shiftMark c m1) (shiftMark c m2)
shiftMark c (MLet me mb) = MLet (shiftMark c me) (shiftMark (Succ c) mb)
shiftMark c (MList ms) = MList (shiftMarks c ms)
shiftMark c (MCase m ms) = MCase (shiftMark c m) (shiftMarks c ms)
shiftMark c (MCaseLit m ms d) = MCaseLit (shiftMark c m) (shiftMarks (Succ c) ms) (shiftMark (Succ c) d)
shiftMark c (MRedBin mb ma) = MRedBin (shiftMark (Succ c) mb) (shiftMark c ma)
shiftMark c (MRedConst mb) = MRedConst (shiftMark (Succ c) mb)
shiftMark c (MRedFix me) = MRedFix (shiftMark (Succ c) me)
shiftMark c (MRedCase ma ms) = MRedCase (shiftMark c ma) (shiftMarks c ms)

-- | Shift each mark tree in a list.
shiftMarks :: Nat -> List RMark -> List RMark
shiftMarks _ [] = []
shiftMarks c (m : ms) = shiftMark c m : shiftMarks c ms

-- | Variable substitution helper for mark trees.
substMarkVar :: RMark -> Maybe Nat -> RMark
substMarkVar s Nothing = s
substMarkVar _ (Just y) = MLeaf y

-- | Substitute mark tree @s@ for index @c@ in a mark tree.
substMark :: Nat -> RMark -> RMark -> RMark
substMark c s (MLeaf x) = substMarkVar s (thick c x)
substMark _ _ MConst = MConst
substMark c s (MUnary m) = MUnary (substMark c s m)
substMark c s (MBind m) = MBind (substMark (Succ c) (shiftMark Zero s) m)
substMark c s (MBin m1 m2) = MBin (substMark c s m1) (substMark c s m2)
substMark c s (MLet me mb) = MLet (substMark c s me) (substMark (Succ c) (shiftMark Zero s) mb)
substMark c s (MList ms) = MList (substMarks c s ms)
substMark c s (MCase m ms) = MCase (substMark c s m) (substMarks c s ms)
substMark c s (MCaseLit m ms d) =
    MCaseLit (substMark c s m) (substMarks (Succ c) (shiftMark Zero s) ms) (substMark (Succ c) (shiftMark Zero s) d)
substMark c s (MRedBin mb ma) = MRedBin (substMark (Succ c) (shiftMark Zero s) mb) (substMark c s ma)
substMark c s (MRedConst mb) = MRedConst (substMark (Succ c) (shiftMark Zero s) mb)
substMark c s (MRedFix me) = MRedFix (substMark (Succ c) (shiftMark Zero s) me)
substMark c s (MRedCase ma ms) = MRedCase (substMark c s ma) (substMarks c s ms)

-- | Substitute mark tree @s@ in each mark tree of a list.
substMarks :: Nat -> RMark -> List RMark -> List RMark
substMarks _ _ [] = []
substMarks c s (m : ms) = substMark c s m : substMarks c s ms

-- | Apply constructor field marks to an alternative mark in telescope slot order.
applyOrdMark :: List SlotTag -> RMark -> List RMark -> RMark
applyOrdMark [] alt _ = alt
applyOrdMark (TagTy : ord) alt ms = applyOrdMark ord (MUnary alt) ms
applyOrdMark (TagTyK : ord) alt ms = applyOrdMark ord (MUnary alt) ms
applyOrdMark (TagTyArr : ord) alt ms = applyOrdMark ord (MUnary alt) ms
applyOrdMark (TagCo : ord) alt ms = applyOrdMark ord (MUnary alt) ms
applyOrdMark (TagPrim : _) alt [] = alt
applyOrdMark (TagPrim : ord) alt (m : ms) = applyOrdMark ord (MBin alt (MBind (shiftMark Zero m))) ms
applyOrdMark (TagTm : _) alt [] = alt
applyOrdMark (TagTm : ord) alt (m : ms) = applyOrdMark ord (MBin alt m) ms
applyOrdMark (TagRet : _) alt [] = alt
applyOrdMark (TagRet : ord) alt (m : ms) = applyOrdMark ord (MBin alt m) ms

-- | De Vrijer development weight of a mark tree under weight environment @ws@.
markWeight :: List Nat -> RMark -> Nat
markWeight ws (MLeaf x) = envAt ws x
markWeight _ MConst = Succ Zero
markWeight ws (MUnary m) = markWeight ws m
markWeight ws (MBind m) = markWeight (Succ Zero : ws) m
markWeight ws (MBin m1 m2) = plus (markWeight ws m1) (markWeight ws m2)
markWeight ws (MLet me mb) = plus (markWeight ws me) (markWeight (Succ Zero : ws) mb)
markWeight ws (MList ms) = markWeights ws ms
markWeight ws (MCase m ms) = plus (markWeight ws m) (markWeights ws ms)
markWeight ws (MCaseLit m ms d) =
    plus (markWeight ws m) (plus (markWeights (Succ Zero : ws) ms) (markWeight (Succ Zero : ws) d))
markWeight ws (MRedBin mb ma) = Succ (plus (markWeight (markWeight ws ma : ws) mb) (markWeight ws ma))
markWeight ws (MRedConst mb) = Succ (markWeight (Succ Zero : ws) mb)
markWeight ws (MRedFix me) = Succ (markWeight (markWeight (Succ Zero : ws) me : ws) me)
markWeight ws (MRedCase ma ms) = Succ (plus (markWeight ws ma) (markWeights ws ms))

-- | Total de Vrijer weight of a list of mark trees.
markWeights :: List Nat -> List RMark -> Nat
markWeights _ [] = Zero
markWeights ws (m : ms) = plus (markWeight ws m) (markWeights ws ms)
