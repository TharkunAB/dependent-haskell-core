{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Weakening of the reduction judgments along a 'WkChain' and along a
'WkOk' (Slice 13b-3a). Each lemma is a fold of a single-insert lemma of
"DHCore.Dep.Weaken", as in "DHCore.Dep.Logical.WkTyping".

See Note [Weakenings as one type] in "DHCore.Dep.Logical.Wk", decision 3.
-}
module DHCore.Dep.Logical.WkStep (
    stepsWkChain,
    stepsWkOk,
    nonCastWk,
    nonCastWkChain,
    nonCastWkOk,
    valueWkChain,
    valueWkOk,
    readyWkAt,
) where

import DHCore.Dep.Context (Insert)
import DHCore.Dep.Logical.Wk (Wk (..), WkChain (..), WkOk, wkEAt (..), wkEsAt (..), wkOkChain (..))
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Step (stepTarget)
import DHCore.Dep.StepLemmas (readyShift)
import DHCore.Dep.StrictFields (FieldsReady)
import DHCore.Dep.Syntax (Expr (..), shiftE (..))
import DHCore.Dep.Typing (Entry, NonCastSteps (..), StepsTo, Value, isCastShift)
import DHCore.Dep.Weaken (stepWk, traceWk, valueWk)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | 'traceWk' along a 'WkChain'.
stepsWkChain ::
    forall {g'} {g} {v}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (e :: Expr) ->
    WkChain c w g' g ->
    StepsTo sig g e v ->
    StepsTo sig g' (wkEAt w c e) (wkEAt w c v)
stepsWkChain _ _ WkId _ WkChainId st = st
stepsWkChain sig c (WkStep w) e (WkChainStep g1 wo ins) st =
    traceWk sig c g1 (wkEAt w c e) ins (stepsWkChain sig c w e wo st)
stepsWkChain sig c (WkLift w) e (WkChainLift wo) st = stepsWkChain sig (Succ c) w e wo st

-- | 'traceWk' along a 'WkOk'.
stepsWkOk ::
    forall {g'} {v}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    WkOk w g' g ->
    StepsTo sig g e v ->
    StepsTo sig g' (wkEAt w Zero e) (wkEAt w Zero v)
stepsWkOk sig w g e wo = stepsWkChain sig Zero w e (wkOkChain w g wo)

-- | Weakening of a reduction without an outer cast across one insert.
nonCastWk ::
    forall en g' q.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (p :: Expr) ->
    Insert c en g g' ->
    NonCastSteps sig g p q ->
    NonCastSteps sig g' (shiftE c p) (shiftE c q)
nonCastWk _ _ _ _ _ NCSRefl = NCSRefl
nonCastWk sig c g p ins (NCSStep eq st rest) = case stepTarget sig g p st of
    Is mid -> case isCastShift c p of
        Refl -> NCSStep eq (stepWk sig c g p ins st) (nonCastWk sig c g mid ins rest)

-- | 'nonCastWk' along a 'WkChain'.
nonCastWkChain ::
    forall {g'} {g} {v}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (e :: Expr) ->
    WkChain c w g' g ->
    NonCastSteps sig g e v ->
    NonCastSteps sig g' (wkEAt w c e) (wkEAt w c v)
nonCastWkChain _ _ WkId _ WkChainId st = st
nonCastWkChain sig c (WkStep w) e (WkChainStep g1 wo ins) st =
    nonCastWk sig c g1 (wkEAt w c e) ins (nonCastWkChain sig c w e wo st)
nonCastWkChain sig c (WkLift w) e (WkChainLift wo) st = nonCastWkChain sig (Succ c) w e wo st

-- | 'nonCastWk' along a 'WkOk'.
nonCastWkOk ::
    forall {g'} {v}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (e :: Expr) ->
    WkOk w g' g ->
    NonCastSteps sig g e v ->
    NonCastSteps sig g' (wkEAt w Zero e) (wkEAt w Zero v)
nonCastWkOk sig w g e wo = nonCastWkChain sig Zero w e (wkOkChain w g wo)

-- | 'valueWk' along a 'WkChain'.
valueWkChain ::
    forall {g'} {g}.
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (v :: Expr) ->
    WkChain c w g' g ->
    Value sig g v ->
    Value sig g' (wkEAt w c v)
valueWkChain _ _ WkId _ WkChainId val = val
valueWkChain sig c (WkStep w) v (WkChainStep g1 wo ins) val =
    valueWk sig c g1 (wkEAt w c v) ins (valueWkChain sig c w v wo val)
valueWkChain sig c (WkLift w) v (WkChainLift wo) val = valueWkChain sig (Succ c) w v wo val

-- | 'valueWk' along a 'WkOk'.
valueWkOk ::
    forall {g'}.
    foreach (sig :: Sig) (w :: Wk) (g :: List Entry) (v :: Expr) ->
    WkOk w g' g ->
    Value sig g v ->
    Value sig g' (wkEAt w Zero v)
valueWkOk sig w g v wo = valueWkChain sig Zero w v (wkOkChain w g wo)

-- | 'readyShift' under the action of a weakening. It needs no context.
readyWkAt ::
    foreach (w :: Wk) (c :: Nat) (es :: List Expr) ->
    FieldsReady ELit ord es ->
    FieldsReady ELit ord (wkEsAt w c es)
readyWkAt WkId _ _ r = r
readyWkAt (WkStep w) c es r = readyShift c (wkEsAt w c es) (readyWkAt w c es r)
readyWkAt (WkLift w) c es r = readyWkAt w (Succ c) es r
