{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Stage 2 of verified combinator compilation: Turner / MicroHs bracket
abstraction ('compileOpen', 'improveT', 'compileOpt') simulation from untyped
weak call-by-name lambda reduction ('LamStep') to MicroHs combinators
('CombHeadStepsTo' in the full 20-combinator basis, as well as @{S, K, I, Y}@,
@{S, K, I}@, and @{S, K}@).

To avoid the Curry-Feys re-compilation non-commutativity of bracket abstraction
with substitution, 'Sim' relates open lambda closures @psubstL Zero es t@ to
their bracket-abstracted combinator closures
@psubstComb cs (lowerToSKIBCY (compileOpen t))@ in the @{S, K, I, B, C, Y}@
basis, closes observable probes via 'combChurchRosser' and 'combStandardize',
and reflects backward across all 14 CakeML elimination passes
('lowerToSKIBCYReflect') to deliver direct deterministic head reduction in the
full 20-combinator MicroHs basis.

See Note [Strictly-positive closure simulation and MicroHs reflection].
-}
module DHCore.Dep.Comb.Bracket (
    -- * Substitution and bracket-abstraction soundness in SKIBCY
    psubstCombNil,
    aBSound,
    aCSound,
    aSSound,
    abstract0App,
    improveTSound,

    -- * Strictly-positive closure simulation
    Sim (..),
    SimProbeAppResult (..),
    simLamInv,
    simYInv,
    simProbe,
    simProbeApp,
    simCompileOpt,
    lamStepTarget,
    simStep,
    simSteps,
    simAppProbes,

    -- * Stage 2 end-to-end theorems across every combinator layer
    lamProbeToSKIBCY,
    lamProbeToMhs,
    lamProbeToSKIY,
    lamProbeToSKI,
    lamProbeToSK,
) where

import DHCore.Dep.Comb.Confluence (
    CombConv (..),
    CombHeadStepsTo,
    CombStep (..),
    combConvApp,
    combConvAppL,
    combConvAppR,
    combConvAppSpine,
    combConvToProbe,
    combConvTrans,
    combStandardize,
 )
import DHCore.Dep.Comb.Elim (
    lowerToSKAppProbes,
    lowerToSKIAppProbes,
    lowerToSKIBCYAppProbes,
    lowerToSKIBCYReflect,
    lowerToSKIProbe,
    lowerToSKIYAppProbes,
    lowerToSKIYProbe,
    lowerToSKProbe,
 )
import DHCore.Dep.Comb.Lambda (
    LTerm (..),
    appList (..),
    appProbesL (..),
    lookupAtDepthL (..),
    lookupTailL (..),
    probeListL (..),
    psubstL (..),
    substL (..),
 )
import DHCore.Dep.Comb.Scott (LamStep (..), LamStepsTo, psubstLCons, psubstLNil)
import DHCore.Dep.Comb.Syntax (
    CombOp (..),
    CombTerm (..),
    aB (..),
    aBAfterO (..),
    aBAfterY (..),
    aC (..),
    aC' (..),
    aCApp (..),
    aK (..),
    aS (..),
    aS' (..),
    aSAfterK (..),
    aSCheckB (..),
    aSK (..),
    aSNonK1 (..),
    abstract0 (..),
    andBool (..),
    appProbesC (..),
    appSpine (..),
    chooseComb (..),
    chooseMaybe (..),
    compileOpen (..),
    compileOpt (..),
    eqCombOp (..),
    eqNat (..),
    fromMaybeComb (..),
    improveT (..),
    improveTApp (..),
    improveTKApp (..),
    improveTKApp2 (..),
    improveTKApp3 (..),
    improveTOp (..),
    isComb (..),
    isOpOp (..),
    lookupTailC (..),
    lowerToSK (..),
    lowerToSKI (..),
    lowerToSKIBCY (..),
    lowerToSKIY (..),
    matchOpApp (..),
    matchOpAppHead (..),
    matchOpOpApp (..),
    opTag (..),
    probeListC (..),
    psubstComb (..),
    tagToOp (..),
 )
import DHCore.Dep.Sig (Is (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)

{- Note [Strictly-positive closure simulation and MicroHs reflection]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Turner (1979), Barendregt (1984), and MicroHs (@MicroHs.Abstract@):

  1. Every smart-constructor optimization in 'aB', 'aC', 'aS', and every one
     of the 14 peephole contractions in 'improveT' holds in @{S, K, I, B, C, Y}@
     by pure intensional conversion ('CombConv') with zero extensionality
     axioms.
  2. 'Sim' is a strictly-positive inductive relation whose 'SimClos'
     constructor pairs a lambda environment @es@ and combinator environment
     @cs@ related by 'All2 Sim'. Beta reduction extends both environments
     without ever re-running 'compileOpen' on a substituted body; the
     combinator side fires 'abstract0App' in 'CombConv'.
  3. On observable probes, 'simSteps' + 'simProbe' + 'combConvToProbe' +
     'combStandardize' yields 'CombHeadStepsTo' in @{S, K, I, B, C, Y}@.
     'lowerToSKIBCYReflect' then reflects that trace backward through all 14
     CakeML elimination passes to 'CombHeadStepsTo' on 'compileOpt' in the
     full 20-combinator MicroHs basis, while 'lowerToSKIYProbe',
     'lowerToSKIProbe', and 'lowerToSKProbe' push it forward down to @{S, K}@.
-}

--------------------------------------------------------------------------------
-- Part 1: Substitution and bracket-abstraction soundness in SKIBCY
--------------------------------------------------------------------------------

-- | Parallel substitution with the empty environment is the identity on 'CombTerm'.
psubstCombNil :: foreach (t :: CombTerm) -> psubstComb [] t :~: t
psubstCombNil (CVar _) = Refl
psubstCombNil (CComb _) = Refl
psubstCombNil (CProbe _) = Refl
psubstCombNil (CApp f a) = case psubstCombNil f of
    Refl -> case psubstCombNil a of Refl -> Refl

psubstLowerOpClosed ::
    foreach (cs :: List CombTerm) (op :: CombOp) ->
    psubstComb cs (lowerToSKIBCY (CComb op)) :~: lowerToSKIBCY (CComb op)
psubstLowerOpClosed _ CS = Refl
psubstLowerOpClosed _ CK = Refl
psubstLowerOpClosed _ CI = Refl
psubstLowerOpClosed _ CB = Refl
psubstLowerOpClosed _ CC = Refl
psubstLowerOpClosed _ CS' = Refl
psubstLowerOpClosed _ CB' = Refl
psubstLowerOpClosed _ CC' = Refl
psubstLowerOpClosed _ CC'B = Refl
psubstLowerOpClosed _ CA = Refl
psubstLowerOpClosed _ CU = Refl
psubstLowerOpClosed _ CZ = Refl
psubstLowerOpClosed _ CP = Refl
psubstLowerOpClosed _ CR = Refl
psubstLowerOpClosed _ CO = Refl
psubstLowerOpClosed _ CJ = Refl
psubstLowerOpClosed _ CK2 = Refl
psubstLowerOpClosed _ CK3 = Refl
psubstLowerOpClosed _ CK4 = Refl
psubstLowerOpClosed _ CY = Refl

reveal :: forall {a}. foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

eqNatTrue :: foreach (m :: Nat) (n :: Nat) -> eqNat m n :~: True -> m :~: n
eqNatTrue Zero Zero Refl = Refl
eqNatTrue (Succ m) (Succ n) eq = case eqNatTrue m n eq of Refl -> Refl
eqNatTrue Zero (Succ _) eq = case eq of {}
eqNatTrue (Succ _) Zero eq = case eq of {}

tagToOpRoundTrip :: foreach (op :: CombOp) -> tagToOp (opTag op) :~: op
tagToOpRoundTrip CS = Refl
tagToOpRoundTrip CK = Refl
tagToOpRoundTrip CI = Refl
tagToOpRoundTrip CB = Refl
tagToOpRoundTrip CC = Refl
tagToOpRoundTrip CS' = Refl
tagToOpRoundTrip CB' = Refl
tagToOpRoundTrip CC' = Refl
tagToOpRoundTrip CC'B = Refl
tagToOpRoundTrip CA = Refl
tagToOpRoundTrip CU = Refl
tagToOpRoundTrip CZ = Refl
tagToOpRoundTrip CP = Refl
tagToOpRoundTrip CR = Refl
tagToOpRoundTrip CO = Refl
tagToOpRoundTrip CJ = Refl
tagToOpRoundTrip CK2 = Refl
tagToOpRoundTrip CK3 = Refl
tagToOpRoundTrip CK4 = Refl
tagToOpRoundTrip CY = Refl

eqCombOpTrue :: foreach (a :: CombOp) (b :: CombOp) -> eqCombOp a b :~: True -> a :~: b
eqCombOpTrue a b eq = case eqNatTrue (opTag a) (opTag b) eq of
    Refl -> case tagToOpRoundTrip a of
        Refl -> case tagToOpRoundTrip b of
            Refl -> Refl

andBoolTrueL :: foreach (a :: Bool) (b :: Bool) -> andBool a b :~: True -> a :~: True
andBoolTrueL True _ _ = Refl
andBoolTrueL False _ eq = case eq of {}

andBoolTrueR :: foreach (a :: Bool) (b :: Bool) -> andBool a b :~: True -> b :~: True
andBoolTrueR True b eq = eq
andBoolTrueR False _ eq = case eq of {}

isCombTrue :: foreach (c :: CombOp) (t :: CombTerm) -> isComb c t :~: True -> t :~: CComb c
isCombTrue c (CComb op) eq = case eqCombOpTrue op c eq of Refl -> Refl
isCombTrue _ (CVar _) eq = case eq of {}
isCombTrue _ (CProbe _) eq = case eq of {}
isCombTrue _ (CApp _ _) eq = case eq of {}

matchOpAppHeadJust ::
    foreach (c :: CombOp) (f :: CombTerm) (a :: CombTerm) (e :: CombTerm) ->
    matchOpAppHead c f a :~: Just e ->
    CApp f a :~: CApp (CComb c) e
matchOpAppHeadJust c (CComb op) a e eq = case reveal (eqCombOp op c) of
    Reveal b beq -> case b of
        True -> case beq of
            Refl -> case eqCombOpTrue op c Refl of
                Refl -> case eq of Refl -> Refl
        False -> case beq of
            Refl -> case eq of {}
matchOpAppHeadJust _ (CVar _) _ _ eq = case eq of {}
matchOpAppHeadJust _ (CProbe _) _ _ eq = case eq of {}
matchOpAppHeadJust _ (CApp _ _) _ _ eq = case eq of {}

matchOpAppJust ::
    foreach (c :: CombOp) (t :: CombTerm) (e :: CombTerm) ->
    matchOpApp c t :~: Just e ->
    t :~: CApp (CComb c) e
matchOpAppJust c (CApp f a) e eq = matchOpAppHeadJust c f a e eq
matchOpAppJust _ (CVar _) _ eq = case eq of {}
matchOpAppJust _ (CComb _) _ eq = case eq of {}
matchOpAppJust _ (CProbe _) _ eq = case eq of {}

isOpOpTrue ::
    foreach (c1 :: CombOp) (c2 :: CombOp) (t :: CombTerm) ->
    isOpOp c1 c2 t :~: True ->
    t :~: CApp (CComb c1) (CComb c2)
isOpOpTrue c1 c2 (CApp f a) eq =
    case isCombTrue c1 f (andBoolTrueL (isComb c1 f) (isComb c2 a) eq) of
        Refl -> case isCombTrue c2 a (andBoolTrueR (isComb c1 f) (isComb c2 a) eq) of
            Refl -> Refl
isOpOpTrue _ _ (CVar _) eq = case eq of {}
isOpOpTrue _ _ (CComb _) eq = case eq of {}
isOpOpTrue _ _ (CProbe _) eq = case eq of {}

matchOpOpAppJust ::
    foreach (c1 :: CombOp) (c2 :: CombOp) (t :: CombTerm) (e :: CombTerm) ->
    matchOpOpApp c1 c2 t :~: Just e ->
    t :~: CApp (CApp (CComb c1) (CComb c2)) e
matchOpOpAppJust c1 c2 (CApp f a) e eq = case reveal (isOpOp c1 c2 f) of
    Reveal b beq -> case b of
        True -> case beq of
            Refl -> case isOpOpTrue c1 c2 f Refl of
                Refl -> case eq of Refl -> Refl
        False -> case beq of
            Refl -> case eq of {}
matchOpOpAppJust _ _ (CVar _) _ eq = case eq of {}
matchOpOpAppJust _ _ (CComb _) _ eq = case eq of {}
matchOpOpAppJust _ _ (CProbe _) _ eq = case eq of {}

stepB ::
    foreach (cs :: List CombTerm) (a1 :: CombTerm) (a2 :: CombTerm) (x :: CombTerm) ->
    CombConv
        (CApp (psubstComb cs (lowerToSKIBCY (CApp (CApp (CComb CB) a1) a2))) x)
        (CApp (psubstComb cs (lowerToSKIBCY a1)) (CApp (psubstComb cs (lowerToSKIBCY a2)) x))
stepB cs a1 a2 x =
    CCFwd
        (CApp (psubstComb cs (lowerToSKIBCY a1)) (CApp (psubstComb cs (lowerToSKIBCY a2)) x))
        CStepB
        CCRefl

stepYKCore ::
    foreach (e' :: CombTerm) (x :: CombTerm) ->
    CombConv
        (CApp e' x)
        (CApp (CComb CY) (CApp (CApp (CApp (CComb CB) (CComb CK)) e') x))
stepYKCore e' x =
    CCBwd
        (CApp (CApp (CComb CK) (CApp e' x)) (CApp (CComb CY) (CApp (CComb CK) (CApp e' x))))
        CStepK
        ( CCBwd
            (CApp (CComb CY) (CApp (CComb CK) (CApp e' x)))
            CStepY
            (CCBwd (CApp (CComb CY) (CApp (CApp (CApp (CComb CB) (CComb CK)) e') x)) (CAppR CStepB) CCRefl)
        )

-- | Soundness of MicroHs's @aB@ smart constructor in @{S, K, I, B, C, Y}@.
aBSound ::
    foreach (cs :: List CombTerm) (a1 :: CombTerm) (a2 :: CombTerm) (x :: CombTerm) ->
    CombConv
        (CApp (psubstComb cs (lowerToSKIBCY (aB a1 a2))) x)
        (CApp (psubstComb cs (lowerToSKIBCY a1)) (CApp (psubstComb cs (lowerToSKIBCY a2)) x))
aBSound cs a1 a2 x = case reveal (andBool (isOpOp CB CK a1) (isComb CP a2)) of
    Reveal b1 eq1 -> case b1 of
        True ->
            case isOpOpTrue CB CK a1 (andBoolTrueL (isOpOp CB CK a1) (isComb CP a2) eq1) of
                Refl -> case isCombTrue CP a2 (andBoolTrueR (isOpOp CB CK a1) (isComb CP a2) eq1) of
                    Refl ->
                        CCFwd
                            (CApp (CApp (CComb CB) (CComb CK)) (CApp (psubstComb cs (lowerToSKIBCY (CComb CP))) x))
                            CStepB
                            CCRefl
        False -> case eq1 of
            Refl -> case reveal (isComb CY a1) of
                Reveal b2 eq2 -> case b2 of
                    True -> case isCombTrue CY a1 eq2 of
                        Refl -> case reveal (matchOpOpApp CB CK a2) of
                            Reveal m eqm -> case m of
                                Just e -> case matchOpOpAppJust CB CK a2 e eqm of
                                    Refl -> stepYKCore (psubstComb cs (lowerToSKIBCY e)) x
                                Nothing -> case eqm of
                                    Refl -> stepB cs (CComb CY) a2 x
                    False -> case eq2 of
                        Refl -> case reveal (andBool (isComb CC a1) (isOpOp CC CI a2)) of
                            Reveal b3 eq3 -> case b3 of
                                True ->
                                    case isCombTrue CC a1 (andBoolTrueL (isComb CC a1) (isOpOp CC CI a2) eq3) of
                                        Refl -> case isOpOpTrue CC CI a2 (andBoolTrueR (isComb CC a1) (isOpOp CC CI a2) eq3) of
                                            Refl ->
                                                CCFwd
                                                    (CApp (CComb CC) (CApp (CApp (CComb CC) (CComb CI)) x))
                                                    CStepB
                                                    CCRefl
                                False -> case eq3 of
                                    Refl -> case reveal (isComb CI a1) of
                                        Reveal b4 eq4 -> case b4 of
                                            True -> case isCombTrue CI a1 eq4 of
                                                Refl ->
                                                    CCBwd
                                                        (CApp (CComb CI) (CApp (psubstComb cs (lowerToSKIBCY a2)) x))
                                                        CStepI
                                                        CCRefl
                                            False -> case eq4 of
                                                Refl -> stepB cs a1 a2 x

stepC ::
    foreach (cs :: List CombTerm) (a1 :: CombTerm) (a2 :: CombTerm) (x :: CombTerm) ->
    CombConv
        (CApp (psubstComb cs (lowerToSKIBCY (CApp (CApp (CComb CC) a1) a2))) x)
        (CApp (CApp (psubstComb cs (lowerToSKIBCY a1)) x) (psubstComb cs (lowerToSKIBCY a2)))
stepC cs a1 a2 x =
    CCFwd
        (CApp (CApp (psubstComb cs (lowerToSKIBCY a1)) x) (psubstComb cs (lowerToSKIBCY a2)))
        CStepC
        CCRefl

stepC'Core ::
    foreach (e1' :: CombTerm) (e2' :: CombTerm) (a2' :: CombTerm) (x :: CombTerm) ->
    CombConv
        (CApp (CApp (CApp (CApp (CApp (CApp (CComb CB) (CApp (CComb CB) (CComb CC))) (CComb CB)) e1') e2') a2') x)
        (CApp (CApp (CApp (CApp (CComb CB) e1') e2') x) a2')
stepC'Core e1' e2' a2' x =
    CCFwd
        (CApp (CApp (CApp (CApp (CApp (CComb CB) (CComb CC)) (CApp (CComb CB) e1')) e2') a2') x)
        (CAppL (CAppL (CAppL CStepB)))
        ( CCFwd
            (CApp (CApp (CApp (CComb CC) (CApp (CApp (CComb CB) e1') e2')) a2') x)
            (CAppL (CAppL CStepB))
            (CCFwd (CApp (CApp (CApp (CApp (CComb CB) e1') e2') x) a2') CStepC CCRefl)
        )

stepCPCore ::
    foreach (e2' :: CombTerm) (a2' :: CombTerm) (x :: CombTerm) ->
    CombConv
        (CApp (CApp (CApp (CApp (CComb CB) (CComb CC)) (CApp (CComb CC) (CComb CI))) e2') a2' `CApp` x)
        (CApp (CApp (CApp (CApp (CComb CC) (CComb CI)) e2') x) a2')
stepCPCore e2' a2' x =
    CCFwd
        (CApp (CApp (CApp (CComb CC) (CApp (CApp (CComb CC) (CComb CI)) e2')) a2') x)
        (CAppL (CAppL CStepB))
        (CCFwd (CApp (CApp (CApp (CApp (CComb CC) (CComb CI)) e2') x) a2') CStepC CCRefl)

-- | Soundness of MicroHs's @aC@ smart constructor in @{S, K, I, B, C, Y}@.
aCSound ::
    foreach (cs :: List CombTerm) (a1 :: CombTerm) (a2 :: CombTerm) (x :: CombTerm) ->
    CombConv
        (CApp (psubstComb cs (lowerToSKIBCY (aC a1 a2))) x)
        (CApp (CApp (psubstComb cs (lowerToSKIBCY a1)) x) (psubstComb cs (lowerToSKIBCY a2)))
aCSound cs (CVar y) a2 x = stepC cs (CVar y) a2 x
aCSound cs (CComb op) a2 x = stepC cs (CComb op) a2 x
aCSound cs (CProbe k) a2 x = stepC cs (CProbe k) a2 x
aCSound cs (CApp f e2) a2 x = case reveal (matchOpApp CB f) of
    Reveal m eqm -> case m of
        Just e1 -> case matchOpAppJust CB f e1 eqm of
            Refl ->
                stepC'Core
                    (psubstComb cs (lowerToSKIBCY e1))
                    (psubstComb cs (lowerToSKIBCY e2))
                    (psubstComb cs (lowerToSKIBCY a2))
                    x
        Nothing -> case eqm of
            Refl -> case reveal (isOpOp CC CI f) of
                Reveal b eqb -> case b of
                    True -> case isOpOpTrue CC CI f eqb of
                        Refl ->
                            stepCPCore
                                (psubstComb cs (lowerToSKIBCY e2))
                                (psubstComb cs (lowerToSKIBCY a2))
                                x
                    False -> case eqb of
                        Refl -> stepC cs (CApp f e2) a2 x

stepS ::
    foreach (cs :: List CombTerm) (a1 :: CombTerm) (a2 :: CombTerm) (x :: CombTerm) ->
    CombConv
        (CApp (psubstComb cs (lowerToSKIBCY (CApp (CApp (CComb CS) a1) a2))) x)
        (CApp (CApp (psubstComb cs (lowerToSKIBCY a1)) x) (CApp (psubstComb cs (lowerToSKIBCY a2)) x))
stepS cs a1 a2 x =
    CCFwd
        (CApp (CApp (psubstComb cs (lowerToSKIBCY a1)) x) (CApp (psubstComb cs (lowerToSKIBCY a2)) x))
        CStepS
        CCRefl

stepS'Core ::
    foreach (e1' :: CombTerm) (e2' :: CombTerm) (a2' :: CombTerm) (x :: CombTerm) ->
    CombConv
        (CApp (CApp (CApp (CApp (CApp (CApp (CComb CB) (CApp (CComb CB) (CComb CS))) (CComb CB)) e1') e2') a2') x)
        (CApp (CApp (CApp (CApp (CComb CB) e1') e2') x) (CApp a2' x))
stepS'Core e1' e2' a2' x =
    CCFwd
        (CApp (CApp (CApp (CApp (CApp (CComb CB) (CComb CS)) (CApp (CComb CB) e1')) e2') a2') x)
        (CAppL (CAppL (CAppL CStepB)))
        ( CCFwd
            (CApp (CApp (CApp (CComb CS) (CApp (CApp (CComb CB) e1') e2')) a2') x)
            (CAppL (CAppL CStepB))
            (CCFwd (CApp (CApp (CApp (CApp (CComb CB) e1') e2') x) (CApp a2' x)) CStepS CCRefl)
        )

stepSKKCore ::
    foreach (e1' :: CombTerm) (e2' :: CombTerm) (x :: CombTerm) ->
    CombConv
        (CApp (CApp (CComb CK) (CApp e1' e2')) x)
        (CApp (CApp (CApp (CComb CK) e1') x) (CApp (CApp (CComb CK) e2') x))
stepSKKCore e1' e2' x =
    CCFwd
        (CApp e1' e2')
        CStepK
        ( CCBwd
            (CApp e1' (CApp (CApp (CComb CK) e2') x))
            (CAppR CStepK)
            (CCBwd (CApp (CApp (CApp (CComb CK) e1') x) (CApp (CApp (CComb CK) e2') x)) (CAppL CStepK) CCRefl)
        )

stepSKICore ::
    foreach (e1' :: CombTerm) (x :: CombTerm) ->
    CombConv
        (CApp e1' x)
        (CApp (CApp (CApp (CComb CK) e1') x) (CApp (CComb CI) x))
stepSKICore e1' x =
    CCBwd
        (CApp e1' (CApp (CComb CI) x))
        (CAppR CStepI)
        (CCBwd (CApp (CApp (CApp (CComb CK) e1') x) (CApp (CComb CI) x)) (CAppL CStepK) CCRefl)

stepSKOther ::
    foreach (cs :: List CombTerm) (e1 :: CombTerm) (a2 :: CombTerm) (x :: CombTerm) ->
    CombConv
        (CApp (psubstComb cs (lowerToSKIBCY (aB e1 a2))) x)
        (CApp (CApp (CApp (CComb CK) (psubstComb cs (lowerToSKIBCY e1))) x) (CApp (psubstComb cs (lowerToSKIBCY a2)) x))
stepSKOther cs e1 a2 x =
    combConvTrans
        (aBSound cs e1 a2 x)
        ( CCBwd
            (CApp (CApp (CApp (CComb CK) (psubstComb cs (lowerToSKIBCY e1))) x) (CApp (psubstComb cs (lowerToSKIBCY a2)) x))
            (CAppL CStepK)
            CCRefl
        )

stepSNonK1K2 ::
    foreach (cs :: List CombTerm) (a1 :: CombTerm) (e2 :: CombTerm) (x :: CombTerm) ->
    CombConv
        (CApp (psubstComb cs (lowerToSKIBCY (aC a1 e2))) x)
        (CApp (CApp (psubstComb cs (lowerToSKIBCY a1)) x) (CApp (CApp (CComb CK) (psubstComb cs (lowerToSKIBCY e2))) x))
stepSNonK1K2 cs a1 e2 x =
    combConvTrans
        (aCSound cs a1 e2 x)
        ( CCBwd
            (CApp (CApp (psubstComb cs (lowerToSKIBCY a1)) x) (CApp (CApp (CComb CK) (psubstComb cs (lowerToSKIBCY e2))) x))
            (CAppR CStepK)
            CCRefl
        )

-- | Soundness of MicroHs's @aS@ smart constructor in @{S, K, I, B, C, Y}@.
aSSound ::
    foreach (cs :: List CombTerm) (a1 :: CombTerm) (a2 :: CombTerm) (x :: CombTerm) ->
    CombConv
        (CApp (psubstComb cs (lowerToSKIBCY (aS a1 a2))) x)
        (CApp (CApp (psubstComb cs (lowerToSKIBCY a1)) x) (CApp (psubstComb cs (lowerToSKIBCY a2)) x))
aSSound cs a1 a2 x = case reveal (isComb CK a1) of
    Reveal b1 eq1 -> case b1 of
        True -> case isCombTrue CK a1 eq1 of
            Refl ->
                CCFwd
                    x
                    CStepI
                    (CCBwd (CApp (CApp (CComb CK) x) (CApp (psubstComb cs (lowerToSKIBCY a2)) x)) CStepK CCRefl)
        False -> case eq1 of
            Refl -> case reveal (matchOpApp CK a1) of
                Reveal m1 eqm1 -> case m1 of
                    Just e1 -> case matchOpAppJust CK a1 e1 eqm1 of
                        Refl -> case reveal (matchOpApp CK a2) of
                            Reveal m2 eqm2 -> case m2 of
                                Just e2 -> case matchOpAppJust CK a2 e2 eqm2 of
                                    Refl ->
                                        stepSKKCore
                                            (psubstComb cs (lowerToSKIBCY e1))
                                            (psubstComb cs (lowerToSKIBCY e2))
                                            x
                                Nothing -> case eqm2 of
                                    Refl -> case reveal (isComb CI a2) of
                                        Reveal b2 eq2 -> case b2 of
                                            True -> case isCombTrue CI a2 eq2 of
                                                Refl -> stepSKICore (psubstComb cs (lowerToSKIBCY e1)) x
                                            False -> case eq2 of
                                                Refl -> stepSKOther cs e1 a2 x
                    Nothing -> case eqm1 of
                        Refl -> case reveal (matchOpApp CK a2) of
                            Reveal m2 eqm2 -> case m2 of
                                Just e2 -> case matchOpAppJust CK a2 e2 eqm2 of
                                    Refl -> stepSNonK1K2 cs a1 e2 x
                                Nothing -> case eqm2 of
                                    Refl -> case a1 of
                                        CVar y -> stepS cs (CVar y) a2 x
                                        CComb op -> stepS cs (CComb op) a2 x
                                        CProbe k -> stepS cs (CProbe k) a2 x
                                        CApp f e2 -> case reveal (matchOpApp CB f) of
                                            Reveal m3 eqm3 -> case m3 of
                                                Just e1 -> case matchOpAppJust CB f e1 eqm3 of
                                                    Refl ->
                                                        stepS'Core
                                                            (psubstComb cs (lowerToSKIBCY e1))
                                                            (psubstComb cs (lowerToSKIBCY e2))
                                                            (psubstComb cs (lowerToSKIBCY a2))
                                                            x
                                                Nothing -> case eqm3 of
                                                    Refl -> stepS cs (CApp f e2) a2 x

-- | Beta-law for 'abstract0' under parallel substitution in @{S, K, I, B, C, Y}@.
abstract0App ::
    foreach (cs :: List CombTerm) (t :: CombTerm) (x :: CombTerm) ->
    CombConv
        (CApp (psubstComb cs (lowerToSKIBCY (abstract0 t))) x)
        (psubstComb (x : cs) (lowerToSKIBCY t))
abstract0App _ (CVar Zero) x = CCFwd x CStepI CCRefl
abstract0App cs (CVar (Succ y)) _ = CCFwd (lookupTailC cs y) CStepK CCRefl
abstract0App cs (CComb op) x = case psubstLowerOpClosed cs op of
    Refl -> case psubstLowerOpClosed (x : cs) op of
        Refl -> CCFwd (lowerToSKIBCY (CComb op)) CStepK CCRefl
abstract0App _ (CProbe k) _ = CCFwd (CProbe k) CStepK CCRefl
abstract0App cs (CApp f a) x =
    combConvTrans
        (aSSound cs (abstract0 f) (abstract0 a) x)
        ( combConvApp
            (psubstComb (x : cs) (lowerToSKIBCY f))
            (CApp (psubstComb cs (lowerToSKIBCY (abstract0 a))) x)
            (abstract0App cs f x)
            (abstract0App cs a x)
        )

stepImproveYK ::
    foreach (e' :: CombTerm) ->
    CombConv e' (CApp (CComb CY) (CApp (CComb CK) e'))
stepImproveYK e' =
    CCBwd
        (CApp (CApp (CComb CK) e') (CApp (CComb CY) (CApp (CComb CK) e')))
        CStepK
        (CCBwd (CApp (CComb CY) (CApp (CComb CK) e')) CStepY CCRefl)

-- | Soundness of all 14 'improveTApp' peephole contractions in @{S, K, I, B, C, Y}@.
improveTAppSound ::
    foreach (f :: CombTerm) (a :: CombTerm) ->
    CombConv (lowerToSKIBCY (improveTApp f a)) (CApp (lowerToSKIBCY f) (lowerToSKIBCY a))
improveTAppSound (CVar _) _ = CCRefl
improveTAppSound (CProbe _) _ = CCRefl
improveTAppSound (CApp _ _) _ = CCRefl
improveTAppSound (CComb op) a = case op of
    CK -> case reveal (isComb CI a) of
        Reveal b1 eq1 -> case b1 of
            True -> case isCombTrue CI a eq1 of Refl -> CCRefl
            False -> case eq1 of
                Refl -> case reveal (matchOpApp CK a) of
                    Reveal m1 eqm1 -> case m1 of
                        Just x -> case matchOpAppJust CK a x eqm1 of
                            Refl -> CCFwd (CApp (CComb CK) (CApp (CComb CK) (lowerToSKIBCY x))) CStepB CCRefl
                        Nothing -> case eqm1 of
                            Refl -> case reveal (matchOpApp CK2 a) of
                                Reveal m2 eqm2 -> case m2 of
                                    Just x -> case matchOpAppJust CK2 a x eqm2 of
                                        Refl ->
                                            CCFwd
                                                (CApp (CComb CK) (CApp (lowerToSKIBCY (CComb CK2)) (lowerToSKIBCY x)))
                                                CStepB
                                                CCRefl
                                    Nothing -> case eqm2 of
                                        Refl -> case reveal (matchOpApp CK3 a) of
                                            Reveal m3 eqm3 -> case m3 of
                                                Just x -> case matchOpAppJust CK3 a x eqm3 of
                                                    Refl ->
                                                        CCFwd
                                                            (CApp (CComb CK) (CApp (lowerToSKIBCY (CComb CK3)) (lowerToSKIBCY x)))
                                                            CStepB
                                                            CCRefl
                                                Nothing -> case eqm3 of Refl -> CCRefl
    CB -> case reveal (isComb CK a) of
        Reveal b1 eq1 -> case b1 of
            True -> case isCombTrue CK a eq1 of Refl -> CCRefl
            False -> case eq1 of
                Refl -> case reveal (isComb CB a) of
                    Reveal b2 eq2 -> case b2 of
                        True -> case isCombTrue CB a eq2 of Refl -> CCRefl
                        False -> case eq2 of Refl -> CCRefl
    CC -> case reveal (isComb CI a) of
        Reveal b1 eq1 -> case b1 of
            True -> case isCombTrue CI a eq1 of Refl -> CCRefl
            False -> case eq1 of
                Refl -> case reveal (isComb CC a) of
                    Reveal b2 eq2 -> case b2 of
                        True -> case isCombTrue CC a eq2 of Refl -> CCRefl
                        False -> case eq2 of Refl -> CCRefl
    CC' -> case reveal (isComb CB a) of
        Reveal b1 eq1 -> case b1 of
            True -> case isCombTrue CB a eq1 of Refl -> CCRefl
            False -> case eq1 of Refl -> CCRefl
    CZ -> case reveal (isComb CK a) of
        Reveal b1 eq1 -> case b1 of
            True -> case isCombTrue CK a eq1 of Refl -> CCRefl
            False -> case eq1 of
                Refl -> case reveal (isComb CU a) of
                    Reveal b2 eq2 -> case b2 of
                        True -> case isCombTrue CU a eq2 of Refl -> CCRefl
                        False -> case eq2 of
                            Refl -> case reveal (isComb CK2 a) of
                                Reveal b3 eq3 -> case b3 of
                                    True -> case isCombTrue CK2 a eq3 of Refl -> CCRefl
                                    False -> case eq3 of
                                        Refl -> case reveal (isComb CK3 a) of
                                            Reveal b4 eq4 -> case b4 of
                                                True -> case isCombTrue CK3 a eq4 of Refl -> CCRefl
                                                False -> case eq4 of Refl -> CCRefl
    CY -> case reveal (matchOpApp CK a) of
        Reveal m eqm -> case m of
            Just e -> case matchOpAppJust CK a e eqm of
                Refl -> stepImproveYK (lowerToSKIBCY e)
            Nothing -> case eqm of Refl -> CCRefl
    CS -> CCRefl
    CI -> CCRefl
    CS' -> CCRefl
    CB' -> CCRefl
    CC'B -> CCRefl
    CA -> CCRefl
    CU -> CCRefl
    CP -> CCRefl
    CR -> CCRefl
    CO -> CCRefl
    CJ -> CCRefl
    CK2 -> CCRefl
    CK3 -> CCRefl
    CK4 -> CCRefl

-- | Soundness of MicroHs's bottom-up 'improveT' peephole pass in @{S, K, I, B, C, Y}@.
improveTSound :: foreach (t :: CombTerm) -> CombConv (lowerToSKIBCY (improveT t)) (lowerToSKIBCY t)
improveTSound (CVar _) = CCRefl
improveTSound (CComb _) = CCRefl
improveTSound (CProbe _) = CCRefl
improveTSound (CApp f a) =
    combConvTrans
        (improveTAppSound (improveT f) (improveT a))
        (combConvApp (lowerToSKIBCY f) (lowerToSKIBCY (improveT a)) (improveTSound f) (improveTSound a))

--------------------------------------------------------------------------------
-- Part 2: Strictly-positive closure simulation Sim
--------------------------------------------------------------------------------

-- | Strictly-positive closure simulation from untyped lambda terms to @{S, K, I, B, C, Y}@ combinators.
type Sim :: LTerm -> CombTerm -> Type
data Sim e c where
    SimProbe :: Sim (LProbe k) (CProbe k)
    SimY :: Sim LY (CComb CY)
    SimApp :: Sim f cf -> Sim a ca -> Sim (LApp f a) (CApp cf ca)
    SimConv :: Is c2 -> CombConv c1 c2 -> Sim e c2 -> Sim e c1
    SimClos ::
        Is es ->
        Is cs ->
        Is t ->
        All2 Sim es cs ->
        Sim (psubstL Zero es t) (psubstComb cs (lowerToSKIBCY (compileOpen t)))

-- | Inversion of 'Sim' on a lambda abstraction: applying any related argument simulates beta reduction.
simLamInv ::
    forall body cf.
    foreach (a :: LTerm) (ca :: CombTerm) ->
    Sim (LLam body) cf ->
    Sim a ca ->
    Sim (substL Zero a body) (CApp cf ca)
simLamInv a ca s sa = case s of
    SimConv (Is c2) conv s2 -> SimConv (Is (CApp c2 ca)) (combConvAppL ca conv) (simLamInv a ca s2 sa)
    SimClos (Is es) (Is cs) (Is t) env -> case t of
        LVar x -> simEnvLamInv a ca es cs env x Refl sa
        LLam b -> case psubstLCons Zero a es b of
            Refl ->
                SimConv
                    (Is (psubstComb (ca : cs) (lowerToSKIBCY (compileOpen b))))
                    (abstract0App cs (compileOpen b) ca)
                    (SimClos (Is (a : es)) (Is (ca : cs)) (Is b) (ACons2 sa env))

simEnvLamInv ::
    forall body.
    foreach (a :: LTerm) (ca :: CombTerm) (es :: List LTerm) (cs :: List CombTerm) ->
    All2 Sim es cs ->
    foreach (x :: Nat) ->
    lookupTailL Zero es x :~: LLam body ->
    Sim a ca ->
    Sim (substL Zero a body) (CApp (lookupTailC cs x) ca)
simEnvLamInv _ _ [] [] ANil2 _ eq _ = case eq of {}
simEnvLamInv a ca (_ : _) (_ : _) (ACons2 s0 _) Zero Refl sa = simLamInv a ca s0 sa
simEnvLamInv a ca (_ : es) (_ : cs) (ACons2 _ rest) (Succ j) eq sa = simEnvLamInv a ca es cs rest j eq sa

-- | Inversion of 'Sim' on 'LY': the combinator side converts to @CComb CY@.
simYInv :: Sim LY cf -> CombConv cf (CComb CY)
simYInv s = case s of
    SimY -> CCRefl
    SimConv _ conv s2 -> combConvTrans conv (simYInv s2)
    SimClos (Is es) (Is cs) (Is t) env -> case t of
        LY -> CCRefl
        LVar x -> simEnvYInv es cs env x Refl

simEnvYInv ::
    foreach (es :: List LTerm) (cs :: List CombTerm) ->
    All2 Sim es cs ->
    foreach (x :: Nat) ->
    lookupTailL Zero es x :~: LY ->
    CombConv (lookupTailC cs x) (CComb CY)
simEnvYInv [] [] ANil2 _ eq = case eq of {}
simEnvYInv (_ : _) (_ : _) (ACons2 s0 _) Zero Refl = simYInv s0
simEnvYInv (_ : es) (_ : cs) (ACons2 _ rest) (Succ j) eq = simEnvYInv es cs rest j eq

-- | Inversion of 'Sim' on an observation probe: the combinator side converts to @CProbe k@.
simProbe :: Sim (LProbe k) cf -> CombConv cf (CProbe k)
simProbe s = case s of
    SimProbe -> CCRefl
    SimConv _ conv s2 -> combConvTrans conv (simProbe s2)
    SimClos (Is es) (Is cs) (Is t) env -> case t of
        LProbe _ -> CCRefl
        LVar x -> simEnvProbe es cs env x Refl

simEnvProbe ::
    foreach (es :: List LTerm) (cs :: List CombTerm) ->
    All2 Sim es cs ->
    foreach (x :: Nat) ->
    lookupTailL Zero es x :~: LProbe k ->
    CombConv (lookupTailC cs x) (CProbe k)
simEnvProbe [] [] ANil2 _ eq = case eq of {}
simEnvProbe (_ : _) (_ : _) (ACons2 s0 _) Zero Refl = simProbe s0
simEnvProbe (_ : es) (_ : cs) (ACons2 _ rest) (Succ j) eq = simEnvProbe es cs rest j eq

-- | Result of inverting 'Sim' on an observation-probe application @LApp (LProbe k) u@.
type SimProbeAppResult :: Nat -> LTerm -> CombTerm -> Type
data SimProbeAppResult k u c where
    MkSimProbeApp :: Is cu -> CombConv c (CApp (CProbe k) cu) -> Sim u cu -> SimProbeAppResult k u c

-- | Inversion of 'Sim' on a probe application @LApp (LProbe k) u@.
simProbeApp ::
    foreach (c :: CombTerm) ->
    Sim (LApp (LProbe k) u) c ->
    SimProbeAppResult k u c
simProbeApp c s = case s of
    SimApp sf sa -> case c of
        CApp _ ca -> MkSimProbeApp (Is ca) (combConvAppL ca (simProbe sf)) sa
    SimConv (Is c2) conv s2 -> case simProbeApp c2 s2 of
        MkSimProbeApp cu conv2 su -> MkSimProbeApp cu (combConvTrans conv conv2) su
    SimClos (Is es) (Is cs) (Is t) env -> case t of
        LVar x -> simEnvProbeApp es cs env x Refl
        LApp tf ta ->
            let sf = SimClos (Is es) (Is cs) (Is tf) env
                sa = SimClos (Is es) (Is cs) (Is ta) env
                ca = psubstComb cs (lowerToSKIBCY (compileOpen ta))
             in MkSimProbeApp (Is ca) (combConvAppL ca (simProbe sf)) sa

simEnvProbeApp ::
    foreach (es :: List LTerm) (cs :: List CombTerm) ->
    All2 Sim es cs ->
    foreach (x :: Nat) ->
    lookupTailL Zero es x :~: LApp (LProbe k) u ->
    SimProbeAppResult k u (lookupTailC cs x)
simEnvProbeApp [] [] ANil2 _ eq = case eq of {}
simEnvProbeApp (_ : _) (c0 : _) (ACons2 s0 _) Zero Refl = simProbeApp c0 s0
simEnvProbeApp (_ : es) (_ : cs) (ACons2 _ rest) (Succ j) eq = simEnvProbeApp es cs rest j eq

-- | Recover the retained target of a single weak call-by-name lambda step.
lamStepTarget :: foreach (e1 :: LTerm) -> LamStep e1 e2 -> Is e2
lamStepTarget (LApp (LLam b) a) LBeta = Is (substL Zero a b)
lamStepTarget (LApp LY f) LFix = Is (LApp f (LApp LY f))
lamStepTarget (LApp f a) (LAppL stF) = case lamStepTarget f stF of
    Is f' -> Is (LApp f' a)

-- | Single-step preservation of 'Sim' under weak call-by-name lambda reduction.
simStep ::
    foreach (e1 :: LTerm) (c1 :: CombTerm) ->
    LamStep e1 e2 ->
    Sim e1 c1 ->
    Sim e2 c1
simStep _ _ st SimProbe = case st of {}
simStep _ _ st SimY = case st of {}
simStep e1 _ st (SimConv (Is c2) conv s2) = SimConv (Is c2) conv (simStep e1 c2 st s2)
simStep e1 c1 st (SimApp sf sa) = case e1 of
    LApp f a -> case c1 of
        CApp cf ca -> case st of
            LBeta -> simLamInv a ca sf sa
            LFix ->
                let cNext = CApp ca (CApp (CComb CY) ca)
                 in SimConv
                        (Is cNext)
                        (combConvTrans (combConvAppL ca (simYInv sf)) (CCFwd cNext CStepY CCRefl))
                        (SimApp sa (SimApp SimY sa))
            LAppL stF -> SimApp (simStep f cf stF sf) sa
simStep _ _ st (SimClos (Is es) (Is cs) (Is t) env) = simClosStep es cs env t st

simClosStep ::
    foreach (es :: List LTerm) (cs :: List CombTerm) ->
    All2 Sim es cs ->
    foreach (t :: LTerm) ->
    LamStep (psubstL Zero es t) e2 ->
    Sim e2 (psubstComb cs (lowerToSKIBCY (compileOpen t)))
simClosStep es cs env (LVar x) st = simEnvStep es cs env x st
simClosStep es cs env (LApp tf ta) st =
    let sf = SimClos (Is es) (Is cs) (Is tf) env
        sa = SimClos (Is es) (Is cs) (Is ta) env
        a = psubstL Zero es ta
        ca = psubstComb cs (lowerToSKIBCY (compileOpen ta))
     in case st of
            LBeta -> simLamInv a ca sf sa
            LFix ->
                let cNext = CApp ca (CApp (CComb CY) ca)
                 in SimConv
                        (Is cNext)
                        (combConvTrans (combConvAppL ca (simYInv sf)) (CCFwd cNext CStepY CCRefl))
                        (SimApp sa (SimApp SimY sa))
            LAppL stF -> SimApp (simClosStep es cs env tf stF) sa
simClosStep _ _ _ (LLam _) st = case st of {}
simClosStep _ _ _ LY st = case st of {}
simClosStep _ _ _ (LProbe _) st = case st of {}

simEnvStep ::
    foreach (es :: List LTerm) (cs :: List CombTerm) ->
    All2 Sim es cs ->
    foreach (x :: Nat) ->
    LamStep (lookupTailL Zero es x) e2 ->
    Sim e2 (lookupTailC cs x)
simEnvStep [] [] ANil2 _ st = case st of {}
simEnvStep (e0 : _) (c0 : _) (ACons2 s0 _) Zero st = simStep e0 c0 st s0
simEnvStep (_ : es) (_ : cs) (ACons2 _ rest) (Succ j) st = simEnvStep es cs rest j st

-- | Multi-step preservation of 'Sim' under 'LamStepsTo'.
simSteps ::
    foreach (e1 :: LTerm) (c1 :: CombTerm) ->
    LamStepsTo e1 e2 ->
    Sim e1 c1 ->
    Sim e2 c1
simSteps _ _ StarRefl s = s
simSteps e1 c1 (StarStep st rest) s = case lamStepTarget e1 st of
    Is mid -> simSteps mid c1 rest (simStep e1 c1 st s)

-- | Applying @n@ matching observation probes preserves 'Sim'.
simAppProbesAcc ::
    forall e c.
    foreach (k :: Nat) (n :: Nat) ->
    Sim e c ->
    Sim (appList e (probeListL k n)) (appSpine c (probeListC k n))
simAppProbesAcc _ Zero s = s
simAppProbesAcc k (Succ n) s =
    simAppProbesAcc
        @(LApp e (LProbe k))
        @(CApp c (CProbe k))
        (Succ k)
        n
        (SimApp s (SimProbe :: Sim (LProbe k) (CProbe k)))

-- | Applying 'appProbesL' and 'appProbesC' preserves 'Sim'.
simAppProbes ::
    foreach (n :: Nat) ->
    Sim e c ->
    Sim (appProbesL e n) (appProbesC c n)
simAppProbes n s = simAppProbesAcc Zero n s

--------------------------------------------------------------------------------
-- Part 3: Stage 2 end-to-end theorems across every combinator layer
--------------------------------------------------------------------------------

-- | Initial simulation relating any lambda term @e@ to @lowerToSKIBCY (compileOpt e)@.
simCompileOpt :: foreach (e :: LTerm) -> Sim e (lowerToSKIBCY (compileOpt e))
simCompileOpt e =
    case psubstLNil Zero e of
        Refl -> case psubstCombNil (lowerToSKIBCY (compileOpen e)) of
            Refl ->
                SimConv
                    (Is (lowerToSKIBCY (compileOpen e)))
                    (improveTSound (compileOpen e))
                    (SimClos (Is []) (Is []) (Is e) ANil2)

-- | Stage 2 into @{S, K, I, B, C, Y}@: probe reduction on @e@ simulates as deterministic head reduction.
lamProbeToSKIBCY ::
    foreach (e :: LTerm) (n :: Nat) ->
    LamStepsTo (appProbesL e n) (LProbe i) ->
    CombHeadStepsTo (appProbesC (lowerToSKIBCY (compileOpt e)) n) (CProbe i)
lamProbeToSKIBCY e n steps =
    let sInit = simAppProbes n (simCompileOpt e)
        sEnd = simSteps (appProbesL e n) (appProbesC (lowerToSKIBCY (compileOpt e)) n) steps sInit
     in combStandardize (combConvToProbe (simProbe sEnd))

-- | Stage 2 reflected back to the full 20-combinator MicroHs basis ('compileOpt').
lamProbeToMhs ::
    foreach (e :: LTerm) (n :: Nat) ->
    LamStepsTo (appProbesL e n) (LProbe i) ->
    CombHeadStepsTo (appProbesC (compileOpt e) n) (CProbe i)
lamProbeToMhs e n steps =
    case lowerToSKIBCYAppProbes (compileOpt e) n of
        Refl -> lowerToSKIBCYReflect (appProbesC (compileOpt e) n) (lamProbeToSKIBCY e n steps)

-- | Stage 2 + Passes 2..17 into @{S, K, I, Y}@.
lamProbeToSKIY ::
    foreach (e :: LTerm) (n :: Nat) ->
    LamStepsTo (appProbesL e n) (LProbe i) ->
    CombHeadStepsTo (appProbesC (lowerToSKIY (compileOpt e)) n) (CProbe i)
lamProbeToSKIY e n steps =
    case lowerToSKIYAppProbes (compileOpt e) n of
        Refl -> lowerToSKIYProbe (lamProbeToMhs e n steps)

-- | Stage 2 + Passes 2..18 into @{S, K, I}@.
lamProbeToSKI ::
    foreach (e :: LTerm) (n :: Nat) ->
    LamStepsTo (appProbesL e n) (LProbe i) ->
    CombHeadStepsTo (appProbesC (lowerToSKI (compileOpt e)) n) (CProbe i)
lamProbeToSKI e n steps =
    case lowerToSKIAppProbes (compileOpt e) n of
        Refl -> lowerToSKIProbe (appProbesC (compileOpt e) n) (lamProbeToMhs e n steps)

-- | Stage 2 + Passes 2..19 into pure @{S, K}@.
lamProbeToSK ::
    foreach (e :: LTerm) (n :: Nat) ->
    LamStepsTo (appProbesL e n) (LProbe i) ->
    CombHeadStepsTo (appProbesC (lowerToSK (compileOpt e)) n) (CProbe i)
lamProbeToSK e n steps =
    case lowerToSKAppProbes (compileOpt e) n of
        Refl -> lowerToSKProbe (appProbesC (compileOpt e) n) (lamProbeToMhs e n steps)
