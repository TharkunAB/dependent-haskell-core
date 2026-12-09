{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Operational semantics, Takahashi confluence, and head-reduction
standardization for the unified 20-combinator MicroHs calculus ('CombTerm').

Because none of the 20 combinator rules introduces a new combinator or binds
variables, one orthogonal parallel-reduction proof ('combConfluentR') and one
erased-endpoint standardization proof ('combStandardize') serve the full
MicroHs basis and every intermediate basis in the CakeML-style lowering stack.

See Note [Uniform combinator confluence and standardization].
-}
module Data.Combinator.Confluence.Dependent (
    -- * Full combinator reduction and convertible closure
    CombStep (..),
    CombStepsTo,
    CombJoin,
    CombConv (..),
    combStepTarget,
    combStepsAppL,
    combStepsAppR,
    combStepsApp,
    combStepsAppSpine,
    combStepPsubst,
    combStepsPsubst,
    combConvRefl,
    combConvSym,
    combConvTrans,
    combStarToConv,
    combJoinToConv,
    combConvAppL,
    combConvAppR,
    combConvApp,
    combConvAppSpine,
    combConvPsubst,
    combStepProbe,

    -- * Deterministic head reduction
    CombHeadStep (..),
    CombHeadStepsTo,
    CombHeadStepsPos (..),
    CombHeadStepsLe (..),
    SomeHeadLe (..),
    chStepAppSpine,
    chStepsAppL,
    chStepsAppSpine,
    chPosAppL,
    chPosAppSpine,
    chPosToStar,
    combHeadStepToComb,
    combHeadStepsToComb,
    combHeadStepProbe,
    combHeadStepUnique,
    hlWeaken,
    combHeadStepsToLe,
    combHeadLeToSteps,
    detHeadStepLe,
    detHeadStarLe,
    detHeadPosLe,
    HeadNF,
    detHeadNFUnique,

    -- * Takahashi parallel reduction and confluence
    ParComb (..),
    parCombTarget,
    combStepToPar,
    parCombToStar,
    parCombDev,
    parCombTriangle,
    combConfluentR,
    combJoinTrans,
    combChurchRosser,
    combJoinToProbe,
    combJoinProbesEq,
    combConvToProbe,
    combNFUnique,

    -- * Standardization from full reduction to deterministic head reduction
    SpineRev (..),
    ExposeResult (..),
    PostponeResult (..),
    parCombExpose,
    postponeParHead,
    parCombExposeProbe,
    parCombHeadPrepend,
    combStandardize,
) where

import Data.Combinator.Dependent (
    CombOp (..),
    CombTerm (..),
    appSpine (..),
    appSpineRev (..),
    devComb (..),
    psubstComb (..),
 )
import Data.Decision (Not, absurd)
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (
    ConfluentR,
    Join (..),
    Star (..),
    StepTarget,
    joinRefl,
    joinStepL,
    joinTransR,
    sandwichedConfluentR,
    starSingle,
    starTrans,
    triangleToConfluentR,
 )
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)

{- Note [Uniform combinator confluence and standardization]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
All 20 MicroHs combinator rules are left-linear, binder-free, and pairwise
orthogonal (distinct 'CombOp' heads, unique arities 1..5):

  * Confluence ('combConfluentR'): Takahashi's complete development ('devComb')
    satisfies the triangle property 'parCombTriangle' with structural recursion
    on the retained source term, yielding 'ConfluentR CombStep' via
    @dependent-math@'s 'triangleToConfluentR' and 'sandwichedConfluentR'.
  * Convertible closure ('CombConv'): storing the retained midpoint on each
    step lets 'combChurchRosser' join any zig-zag via 'joinTransR' without
    requiring a 'StepSource' callback (which does not exist for erasing rules
    such as @K@).
  * Standardization ('combStandardize'): because combinator terms have no
    binders or substitution, 'parCombExpose' exposes any spine head in
    'CombHeadStepsTo' by structural induction on 'ParComb', and
    'postponeParHead' postpones 'ParComb' past 'CombHeadStep' by lexicographic
    induction on @(CombHeadStep, ParComb)@, yielding
    @Star CombStep a (CProbe i) -> CombHeadStepsTo a (CProbe i)@ with zero
    marked terms or arithmetic weights.
-}

--------------------------------------------------------------------------------
-- Part 1: Full combinator reduction and convertible closure
--------------------------------------------------------------------------------

-- | Single-step full reduction over the 20 MicroHs combinators (with both congruences).
type CombStep :: CombTerm -> CombTerm -> Type
data CombStep a b where
    CStepI :: CombStep (CApp (CComb CI) x) x
    CStepY :: CombStep (CApp (CComb CY) f) (CApp f (CApp (CComb CY) f))
    CStepK :: CombStep (CApp (CApp (CComb CK) x) y) x
    CStepA :: CombStep (CApp (CApp (CComb CA) x) y) y
    CStepU :: CombStep (CApp (CApp (CComb CU) x) y) (CApp y x)
    CStepS :: CombStep (CApp (CApp (CApp (CComb CS) x) y) z) (CApp (CApp x z) (CApp y z))
    CStepB :: CombStep (CApp (CApp (CApp (CComb CB) x) y) z) (CApp x (CApp y z))
    CStepC :: CombStep (CApp (CApp (CApp (CComb CC) x) y) z) (CApp (CApp x z) y)
    CStepZ :: CombStep (CApp (CApp (CApp (CComb CZ) x) y) z) (CApp x y)
    CStepP :: CombStep (CApp (CApp (CApp (CComb CP) x) y) z) (CApp (CApp z x) y)
    CStepR :: CombStep (CApp (CApp (CApp (CComb CR) x) y) z) (CApp (CApp y z) x)
    CStepJ :: CombStep (CApp (CApp (CApp (CComb CJ) x) y) z) (CApp z x)
    CStepK2 :: CombStep (CApp (CApp (CApp (CComb CK2) x) y) z) x
    CStepS' :: CombStep (CApp (CApp (CApp (CApp (CComb CS') k) f) g) x) (CApp (CApp k (CApp f x)) (CApp g x))
    CStepB' :: CombStep (CApp (CApp (CApp (CApp (CComb CB') k) f) g) x) (CApp (CApp k f) (CApp g x))
    CStepC' :: CombStep (CApp (CApp (CApp (CApp (CComb CC') k) f) g) x) (CApp (CApp k (CApp f x)) g)
    CStepC'B :: CombStep (CApp (CApp (CApp (CApp (CComb CC'B) k) f) g) x) (CApp (CApp k g) (CApp f x))
    CStepO :: CombStep (CApp (CApp (CApp (CApp (CComb CO) x) y) z) w) (CApp (CApp w x) y)
    CStepK3 :: CombStep (CApp (CApp (CApp (CApp (CComb CK3) x) y) z) w) x
    CStepK4 :: CombStep (CApp (CApp (CApp (CApp (CApp (CComb CK4) x) y) z) w) v) x
    CAppL :: CombStep f f' -> CombStep (CApp f a) (CApp f' a)
    CAppR :: CombStep a a' -> CombStep (CApp f a) (CApp f a')

-- | Multi-step full combinator reduction.
type CombStepsTo = Star CombStep

-- | Joinability under full combinator reduction.
type CombJoin = Join CombStep

-- | Convertible closure of 'CombStep' carrying retained intermediate terms for Church-Rosser.
type CombConv :: CombTerm -> CombTerm -> Type
data CombConv a b where
    CCRefl :: CombConv a a
    CCFwd :: foreach (y :: CombTerm) -> CombStep a y -> CombConv y b -> CombConv a b
    CCBwd :: foreach (y :: CombTerm) -> CombStep y a -> CombConv y b -> CombConv a b

-- | Recover the retained right endpoint of a 'CombStep'.
combStepTarget :: StepTarget CombStep
combStepTarget a st = case st of
    CStepI -> case a of CApp _ x -> Reveal x Refl
    CStepY -> case a of CApp _ f -> Reveal (CApp f (CApp (CComb CY) f)) Refl
    CStepK -> case a of CApp f _ -> case f of CApp _ x -> Reveal x Refl
    CStepA -> case a of CApp _ y -> Reveal y Refl
    CStepU -> case a of CApp f y -> case f of CApp _ x -> Reveal (CApp y x) Refl
    CStepS -> case a of CApp f z -> case f of CApp f2 y -> case f2 of CApp _ x -> Reveal (CApp (CApp x z) (CApp y z)) Refl
    CStepB -> case a of CApp f z -> case f of CApp f2 y -> case f2 of CApp _ x -> Reveal (CApp x (CApp y z)) Refl
    CStepC -> case a of CApp f z -> case f of CApp f2 y -> case f2 of CApp _ x -> Reveal (CApp (CApp x z) y) Refl
    CStepZ -> case a of CApp f _ -> case f of CApp f2 y -> case f2 of CApp _ x -> Reveal (CApp x y) Refl
    CStepP -> case a of CApp f z -> case f of CApp f2 y -> case f2 of CApp _ x -> Reveal (CApp (CApp z x) y) Refl
    CStepR -> case a of CApp f z -> case f of CApp f2 y -> case f2 of CApp _ x -> Reveal (CApp (CApp y z) x) Refl
    CStepJ -> case a of CApp f z -> case f of CApp f2 _ -> case f2 of CApp _ x -> Reveal (CApp z x) Refl
    CStepK2 -> case a of CApp f _ -> case f of CApp f2 _ -> case f2 of CApp _ x -> Reveal x Refl
    CStepS' -> case a of
        CApp f0 x -> case f0 of
            CApp f1 g -> case f1 of
                CApp f2 f -> case f2 of CApp _ k -> Reveal (CApp (CApp k (CApp f x)) (CApp g x)) Refl
    CStepB' -> case a of
        CApp f0 x -> case f0 of
            CApp f1 g -> case f1 of
                CApp f2 f -> case f2 of CApp _ k -> Reveal (CApp (CApp k f) (CApp g x)) Refl
    CStepC' -> case a of
        CApp f0 x -> case f0 of
            CApp f1 g -> case f1 of
                CApp f2 f -> case f2 of CApp _ k -> Reveal (CApp (CApp k (CApp f x)) g) Refl
    CStepC'B -> case a of
        CApp f0 x -> case f0 of
            CApp f1 g -> case f1 of
                CApp f2 f -> case f2 of CApp _ k -> Reveal (CApp (CApp k g) (CApp f x)) Refl
    CStepO -> case a of
        CApp f0 w -> case f0 of
            CApp f1 _ -> case f1 of
                CApp f2 y -> case f2 of CApp _ x -> Reveal (CApp (CApp w x) y) Refl
    CStepK3 -> case a of
        CApp f0 _ -> case f0 of
            CApp f1 _ -> case f1 of
                CApp f2 _ -> case f2 of CApp _ x -> Reveal x Refl
    CStepK4 -> case a of
        CApp f0 _ -> case f0 of
            CApp f1 _ -> case f1 of
                CApp f2 _ -> case f2 of
                    CApp f3 _ -> case f3 of CApp _ x -> Reveal x Refl
    CAppL sf -> case a of
        CApp f arg -> case combStepTarget f sf of
            Reveal f' Refl -> Reveal (CApp f' arg) Refl
    CAppR sa -> case a of
        CApp f arg -> case combStepTarget arg sa of
            Reveal arg' Refl -> Reveal (CApp f arg') Refl

-- | Lift 'CombStepsTo' into the left child of 'CApp'.
combStepsAppL :: CombStepsTo f f' -> CombStepsTo (CApp f a) (CApp f' a)
combStepsAppL StarRefl = StarRefl
combStepsAppL (StarStep st rest) = StarStep (CAppL st) (combStepsAppL rest)

-- | Lift 'CombStepsTo' into the right child of 'CApp'.
combStepsAppR :: CombStepsTo a a' -> CombStepsTo (CApp f a) (CApp f a')
combStepsAppR StarRefl = StarRefl
combStepsAppR (StarStep st rest) = StarStep (CAppR st) (combStepsAppR rest)

-- | Congruence of 'CombStepsTo' for binary 'CApp'.
combStepsApp :: CombStepsTo f f' -> CombStepsTo a a' -> CombStepsTo (CApp f a) (CApp f' a')
combStepsApp sf sa = starTrans (combStepsAppL sf) (combStepsAppR sa)

-- | Lift 'CombStepsTo' under an application spine.
combStepsAppSpine ::
    forall f f'.
    foreach (as :: List CombTerm) ->
    CombStepsTo f f' ->
    CombStepsTo (appSpine f as) (appSpine f' as)
combStepsAppSpine [] sf = sf
combStepsAppSpine (a : as) sf = combStepsAppSpine as (combStepsAppL sf :: CombStepsTo (CApp f a) (CApp f' a))

-- | Parallel substitution preserves 'CombStep'.
combStepPsubst :: foreach (cs :: List CombTerm) -> CombStep a b -> CombStep (psubstComb cs a) (psubstComb cs b)
combStepPsubst _ CStepI = CStepI
combStepPsubst _ CStepY = CStepY
combStepPsubst _ CStepK = CStepK
combStepPsubst _ CStepA = CStepA
combStepPsubst _ CStepU = CStepU
combStepPsubst _ CStepS = CStepS
combStepPsubst _ CStepB = CStepB
combStepPsubst _ CStepC = CStepC
combStepPsubst _ CStepZ = CStepZ
combStepPsubst _ CStepP = CStepP
combStepPsubst _ CStepR = CStepR
combStepPsubst _ CStepJ = CStepJ
combStepPsubst _ CStepK2 = CStepK2
combStepPsubst _ CStepS' = CStepS'
combStepPsubst _ CStepB' = CStepB'
combStepPsubst _ CStepC' = CStepC'
combStepPsubst _ CStepC'B = CStepC'B
combStepPsubst _ CStepO = CStepO
combStepPsubst _ CStepK3 = CStepK3
combStepPsubst _ CStepK4 = CStepK4
combStepPsubst cs (CAppL st) = CAppL (combStepPsubst cs st)
combStepPsubst cs (CAppR st) = CAppR (combStepPsubst cs st)

-- | Parallel substitution preserves 'CombStepsTo'.
combStepsPsubst :: foreach (cs :: List CombTerm) -> CombStepsTo a b -> CombStepsTo (psubstComb cs a) (psubstComb cs b)
combStepsPsubst _ StarRefl = StarRefl
combStepsPsubst cs (StarStep st rest) = StarStep (combStepPsubst cs st) (combStepsPsubst cs rest)

-- | Reflexivity of 'CombConv'.
combConvRefl :: CombConv a a
combConvRefl = CCRefl

-- | Transitivity of 'CombConv'.
combConvTrans :: CombConv a b -> CombConv b c -> CombConv a c
combConvTrans CCRefl bc = bc
combConvTrans (CCFwd y st rest) bc = CCFwd y st (combConvTrans rest bc)
combConvTrans (CCBwd y st rest) bc = CCBwd y st (combConvTrans rest bc)

-- | Symmetry of 'CombConv' (needs the retained left endpoint).
combConvSym :: foreach (a :: CombTerm) -> CombConv a b -> CombConv b a
combConvSym _ CCRefl = CCRefl
combConvSym a (CCFwd y st rest) = combConvTrans (combConvSym y rest) (CCBwd a st CCRefl)
combConvSym a (CCBwd y st rest) = combConvTrans (combConvSym y rest) (CCFwd a st CCRefl)

-- | Embed 'CombStepsTo' into 'CombConv'.
combStarToConv :: foreach (a :: CombTerm) -> CombStepsTo a b -> CombConv a b
combStarToConv _ StarRefl = CCRefl
combStarToConv a (StarStep st rest) = case combStepTarget a st of
    Reveal y Refl -> CCFwd y st (combStarToConv y rest)

-- | Embed 'CombJoin' into 'CombConv'.
combJoinToConv :: foreach (a :: CombTerm) (b :: CombTerm) -> CombJoin a b -> CombConv a b
combJoinToConv a b (MkJoin aw bw) = combConvTrans (combStarToConv a aw) (combConvSym b (combStarToConv b bw))

-- | Left congruence of 'CombConv'.
combConvAppL :: foreach (arg :: CombTerm) -> CombConv f f' -> CombConv (CApp f arg) (CApp f' arg)
combConvAppL _ CCRefl = CCRefl
combConvAppL arg (CCFwd y st rest) = CCFwd (CApp y arg) (CAppL st) (combConvAppL arg rest)
combConvAppL arg (CCBwd y st rest) = CCBwd (CApp y arg) (CAppL st) (combConvAppL arg rest)

-- | Right congruence of 'CombConv'.
combConvAppR :: foreach (f :: CombTerm) -> CombConv a a' -> CombConv (CApp f a) (CApp f a')
combConvAppR _ CCRefl = CCRefl
combConvAppR f (CCFwd y st rest) = CCFwd (CApp f y) (CAppR st) (combConvAppR f rest)
combConvAppR f (CCBwd y st rest) = CCBwd (CApp f y) (CAppR st) (combConvAppR f rest)

-- | Binary congruence of 'CombConv'.
combConvApp ::
    foreach (f' :: CombTerm) (a :: CombTerm) ->
    CombConv f f' ->
    CombConv a a' ->
    CombConv (CApp f a) (CApp f' a')
combConvApp f' a cf ca = combConvTrans (combConvAppL a cf) (combConvAppR f' ca)

-- | Lift 'CombConv' under an application spine.
combConvAppSpine ::
    forall f f'.
    foreach (as :: List CombTerm) ->
    CombConv f f' ->
    CombConv (appSpine f as) (appSpine f' as)
combConvAppSpine [] cf = cf
combConvAppSpine (a : as) cf = combConvAppSpine as (combConvAppL a cf :: CombConv (CApp f a) (CApp f' a))

-- | Parallel substitution preserves 'CombConv'.
combConvPsubst :: foreach (cs :: List CombTerm) -> CombConv a b -> CombConv (psubstComb cs a) (psubstComb cs b)
combConvPsubst _ CCRefl = CCRefl
combConvPsubst cs (CCFwd y st rest) = CCFwd (psubstComb cs y) (combStepPsubst cs st) (combConvPsubst cs rest)
combConvPsubst cs (CCBwd y st rest) = CCBwd (psubstComb cs y) (combStepPsubst cs st) (combConvPsubst cs rest)

-- | Observation probes are normal forms under 'CombStep'.
combStepProbe :: CombStep (CProbe i) b -> r
combStepProbe st = case st of {}

--------------------------------------------------------------------------------
-- Part 2: Deterministic head reduction
--------------------------------------------------------------------------------

-- | Deterministic call-by-name head reduction on 'CombTerm' (left congruence only).
type CombHeadStep :: CombTerm -> CombTerm -> Type
data CombHeadStep a b where
    CHI :: CombHeadStep (CApp (CComb CI) x) x
    CHY :: CombHeadStep (CApp (CComb CY) f) (CApp f (CApp (CComb CY) f))
    CHK :: CombHeadStep (CApp (CApp (CComb CK) x) y) x
    CHA :: CombHeadStep (CApp (CApp (CComb CA) x) y) y
    CHU :: CombHeadStep (CApp (CApp (CComb CU) x) y) (CApp y x)
    CHS :: CombHeadStep (CApp (CApp (CApp (CComb CS) x) y) z) (CApp (CApp x z) (CApp y z))
    CHB :: CombHeadStep (CApp (CApp (CApp (CComb CB) x) y) z) (CApp x (CApp y z))
    CHC :: CombHeadStep (CApp (CApp (CApp (CComb CC) x) y) z) (CApp (CApp x z) y)
    CHZ :: CombHeadStep (CApp (CApp (CApp (CComb CZ) x) y) z) (CApp x y)
    CHP :: CombHeadStep (CApp (CApp (CApp (CComb CP) x) y) z) (CApp (CApp z x) y)
    CHR :: CombHeadStep (CApp (CApp (CApp (CComb CR) x) y) z) (CApp (CApp y z) x)
    CHJ :: CombHeadStep (CApp (CApp (CApp (CComb CJ) x) y) z) (CApp z x)
    CHK2 :: CombHeadStep (CApp (CApp (CApp (CComb CK2) x) y) z) x
    CHS' :: CombHeadStep (CApp (CApp (CApp (CApp (CComb CS') k) f) g) x) (CApp (CApp k (CApp f x)) (CApp g x))
    CHB' :: CombHeadStep (CApp (CApp (CApp (CApp (CComb CB') k) f) g) x) (CApp (CApp k f) (CApp g x))
    CHC' :: CombHeadStep (CApp (CApp (CApp (CApp (CComb CC') k) f) g) x) (CApp (CApp k (CApp f x)) g)
    CHC'B :: CombHeadStep (CApp (CApp (CApp (CApp (CComb CC'B) k) f) g) x) (CApp (CApp k g) (CApp f x))
    CHO :: CombHeadStep (CApp (CApp (CApp (CApp (CComb CO) x) y) z) w) (CApp (CApp w x) y)
    CHK3 :: CombHeadStep (CApp (CApp (CApp (CApp (CComb CK3) x) y) z) w) x
    CHK4 :: CombHeadStep (CApp (CApp (CApp (CApp (CApp (CComb CK4) x) y) z) w) v) x
    CHAppL :: CombHeadStep f f' -> CombHeadStep (CApp f a) (CApp f' a)

-- | Multi-step deterministic head reduction.
type CombHeadStepsTo = Star CombHeadStep

-- | Non-empty (at least one step) deterministic head reduction.
type CombHeadStepsPos :: CombTerm -> CombTerm -> Type
data CombHeadStepsPos a b where
    PosHead :: CombHeadStep a mid -> CombHeadStepsTo mid b -> CombHeadStepsPos a b

-- | Bounded-length (at most @n@ steps) deterministic head reduction.
type CombHeadStepsLe :: Nat -> CombTerm -> CombTerm -> Type
data CombHeadStepsLe n a b where
    HLRefl :: CombHeadStepsLe n a a
    HLStep :: CombHeadStep a mid -> CombHeadStepsLe n mid b -> CombHeadStepsLe (Succ n) a b

-- | Lift a single 'CombHeadStep' under a left-associated spine.
chStepAppSpine ::
    forall f f'.
    foreach (as :: List CombTerm) ->
    CombHeadStep f f' ->
    CombHeadStep (appSpine f as) (appSpine f' as)
chStepAppSpine [] h = h
chStepAppSpine (a : as) h = chStepAppSpine as (CHAppL h :: CombHeadStep (CApp f a) (CApp f' a))

-- | Lift 'CombHeadStepsTo' into left application position.
chStepsAppL :: CombHeadStepsTo f f' -> CombHeadStepsTo (CApp f a) (CApp f' a)
chStepsAppL StarRefl = StarRefl
chStepsAppL (StarStep h rest) = StarStep (CHAppL h) (chStepsAppL rest)

-- | Lift 'CombHeadStepsTo' under a left-associated spine.
chStepsAppSpine ::
    forall f f'.
    foreach (as :: List CombTerm) ->
    CombHeadStepsTo f f' ->
    CombHeadStepsTo (appSpine f as) (appSpine f' as)
chStepsAppSpine [] hs = hs
chStepsAppSpine (a : as) hs = chStepsAppSpine as (chStepsAppL hs :: CombHeadStepsTo (CApp f a) (CApp f' a))

-- | Lift non-empty 'CombHeadStepsPos' into left application position.
chPosAppL :: CombHeadStepsPos f f' -> CombHeadStepsPos (CApp f a) (CApp f' a)
chPosAppL (PosHead h rest) = PosHead (CHAppL h) (chStepsAppL rest)

-- | Lift non-empty 'CombHeadStepsPos' under a left-associated spine.
chPosAppSpine ::
    forall f f'.
    foreach (as :: List CombTerm) ->
    CombHeadStepsPos f f' ->
    CombHeadStepsPos (appSpine f as) (appSpine f' as)
chPosAppSpine [] hp = hp
chPosAppSpine (a : as) hp = chPosAppSpine as (chPosAppL hp :: CombHeadStepsPos (CApp f a) (CApp f' a))

-- | Forget the non-emptiness witness on 'CombHeadStepsPos'.
chPosToStar :: CombHeadStepsPos a b -> CombHeadStepsTo a b
chPosToStar (PosHead h rest) = StarStep h rest

-- | Every head step is a valid full 'CombStep'.
combHeadStepToComb :: CombHeadStep a b -> CombStep a b
combHeadStepToComb CHI = CStepI
combHeadStepToComb CHY = CStepY
combHeadStepToComb CHK = CStepK
combHeadStepToComb CHA = CStepA
combHeadStepToComb CHU = CStepU
combHeadStepToComb CHS = CStepS
combHeadStepToComb CHB = CStepB
combHeadStepToComb CHC = CStepC
combHeadStepToComb CHZ = CStepZ
combHeadStepToComb CHP = CStepP
combHeadStepToComb CHR = CStepR
combHeadStepToComb CHJ = CStepJ
combHeadStepToComb CHK2 = CStepK2
combHeadStepToComb CHS' = CStepS'
combHeadStepToComb CHB' = CStepB'
combHeadStepToComb CHC' = CStepC'
combHeadStepToComb CHC'B = CStepC'B
combHeadStepToComb CHO = CStepO
combHeadStepToComb CHK3 = CStepK3
combHeadStepToComb CHK4 = CStepK4
combHeadStepToComb (CHAppL h) = CAppL (combHeadStepToComb h)

-- | Every multi-step head reduction embeds into 'CombStepsTo'.
combHeadStepsToComb :: CombHeadStepsTo a b -> CombStepsTo a b
combHeadStepsToComb StarRefl = StarRefl
combHeadStepsToComb (StarStep h rest) = StarStep (combHeadStepToComb h) (combHeadStepsToComb rest)

-- | Observation probes cannot take a head step.
combHeadStepProbe :: CombHeadStep (CProbe i) b -> r
combHeadStepProbe h = case h of {}

noHeadComb :: CombHeadStep (CComb op) b -> r
noHeadComb h = case h of {}

-- | Determinism of 'CombHeadStep': every term has at most one head redex.
combHeadStepUnique :: CombHeadStep a b -> CombHeadStep a c -> b :~: c
combHeadStepUnique CHI h2 = case h2 of
    CHI -> Refl
    CHAppL hf -> noHeadComb hf
combHeadStepUnique CHY h2 = case h2 of
    CHY -> Refl
    CHAppL hf -> noHeadComb hf
combHeadStepUnique CHK h2 = case h2 of
    CHK -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> noHeadComb hf2
combHeadStepUnique CHA h2 = case h2 of
    CHA -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> noHeadComb hf2
combHeadStepUnique CHU h2 = case h2 of
    CHU -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> noHeadComb hf2
combHeadStepUnique CHS h2 = case h2 of
    CHS -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> noHeadComb hf3
combHeadStepUnique CHB h2 = case h2 of
    CHB -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> noHeadComb hf3
combHeadStepUnique CHC h2 = case h2 of
    CHC -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> noHeadComb hf3
combHeadStepUnique CHZ h2 = case h2 of
    CHZ -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> noHeadComb hf3
combHeadStepUnique CHP h2 = case h2 of
    CHP -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> noHeadComb hf3
combHeadStepUnique CHR h2 = case h2 of
    CHR -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> noHeadComb hf3
combHeadStepUnique CHJ h2 = case h2 of
    CHJ -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> noHeadComb hf3
combHeadStepUnique CHK2 h2 = case h2 of
    CHK2 -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> noHeadComb hf3
combHeadStepUnique CHS' h2 = case h2 of
    CHS' -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> case hf3 of CHAppL hf4 -> noHeadComb hf4
combHeadStepUnique CHB' h2 = case h2 of
    CHB' -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> case hf3 of CHAppL hf4 -> noHeadComb hf4
combHeadStepUnique CHC' h2 = case h2 of
    CHC' -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> case hf3 of CHAppL hf4 -> noHeadComb hf4
combHeadStepUnique CHC'B h2 = case h2 of
    CHC'B -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> case hf3 of CHAppL hf4 -> noHeadComb hf4
combHeadStepUnique CHO h2 = case h2 of
    CHO -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> case hf3 of CHAppL hf4 -> noHeadComb hf4
combHeadStepUnique CHK3 h2 = case h2 of
    CHK3 -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> case hf3 of CHAppL hf4 -> noHeadComb hf4
combHeadStepUnique CHK4 h2 = case h2 of
    CHK4 -> Refl
    CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> case hf3 of CHAppL hf4 -> case hf4 of CHAppL hf5 -> noHeadComb hf5
combHeadStepUnique (CHAppL hf1) h2 = case h2 of
    CHAppL hf2 -> case combHeadStepUnique hf1 hf2 of Refl -> Refl
    CHI -> noHeadComb hf1
    CHY -> noHeadComb hf1
    CHK -> case hf1 of CHAppL hf -> noHeadComb hf
    CHA -> case hf1 of CHAppL hf -> noHeadComb hf
    CHU -> case hf1 of CHAppL hf -> noHeadComb hf
    CHS -> case hf1 of CHAppL hf -> case hf of CHAppL hf' -> noHeadComb hf'
    CHB -> case hf1 of CHAppL hf -> case hf of CHAppL hf' -> noHeadComb hf'
    CHC -> case hf1 of CHAppL hf -> case hf of CHAppL hf' -> noHeadComb hf'
    CHZ -> case hf1 of CHAppL hf -> case hf of CHAppL hf' -> noHeadComb hf'
    CHP -> case hf1 of CHAppL hf -> case hf of CHAppL hf' -> noHeadComb hf'
    CHR -> case hf1 of CHAppL hf -> case hf of CHAppL hf' -> noHeadComb hf'
    CHJ -> case hf1 of CHAppL hf -> case hf of CHAppL hf' -> noHeadComb hf'
    CHK2 -> case hf1 of CHAppL hf -> case hf of CHAppL hf' -> noHeadComb hf'
    CHS' -> case hf1 of CHAppL hf -> case hf of CHAppL hf' -> case hf' of CHAppL hf'' -> noHeadComb hf''
    CHB' -> case hf1 of CHAppL hf -> case hf of CHAppL hf' -> case hf' of CHAppL hf'' -> noHeadComb hf''
    CHC' -> case hf1 of CHAppL hf -> case hf of CHAppL hf' -> case hf' of CHAppL hf'' -> noHeadComb hf''
    CHC'B -> case hf1 of CHAppL hf -> case hf of CHAppL hf' -> case hf' of CHAppL hf'' -> noHeadComb hf''
    CHO -> case hf1 of CHAppL hf -> case hf of CHAppL hf' -> case hf' of CHAppL hf'' -> noHeadComb hf''
    CHK3 -> case hf1 of CHAppL hf -> case hf of CHAppL hf' -> case hf' of CHAppL hf'' -> noHeadComb hf''
    CHK4 -> case hf1 of CHAppL hf -> case hf of CHAppL hf' -> case hf' of CHAppL hf'' -> case hf'' of CHAppL hf''' -> noHeadComb hf'''

-- | Weakening the step bound of 'CombHeadStepsLe'.
hlWeaken :: CombHeadStepsLe n a b -> CombHeadStepsLe (Succ n) a b
hlWeaken HLRefl = HLRefl
hlWeaken (HLStep h rest) = HLStep h (hlWeaken rest)

-- | Existential wrapper pairing a bounded head trace with its retained step bound.
data SomeHeadLe a b where
    MkSomeHeadLe :: foreach (n :: Nat) -> CombHeadStepsLe n a b -> SomeHeadLe a b

-- | Convert an unbounded 'CombHeadStepsTo' trace into a bounded 'CombHeadStepsLe' trace.
combHeadStepsToLe :: CombHeadStepsTo a b -> SomeHeadLe a b
combHeadStepsToLe StarRefl = MkSomeHeadLe Zero HLRefl
combHeadStepsToLe (StarStep h rest) = case combHeadStepsToLe rest of
    MkSomeHeadLe n le -> MkSomeHeadLe (Succ n) (HLStep h le)

-- | Forget the bound on 'CombHeadStepsLe'.
combHeadLeToSteps :: CombHeadStepsLe n a b -> CombHeadStepsTo a b
combHeadLeToSteps HLRefl = StarRefl
combHeadLeToSteps (HLStep h rest) = StarStep h (combHeadLeToSteps rest)

-- | Strip one deterministic head step from a bounded trace ending at a probe.
detHeadStepLe :: CombHeadStep a b -> CombHeadStepsLe (Succ n) a (CProbe i) -> CombHeadStepsLe n b (CProbe i)
detHeadStepLe h HLRefl = combHeadStepProbe h
detHeadStepLe h (HLStep h' rest) = case combHeadStepUnique h h' of Refl -> rest

-- | Strip a deterministic head trace from a bounded trace ending at a probe.
detHeadStarLe :: CombHeadStepsTo a b -> CombHeadStepsLe n a (CProbe i) -> CombHeadStepsLe n b (CProbe i)
detHeadStarLe StarRefl steps = steps
detHeadStarLe (StarStep h more) HLRefl = combHeadStepProbe h
detHeadStarLe (StarStep h more) (HLStep h' rest) = case combHeadStepUnique h h' of
    Refl -> hlWeaken (detHeadStarLe more rest)

-- | Strip a non-empty deterministic head trace, strictly decreasing the fuel bound.
detHeadPosLe :: CombHeadStepsPos a b -> CombHeadStepsLe (Succ n) a (CProbe i) -> CombHeadStepsLe n b (CProbe i)
detHeadPosLe (PosHead h more) HLRefl = combHeadStepProbe h
detHeadPosLe (PosHead h more) (HLStep h' rest) = case combHeadStepUnique h h' of
    Refl -> detHeadStarLe more rest

-- | Head normal form: no outgoing 'CombHeadStep'.
type HeadNF a = forall b. Not (CombHeadStep a b)

-- | Under deterministic head reduction, two head normal forms reached from the same term are equal.
detHeadNFUnique :: CombHeadStepsTo a b -> CombHeadStepsTo a c -> HeadNF b -> HeadNF c -> b :~: c
detHeadNFUnique StarRefl StarRefl _ _ = Refl
detHeadNFUnique StarRefl (StarStep h _) nfB _ = absurd (nfB h)
detHeadNFUnique (StarStep h _) StarRefl _ nfC = absurd (nfC h)
detHeadNFUnique (StarStep h1 rest1) (StarStep h2 rest2) nfB nfC =
    case combHeadStepUnique h1 h2 of
        Refl -> detHeadNFUnique rest1 rest2 nfB nfC

--------------------------------------------------------------------------------
-- Part 3: Takahashi parallel reduction and confluence
--------------------------------------------------------------------------------

-- | Simultaneous parallel reduction over all 20 MicroHs combinators.
type ParComb :: CombTerm -> CombTerm -> Type
data ParComb a b where
    PCRefl :: ParComb a a
    PCApp :: ParComb f f' -> ParComb a a' -> ParComb (CApp f a) (CApp f' a')
    PCI :: ParComb x x' -> ParComb (CApp (CComb CI) x) x'
    PCY :: ParComb f f' -> ParComb (CApp (CComb CY) f) (CApp f' (CApp (CComb CY) f'))
    PCK :: ParComb x x' -> ParComb (CApp (CApp (CComb CK) x) y) x'
    PCA :: ParComb y y' -> ParComb (CApp (CApp (CComb CA) x) y) y'
    PCU :: ParComb x x' -> ParComb y y' -> ParComb (CApp (CApp (CComb CU) x) y) (CApp y' x')
    PCS :: ParComb x x' -> ParComb y y' -> ParComb z z' -> ParComb (CApp (CApp (CApp (CComb CS) x) y) z) (CApp (CApp x' z') (CApp y' z'))
    PCB :: ParComb x x' -> ParComb y y' -> ParComb z z' -> ParComb (CApp (CApp (CApp (CComb CB) x) y) z) (CApp x' (CApp y' z'))
    PCC :: ParComb x x' -> ParComb y y' -> ParComb z z' -> ParComb (CApp (CApp (CApp (CComb CC) x) y) z) (CApp (CApp x' z') y')
    PCZ :: ParComb x x' -> ParComb y y' -> ParComb (CApp (CApp (CApp (CComb CZ) x) y) z) (CApp x' y')
    PCP :: ParComb x x' -> ParComb y y' -> ParComb z z' -> ParComb (CApp (CApp (CApp (CComb CP) x) y) z) (CApp (CApp z' x') y')
    PCR :: ParComb x x' -> ParComb y y' -> ParComb z z' -> ParComb (CApp (CApp (CApp (CComb CR) x) y) z) (CApp (CApp y' z') x')
    PCJ :: ParComb x x' -> ParComb z z' -> ParComb (CApp (CApp (CApp (CComb CJ) x) y) z) (CApp z' x')
    PCK2 :: ParComb x x' -> ParComb (CApp (CApp (CApp (CComb CK2) x) y) z) x'
    PCS' :: ParComb k k' -> ParComb f f' -> ParComb g g' -> ParComb x x' -> ParComb (CApp (CApp (CApp (CApp (CComb CS') k) f) g) x) (CApp (CApp k' (CApp f' x')) (CApp g' x'))
    PCB' :: ParComb k k' -> ParComb f f' -> ParComb g g' -> ParComb x x' -> ParComb (CApp (CApp (CApp (CApp (CComb CB') k) f) g) x) (CApp (CApp k' f') (CApp g' x'))
    PCC' :: ParComb k k' -> ParComb f f' -> ParComb g g' -> ParComb x x' -> ParComb (CApp (CApp (CApp (CApp (CComb CC') k) f) g) x) (CApp (CApp k' (CApp f' x')) g')
    PCC'B :: ParComb k k' -> ParComb f f' -> ParComb g g' -> ParComb x x' -> ParComb (CApp (CApp (CApp (CApp (CComb CC'B) k) f) g) x) (CApp (CApp k' g') (CApp f' x'))
    PCO :: ParComb x x' -> ParComb y y' -> ParComb w w' -> ParComb (CApp (CApp (CApp (CApp (CComb CO) x) y) z) w) (CApp (CApp w' x') y')
    PCK3 :: ParComb x x' -> ParComb (CApp (CApp (CApp (CApp (CComb CK3) x) y) z) w) x'
    PCK4 :: ParComb x x' -> ParComb (CApp (CApp (CApp (CApp (CApp (CComb CK4) x) y) z) w) v) x'

-- | Recover the retained right endpoint of a 'ParComb' derivation.
parCombTarget :: StepTarget ParComb
parCombTarget a p = case p of
    PCRefl -> Reveal a Refl
    PCApp pf pa -> case a of
        CApp f arg -> case parCombTarget f pf of
            Reveal f' Refl -> case parCombTarget arg pa of
                Reveal arg' Refl -> Reveal (CApp f' arg') Refl
    PCI px -> case a of CApp _ x -> parCombTarget x px
    PCY pf -> case a of
        CApp _ f -> case parCombTarget f pf of
            Reveal f' Refl -> Reveal (CApp f' (CApp (CComb CY) f')) Refl
    PCK px -> case a of CApp f _ -> case f of CApp _ x -> parCombTarget x px
    PCA py -> case a of CApp _ y -> parCombTarget y py
    PCU px py -> case a of
        CApp f y -> case f of
            CApp _ x -> case parCombTarget x px of
                Reveal x' Refl -> case parCombTarget y py of
                    Reveal y' Refl -> Reveal (CApp y' x') Refl
    PCS px py pz -> case a of
        CApp f z -> case f of
            CApp f2 y -> case f2 of
                CApp _ x -> case parCombTarget x px of
                    Reveal x' Refl -> case parCombTarget y py of
                        Reveal y' Refl -> case parCombTarget z pz of
                            Reveal z' Refl -> Reveal (CApp (CApp x' z') (CApp y' z')) Refl
    PCB px py pz -> case a of
        CApp f z -> case f of
            CApp f2 y -> case f2 of
                CApp _ x -> case parCombTarget x px of
                    Reveal x' Refl -> case parCombTarget y py of
                        Reveal y' Refl -> case parCombTarget z pz of
                            Reveal z' Refl -> Reveal (CApp x' (CApp y' z')) Refl
    PCC px py pz -> case a of
        CApp f z -> case f of
            CApp f2 y -> case f2 of
                CApp _ x -> case parCombTarget x px of
                    Reveal x' Refl -> case parCombTarget y py of
                        Reveal y' Refl -> case parCombTarget z pz of
                            Reveal z' Refl -> Reveal (CApp (CApp x' z') y') Refl
    PCZ px py -> case a of
        CApp f _ -> case f of
            CApp f2 y -> case f2 of
                CApp _ x -> case parCombTarget x px of
                    Reveal x' Refl -> case parCombTarget y py of
                        Reveal y' Refl -> Reveal (CApp x' y') Refl
    PCP px py pz -> case a of
        CApp f z -> case f of
            CApp f2 y -> case f2 of
                CApp _ x -> case parCombTarget x px of
                    Reveal x' Refl -> case parCombTarget y py of
                        Reveal y' Refl -> case parCombTarget z pz of
                            Reveal z' Refl -> Reveal (CApp (CApp z' x') y') Refl
    PCR px py pz -> case a of
        CApp f z -> case f of
            CApp f2 y -> case f2 of
                CApp _ x -> case parCombTarget x px of
                    Reveal x' Refl -> case parCombTarget y py of
                        Reveal y' Refl -> case parCombTarget z pz of
                            Reveal z' Refl -> Reveal (CApp (CApp y' z') x') Refl
    PCJ px pz -> case a of
        CApp f z -> case f of
            CApp f2 _ -> case f2 of
                CApp _ x -> case parCombTarget x px of
                    Reveal x' Refl -> case parCombTarget z pz of
                        Reveal z' Refl -> Reveal (CApp z' x') Refl
    PCK2 px -> case a of CApp f _ -> case f of CApp f2 _ -> case f2 of CApp _ x -> parCombTarget x px
    PCS' pk pf pg px -> case a of
        CApp f0 x -> case f0 of
            CApp f1 g -> case f1 of
                CApp f2 f -> case f2 of
                    CApp _ k -> case parCombTarget k pk of
                        Reveal k' Refl -> case parCombTarget f pf of
                            Reveal f' Refl -> case parCombTarget g pg of
                                Reveal g' Refl -> case parCombTarget x px of
                                    Reveal x' Refl -> Reveal (CApp (CApp k' (CApp f' x')) (CApp g' x')) Refl
    PCB' pk pf pg px -> case a of
        CApp f0 x -> case f0 of
            CApp f1 g -> case f1 of
                CApp f2 f -> case f2 of
                    CApp _ k -> case parCombTarget k pk of
                        Reveal k' Refl -> case parCombTarget f pf of
                            Reveal f' Refl -> case parCombTarget g pg of
                                Reveal g' Refl -> case parCombTarget x px of
                                    Reveal x' Refl -> Reveal (CApp (CApp k' f') (CApp g' x')) Refl
    PCC' pk pf pg px -> case a of
        CApp f0 x -> case f0 of
            CApp f1 g -> case f1 of
                CApp f2 f -> case f2 of
                    CApp _ k -> case parCombTarget k pk of
                        Reveal k' Refl -> case parCombTarget f pf of
                            Reveal f' Refl -> case parCombTarget g pg of
                                Reveal g' Refl -> case parCombTarget x px of
                                    Reveal x' Refl -> Reveal (CApp (CApp k' (CApp f' x')) g') Refl
    PCC'B pk pf pg px -> case a of
        CApp f0 x -> case f0 of
            CApp f1 g -> case f1 of
                CApp f2 f -> case f2 of
                    CApp _ k -> case parCombTarget k pk of
                        Reveal k' Refl -> case parCombTarget f pf of
                            Reveal f' Refl -> case parCombTarget g pg of
                                Reveal g' Refl -> case parCombTarget x px of
                                    Reveal x' Refl -> Reveal (CApp (CApp k' g') (CApp f' x')) Refl
    PCO px py pw -> case a of
        CApp f0 w -> case f0 of
            CApp f1 _ -> case f1 of
                CApp f2 y -> case f2 of
                    CApp _ x -> case parCombTarget x px of
                        Reveal x' Refl -> case parCombTarget y py of
                            Reveal y' Refl -> case parCombTarget w pw of
                                Reveal w' Refl -> Reveal (CApp (CApp w' x') y') Refl
    PCK3 px -> case a of
        CApp f0 _ -> case f0 of
            CApp f1 _ -> case f1 of
                CApp f2 _ -> case f2 of CApp _ x -> parCombTarget x px
    PCK4 px -> case a of
        CApp f0 _ -> case f0 of
            CApp f1 _ -> case f1 of
                CApp f2 _ -> case f2 of
                    CApp f3 _ -> case f3 of CApp _ x -> parCombTarget x px

-- | Embed a single 'CombStep' into 'ParComb'.
combStepToPar :: CombStep a b -> ParComb a b
combStepToPar CStepI = PCI PCRefl
combStepToPar CStepY = PCY PCRefl
combStepToPar CStepK = PCK PCRefl
combStepToPar CStepA = PCA PCRefl
combStepToPar CStepU = PCU PCRefl PCRefl
combStepToPar CStepS = PCS PCRefl PCRefl PCRefl
combStepToPar CStepB = PCB PCRefl PCRefl PCRefl
combStepToPar CStepC = PCC PCRefl PCRefl PCRefl
combStepToPar CStepZ = PCZ PCRefl PCRefl
combStepToPar CStepP = PCP PCRefl PCRefl PCRefl
combStepToPar CStepR = PCR PCRefl PCRefl PCRefl
combStepToPar CStepJ = PCJ PCRefl PCRefl
combStepToPar CStepK2 = PCK2 PCRefl
combStepToPar CStepS' = PCS' PCRefl PCRefl PCRefl PCRefl
combStepToPar CStepB' = PCB' PCRefl PCRefl PCRefl PCRefl
combStepToPar CStepC' = PCC' PCRefl PCRefl PCRefl PCRefl
combStepToPar CStepC'B = PCC'B PCRefl PCRefl PCRefl PCRefl
combStepToPar CStepO = PCO PCRefl PCRefl PCRefl
combStepToPar CStepK3 = PCK3 PCRefl
combStepToPar CStepK4 = PCK4 PCRefl
combStepToPar (CAppL st) = PCApp (combStepToPar st) PCRefl
combStepToPar (CAppR st) = PCApp PCRefl (combStepToPar st)

-- | Expand a parallel step into a multi-step 'CombStepsTo' derivation.
parCombToStar :: ParComb a b -> CombStepsTo a b
parCombToStar PCRefl = StarRefl
parCombToStar (PCApp pf pa) = combStepsApp (parCombToStar pf) (parCombToStar pa)
parCombToStar (PCI px) = StarStep CStepI (parCombToStar px)
parCombToStar (PCY pf) =
    let sf = parCombToStar pf
     in StarStep CStepY (combStepsApp sf (combStepsAppR sf))
parCombToStar (PCK px) = StarStep CStepK (parCombToStar px)
parCombToStar (PCA py) = StarStep CStepA (parCombToStar py)
parCombToStar (PCU px py) = StarStep CStepU (combStepsApp (parCombToStar py) (parCombToStar px))
parCombToStar (PCS px py pz) =
    let sx = parCombToStar px
        sy = parCombToStar py
        sz = parCombToStar pz
     in StarStep CStepS (combStepsApp (combStepsApp sx sz) (combStepsApp sy sz))
parCombToStar (PCB px py pz) = StarStep CStepB (combStepsApp (parCombToStar px) (combStepsApp (parCombToStar py) (parCombToStar pz)))
parCombToStar (PCC px py pz) = StarStep CStepC (combStepsApp (combStepsApp (parCombToStar px) (parCombToStar pz)) (parCombToStar py))
parCombToStar (PCZ px py) = StarStep CStepZ (combStepsApp (parCombToStar px) (parCombToStar py))
parCombToStar (PCP px py pz) = StarStep CStepP (combStepsApp (combStepsApp (parCombToStar pz) (parCombToStar px)) (parCombToStar py))
parCombToStar (PCR px py pz) = StarStep CStepR (combStepsApp (combStepsApp (parCombToStar py) (parCombToStar pz)) (parCombToStar px))
parCombToStar (PCJ px pz) = StarStep CStepJ (combStepsApp (parCombToStar pz) (parCombToStar px))
parCombToStar (PCK2 px) = StarStep CStepK2 (parCombToStar px)
parCombToStar (PCS' pk pf pg px) =
    let sk = parCombToStar pk
        sf = parCombToStar pf
        sg = parCombToStar pg
        sx = parCombToStar px
     in StarStep CStepS' (combStepsApp (combStepsApp sk (combStepsApp sf sx)) (combStepsApp sg sx))
parCombToStar (PCB' pk pf pg px) =
    StarStep CStepB' (combStepsApp (combStepsApp (parCombToStar pk) (parCombToStar pf)) (combStepsApp (parCombToStar pg) (parCombToStar px)))
parCombToStar (PCC' pk pf pg px) =
    StarStep CStepC' (combStepsApp (combStepsApp (parCombToStar pk) (combStepsApp (parCombToStar pf) (parCombToStar px))) (parCombToStar pg))
parCombToStar (PCC'B pk pf pg px) =
    StarStep CStepC'B (combStepsApp (combStepsApp (parCombToStar pk) (parCombToStar pg)) (combStepsApp (parCombToStar pf) (parCombToStar px)))
parCombToStar (PCO px py pw) =
    StarStep CStepO (combStepsApp (combStepsApp (parCombToStar pw) (parCombToStar px)) (parCombToStar py))
parCombToStar (PCK3 px) = StarStep CStepK3 (parCombToStar px)
parCombToStar (PCK4 px) = StarStep CStepK4 (parCombToStar px)

-- | Every term reduces in one parallel step to its complete development 'devComb'.
parCombDev :: foreach (a :: CombTerm) -> ParComb a (devComb a)
parCombDev (CVar _) = PCRefl
parCombDev (CComb _) = PCRefl
parCombDev (CProbe _) = PCRefl
parCombDev (CApp f arg) = devApp1 f arg

devApp1 :: foreach (f :: CombTerm) (arg :: CombTerm) -> ParComb (CApp f arg) (devComb (CApp f arg))
devApp1 (CComb op) arg = case op of
    CI -> PCI (parCombDev arg)
    CY -> PCY (parCombDev arg)
    CS -> PCApp PCRefl (parCombDev arg)
    CK -> PCApp PCRefl (parCombDev arg)
    CB -> PCApp PCRefl (parCombDev arg)
    CC -> PCApp PCRefl (parCombDev arg)
    CS' -> PCApp PCRefl (parCombDev arg)
    CB' -> PCApp PCRefl (parCombDev arg)
    CC' -> PCApp PCRefl (parCombDev arg)
    CC'B -> PCApp PCRefl (parCombDev arg)
    CA -> PCApp PCRefl (parCombDev arg)
    CU -> PCApp PCRefl (parCombDev arg)
    CZ -> PCApp PCRefl (parCombDev arg)
    CP -> PCApp PCRefl (parCombDev arg)
    CR -> PCApp PCRefl (parCombDev arg)
    CO -> PCApp PCRefl (parCombDev arg)
    CJ -> PCApp PCRefl (parCombDev arg)
    CK2 -> PCApp PCRefl (parCombDev arg)
    CK3 -> PCApp PCRefl (parCombDev arg)
    CK4 -> PCApp PCRefl (parCombDev arg)
devApp1 (CVar _) arg = PCApp PCRefl (parCombDev arg)
devApp1 (CProbe _) arg = PCApp PCRefl (parCombDev arg)
devApp1 f@(CApp f1 a1) arg = devApp2 f f1 a1 arg Refl

devApp2 ::
    foreach (origF :: CombTerm) (f1 :: CombTerm) (a1 :: CombTerm) (arg :: CombTerm) ->
    origF :~: CApp f1 a1 ->
    ParComb (CApp origF arg) (devComb (CApp origF arg))
devApp2 origF (CComb op) a1 arg Refl = case op of
    CK -> PCK (parCombDev a1)
    CA -> PCA (parCombDev arg)
    CU -> PCU (parCombDev a1) (parCombDev arg)
    CI -> PCApp (parCombDev origF) (parCombDev arg)
    CY -> PCApp (parCombDev origF) (parCombDev arg)
    CS -> PCApp (parCombDev origF) (parCombDev arg)
    CB -> PCApp (parCombDev origF) (parCombDev arg)
    CC -> PCApp (parCombDev origF) (parCombDev arg)
    CS' -> PCApp (parCombDev origF) (parCombDev arg)
    CB' -> PCApp (parCombDev origF) (parCombDev arg)
    CC' -> PCApp (parCombDev origF) (parCombDev arg)
    CC'B -> PCApp (parCombDev origF) (parCombDev arg)
    CZ -> PCApp (parCombDev origF) (parCombDev arg)
    CP -> PCApp (parCombDev origF) (parCombDev arg)
    CR -> PCApp (parCombDev origF) (parCombDev arg)
    CO -> PCApp (parCombDev origF) (parCombDev arg)
    CJ -> PCApp (parCombDev origF) (parCombDev arg)
    CK2 -> PCApp (parCombDev origF) (parCombDev arg)
    CK3 -> PCApp (parCombDev origF) (parCombDev arg)
    CK4 -> PCApp (parCombDev origF) (parCombDev arg)
devApp2 origF (CVar _) _ arg Refl = PCApp (parCombDev origF) (parCombDev arg)
devApp2 origF (CProbe _) _ arg Refl = PCApp (parCombDev origF) (parCombDev arg)
devApp2 origF (CApp f2 a2) a1 arg Refl = devApp3 origF f2 a2 a1 arg Refl

devApp3 ::
    foreach (origF :: CombTerm) (f2 :: CombTerm) (a2 :: CombTerm) (a1 :: CombTerm) (arg :: CombTerm) ->
    origF :~: CApp (CApp f2 a2) a1 ->
    ParComb (CApp origF arg) (devComb (CApp origF arg))
devApp3 origF (CComb op) a2 a1 arg Refl = case op of
    CS -> PCS (parCombDev a2) (parCombDev a1) (parCombDev arg)
    CB -> PCB (parCombDev a2) (parCombDev a1) (parCombDev arg)
    CC -> PCC (parCombDev a2) (parCombDev a1) (parCombDev arg)
    CZ -> PCZ (parCombDev a2) (parCombDev a1)
    CP -> PCP (parCombDev a2) (parCombDev a1) (parCombDev arg)
    CR -> PCR (parCombDev a2) (parCombDev a1) (parCombDev arg)
    CJ -> PCJ (parCombDev a2) (parCombDev arg)
    CK2 -> PCK2 (parCombDev a2)
    CI -> PCApp (parCombDev origF) (parCombDev arg)
    CY -> PCApp (parCombDev origF) (parCombDev arg)
    CK -> PCApp (parCombDev origF) (parCombDev arg)
    CA -> PCApp (parCombDev origF) (parCombDev arg)
    CU -> PCApp (parCombDev origF) (parCombDev arg)
    CS' -> PCApp (parCombDev origF) (parCombDev arg)
    CB' -> PCApp (parCombDev origF) (parCombDev arg)
    CC' -> PCApp (parCombDev origF) (parCombDev arg)
    CC'B -> PCApp (parCombDev origF) (parCombDev arg)
    CO -> PCApp (parCombDev origF) (parCombDev arg)
    CK3 -> PCApp (parCombDev origF) (parCombDev arg)
    CK4 -> PCApp (parCombDev origF) (parCombDev arg)
devApp3 origF (CVar _) _ _ arg Refl = PCApp (parCombDev origF) (parCombDev arg)
devApp3 origF (CProbe _) _ _ arg Refl = PCApp (parCombDev origF) (parCombDev arg)
devApp3 origF (CApp f3 a3) a2 a1 arg Refl = devApp4 origF f3 a3 a2 a1 arg Refl

devApp4 ::
    foreach (origF :: CombTerm) (f3 :: CombTerm) (a3 :: CombTerm) (a2 :: CombTerm) (a1 :: CombTerm) (arg :: CombTerm) ->
    origF :~: CApp (CApp (CApp f3 a3) a2) a1 ->
    ParComb (CApp origF arg) (devComb (CApp origF arg))
devApp4 origF (CComb op) a3 a2 a1 arg Refl = case op of
    CS' -> PCS' (parCombDev a3) (parCombDev a2) (parCombDev a1) (parCombDev arg)
    CB' -> PCB' (parCombDev a3) (parCombDev a2) (parCombDev a1) (parCombDev arg)
    CC' -> PCC' (parCombDev a3) (parCombDev a2) (parCombDev a1) (parCombDev arg)
    CC'B -> PCC'B (parCombDev a3) (parCombDev a2) (parCombDev a1) (parCombDev arg)
    CO -> PCO (parCombDev a3) (parCombDev a2) (parCombDev arg)
    CK3 -> PCK3 (parCombDev a3)
    CI -> PCApp (parCombDev origF) (parCombDev arg)
    CY -> PCApp (parCombDev origF) (parCombDev arg)
    CK -> PCApp (parCombDev origF) (parCombDev arg)
    CA -> PCApp (parCombDev origF) (parCombDev arg)
    CU -> PCApp (parCombDev origF) (parCombDev arg)
    CS -> PCApp (parCombDev origF) (parCombDev arg)
    CB -> PCApp (parCombDev origF) (parCombDev arg)
    CC -> PCApp (parCombDev origF) (parCombDev arg)
    CZ -> PCApp (parCombDev origF) (parCombDev arg)
    CP -> PCApp (parCombDev origF) (parCombDev arg)
    CR -> PCApp (parCombDev origF) (parCombDev arg)
    CJ -> PCApp (parCombDev origF) (parCombDev arg)
    CK2 -> PCApp (parCombDev origF) (parCombDev arg)
    CK4 -> PCApp (parCombDev origF) (parCombDev arg)
devApp4 origF (CVar _) _ _ _ arg Refl = PCApp (parCombDev origF) (parCombDev arg)
devApp4 origF (CProbe _) _ _ _ arg Refl = PCApp (parCombDev origF) (parCombDev arg)
devApp4 origF (CApp f4 a4) a3 a2 a1 arg Refl = devApp5 origF f4 a4 a3 a2 a1 arg Refl

devApp5 ::
    foreach (origF :: CombTerm) (f4 :: CombTerm) (a4 :: CombTerm) (a3 :: CombTerm) (a2 :: CombTerm) (a1 :: CombTerm) (arg :: CombTerm) ->
    origF :~: CApp (CApp (CApp (CApp f4 a4) a3) a2) a1 ->
    ParComb (CApp origF arg) (devComb (CApp origF arg))
devApp5 origF (CComb op) a4 _ _ _ arg Refl = case op of
    CK4 -> PCK4 (parCombDev a4)
    CI -> PCApp (parCombDev origF) (parCombDev arg)
    CY -> PCApp (parCombDev origF) (parCombDev arg)
    CK -> PCApp (parCombDev origF) (parCombDev arg)
    CA -> PCApp (parCombDev origF) (parCombDev arg)
    CU -> PCApp (parCombDev origF) (parCombDev arg)
    CS -> PCApp (parCombDev origF) (parCombDev arg)
    CB -> PCApp (parCombDev origF) (parCombDev arg)
    CC -> PCApp (parCombDev origF) (parCombDev arg)
    CZ -> PCApp (parCombDev origF) (parCombDev arg)
    CP -> PCApp (parCombDev origF) (parCombDev arg)
    CR -> PCApp (parCombDev origF) (parCombDev arg)
    CJ -> PCApp (parCombDev origF) (parCombDev arg)
    CK2 -> PCApp (parCombDev origF) (parCombDev arg)
    CS' -> PCApp (parCombDev origF) (parCombDev arg)
    CB' -> PCApp (parCombDev origF) (parCombDev arg)
    CC' -> PCApp (parCombDev origF) (parCombDev arg)
    CC'B -> PCApp (parCombDev origF) (parCombDev arg)
    CO -> PCApp (parCombDev origF) (parCombDev arg)
    CK3 -> PCApp (parCombDev origF) (parCombDev arg)
devApp5 origF (CVar _) _ _ _ _ arg Refl = PCApp (parCombDev origF) (parCombDev arg)
devApp5 origF (CProbe _) _ _ _ _ arg Refl = PCApp (parCombDev origF) (parCombDev arg)
devApp5 origF (CApp _ _) _ _ _ _ arg Refl = PCApp (parCombDev origF) (parCombDev arg)

-- | Takahashi triangle property for 'ParComb' and 'devComb'.
parCombTriangle :: forall {b}. foreach (a :: CombTerm) -> ParComb a b -> ParComb b (devComb a)
parCombTriangle a p = case p of
    PCRefl -> parCombDev a
    PCApp pf pa -> case a of
        CApp f arg -> triApp1 f arg pf pa
    PCI px -> case a of CApp _ x -> parCombTriangle x px
    PCY pf -> case a of
        CApp _ f ->
            let df = parCombTriangle f pf
             in PCApp df (PCApp PCRefl df)
    PCK px -> case a of CApp f _ -> case f of CApp _ x -> parCombTriangle x px
    PCA py -> case a of CApp _ y -> parCombTriangle y py
    PCU px py -> case a of CApp f y -> case f of CApp _ x -> PCApp (parCombTriangle y py) (parCombTriangle x px)
    PCS px py pz -> case a of
        CApp f z -> case f of
            CApp f2 y -> case f2 of
                CApp _ x ->
                    let dx = parCombTriangle x px
                        dy = parCombTriangle y py
                        dz = parCombTriangle z pz
                     in PCApp (PCApp dx dz) (PCApp dy dz)
    PCB px py pz -> case a of
        CApp f z -> case f of
            CApp f2 y -> case f2 of
                CApp _ x -> PCApp (parCombTriangle x px) (PCApp (parCombTriangle y py) (parCombTriangle z pz))
    PCC px py pz -> case a of
        CApp f z -> case f of
            CApp f2 y -> case f2 of
                CApp _ x -> PCApp (PCApp (parCombTriangle x px) (parCombTriangle z pz)) (parCombTriangle y py)
    PCZ px py -> case a of
        CApp f _ -> case f of
            CApp f2 y -> case f2 of
                CApp _ x -> PCApp (parCombTriangle x px) (parCombTriangle y py)
    PCP px py pz -> case a of
        CApp f z -> case f of
            CApp f2 y -> case f2 of
                CApp _ x -> PCApp (PCApp (parCombTriangle z pz) (parCombTriangle x px)) (parCombTriangle y py)
    PCR px py pz -> case a of
        CApp f z -> case f of
            CApp f2 y -> case f2 of
                CApp _ x -> PCApp (PCApp (parCombTriangle y py) (parCombTriangle z pz)) (parCombTriangle x px)
    PCJ px pz -> case a of
        CApp f z -> case f of
            CApp f2 _ -> case f2 of
                CApp _ x -> PCApp (parCombTriangle z pz) (parCombTriangle x px)
    PCK2 px -> case a of CApp f _ -> case f of CApp f2 _ -> case f2 of CApp _ x -> parCombTriangle x px
    PCS' pk pf pg px -> case a of
        CApp f0 x -> case f0 of
            CApp f1 g -> case f1 of
                CApp f2 f -> case f2 of
                    CApp _ k ->
                        let dx = parCombTriangle x px
                         in PCApp (PCApp (parCombTriangle k pk) (PCApp (parCombTriangle f pf) dx)) (PCApp (parCombTriangle g pg) dx)
    PCB' pk pf pg px -> case a of
        CApp f0 x -> case f0 of
            CApp f1 g -> case f1 of
                CApp f2 f -> case f2 of
                    CApp _ k ->
                        PCApp (PCApp (parCombTriangle k pk) (parCombTriangle f pf)) (PCApp (parCombTriangle g pg) (parCombTriangle x px))
    PCC' pk pf pg px -> case a of
        CApp f0 x -> case f0 of
            CApp f1 g -> case f1 of
                CApp f2 f -> case f2 of
                    CApp _ k ->
                        PCApp (PCApp (parCombTriangle k pk) (PCApp (parCombTriangle f pf) (parCombTriangle x px))) (parCombTriangle g pg)
    PCC'B pk pf pg px -> case a of
        CApp f0 x -> case f0 of
            CApp f1 g -> case f1 of
                CApp f2 f -> case f2 of
                    CApp _ k ->
                        PCApp (PCApp (parCombTriangle k pk) (parCombTriangle g pg)) (PCApp (parCombTriangle f pf) (parCombTriangle x px))
    PCO px py pw -> case a of
        CApp f0 w -> case f0 of
            CApp f1 _ -> case f1 of
                CApp f2 y -> case f2 of
                    CApp _ x -> PCApp (PCApp (parCombTriangle w pw) (parCombTriangle x px)) (parCombTriangle y py)
    PCK3 px -> case a of
        CApp f0 _ -> case f0 of
            CApp f1 _ -> case f1 of
                CApp f2 _ -> case f2 of CApp _ x -> parCombTriangle x px
    PCK4 px -> case a of
        CApp f0 _ -> case f0 of
            CApp f1 _ -> case f1 of
                CApp f2 _ -> case f2 of
                    CApp f3 _ -> case f3 of CApp _ x -> parCombTriangle x px

triApp1 ::
    forall {f'} {arg'}.
    foreach (f :: CombTerm) (arg :: CombTerm) ->
    ParComb f f' ->
    ParComb arg arg' ->
    ParComb (CApp f' arg') (devComb (CApp f arg))
triApp1 (CComb op) arg pf pa = case pf of
    PCRefl -> case op of
        CI -> PCI (parCombTriangle arg pa)
        CY -> PCY (parCombTriangle arg pa)
        CS -> PCApp PCRefl (parCombTriangle arg pa)
        CK -> PCApp PCRefl (parCombTriangle arg pa)
        CB -> PCApp PCRefl (parCombTriangle arg pa)
        CC -> PCApp PCRefl (parCombTriangle arg pa)
        CS' -> PCApp PCRefl (parCombTriangle arg pa)
        CB' -> PCApp PCRefl (parCombTriangle arg pa)
        CC' -> PCApp PCRefl (parCombTriangle arg pa)
        CC'B -> PCApp PCRefl (parCombTriangle arg pa)
        CA -> PCApp PCRefl (parCombTriangle arg pa)
        CU -> PCApp PCRefl (parCombTriangle arg pa)
        CZ -> PCApp PCRefl (parCombTriangle arg pa)
        CP -> PCApp PCRefl (parCombTriangle arg pa)
        CR -> PCApp PCRefl (parCombTriangle arg pa)
        CO -> PCApp PCRefl (parCombTriangle arg pa)
        CJ -> PCApp PCRefl (parCombTriangle arg pa)
        CK2 -> PCApp PCRefl (parCombTriangle arg pa)
        CK3 -> PCApp PCRefl (parCombTriangle arg pa)
        CK4 -> PCApp PCRefl (parCombTriangle arg pa)
triApp1 (CVar _) arg pf pa = case pf of PCRefl -> PCApp PCRefl (parCombTriangle arg pa)
triApp1 (CProbe _) arg pf pa = case pf of PCRefl -> PCApp PCRefl (parCombTriangle arg pa)
triApp1 origF@(CApp f1 a1) arg pf pa = triApp2 origF f1 a1 arg Refl pf pa

triApp2 ::
    forall {f'} {arg'}.
    foreach (origF :: CombTerm) (f1 :: CombTerm) (a1 :: CombTerm) (arg :: CombTerm) ->
    origF :~: CApp f1 a1 ->
    ParComb origF f' ->
    ParComb arg arg' ->
    ParComb (CApp f' arg') (devComb (CApp origF arg))
triApp2 origF (CComb op) a1 arg Refl pf pa = case op of
    CK -> case pf of
        PCRefl -> PCK (parCombDev a1)
        PCApp ph pa1 -> case ph of PCRefl -> PCK (parCombTriangle a1 pa1)
    CA -> case pf of
        PCRefl -> PCA (parCombTriangle arg pa)
        PCApp ph _ -> case ph of PCRefl -> PCA (parCombTriangle arg pa)
    CU -> case pf of
        PCRefl -> PCU (parCombDev a1) (parCombTriangle arg pa)
        PCApp ph pa1 -> case ph of PCRefl -> PCU (parCombTriangle a1 pa1) (parCombTriangle arg pa)
    CI -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CY -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CS -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CB -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CC -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CS' -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CB' -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CC' -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CC'B -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CZ -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CP -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CR -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CO -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CJ -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CK2 -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CK3 -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CK4 -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
triApp2 origF (CVar _) _ arg Refl pf pa = PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
triApp2 origF (CProbe _) _ arg Refl pf pa = PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
triApp2 origF (CApp f2 a2) a1 arg Refl pf pa = triApp3 origF f2 a2 a1 arg Refl pf pa

triApp3 ::
    forall {f'} {arg'}.
    foreach (origF :: CombTerm) (f2 :: CombTerm) (a2 :: CombTerm) (a1 :: CombTerm) (arg :: CombTerm) ->
    origF :~: CApp (CApp f2 a2) a1 ->
    ParComb origF f' ->
    ParComb arg arg' ->
    ParComb (CApp f' arg') (devComb (CApp origF arg))
triApp3 origF (CComb op) a2 a1 arg Refl pf pa = case op of
    CS -> case pf of
        PCRefl -> PCS (parCombDev a2) (parCombDev a1) (parCombTriangle arg pa)
        PCApp pf1 pa1 -> case pf1 of
            PCRefl -> PCS (parCombDev a2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
            PCApp ph pa2 -> case ph of PCRefl -> PCS (parCombTriangle a2 pa2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
    CB -> case pf of
        PCRefl -> PCB (parCombDev a2) (parCombDev a1) (parCombTriangle arg pa)
        PCApp pf1 pa1 -> case pf1 of
            PCRefl -> PCB (parCombDev a2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
            PCApp ph pa2 -> case ph of PCRefl -> PCB (parCombTriangle a2 pa2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
    CC -> case pf of
        PCRefl -> PCC (parCombDev a2) (parCombDev a1) (parCombTriangle arg pa)
        PCApp pf1 pa1 -> case pf1 of
            PCRefl -> PCC (parCombDev a2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
            PCApp ph pa2 -> case ph of PCRefl -> PCC (parCombTriangle a2 pa2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
    CZ -> case pf of
        PCRefl -> PCZ (parCombDev a2) (parCombDev a1)
        PCApp pf1 pa1 -> case pf1 of
            PCRefl -> PCZ (parCombDev a2) (parCombTriangle a1 pa1)
            PCApp ph pa2 -> case ph of PCRefl -> PCZ (parCombTriangle a2 pa2) (parCombTriangle a1 pa1)
    CP -> case pf of
        PCRefl -> PCP (parCombDev a2) (parCombDev a1) (parCombTriangle arg pa)
        PCApp pf1 pa1 -> case pf1 of
            PCRefl -> PCP (parCombDev a2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
            PCApp ph pa2 -> case ph of PCRefl -> PCP (parCombTriangle a2 pa2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
    CR -> case pf of
        PCRefl -> PCR (parCombDev a2) (parCombDev a1) (parCombTriangle arg pa)
        PCApp pf1 pa1 -> case pf1 of
            PCRefl -> PCR (parCombDev a2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
            PCApp ph pa2 -> case ph of PCRefl -> PCR (parCombTriangle a2 pa2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
    CJ -> case pf of
        PCRefl -> PCJ (parCombDev a2) (parCombTriangle arg pa)
        PCApp pf1 _ -> case pf1 of
            PCRefl -> PCJ (parCombDev a2) (parCombTriangle arg pa)
            PCApp ph pa2 -> case ph of PCRefl -> PCJ (parCombTriangle a2 pa2) (parCombTriangle arg pa)
    CK2 -> case pf of
        PCRefl -> PCK2 (parCombDev a2)
        PCApp pf1 _ -> case pf1 of
            PCRefl -> PCK2 (parCombDev a2)
            PCApp ph pa2 -> case ph of PCRefl -> PCK2 (parCombTriangle a2 pa2)
    CI -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CY -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CK -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CA -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CU -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CS' -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CB' -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CC' -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CC'B -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CO -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CK3 -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CK4 -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
triApp3 origF (CVar _) _ _ arg Refl pf pa = PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
triApp3 origF (CProbe _) _ _ arg Refl pf pa = PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
triApp3 origF (CApp f3 a3) a2 a1 arg Refl pf pa = triApp4 origF f3 a3 a2 a1 arg Refl pf pa

triApp4 ::
    forall {f'} {arg'}.
    foreach (origF :: CombTerm) (f3 :: CombTerm) (a3 :: CombTerm) (a2 :: CombTerm) (a1 :: CombTerm) (arg :: CombTerm) ->
    origF :~: CApp (CApp (CApp f3 a3) a2) a1 ->
    ParComb origF f' ->
    ParComb arg arg' ->
    ParComb (CApp f' arg') (devComb (CApp origF arg))
triApp4 origF (CComb op) a3 a2 a1 arg Refl pf pa = case op of
    CS' -> case pf of
        PCRefl -> PCS' (parCombDev a3) (parCombDev a2) (parCombDev a1) (parCombTriangle arg pa)
        PCApp pf1 pa1 -> case pf1 of
            PCRefl -> PCS' (parCombDev a3) (parCombDev a2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
            PCApp pf2 pa2 -> case pf2 of
                PCRefl -> PCS' (parCombDev a3) (parCombTriangle a2 pa2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
                PCApp ph pa3 -> case ph of PCRefl -> PCS' (parCombTriangle a3 pa3) (parCombTriangle a2 pa2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
    CB' -> case pf of
        PCRefl -> PCB' (parCombDev a3) (parCombDev a2) (parCombDev a1) (parCombTriangle arg pa)
        PCApp pf1 pa1 -> case pf1 of
            PCRefl -> PCB' (parCombDev a3) (parCombDev a2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
            PCApp pf2 pa2 -> case pf2 of
                PCRefl -> PCB' (parCombDev a3) (parCombTriangle a2 pa2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
                PCApp ph pa3 -> case ph of PCRefl -> PCB' (parCombTriangle a3 pa3) (parCombTriangle a2 pa2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
    CC' -> case pf of
        PCRefl -> PCC' (parCombDev a3) (parCombDev a2) (parCombDev a1) (parCombTriangle arg pa)
        PCApp pf1 pa1 -> case pf1 of
            PCRefl -> PCC' (parCombDev a3) (parCombDev a2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
            PCApp pf2 pa2 -> case pf2 of
                PCRefl -> PCC' (parCombDev a3) (parCombTriangle a2 pa2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
                PCApp ph pa3 -> case ph of PCRefl -> PCC' (parCombTriangle a3 pa3) (parCombTriangle a2 pa2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
    CC'B -> case pf of
        PCRefl -> PCC'B (parCombDev a3) (parCombDev a2) (parCombDev a1) (parCombTriangle arg pa)
        PCApp pf1 pa1 -> case pf1 of
            PCRefl -> PCC'B (parCombDev a3) (parCombDev a2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
            PCApp pf2 pa2 -> case pf2 of
                PCRefl -> PCC'B (parCombDev a3) (parCombTriangle a2 pa2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
                PCApp ph pa3 -> case ph of PCRefl -> PCC'B (parCombTriangle a3 pa3) (parCombTriangle a2 pa2) (parCombTriangle a1 pa1) (parCombTriangle arg pa)
    CO -> case pf of
        PCRefl -> PCO (parCombDev a3) (parCombDev a2) (parCombTriangle arg pa)
        PCApp pf1 _ -> case pf1 of
            PCRefl -> PCO (parCombDev a3) (parCombDev a2) (parCombTriangle arg pa)
            PCApp pf2 pa2 -> case pf2 of
                PCRefl -> PCO (parCombDev a3) (parCombTriangle a2 pa2) (parCombTriangle arg pa)
                PCApp ph pa3 -> case ph of PCRefl -> PCO (parCombTriangle a3 pa3) (parCombTriangle a2 pa2) (parCombTriangle arg pa)
    CK3 -> case pf of
        PCRefl -> PCK3 (parCombDev a3)
        PCApp pf1 _ -> case pf1 of
            PCRefl -> PCK3 (parCombDev a3)
            PCApp pf2 _ -> case pf2 of
                PCRefl -> PCK3 (parCombDev a3)
                PCApp ph pa3 -> case ph of PCRefl -> PCK3 (parCombTriangle a3 pa3)
    CI -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CY -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CK -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CA -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CU -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CS -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CB -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CC -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CZ -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CP -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CR -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CJ -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CK2 -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CK4 -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
triApp4 origF (CVar _) _ _ _ arg Refl pf pa = PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
triApp4 origF (CProbe _) _ _ _ arg Refl pf pa = PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
triApp4 origF (CApp f4 a4) a3 a2 a1 arg Refl pf pa = triApp5 origF f4 a4 a3 a2 a1 arg Refl pf pa

triApp5 ::
    forall {f'} {arg'}.
    foreach (origF :: CombTerm) (f4 :: CombTerm) (a4 :: CombTerm) (a3 :: CombTerm) (a2 :: CombTerm) (a1 :: CombTerm) (arg :: CombTerm) ->
    origF :~: CApp (CApp (CApp (CApp f4 a4) a3) a2) a1 ->
    ParComb origF f' ->
    ParComb arg arg' ->
    ParComb (CApp f' arg') (devComb (CApp origF arg))
triApp5 origF (CComb op) a4 _ _ _ arg Refl pf pa = case op of
    CK4 -> case pf of
        PCRefl -> PCK4 (parCombDev a4)
        PCApp pf1 _ -> case pf1 of
            PCRefl -> PCK4 (parCombDev a4)
            PCApp pf2 _ -> case pf2 of
                PCRefl -> PCK4 (parCombDev a4)
                PCApp pf3 _ -> case pf3 of
                    PCRefl -> PCK4 (parCombDev a4)
                    PCApp ph pa4 -> case ph of PCRefl -> PCK4 (parCombTriangle a4 pa4)
    CI -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CY -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CK -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CA -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CU -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CS -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CB -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CC -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CZ -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CP -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CR -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CJ -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CK2 -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CS' -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CB' -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CC' -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CC'B -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CO -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
    CK3 -> PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
triApp5 origF (CVar _) _ _ _ _ arg Refl pf pa = PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
triApp5 origF (CProbe _) _ _ _ _ arg Refl pf pa = PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)
triApp5 origF (CApp _ _) _ _ _ _ arg Refl pf pa = PCApp (parCombTriangle origF pf) (parCombTriangle arg pa)

-- | Confluence of full 20-combinator reduction via Takahashi's complete development.
combConfluentR :: ConfluentR CombStep
combConfluentR =
    sandwichedConfluentR
        combStepToPar
        parCombToStar
        (triangleToConfluentR @devComb parCombTarget parCombTriangle)

-- | Transitivity of combinator joinability through a retained midpoint.
combJoinTrans :: foreach (y :: CombTerm) -> CombJoin x y -> CombJoin y z -> CombJoin x z
combJoinTrans = joinTransR combConfluentR

-- | Church-Rosser theorem for 'CombConv'.
combChurchRosser :: CombConv a b -> CombJoin a b
combChurchRosser CCRefl = joinRefl
combChurchRosser (CCFwd _ st rest) = joinStepL st (combChurchRosser rest)
combChurchRosser (CCBwd y st rest) = combJoinTrans y (MkJoin StarRefl (starSingle st)) (combChurchRosser rest)

-- | Joinability to an observation probe collapses to forward reduction.
combJoinToProbe :: CombJoin a (CProbe i) -> CombStepsTo a (CProbe i)
combJoinToProbe (MkJoin aw StarRefl) = aw
combJoinToProbe (MkJoin _ (StarStep st _)) = combStepProbe st

-- | Two joinable observation probes have equal indices.
combJoinProbesEq :: CombJoin (CProbe i) (CProbe j) -> i :~: j
combJoinProbesEq (MkJoin StarRefl StarRefl) = Refl
combJoinProbesEq (MkJoin (StarStep st _) _) = combStepProbe st
combJoinProbesEq (MkJoin StarRefl (StarStep st _)) = combStepProbe st

-- | Any term convertible to an observation probe reduces to it under 'CombStepsTo'.
combConvToProbe :: CombConv a (CProbe i) -> CombStepsTo a (CProbe i)
combConvToProbe conv = combJoinToProbe (combChurchRosser conv)

-- | Convertible observation probes have equal indices.
combNFUnique :: CombConv (CProbe i) (CProbe j) -> i :~: j
combNFUnique conv = combJoinProbesEq (combChurchRosser conv)

--------------------------------------------------------------------------------
-- Part 4: Standardization from full reduction to deterministic head reduction
--------------------------------------------------------------------------------

-- | Reversed-spine view witnessing @t == appSpineRev (CComb op) ys@.
type SpineRev :: CombOp -> List CombTerm -> CombTerm -> Type
data SpineRev op ys t where
    SRNil :: SpineRev op [] (CComb op)
    SRCons :: SpineRev op ys f -> SpineRev op (y : ys) (CApp f y)

-- | Result of exposing a combinator head spine across a parallel step.
type ExposeResult :: CombOp -> CombTerm -> List CombTerm -> Type
data ExposeResult op a ys where
    MkExpose :: CombHeadStepsTo a (appSpineRev (CComb op) xs) -> All2 ParComb xs ys -> ExposeResult op a ys

-- | Result of postponing a parallel step past a single head step.
type PostponeResult :: CombTerm -> CombTerm -> Type
data PostponeResult a c where
    MkPostpone :: CombHeadStepsTo a m -> ParComb m c -> PostponeResult a c

spineRevEq :: SpineRev op ys b -> b :~: appSpineRev (CComb op) ys
spineRevEq SRNil = Refl
spineRevEq (SRCons rest) = case spineRevEq rest of Refl -> Refl

spineRevReflAll :: SpineRev op ys b -> All2 ParComb ys ys
spineRevReflAll SRNil = ANil2
spineRevReflAll (SRCons rest) = ACons2 PCRefl (spineRevReflAll rest)

-- | Expose a combinator spine head across a parallel step via head reduction alone.
parCombExpose :: ParComb a b -> SpineRev op ys b -> ExposeResult op a ys
parCombExpose p sr = case p of
    PCRefl -> case spineRevEq sr of
        Refl -> MkExpose StarRefl (spineRevReflAll sr)
    PCApp pf pa -> case sr of
        SRCons sr1 -> case parCombExpose pf sr1 of
            MkExpose hs all1 -> MkExpose (chStepsAppL hs) (ACons2 pa all1)
    PCI px -> case parCombExpose px sr of
        MkExpose hs all1 -> MkExpose (StarStep CHI hs) all1
    PCY pf -> case sr of
        SRCons sr1 -> case parCombExpose pf sr1 of
            MkExpose hs all1 -> MkExpose (StarStep CHY (chStepsAppL hs)) (ACons2 (PCApp PCRefl pf) all1)
    PCK px -> case parCombExpose px sr of
        MkExpose hs all1 -> MkExpose (StarStep CHK hs) all1
    PCA py -> case parCombExpose py sr of
        MkExpose hs all1 -> MkExpose (StarStep CHA hs) all1
    PCU px py -> case sr of
        SRCons sr1 -> case parCombExpose py sr1 of
            MkExpose hs all1 -> MkExpose (StarStep CHU (chStepsAppL hs)) (ACons2 px all1)
    PCS px py pz -> case sr of
        SRCons (SRCons sr2) -> case parCombExpose px sr2 of
            MkExpose hs all2 -> MkExpose (StarStep CHS (chStepsAppL (chStepsAppL hs))) (ACons2 (PCApp py pz) (ACons2 pz all2))
    PCB px py pz -> case sr of
        SRCons sr1 -> case parCombExpose px sr1 of
            MkExpose hs all1 -> MkExpose (StarStep CHB (chStepsAppL hs)) (ACons2 (PCApp py pz) all1)
    PCC px py pz -> case sr of
        SRCons (SRCons sr2) -> case parCombExpose px sr2 of
            MkExpose hs all2 -> MkExpose (StarStep CHC (chStepsAppL (chStepsAppL hs))) (ACons2 py (ACons2 pz all2))
    PCZ px py -> case sr of
        SRCons sr1 -> case parCombExpose px sr1 of
            MkExpose hs all1 -> MkExpose (StarStep CHZ (chStepsAppL hs)) (ACons2 py all1)
    PCP px py pz -> case sr of
        SRCons (SRCons sr2) -> case parCombExpose pz sr2 of
            MkExpose hs all2 -> MkExpose (StarStep CHP (chStepsAppL (chStepsAppL hs))) (ACons2 py (ACons2 px all2))
    PCR px py pz -> case sr of
        SRCons (SRCons sr2) -> case parCombExpose py sr2 of
            MkExpose hs all2 -> MkExpose (StarStep CHR (chStepsAppL (chStepsAppL hs))) (ACons2 px (ACons2 pz all2))
    PCJ px pz -> case sr of
        SRCons sr1 -> case parCombExpose pz sr1 of
            MkExpose hs all1 -> MkExpose (StarStep CHJ (chStepsAppL hs)) (ACons2 px all1)
    PCK2 px -> case parCombExpose px sr of
        MkExpose hs all1 -> MkExpose (StarStep CHK2 hs) all1
    PCS' pk pf pg px -> case sr of
        SRCons (SRCons sr2) -> case parCombExpose pk sr2 of
            MkExpose hs all2 -> MkExpose (StarStep CHS' (chStepsAppL (chStepsAppL hs))) (ACons2 (PCApp pg px) (ACons2 (PCApp pf px) all2))
    PCB' pk pf pg px -> case sr of
        SRCons (SRCons sr2) -> case parCombExpose pk sr2 of
            MkExpose hs all2 -> MkExpose (StarStep CHB' (chStepsAppL (chStepsAppL hs))) (ACons2 (PCApp pg px) (ACons2 pf all2))
    PCC' pk pf pg px -> case sr of
        SRCons (SRCons sr2) -> case parCombExpose pk sr2 of
            MkExpose hs all2 -> MkExpose (StarStep CHC' (chStepsAppL (chStepsAppL hs))) (ACons2 pg (ACons2 (PCApp pf px) all2))
    PCC'B pk pf pg px -> case sr of
        SRCons (SRCons sr2) -> case parCombExpose pk sr2 of
            MkExpose hs all2 -> MkExpose (StarStep CHC'B (chStepsAppL (chStepsAppL hs))) (ACons2 (PCApp pf px) (ACons2 pg all2))
    PCO px py pw -> case sr of
        SRCons (SRCons sr2) -> case parCombExpose pw sr2 of
            MkExpose hs all2 -> MkExpose (StarStep CHO (chStepsAppL (chStepsAppL hs))) (ACons2 py (ACons2 px all2))
    PCK3 px -> case parCombExpose px sr of
        MkExpose hs all1 -> MkExpose (StarStep CHK3 hs) all1
    PCK4 px -> case parCombExpose px sr of
        MkExpose hs all1 -> MkExpose (StarStep CHK4 hs) all1

-- | Postpone a parallel step past a single deterministic head step (lexicographic on @(CombHeadStep, ParComb)@).
postponeParHead :: CombHeadStep b c -> ParComb a b -> PostponeResult a c
postponeParHead CHI p = case parCombExpose p (SRCons SRNil) of
    MkExpose hs (ACons2 px ANil2) -> MkPostpone (starTrans hs (starSingle CHI)) px
postponeParHead CHY p = case parCombExpose p (SRCons SRNil) of
    MkExpose hs (ACons2 pf ANil2) -> MkPostpone (starTrans hs (starSingle CHY)) (PCApp pf (PCApp PCRefl pf))
postponeParHead CHK p = case parCombExpose p (SRCons (SRCons SRNil)) of
    MkExpose hs (ACons2 _ (ACons2 px ANil2)) -> MkPostpone (starTrans hs (starSingle CHK)) px
postponeParHead CHA p = case parCombExpose p (SRCons (SRCons SRNil)) of
    MkExpose hs (ACons2 py (ACons2 _ ANil2)) -> MkPostpone (starTrans hs (starSingle CHA)) py
postponeParHead CHU p = case parCombExpose p (SRCons (SRCons SRNil)) of
    MkExpose hs (ACons2 py (ACons2 px ANil2)) -> MkPostpone (starTrans hs (starSingle CHU)) (PCApp py px)
postponeParHead CHS p = case parCombExpose p (SRCons (SRCons (SRCons SRNil))) of
    MkExpose hs (ACons2 pz (ACons2 py (ACons2 px ANil2))) -> MkPostpone (starTrans hs (starSingle CHS)) (PCApp (PCApp px pz) (PCApp py pz))
postponeParHead CHB p = case parCombExpose p (SRCons (SRCons (SRCons SRNil))) of
    MkExpose hs (ACons2 pz (ACons2 py (ACons2 px ANil2))) -> MkPostpone (starTrans hs (starSingle CHB)) (PCApp px (PCApp py pz))
postponeParHead CHC p = case parCombExpose p (SRCons (SRCons (SRCons SRNil))) of
    MkExpose hs (ACons2 pz (ACons2 py (ACons2 px ANil2))) -> MkPostpone (starTrans hs (starSingle CHC)) (PCApp (PCApp px pz) py)
postponeParHead CHZ p = case parCombExpose p (SRCons (SRCons (SRCons SRNil))) of
    MkExpose hs (ACons2 _ (ACons2 py (ACons2 px ANil2))) -> MkPostpone (starTrans hs (starSingle CHZ)) (PCApp px py)
postponeParHead CHP p = case parCombExpose p (SRCons (SRCons (SRCons SRNil))) of
    MkExpose hs (ACons2 pz (ACons2 py (ACons2 px ANil2))) -> MkPostpone (starTrans hs (starSingle CHP)) (PCApp (PCApp pz px) py)
postponeParHead CHR p = case parCombExpose p (SRCons (SRCons (SRCons SRNil))) of
    MkExpose hs (ACons2 pz (ACons2 py (ACons2 px ANil2))) -> MkPostpone (starTrans hs (starSingle CHR)) (PCApp (PCApp py pz) px)
postponeParHead CHJ p = case parCombExpose p (SRCons (SRCons (SRCons SRNil))) of
    MkExpose hs (ACons2 pz (ACons2 _ (ACons2 px ANil2))) -> MkPostpone (starTrans hs (starSingle CHJ)) (PCApp pz px)
postponeParHead CHK2 p = case parCombExpose p (SRCons (SRCons (SRCons SRNil))) of
    MkExpose hs (ACons2 _ (ACons2 _ (ACons2 px ANil2))) -> MkPostpone (starTrans hs (starSingle CHK2)) px
postponeParHead CHS' p = case parCombExpose p (SRCons (SRCons (SRCons (SRCons SRNil)))) of
    MkExpose hs (ACons2 px (ACons2 pg (ACons2 pf (ACons2 pk ANil2)))) ->
        MkPostpone (starTrans hs (starSingle CHS')) (PCApp (PCApp pk (PCApp pf px)) (PCApp pg px))
postponeParHead CHB' p = case parCombExpose p (SRCons (SRCons (SRCons (SRCons SRNil)))) of
    MkExpose hs (ACons2 px (ACons2 pg (ACons2 pf (ACons2 pk ANil2)))) ->
        MkPostpone (starTrans hs (starSingle CHB')) (PCApp (PCApp pk pf) (PCApp pg px))
postponeParHead CHC' p = case parCombExpose p (SRCons (SRCons (SRCons (SRCons SRNil)))) of
    MkExpose hs (ACons2 px (ACons2 pg (ACons2 pf (ACons2 pk ANil2)))) ->
        MkPostpone (starTrans hs (starSingle CHC')) (PCApp (PCApp pk (PCApp pf px)) pg)
postponeParHead CHC'B p = case parCombExpose p (SRCons (SRCons (SRCons (SRCons SRNil)))) of
    MkExpose hs (ACons2 px (ACons2 pg (ACons2 pf (ACons2 pk ANil2)))) ->
        MkPostpone (starTrans hs (starSingle CHC'B)) (PCApp (PCApp pk pg) (PCApp pf px))
postponeParHead CHO p = case parCombExpose p (SRCons (SRCons (SRCons (SRCons SRNil)))) of
    MkExpose hs (ACons2 pw (ACons2 _ (ACons2 py (ACons2 px ANil2)))) ->
        MkPostpone (starTrans hs (starSingle CHO)) (PCApp (PCApp pw px) py)
postponeParHead CHK3 p = case parCombExpose p (SRCons (SRCons (SRCons (SRCons SRNil)))) of
    MkExpose hs (ACons2 _ (ACons2 _ (ACons2 _ (ACons2 px ANil2)))) ->
        MkPostpone (starTrans hs (starSingle CHK3)) px
postponeParHead CHK4 p = case parCombExpose p (SRCons (SRCons (SRCons (SRCons (SRCons SRNil))))) of
    MkExpose hs (ACons2 _ (ACons2 _ (ACons2 _ (ACons2 _ (ACons2 px ANil2))))) ->
        MkPostpone (starTrans hs (starSingle CHK4)) px
postponeParHead h@(CHAppL hf) p = case p of
    PCRefl -> MkPostpone (starSingle (CHAppL hf)) PCRefl
    PCApp pf pa -> case postponeParHead hf pf of
        MkPostpone hs p' -> MkPostpone (chStepsAppL hs) (PCApp p' pa)
    PCI px -> case postponeParHead h px of
        MkPostpone hs p' -> MkPostpone (StarStep CHI hs) p'
    PCY pf -> case postponeParHead hf pf of
        MkPostpone hs p' -> MkPostpone (StarStep CHY (chStepsAppL hs)) (PCApp p' (PCApp PCRefl pf))
    PCK px -> case postponeParHead h px of
        MkPostpone hs p' -> MkPostpone (StarStep CHK hs) p'
    PCA py -> case postponeParHead h py of
        MkPostpone hs p' -> MkPostpone (StarStep CHA hs) p'
    PCU px py -> case postponeParHead hf py of
        MkPostpone hs p' -> MkPostpone (StarStep CHU (chStepsAppL hs)) (PCApp p' px)
    PCS px py pz -> case postponeParHead hf (PCApp px pz) of
        MkPostpone hs p' -> MkPostpone (StarStep CHS (chStepsAppL hs)) (PCApp p' (PCApp py pz))
    PCB px py pz -> case postponeParHead hf px of
        MkPostpone hs p' -> MkPostpone (StarStep CHB (chStepsAppL hs)) (PCApp p' (PCApp py pz))
    PCC px py pz -> case postponeParHead hf (PCApp px pz) of
        MkPostpone hs p' -> MkPostpone (StarStep CHC (chStepsAppL hs)) (PCApp p' py)
    PCZ px py -> case postponeParHead hf px of
        MkPostpone hs p' -> MkPostpone (StarStep CHZ (chStepsAppL hs)) (PCApp p' py)
    PCP px py pz -> case postponeParHead hf (PCApp pz px) of
        MkPostpone hs p' -> MkPostpone (StarStep CHP (chStepsAppL hs)) (PCApp p' py)
    PCR px py pz -> case postponeParHead hf (PCApp py pz) of
        MkPostpone hs p' -> MkPostpone (StarStep CHR (chStepsAppL hs)) (PCApp p' px)
    PCJ px pz -> case postponeParHead hf pz of
        MkPostpone hs p' -> MkPostpone (StarStep CHJ (chStepsAppL hs)) (PCApp p' px)
    PCK2 px -> case postponeParHead h px of
        MkPostpone hs p' -> MkPostpone (StarStep CHK2 hs) p'
    PCS' pk pf pg px -> case postponeParHead hf (PCApp pk (PCApp pf px)) of
        MkPostpone hs p' -> MkPostpone (StarStep CHS' (chStepsAppL hs)) (PCApp p' (PCApp pg px))
    PCB' pk pf pg px -> case postponeParHead hf (PCApp pk pf) of
        MkPostpone hs p' -> MkPostpone (StarStep CHB' (chStepsAppL hs)) (PCApp p' (PCApp pg px))
    PCC' pk pf pg px -> case postponeParHead hf (PCApp pk (PCApp pf px)) of
        MkPostpone hs p' -> MkPostpone (StarStep CHC' (chStepsAppL hs)) (PCApp p' pg)
    PCC'B pk pf pg px -> case postponeParHead hf (PCApp pk pg) of
        MkPostpone hs p' -> MkPostpone (StarStep CHC'B (chStepsAppL hs)) (PCApp p' (PCApp pf px))
    PCO px py pw -> case postponeParHead hf (PCApp pw px) of
        MkPostpone hs p' -> MkPostpone (StarStep CHO (chStepsAppL hs)) (PCApp p' py)
    PCK3 px -> case postponeParHead h px of
        MkPostpone hs p' -> MkPostpone (StarStep CHK3 hs) p'
    PCK4 px -> case postponeParHead h px of
        MkPostpone hs p' -> MkPostpone (StarStep CHK4 hs) p'

-- | Expose an observation probe across a parallel step via head reduction alone.
parCombExposeProbe :: ParComb a (CProbe i) -> CombHeadStepsTo a (CProbe i)
parCombExposeProbe PCRefl = StarRefl
parCombExposeProbe (PCI px) = StarStep CHI (parCombExposeProbe px)
parCombExposeProbe (PCK px) = StarStep CHK (parCombExposeProbe px)
parCombExposeProbe (PCA py) = StarStep CHA (parCombExposeProbe py)
parCombExposeProbe (PCK2 px) = StarStep CHK2 (parCombExposeProbe px)
parCombExposeProbe (PCK3 px) = StarStep CHK3 (parCombExposeProbe px)
parCombExposeProbe (PCK4 px) = StarStep CHK4 (parCombExposeProbe px)

-- | Prepend a parallel step before a head reduction to an observation probe.
parCombHeadPrepend :: CombHeadStepsTo b (CProbe i) -> ParComb a b -> CombHeadStepsTo a (CProbe i)
parCombHeadPrepend StarRefl p = parCombExposeProbe p
parCombHeadPrepend (StarStep h rest) p = case postponeParHead h p of
    MkPostpone hs p' -> starTrans hs (parCombHeadPrepend rest p')

-- | Standardization: any full combinator reduction to an observation probe has a deterministic head reduction.
combStandardize :: CombStepsTo a (CProbe i) -> CombHeadStepsTo a (CProbe i)
combStandardize StarRefl = StarRefl
combStandardize (StarStep st rest) = parCombHeadPrepend (combStandardize rest) (combStepToPar st)
