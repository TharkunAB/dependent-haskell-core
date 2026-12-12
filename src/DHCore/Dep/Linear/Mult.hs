{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Graded multiplicity semiring, usage lattice, directional sub-multiplicity
entailment, decidable solver, and semantic soundness for Slice 9f.

See Note [Multiplicity semiring and usage lattice] and
Note [No symmetry on SubMult].
-}
module DHCore.Dep.Linear.Mult (
    -- * Syntactic multiplicities and usages
    Mult (..),
    Usage (..),
    BotFree (..),
    uOne,
    uMany,
    countUsage (..),
    countUsageBotFree,
    countUsageAdd,
    countUsageOne,
    eqNat,
    eqMult,
    eqUsage,
    shiftMult (..),
    substMultVar (..),
    substMult (..),
    shiftUsage (..),
    substUsage (..),
    substShiftMult,
    mMul (..),
    uAdd (..),
    uSup (..),
    uScale (..),
    uScaleU (..),
    botFreeAdd,
    botFreeSup,
    botFreeScale,
    botFreeScaleU,
    botFreeShift,
    botFreeSubst,

    -- * Directional sub-multiplicity and sub-usage entailment
    SubMult (..),
    SubUsage (..),
    subMultToMMul,
    subMultFromMMul,
    subMultMul,
    subMultMulL,
    subMultMulR,
    subMultMulLub,
    subMultMulComm,
    subMultMulAssoc,
    subMultMulAssocR,
    subMultMulIdem,
    subMultShift,
    subMultSubst,
    subUsageRefl,
    subUsageTrans,
    subUsageShift,
    subUsageSubst,
    subUsageZeroMany,
    subUsageMany,
    subUsageBotFreeR,
    uAddComm,
    uAddAssoc,
    uAddZeroL,
    uAddZeroR,
    subUsageAdd,
    subUsageAddBotL,
    subUsageAddBotR,
    subUsageAddManyAbsorb,
    uSupComm,
    uSupBotL,
    uSupBotR,
    subUsageSupL,
    subUsageSupR,
    subUsageSupLub,
    subUsageScaleBF,
    subUsageScaleConcrete,
    subUsageScaleUBF,
    subUsageScaleAddDistBF,
    subUsageScaleUAddDistRBF,
    subUsageScaleUAddDistLBF,
    subUsageScaleUScaleAssocBF,
    subUsageScaleUMulAssocBF,
    subUsageFixAbsorbBF,
    DerefSplit (..),
    subUsageDerefSplit,

    -- * Decidable solvers
    checkSubMult,
    checkSubUsage,

    -- * Semantic soundness and refutations
    SemMult (..),
    SemUsage (..),
    Val (..),
    lookupMultVal (..),
    semMul (..),
    semAdd (..),
    semSup (..),
    semScale (..),
    semScaleU (..),
    SemSubMult (..),
    SemSubUsage (..),
    evalMult (..),
    evalUsage (..),
    subMultSound,
    subUsageSound,
    uAddSound,
    uSupSound,
    uScaleSound,
    uScaleUSound,
    notManyLeOne,
    notZeroLeOne,
    notOneLeZero,
    notManyLeZero,

    -- * Verified dependent-math algebraic instances
    semUsageIsBoundedJoinSemilattice,
    semUsageIsOrderedMonoid,
    SemBFUsage (..),
    semBFAdd (..),
    semBFMul (..),
    SemBFSubUsage (..),
    semBFToUsage (..),
    semBFIsPreorderedSemiring,
) where

import DHCore.Type (shiftVar (..), thick (..))
import Data.Algebra.Dependent (IsMonoid (..), IsSemigroup (..))
import Data.Kind (Type)
import Data.Lattice.Order.Dependent (
    IsBoundedJoinSemilattice (..),
    IsJoinSemilattice (..),
    IsOrderedMonoid (..),
    IsPreorderedSemiring (..),
 )
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (eqNatMaybe, plusZero)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)

{- Note [Multiplicity semiring and usage lattice]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module models the graded multiplicities of GraD (Choudhury, Eades,
Eisenberg, and Weirich, POPL 2021), Linear Haskell (Bernardy et al.,
POPL 2018), and Dependent GHC's @CORE.md@ (@GHC.Core.Multiplicity@ and
@GHC.Core.UsageEnv@).

Two sorts separate syntactic arrow multiplicities from usage grades:

  * 'Mult' represents non-zero syntactic multiplicities on arrows, binders,
    and constructor fields: @MOne@ (@1@), @MMany@ (@ω@), multiplicity
    variables @MVar x@, and multiplicity products @MMul p q@ (GHC's
    @MultMul@). Because @0@ is absent from 'Mult', erased arrows @a %0 -> b@
    are unrepresentable in syntax (erased binders use @forall@ / 'TAll').
  * 'Usage' adds @UBot@ (unreachable empty-case / 'EAbsurd' branches in
    algorithmic checking) and @UZero@ (unused variables and type/coercion
    positions) to 'Mult'.

In the 2-element multiplicity semiring @{1, ω}@, multiplication @mMul@
equals the join @max@: @1 * 1 = 1@ and @1 * ω = ω * 1 = ω * ω = ω@.
Accordingly, @MMul p q@ is the least upper bound of @p@ and @q@ under
'SubMult', which matches @GHC.Core.Multiplicity.deepSubMult@ and makes
'checkSubMult' both structurally terminating and complete for all valuations.

For 'uAdd', @UBot@ acts as a zero-absorber without erasing concrete usages:
@uAdd UBot UZero = UBot@ and @uAdd UBot (UMult p) = UMult p@. Thus an empty
case @case x of {}@ lets an untouched linear variable @y@ satisfy
@0 + ⊥ = ⊥ <= 1@, while @case (dup x) of {}@ still charges @ω + ⊥ = ω </= 1@
and fails linearity checking.

For 'uScale', @uScale MOne UBot = UBot@ while @uScale p UBot = UZero@ for
every @p /= MOne@, matching @GHC.Core.UsageEnv.scaleUE@. Under lazy
evaluation, a non-linear argument may be evaluated zero times, so an
'EAbsurd' inside a @Many@ or polymorphic-@m@ argument must not absorb a
linear obligation in the caller. Notice a subtle interaction with
polymorphic multiplicity variables @MVar i@: @uScale (MVar i) UBot = UZero@
is a sound over-approximation ('uScaleSound'), but @UZero </= UMult (MVar i)@,
so syntactic monotonicity of @uScale@ on @UBot@ holds for concrete @MOne@
and @MMany@ ('subUsageScaleConcrete') and unconditionally for all @BotFree@
usages ('subUsageScaleBF'). Following GraD (POPL 2021, Fig. 2), declarative
'UsageOk' derivations keep every usage context 'BotFree' (choosing any
'BotFree' context at 'EAbsurd' and empty 'ECase'), while the algorithmic
checker uses 'UBot' and materializes 'UBot' entries into 'BotFree' usages.
-}

{- Note [No symmetry on SubMult]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'SubMult' is a directional preorder (@1 <= m <= ω@) with no symmetry rule.
Admitting symmetry would derive @SubMult MMany MOne@ from @SMOne@, letting
any unrestricted function pose as a linear function and breaking linearity
soundness ('notManyLeOne'). In Phase 1, directional multiplicity subsumption
('SubMultProv') stays strictly outside symmetric 'Co' and 'RCo'.
-}

-- | Non-zero syntactic multiplicities matching @GHC.Core.Multiplicity@.
data Mult
    = MOne
    | MMany
    | MVar Nat
    | MMul Mult Mult
    deriving (Eq, Show)

-- | Usage grades in a graded usage context @Δ@.
data Usage
    = UBot
    | UZero
    | UMult Mult
    deriving (Eq, Show)

-- | Witness that a 'Usage' is not 'UBot' (used in declarative 'UsageOk').
type BotFree :: Usage -> Type
data BotFree u where
    BFZero :: BotFree UZero
    BFMult :: foreach (p :: Mult) -> BotFree (UMult p)

-- | Usage grade @1@.
uOne :: Usage
uOne = UMult MOne

-- | Usage grade @ω@.
uMany :: Usage
uMany = UMult MMany

-- | Saturate an occurrence count to zero, one, or unrestricted usage.
countUsage :: Nat -> Usage
countUsage Zero = UZero
countUsage (Succ Zero) = UMult MOne
countUsage (Succ (Succ _)) = UMult MMany

-- | Occurrence counts cannot generate the bottom usage grade.
countUsageBotFree :: foreach (n :: Nat) -> BotFree (countUsage n)
countUsageBotFree Zero = BFZero
countUsageBotFree (Succ Zero) = BFMult MOne
countUsageBotFree (Succ (Succ _)) = BFMult MMany

-- | Saturating a sum of occurrences agrees with usage addition.
countUsageAdd :: foreach (n :: Nat) (m :: Nat) -> countUsage (plus n m) :~: uAdd (countUsage n) (countUsage m)
countUsageAdd Zero m = case uAddZeroL (countUsage m) of Refl -> Refl
countUsageAdd (Succ n) Zero = case plusZero n of
    Refl -> case uAddZeroR (countUsage (Succ n)) of Refl -> Refl
countUsageAdd (Succ Zero) (Succ Zero) = Refl
countUsageAdd (Succ Zero) (Succ (Succ _)) = Refl
countUsageAdd (Succ (Succ _)) (Succ Zero) = Refl
countUsageAdd (Succ (Succ _)) (Succ (Succ _)) = Refl

-- | A count whose saturated usage fits a One premise is exactly one.
countUsageOne :: foreach (n :: Nat) -> SubUsage (countUsage n) (UMult MOne) -> n :~: Succ Zero
countUsageOne Zero p = case notZeroLeOne p of {}
countUsageOne (Succ Zero) _ = Refl
countUsageOne (Succ (Succ _)) (SUMult p) = case notManyLeOne p of {}

-- | Propositional equality on natural numbers, re-exported from @dependent-base@.
eqNat :: foreach (a :: Nat) (b :: Nat) -> Maybe (a :~: b)
eqNat = eqNatMaybe

-- | Propositional equality on 'Mult'.
eqMult :: foreach (p :: Mult) (q :: Mult) -> Maybe (p :~: q)
eqMult MOne MOne = Just Refl
eqMult MMany MMany = Just Refl
eqMult (MVar i) (MVar j) = case eqNat i j of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqMult (MMul p1 p2) (MMul q1 q2) = case eqMult p1 q1 of
    Just Refl -> case eqMult p2 q2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqMult _ _ = Nothing

-- | Propositional equality on 'Usage'.
eqUsage :: foreach (u :: Usage) (v :: Usage) -> Maybe (u :~: v)
eqUsage UBot UBot = Just Refl
eqUsage UZero UZero = Just Refl
eqUsage (UMult p) (UMult q) = case eqMult p q of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqUsage _ _ = Nothing

-- | Shift multiplicity variables at or above cutoff @c@ up by one.
shiftMult :: Nat -> Mult -> Mult
shiftMult _ MOne = MOne
shiftMult _ MMany = MMany
shiftMult c (MVar x) = MVar (shiftVar c x)
shiftMult c (MMul p q) = MMul (shiftMult c p) (shiftMult c q)

-- | Helper for variable substitution in 'Mult'.
substMultVar :: Mult -> Maybe Nat -> Mult
substMultVar s Nothing = s
substMultVar _ (Just y) = MVar y

-- | Substitute a multiplicity @s@ for variable @c@ in a multiplicity expression.
substMult :: Nat -> Mult -> Mult -> Mult
substMult _ _ MOne = MOne
substMult _ _ MMany = MMany
substMult c s (MVar x) = substMultVar s (thick c x)
substMult c s (MMul p q) = MMul (substMult c s p) (substMult c s q)

-- | Shift multiplicity variables inside a 'Usage'.
shiftUsage :: Nat -> Usage -> Usage
shiftUsage _ UBot = UBot
shiftUsage _ UZero = UZero
shiftUsage c (UMult p) = UMult (shiftMult c p)

-- | Substitute a multiplicity inside a 'Usage'.
substUsage :: Nat -> Mult -> Usage -> Usage
substUsage _ _ UBot = UBot
substUsage _ _ UZero = UZero
substUsage c s (UMult p) = UMult (substMult c s p)

-- | Helper: @thick c (shiftVar c x) == Just x@.
thickShift :: foreach (c :: Nat) (x :: Nat) -> thick c (shiftVar c x) :~: Just x
thickShift Zero _ = Refl
thickShift (Succ _) Zero = Refl
thickShift (Succ c) (Succ x) = case thickShift c x of Refl -> Refl

-- | Substituting into a shifted multiplicity cancels the shift.
substShiftMult :: foreach (c :: Nat) (s :: Mult) (p :: Mult) -> substMult c s (shiftMult c p) :~: p
substShiftMult _ _ MOne = Refl
substShiftMult _ _ MMany = Refl
substShiftMult c _ (MVar x) = case thickShift c x of Refl -> Refl
substShiftMult c s (MMul p q) = case substShiftMult c s p of
    Refl -> case substShiftMult c s q of Refl -> Refl

-- | Simplifying multiplicity product (matching @GHC.Core.Multiplicity.mkMultMul@).
mMul :: Mult -> Mult -> Mult
mMul MOne q = q
mMul MMany _ = MMany
mMul p MOne = p
mMul _ MMany = MMany
mMul p q = MMul p q

-- | Usage addition. See Note [Multiplicity semiring and usage lattice].
uAdd :: Usage -> Usage -> Usage
uAdd UBot UBot = UBot
uAdd UBot UZero = UBot
uAdd UZero UBot = UBot
uAdd UBot (UMult p) = UMult p
uAdd (UMult p) UBot = UMult p
uAdd UZero UZero = UZero
uAdd UZero (UMult p) = UMult p
uAdd (UMult p) UZero = UMult p
uAdd (UMult _) (UMult _) = UMult MMany

-- | Branch join (least upper bound in the usage lattice).
uSup :: Usage -> Usage -> Usage
uSup UBot u = u
uSup u UBot = u
uSup UZero UZero = UZero
uSup UZero (UMult _) = UMult MMany
uSup (UMult _) UZero = UMult MMany
uSup (UMult p) (UMult q) = UMult (mMul p q)

-- | Scale a usage by a non-zero multiplicity (matching @GHC.Core.UsageEnv.scaleUE@).
uScale :: Mult -> Usage -> Usage
uScale MOne u = u
uScale _ UZero = UZero
uScale _ UBot = UZero
uScale p (UMult q) = UMult (mMul p q)

-- | Scale a usage by another usage (used in graded substitution).
uScaleU :: Usage -> Usage -> Usage
uScaleU UBot _ = UBot
uScaleU UZero _ = UZero
uScaleU (UMult p) u = uScale p u

-- | 'uAdd' preserves 'BotFree'.
botFreeAdd :: BotFree u -> BotFree v -> BotFree (uAdd u v)
botFreeAdd BFZero BFZero = BFZero
botFreeAdd BFZero (BFMult p) = BFMult p
botFreeAdd (BFMult p) BFZero = BFMult p
botFreeAdd (BFMult _) (BFMult _) = BFMult MMany

-- | 'uSup' preserves 'BotFree'.
botFreeSup :: BotFree u -> BotFree v -> BotFree (uSup u v)
botFreeSup BFZero BFZero = BFZero
botFreeSup BFZero (BFMult _) = BFMult MMany
botFreeSup (BFMult _) BFZero = BFMult MMany
botFreeSup (BFMult p) (BFMult q) = BFMult (mMul p q)

-- | 'uScale' preserves 'BotFree'.
botFreeScale :: foreach (p :: Mult) -> BotFree u -> BotFree (uScale p u)
botFreeScale MOne bf = bf
botFreeScale MMany BFZero = BFZero
botFreeScale MMany (BFMult q) = BFMult (mMul MMany q)
botFreeScale (MVar x) BFZero = BFZero
botFreeScale (MVar x) (BFMult q) = BFMult (mMul (MVar x) q)
botFreeScale (MMul p1 p2) BFZero = BFZero
botFreeScale (MMul p1 p2) (BFMult q) = BFMult (mMul (MMul p1 p2) q)

-- | 'uScaleU' preserves 'BotFree'.
botFreeScaleU :: BotFree u -> BotFree v -> BotFree (uScaleU u v)
botFreeScaleU BFZero _ = BFZero
botFreeScaleU (BFMult p) bfv = botFreeScale p bfv

-- | 'shiftUsage' preserves 'BotFree'.
botFreeShift :: foreach (c :: Nat) -> BotFree u -> BotFree (shiftUsage c u)
botFreeShift _ BFZero = BFZero
botFreeShift c (BFMult p) = BFMult (shiftMult c p)

-- | 'substUsage' preserves 'BotFree'.
botFreeSubst :: foreach (c :: Nat) (s :: Mult) -> BotFree u -> BotFree (substUsage c s u)
botFreeSubst _ _ BFZero = BFZero
botFreeSubst c s (BFMult p) = BFMult (substMult c s p)

-- | Directional sub-multiplicity entailment @p <= q@. See Note [No symmetry on SubMult].
type SubMult :: Mult -> Mult -> Type
data SubMult p q where
    SMRefl :: SubMult p p
    SMOne :: SubMult MOne q
    SMMany :: SubMult p MMany
    SMTrans :: foreach (q :: Mult) -> SubMult p q -> SubMult q r -> SubMult p r
    SMMulL :: SubMult p r -> SubMult q r -> SubMult (MMul p q) r
    SMMulRL :: SubMult p q -> SubMult p (MMul q r)
    SMMulRR :: SubMult p r -> SubMult p (MMul q r)

-- | Directional sub-usage entailment @u <= v@ over @{⊥, 0, 1, m, ω}@.
type SubUsage :: Usage -> Usage -> Type
data SubUsage u v where
    SUBot :: SubUsage UBot v
    SUZero :: SubUsage UZero UZero
    SUZeroMany :: SubMult MMany q -> SubUsage UZero (UMult q)
    SUMult :: SubMult p q -> SubUsage (UMult p) (UMult q)

-- | @MMul p q <= mMul p q@.
subMultToMMul :: foreach (p :: Mult) (q :: Mult) -> SubMult (MMul p q) (mMul p q)
subMultToMMul MOne _ = SMMulL SMOne SMRefl
subMultToMMul MMany MOne = SMMulL SMRefl SMOne
subMultToMMul MMany MMany = SMMany
subMultToMMul MMany (MVar _) = SMMany
subMultToMMul MMany (MMul _ _) = SMMany
subMultToMMul (MVar _) MOne = SMMulL SMRefl SMOne
subMultToMMul (MVar _) MMany = SMMany
subMultToMMul (MVar _) (MVar _) = SMRefl
subMultToMMul (MVar _) (MMul _ _) = SMRefl
subMultToMMul (MMul _ _) MOne = SMMulL SMRefl SMOne
subMultToMMul (MMul _ _) MMany = SMMany
subMultToMMul (MMul _ _) (MVar _) = SMRefl
subMultToMMul (MMul _ _) (MMul _ _) = SMRefl

-- | @mMul p q <= MMul p q@.
subMultFromMMul :: foreach (p :: Mult) (q :: Mult) -> SubMult (mMul p q) (MMul p q)
subMultFromMMul MOne _ = SMMulRR SMRefl
subMultFromMMul MMany MOne = SMMulRL SMRefl
subMultFromMMul MMany MMany = SMMulRL SMRefl
subMultFromMMul MMany (MVar _) = SMMulRL SMRefl
subMultFromMMul MMany (MMul _ _) = SMMulRL SMRefl
subMultFromMMul (MVar _) MOne = SMMulRL SMRefl
subMultFromMMul (MVar _) MMany = SMMulRR SMRefl
subMultFromMMul (MVar _) (MVar _) = SMRefl
subMultFromMMul (MVar _) (MMul _ _) = SMRefl
subMultFromMMul (MMul _ _) MOne = SMMulRL SMRefl
subMultFromMMul (MMul _ _) MMany = SMMulRR SMRefl
subMultFromMMul (MMul _ _) (MVar _) = SMRefl
subMultFromMMul (MMul _ _) (MMul _ _) = SMRefl

-- | Left projection @p <= mMul p q@.
subMultMulL :: foreach (p :: Mult) (q :: Mult) -> SubMult p (mMul p q)
subMultMulL p q = SMTrans (MMul p q) (SMMulRL SMRefl) (subMultToMMul p q)

-- | Right projection @q <= mMul p q@.
subMultMulR :: foreach (p :: Mult) (q :: Mult) -> SubMult q (mMul p q)
subMultMulR p q = SMTrans (MMul p q) (SMMulRR SMRefl) (subMultToMMul p q)

-- | Least upper bound property: @p <= r@ and @q <= r@ implies @mMul p q <= r@.
subMultMulLub :: foreach (p :: Mult) (q :: Mult) -> SubMult p r -> SubMult q r -> SubMult (mMul p q) r
subMultMulLub p q d1 d2 = SMTrans (MMul p q) (subMultFromMMul p q) (SMMulL d1 d2)

-- | Monotonicity of 'mMul'.
subMultMul ::
    foreach (p1 :: Mult) (p2 :: Mult) (q1 :: Mult) (q2 :: Mult) ->
    SubMult p1 p2 ->
    SubMult q1 q2 ->
    SubMult (mMul p1 q1) (mMul p2 q2)
subMultMul p1 p2 q1 q2 dp dq =
    subMultMulLub
        p1
        q1
        (SMTrans p2 dp (subMultMulL p2 q2))
        (SMTrans q2 dq (subMultMulR p2 q2))

-- | Commutativity of 'mMul' up to 'SubMult'.
subMultMulComm :: foreach (p :: Mult) (q :: Mult) -> SubMult (mMul p q) (mMul q p)
subMultMulComm p q = subMultMulLub p q (subMultMulR q p) (subMultMulL q p)

-- | Associativity @mMul (mMul p q) r <= mMul p (mMul q r)@.
subMultMulAssoc :: foreach (p :: Mult) (q :: Mult) (r :: Mult) -> SubMult (mMul (mMul p q) r) (mMul p (mMul q r))
subMultMulAssoc p q r =
    subMultMulLub
        (mMul p q)
        r
        (subMultMulLub p q (subMultMulL p (mMul q r)) (SMTrans (mMul q r) (subMultMulL q r) (subMultMulR p (mMul q r))))
        (SMTrans (mMul q r) (subMultMulR q r) (subMultMulR p (mMul q r)))

-- | Reverse associativity @mMul p (mMul q r) <= mMul (mMul p q) r@.
subMultMulAssocR :: foreach (p :: Mult) (q :: Mult) (r :: Mult) -> SubMult (mMul p (mMul q r)) (mMul (mMul p q) r)
subMultMulAssocR p q r =
    subMultMulLub
        p
        (mMul q r)
        (SMTrans (mMul p q) (subMultMulL p q) (subMultMulL (mMul p q) r))
        (subMultMulLub q r (SMTrans (mMul p q) (subMultMulR p q) (subMultMulL (mMul p q) r)) (subMultMulR (mMul p q) r))

-- | Idempotence @mMul p p <= p@.
subMultMulIdem :: foreach (p :: Mult) -> SubMult (mMul p p) p
subMultMulIdem p = subMultMulLub p p SMRefl SMRefl

-- | Shifting preserves 'SubMult'.
subMultShift :: foreach (c :: Nat) -> SubMult p q -> SubMult (shiftMult c p) (shiftMult c q)
subMultShift _ SMRefl = SMRefl
subMultShift _ SMOne = SMOne
subMultShift _ SMMany = SMMany
subMultShift c (SMTrans mid d1 d2) = SMTrans (shiftMult c mid) (subMultShift c d1) (subMultShift c d2)
subMultShift c (SMMulL d1 d2) = SMMulL (subMultShift c d1) (subMultShift c d2)
subMultShift c (SMMulRL d) = SMMulRL (subMultShift c d)
subMultShift c (SMMulRR d) = SMMulRR (subMultShift c d)

-- | Substitution preserves 'SubMult'.
subMultSubst :: foreach (c :: Nat) (s :: Mult) -> SubMult p q -> SubMult (substMult c s p) (substMult c s q)
subMultSubst _ _ SMRefl = SMRefl
subMultSubst _ _ SMOne = SMOne
subMultSubst _ _ SMMany = SMMany
subMultSubst c s (SMTrans mid d1 d2) = SMTrans (substMult c s mid) (subMultSubst c s d1) (subMultSubst c s d2)
subMultSubst c s (SMMulL d1 d2) = SMMulL (subMultSubst c s d1) (subMultSubst c s d2)
subMultSubst c s (SMMulRL d) = SMMulRL (subMultSubst c s d)
subMultSubst c s (SMMulRR d) = SMMulRR (subMultSubst c s d)

-- | Reflexivity of 'SubUsage'.
subUsageRefl :: foreach (u :: Usage) -> SubUsage u u
subUsageRefl UBot = SUBot
subUsageRefl UZero = SUZero
subUsageRefl (UMult _) = SUMult SMRefl

-- | Transitivity of 'SubUsage'.
subUsageTrans :: foreach (v :: Usage) -> SubUsage u v -> SubUsage v w -> SubUsage u w
subUsageTrans v d1 d2 = case d1 of
    SUBot -> SUBot
    SUZero -> d2
    SUZeroMany dm -> case v of
        UMult q -> case d2 of
            SUMult d2' -> SUZeroMany (SMTrans q dm d2')
    SUMult dm -> case v of
        UMult q -> case d2 of
            SUMult d2' -> SUMult (SMTrans q dm d2')

-- | Shifting preserves 'SubUsage'.
subUsageShift :: foreach (c :: Nat) -> SubUsage u v -> SubUsage (shiftUsage c u) (shiftUsage c v)
subUsageShift _ SUBot = SUBot
subUsageShift _ SUZero = SUZero
subUsageShift c (SUZeroMany d) = SUZeroMany (subMultShift c d)
subUsageShift c (SUMult d) = SUMult (subMultShift c d)

-- | Substitution preserves 'SubUsage'.
subUsageSubst :: foreach (c :: Nat) (s :: Mult) -> SubUsage u v -> SubUsage (substUsage c s u) (substUsage c s v)
subUsageSubst _ _ SUBot = SUBot
subUsageSubst _ _ SUZero = SUZero
subUsageSubst c s (SUZeroMany d) = SUZeroMany (subMultSubst c s d)
subUsageSubst c s (SUMult d) = SUMult (subMultSubst c s d)

-- | @UZero <= UMult MMany@.
subUsageZeroMany :: SubUsage UZero (UMult MMany)
subUsageZeroMany = SUZeroMany SMRefl

-- | Every usage lies below @UMult MMany@.
subUsageMany :: foreach (u :: Usage) -> SubUsage u (UMult MMany)
subUsageMany UBot = SUBot
subUsageMany UZero = subUsageZeroMany
subUsageMany (UMult _) = SUMult SMMany

-- | If @u@ is 'BotFree' and @u <= v@, then @v@ is 'BotFree'.
subUsageBotFreeR :: foreach (v :: Usage) -> BotFree u -> SubUsage u v -> BotFree v
subUsageBotFreeR UZero BFZero SUZero = BFZero
subUsageBotFreeR (UMult q) BFZero (SUZeroMany _) = BFMult q
subUsageBotFreeR (UMult q) (BFMult _) (SUMult _) = BFMult q

-- | Commutativity of 'uAdd'.
uAddComm :: foreach (u :: Usage) (v :: Usage) -> uAdd u v :~: uAdd v u
uAddComm UBot UBot = Refl
uAddComm UBot UZero = Refl
uAddComm UBot (UMult _) = Refl
uAddComm UZero UBot = Refl
uAddComm UZero UZero = Refl
uAddComm UZero (UMult _) = Refl
uAddComm (UMult _) UBot = Refl
uAddComm (UMult _) UZero = Refl
uAddComm (UMult _) (UMult _) = Refl

-- | Associativity of 'uAdd'.
uAddAssoc :: foreach (u :: Usage) (v :: Usage) (w :: Usage) -> uAdd (uAdd u v) w :~: uAdd u (uAdd v w)
uAddAssoc UBot UBot UBot = Refl
uAddAssoc UBot UBot UZero = Refl
uAddAssoc UBot UBot (UMult _) = Refl
uAddAssoc UBot UZero UBot = Refl
uAddAssoc UBot UZero UZero = Refl
uAddAssoc UBot UZero (UMult _) = Refl
uAddAssoc UBot (UMult _) UBot = Refl
uAddAssoc UBot (UMult _) UZero = Refl
uAddAssoc UBot (UMult _) (UMult _) = Refl
uAddAssoc UZero UBot UBot = Refl
uAddAssoc UZero UBot UZero = Refl
uAddAssoc UZero UBot (UMult _) = Refl
uAddAssoc UZero UZero UBot = Refl
uAddAssoc UZero UZero UZero = Refl
uAddAssoc UZero UZero (UMult _) = Refl
uAddAssoc UZero (UMult _) UBot = Refl
uAddAssoc UZero (UMult _) UZero = Refl
uAddAssoc UZero (UMult _) (UMult _) = Refl
uAddAssoc (UMult _) UBot UBot = Refl
uAddAssoc (UMult _) UBot UZero = Refl
uAddAssoc (UMult _) UBot (UMult _) = Refl
uAddAssoc (UMult _) UZero UBot = Refl
uAddAssoc (UMult _) UZero UZero = Refl
uAddAssoc (UMult _) UZero (UMult _) = Refl
uAddAssoc (UMult _) (UMult _) UBot = Refl
uAddAssoc (UMult _) (UMult _) UZero = Refl
uAddAssoc (UMult _) (UMult _) (UMult _) = Refl

-- | Left identity of 'uAdd'.
uAddZeroL :: foreach (u :: Usage) -> uAdd UZero u :~: u
uAddZeroL UBot = Refl
uAddZeroL UZero = Refl
uAddZeroL (UMult _) = Refl

-- | Right identity of 'uAdd'.
uAddZeroR :: foreach (u :: Usage) -> uAdd u UZero :~: u
uAddZeroR UBot = Refl
uAddZeroR UZero = Refl
uAddZeroR (UMult _) = Refl

-- | Monotonicity of 'uAdd'.
subUsageAdd ::
    foreach (u1 :: Usage) (v1 :: Usage) (u2 :: Usage) (v2 :: Usage) ->
    SubUsage u1 v1 ->
    SubUsage u2 v2 ->
    SubUsage (uAdd u1 u2) (uAdd v1 v2)
subUsageAdd UBot _ UBot _ SUBot SUBot = SUBot
subUsageAdd UBot _ UZero _ SUBot _ = SUBot
subUsageAdd UBot v1 (UMult _) v2 SUBot d2 = case d2 of
    SUMult _ -> case v1 of
        UBot -> d2
        UZero -> d2
        UMult _ -> SUMult SMMany
subUsageAdd UZero _ UBot _ d1 SUBot = case d1 of
    SUZero -> SUBot
    SUZeroMany _ -> SUBot
subUsageAdd UZero _ UZero v2 d1 d2 = case d1 of
    SUZero -> case uAddZeroL v2 of Refl -> d2
    SUZeroMany dm -> case d2 of
        SUZero -> SUZeroMany dm
        SUZeroMany _ -> subUsageZeroMany
subUsageAdd UZero _ (UMult _) v2 d1 d2 = case d1 of
    SUZero -> case uAddZeroL v2 of Refl -> d2
    SUZeroMany _ -> case d2 of SUMult _ -> SUMult SMMany
subUsageAdd (UMult _) v1 UBot v2 d1 SUBot = case d1 of
    SUMult _ -> case v2 of
        UBot -> d1
        UZero -> case uAddZeroR v1 of Refl -> d1
        UMult _ -> SUMult SMMany
subUsageAdd (UMult _) v1 UZero _ d1 d2 = case d2 of
    SUZero -> case uAddZeroR v1 of Refl -> d1
    SUZeroMany _ -> case d1 of SUMult _ -> SUMult SMMany
subUsageAdd (UMult _) _ (UMult _) _ (SUMult _) (SUMult _) = SUMult SMRefl

-- | @uAdd UBot u <= u@.
subUsageAddBotL :: foreach (u :: Usage) -> SubUsage (uAdd UBot u) u
subUsageAddBotL UBot = SUBot
subUsageAddBotL UZero = SUBot
subUsageAddBotL (UMult _) = SUMult SMRefl

-- | @uAdd u UBot <= u@.
subUsageAddBotR :: foreach (u :: Usage) -> SubUsage (uAdd u UBot) u
subUsageAddBotR u = case uAddComm u UBot of Refl -> subUsageAddBotL u

-- | When @MMany <= p@, @uAdd (uScale p u) u <= uScale p u@.
subUsageAddManyAbsorb ::
    foreach (p :: Mult) (u :: Usage) ->
    SubMult MMany p ->
    SubUsage (uAdd (uScale p u) u) (uScale p u)
subUsageAddManyAbsorb p u dMany = case p of
    MOne -> case notManyLeOne dMany of {}
    MMany -> case u of
        UBot -> SUBot
        UZero -> SUZero
        UMult _ -> SUMult SMMany
    MVar _ -> case u of
        UBot -> SUBot
        UZero -> SUZero
        UMult q -> SUMult (SMTrans p dMany (subMultMulL p q))
    MMul _ _ -> case u of
        UBot -> SUBot
        UZero -> SUZero
        UMult q -> SUMult (SMTrans p dMany (subMultMulL p q))

-- | Commutativity of 'uSup' up to 'SubUsage'.
uSupComm :: foreach (u :: Usage) (v :: Usage) -> SubUsage (uSup u v) (uSup v u)
uSupComm UBot v = case uSupBotR v of Refl -> subUsageRefl v
uSupComm UZero UBot = SUZero
uSupComm UZero UZero = SUZero
uSupComm UZero (UMult _) = SUMult SMRefl
uSupComm (UMult _) UBot = SUMult SMRefl
uSupComm (UMult _) UZero = SUMult SMRefl
uSupComm (UMult p) (UMult q) = SUMult (subMultMulComm p q)

-- | Left identity of 'uSup'.
uSupBotL :: foreach (u :: Usage) -> uSup UBot u :~: u
uSupBotL _ = Refl

-- | Right identity of 'uSup'.
uSupBotR :: foreach (u :: Usage) -> uSup u UBot :~: u
uSupBotR UBot = Refl
uSupBotR UZero = Refl
uSupBotR (UMult _) = Refl

-- | Left injection @u <= uSup u v@.
subUsageSupL :: foreach (u :: Usage) (v :: Usage) -> SubUsage u (uSup u v)
subUsageSupL UBot _ = SUBot
subUsageSupL UZero UBot = SUZero
subUsageSupL UZero UZero = SUZero
subUsageSupL UZero (UMult _) = subUsageZeroMany
subUsageSupL (UMult _) UBot = SUMult SMRefl
subUsageSupL (UMult _) UZero = SUMult SMMany
subUsageSupL (UMult p) (UMult q) = SUMult (subMultMulL p q)

-- | Right injection @v <= uSup u v@.
subUsageSupR :: foreach (u :: Usage) (v :: Usage) -> SubUsage v (uSup u v)
subUsageSupR u v = subUsageTrans (uSup v u) (subUsageSupL v u) (uSupComm v u)

-- | Exact least upper bound: @u <= w@ and @v <= w@ implies @uSup u v <= w@.
subUsageSupLub ::
    foreach (u :: Usage) (v :: Usage) ->
    SubUsage u w ->
    SubUsage v w ->
    SubUsage (uSup u v) w
subUsageSupLub UBot _ _ d2 = d2
subUsageSupLub UZero UBot d1 _ = d1
subUsageSupLub UZero UZero d1 _ = d1
subUsageSupLub UZero (UMult _) (SUZeroMany dm) _ = SUMult dm
subUsageSupLub (UMult _) UBot d1 _ = d1
subUsageSupLub (UMult _) UZero _ (SUZeroMany dm) = SUMult dm
subUsageSupLub (UMult p) (UMult q) (SUMult d1) (SUMult d2) = SUMult (subMultMulLub p q d1 d2)

-- | Helper: @uScale p UZero == UZero@ for every @p@.
uScaleZero :: foreach (p :: Mult) -> uScale p UZero :~: UZero
uScaleZero MOne = Refl
uScaleZero MMany = Refl
uScaleZero (MVar _) = Refl
uScaleZero (MMul _ _) = Refl

-- | Helper: @uScale p (UMult r) == UMult (mMul p r)@ for every @p@ and @r@.
uScaleMult :: foreach (p :: Mult) (r :: Mult) -> uScale p (UMult r) :~: UMult (mMul p r)
uScaleMult MOne _ = Refl
uScaleMult MMany _ = Refl
uScaleMult (MVar _) _ = Refl
uScaleMult (MMul _ _) _ = Refl

-- | Monotonicity of 'uScale' on all 'BotFree' usages (works for all polymorphic 'Mult').
subUsageScaleBF ::
    foreach (p :: Mult) (q :: Mult) (u :: Usage) (v :: Usage) ->
    BotFree u ->
    SubMult p q ->
    SubUsage u v ->
    SubUsage (uScale p u) (uScale q v)
subUsageScaleBF p q UZero v BFZero _ dv = case uScaleZero p of
    Refl -> case dv of
        SUZero -> case uScaleZero q of Refl -> SUZero
        SUZeroMany dm -> case v of
            UMult r -> case uScaleMult q r of
                Refl -> SUZeroMany (SMTrans r dm (subMultMulR q r))
subUsageScaleBF p q (UMult r1) (UMult r2) (BFMult _) dp (SUMult dr) =
    case uScaleMult p r1 of
        Refl -> case uScaleMult q r2 of
            Refl -> SUMult (subMultMul p q r1 r2 dp dr)

-- | Monotonicity of 'uScale' on concrete @MOne@/@MMany@ even when @u = UBot@.
subUsageScaleConcrete ::
    foreach (p :: Mult) (q :: Mult) (u :: Usage) (v :: Usage) ->
    SubMult p q ->
    SubUsage u v ->
    Either (p :~: MOne) (p :~: MMany) ->
    SubUsage (uScale p u) (uScale q v)
subUsageScaleConcrete _ q u v dp dv (Left Refl) = case u of
    UBot -> SUBot
    UZero -> subUsageScaleBF MOne q UZero v BFZero dp dv
    UMult r -> subUsageScaleBF MOne q (UMult r) v (BFMult r) dp dv
subUsageScaleConcrete _ q u v dp dv (Right Refl) = case u of
    UBot -> case q of
        MOne -> case notManyLeOne dp of {}
        MMany -> case v of
            UBot -> SUZero
            UZero -> SUZero
            UMult _ -> subUsageZeroMany
        MVar _ -> case v of
            UBot -> SUZero
            UZero -> SUZero
            UMult r -> SUZeroMany (SMTrans q dp (subMultMulL q r))
        MMul _ _ -> case v of
            UBot -> SUZero
            UZero -> SUZero
            UMult r -> SUZeroMany (SMTrans q dp (subMultMulL q r))
    UZero -> subUsageScaleBF MMany q UZero v BFZero dp dv
    UMult r -> subUsageScaleBF MMany q (UMult r) v (BFMult r) dp dv

-- | Monotonicity of 'uScaleU' on 'BotFree' usages.
subUsageScaleUBF ::
    foreach (u1 :: Usage) (v1 :: Usage) (u2 :: Usage) (v2 :: Usage) ->
    BotFree u1 ->
    BotFree u2 ->
    SubUsage u1 v1 ->
    SubUsage u2 v2 ->
    SubUsage (uScaleU u1 u2) (uScaleU v1 v2)
subUsageScaleUBF UZero v1 u2 v2 BFZero bfu2 d1 d2 = case d1 of
    SUZero -> SUZero
    SUZeroMany dm -> case v1 of
        UMult q -> case subUsageBotFreeR v2 bfu2 d2 of
            BFZero -> case uScaleZero q of Refl -> SUZero
            BFMult r -> case uScaleMult q r of
                Refl -> SUZeroMany (SMTrans q dm (subMultMulL q r))
subUsageScaleUBF (UMult p) (UMult q) u2 v2 (BFMult _) bfu2 (SUMult dp) d2 =
    subUsageScaleBF p q u2 v2 bfu2 dp d2

-- | Right distributivity: @uScale p (uAdd u v) <= uAdd (uScale p u) (uScale p v)@ for 'BotFree' usages.
subUsageScaleAddDistBF ::
    foreach (p :: Mult) (u :: Usage) (v :: Usage) ->
    BotFree u ->
    BotFree v ->
    SubUsage (uScale p (uAdd u v)) (uAdd (uScale p u) (uScale p v))
subUsageScaleAddDistBF p UZero UZero BFZero BFZero = case uScaleZero p of Refl -> SUZero
subUsageScaleAddDistBF p UZero (UMult r) BFZero (BFMult _) = case uScaleZero p of
    Refl -> case uScaleMult p r of Refl -> SUMult SMRefl
subUsageScaleAddDistBF p (UMult r) UZero (BFMult _) BFZero = case uScaleZero p of
    Refl -> case uScaleMult p r of Refl -> SUMult SMRefl
subUsageScaleAddDistBF p (UMult r1) (UMult r2) (BFMult _) (BFMult _) = case uScaleMult p r1 of
    Refl -> case uScaleMult p r2 of
        Refl -> case uScaleMult p MMany of Refl -> SUMult SMMany

-- | Right distributivity of 'uScaleU' over 'uAdd' for 'BotFree' usages.
subUsageScaleUAddDistRBF ::
    foreach (u :: Usage) (v1 :: Usage) (v2 :: Usage) ->
    BotFree u ->
    BotFree v1 ->
    BotFree v2 ->
    SubUsage (uScaleU u (uAdd v1 v2)) (uAdd (uScaleU u v1) (uScaleU u v2))
subUsageScaleUAddDistRBF UZero _ _ BFZero _ _ = SUZero
subUsageScaleUAddDistRBF (UMult p) v1 v2 (BFMult _) b1 b2 = subUsageScaleAddDistBF p v1 v2 b1 b2

-- | Left distributivity: @uAdd (uScaleU u1 v) (uScaleU u2 v) <= uScaleU (uAdd u1 u2) v@ for 'BotFree' usages.
subUsageScaleUAddDistLBF ::
    foreach (u1 :: Usage) (u2 :: Usage) (v :: Usage) ->
    BotFree u1 ->
    BotFree u2 ->
    BotFree v ->
    SubUsage (uAdd (uScaleU u1 v) (uScaleU u2 v)) (uScaleU (uAdd u1 u2) v)
subUsageScaleUAddDistLBF u1 u2 v b1 b2 bv = case b1 of
    BFZero -> case uAddZeroL u2 of
        Refl -> case uAddZeroL (uScaleU u2 v) of Refl -> subUsageRefl (uScaleU u2 v)
    BFMult p1 -> case b2 of
        BFZero ->
            case uAddZeroR (uScaleU u1 v) of
                Refl -> case uAddZeroR u1 of Refl -> subUsageRefl (uScaleU u1 v)
        BFMult p2 -> case bv of
            BFZero ->
                case uScaleZero p1 of
                    Refl -> case uScaleZero p2 of Refl -> SUZero
            BFMult r ->
                case uScaleMult p1 r of
                    Refl -> case uScaleMult p2 r of Refl -> SUMult SMMany

-- | Associativity of 'uScaleU' on 'BotFree' usages.
subUsageScaleUScaleAssocBF ::
    foreach (u :: Usage) (v :: Usage) (w :: Usage) ->
    BotFree u ->
    BotFree v ->
    BotFree w ->
    SubUsage (uScaleU u (uScaleU v w)) (uScaleU (uScaleU u v) w)
subUsageScaleUScaleAssocBF UZero _ _ BFZero _ _ = SUZero
subUsageScaleUScaleAssocBF (UMult p) UZero _ (BFMult _) BFZero _ =
    case uScaleZero p of Refl -> SUZero
subUsageScaleUScaleAssocBF (UMult p) (UMult q) UZero (BFMult _) (BFMult _) BFZero =
    case uScaleZero q of
        Refl -> case uScaleZero p of
            Refl -> case uScaleMult p q of
                Refl -> case uScaleZero (mMul p q) of Refl -> SUZero
subUsageScaleUScaleAssocBF (UMult p) (UMult q) (UMult r) (BFMult _) (BFMult _) (BFMult _) =
    case uScaleMult q r of
        Refl -> case uScaleMult p (mMul q r) of
            Refl -> case uScaleMult p q of
                Refl -> case uScaleMult (mMul p q) r of
                    Refl -> SUMult (subMultMulAssocR p q r)

-- | Associativity of 'uScale' with 'mMul': @uScale (mMul p q) u <= uScale p (uScale q u)@.
subUsageScaleUMulAssocBF ::
    foreach (p :: Mult) (q :: Mult) (u :: Usage) ->
    BotFree u ->
    SubUsage (uScale (mMul p q) u) (uScale p (uScale q u))
subUsageScaleUMulAssocBF p q UZero BFZero =
    case uScaleZero (mMul p q) of
        Refl -> case uScaleZero q of
            Refl -> case uScaleZero p of Refl -> SUZero
subUsageScaleUMulAssocBF p q (UMult r) (BFMult _) =
    case uScaleMult (mMul p q) r of
        Refl -> case uScaleMult q r of
            Refl -> case uScaleMult p (mMul q r) of
                Refl -> SUMult (subMultMulAssoc p q r)

-- | Fixpoint absorption: @uAdd u (uScaleU d0 (uScale MMany u)) <= uScale MMany u@ for 'BotFree' usages.
subUsageFixAbsorbBF ::
    foreach (d0 :: Usage) (u :: Usage) ->
    BotFree d0 ->
    BotFree u ->
    SubUsage (uAdd u (uScaleU d0 (uScale MMany u))) (uScale MMany u)
subUsageFixAbsorbBF UZero UZero BFZero BFZero = SUZero
subUsageFixAbsorbBF (UMult p) UZero (BFMult _) BFZero =
    case uScaleZero p of Refl -> SUZero
subUsageFixAbsorbBF UZero (UMult _) BFZero (BFMult _) = SUMult SMMany
subUsageFixAbsorbBF (UMult p) (UMult r) (BFMult _) (BFMult _) =
    case uScaleMult p (mMul MMany r) of Refl -> SUMult SMMany

-- | Case split on remaining occurrences when dereferencing a live call-by-need @RLet@.
data DerefSplit (dRest :: Usage) (pm :: Mult) where
    -- | No other occurrences of the bound variable remain: transition @RLet@ to spent.
    DerefLast :: SubUsage dRest UZero -> DerefSplit dRest pm
    -- | Another occurrence remains, forcing @MMany <= pm@: keep @RLet@ live.
    DerefReuse :: SubMult MMany pm -> DerefSplit dRest pm

-- | Split @uAdd dRest uOne <= UMult pm@ into last-use vs reusable binding.
subUsageDerefSplit ::
    foreach (dRest :: Usage) (pm :: Mult) ->
    SubUsage (uAdd dRest uOne) (UMult pm) ->
    DerefSplit dRest pm
subUsageDerefSplit UBot _ _ = DerefLast SUBot
subUsageDerefSplit UZero _ _ = DerefLast SUZero
subUsageDerefSplit (UMult _) _ (SUMult dm) = DerefReuse dm

-- | Decidable sound and complete solver for 'SubMult' (matches @deepSubMult@).
checkSubMult :: foreach (p :: Mult) (q :: Mult) -> Maybe (SubMult p q)
checkSubMult p q = case p of
    MOne -> Just SMOne
    MMul p1 p2 -> case checkSubMult p1 q of
        Just d1 -> case checkSubMult p2 q of
            Just d2 -> Just (SMMulL d1 d2)
            Nothing -> Nothing
        Nothing -> Nothing
    MMany -> case q of
        MMany -> Just SMMany
        MMul q1 q2 -> case checkSubMult p q1 of
            Just d1 -> Just (SMMulRL d1)
            Nothing -> case checkSubMult p q2 of
                Just d2 -> Just (SMMulRR d2)
                Nothing -> Nothing
        MOne -> Nothing
        MVar _ -> Nothing
    MVar i -> case q of
        MMany -> Just SMMany
        MMul q1 q2 -> case checkSubMult p q1 of
            Just d1 -> Just (SMMulRL d1)
            Nothing -> case checkSubMult p q2 of
                Just d2 -> Just (SMMulRR d2)
                Nothing -> Nothing
        MVar j -> case eqNat i j of
            Just Refl -> Just SMRefl
            Nothing -> Nothing
        MOne -> Nothing

-- | Decidable solver for 'SubUsage'.
checkSubUsage :: foreach (u :: Usage) (v :: Usage) -> Maybe (SubUsage u v)
checkSubUsage UBot _ = Just SUBot
checkSubUsage UZero UZero = Just SUZero
checkSubUsage UZero (UMult q) = case checkSubMult MMany q of
    Just dm -> Just (SUZeroMany dm)
    Nothing -> Nothing
checkSubUsage (UMult p) (UMult q) = case checkSubMult p q of
    Just dp -> Just (SUMult dp)
    Nothing -> Nothing
checkSubUsage UZero UBot = Nothing
checkSubUsage (UMult _) UBot = Nothing
checkSubUsage (UMult _) UZero = Nothing

-- ---------------------------------------------------------------------------
-- Semantic 2-element multiplicity semiring and 4-element usage lattice
-- ---------------------------------------------------------------------------

-- | Semantic multiplicities @{1, ω}@.
data SemMult
    = SOne
    | SMany
    deriving (Eq, Show)

-- | Semantic usage lattice @{⊥, 0, 1, ω}@.
data SemUsage
    = SBot
    | SZeroU
    | SOneU
    | SManyU
    deriving (Eq, Show)

-- | Algebraic valuation assigning a 'SemMult' to every multiplicity variable.
data Val
    = VConst SemMult
    | VCons SemMult Val
    deriving (Eq, Show)

-- | Look up a multiplicity variable in an algebraic valuation.
lookupMultVal :: Val -> Nat -> SemMult
lookupMultVal (VConst s) _ = s
lookupMultVal (VCons s _) Zero = s
lookupMultVal (VCons _ vs) (Succ n) = lookupMultVal vs n

-- | Semantic multiplicity product (@max@ on @{1, ω}@).
semMul :: SemMult -> SemMult -> SemMult
semMul SOne q = q
semMul SMany _ = SMany

-- | Semantic usage addition.
semAdd :: SemUsage -> SemUsage -> SemUsage
semAdd SBot SBot = SBot
semAdd SBot SZeroU = SBot
semAdd SZeroU SBot = SBot
semAdd SBot SOneU = SOneU
semAdd SOneU SBot = SOneU
semAdd SBot SManyU = SManyU
semAdd SManyU SBot = SManyU
semAdd SZeroU u = u
semAdd u SZeroU = u
semAdd SOneU SOneU = SManyU
semAdd SOneU SManyU = SManyU
semAdd SManyU SOneU = SManyU
semAdd SManyU SManyU = SManyU

-- | Semantic usage join (exact LUB).
semSup :: SemUsage -> SemUsage -> SemUsage
semSup SBot u = u
semSup u SBot = u
semSup SZeroU SZeroU = SZeroU
semSup SZeroU SOneU = SManyU
semSup SZeroU SManyU = SManyU
semSup SOneU SZeroU = SManyU
semSup SOneU SOneU = SOneU
semSup SOneU SManyU = SManyU
semSup SManyU _ = SManyU

-- | Semantic scaling by a non-zero multiplicity.
semScale :: SemMult -> SemUsage -> SemUsage
semScale SOne u = u
semScale SMany SBot = SZeroU
semScale SMany SZeroU = SZeroU
semScale SMany SOneU = SManyU
semScale SMany SManyU = SManyU

-- | Semantic scaling by a usage.
semScaleU :: SemUsage -> SemUsage -> SemUsage
semScaleU SBot _ = SBot
semScaleU SZeroU _ = SZeroU
semScaleU SOneU u = u
semScaleU SManyU u = semScale SMany u

-- | Semantic order @SOne <= SMany@.
type SemSubMult :: SemMult -> SemMult -> Type
data SemSubMult p q where
    SSMOne :: SemSubMult SOne q
    SSMMany :: SemSubMult SMany SMany

-- | Semantic order on @{⊥, 0, 1, ω}@.
type SemSubUsage :: SemUsage -> SemUsage -> Type
data SemSubUsage u v where
    SSUBot :: SemSubUsage SBot v
    SSUZero :: SemSubUsage SZeroU SZeroU
    SSUZeroMany :: SemSubUsage SZeroU SManyU
    SSUOne :: SemSubUsage SOneU SOneU
    SSUOneMany :: SemSubUsage SOneU SManyU
    SSUMany :: SemSubUsage SManyU SManyU

-- | Evaluate a syntactic 'Mult' under an algebraic valuation.
evalMult :: Val -> Mult -> SemMult
evalMult _ MOne = SOne
evalMult _ MMany = SMany
evalMult rho (MVar x) = lookupMultVal rho x
evalMult rho (MMul p q) = semMul (evalMult rho p) (evalMult rho q)

-- | Embed a semantic multiplicity into 'SemUsage'.
semMultToUsage :: SemMult -> SemUsage
semMultToUsage SOne = SOneU
semMultToUsage SMany = SManyU

-- | Evaluate a syntactic 'Usage' under an algebraic valuation.
evalUsage :: Val -> Usage -> SemUsage
evalUsage _ UBot = SBot
evalUsage _ UZero = SZeroU
evalUsage rho (UMult p) = semMultToUsage (evalMult rho p)

-- | Transitivity of 'SemSubMult'.
semSubMultTrans :: SemSubMult a b -> SemSubMult b c -> SemSubMult a c
semSubMultTrans SSMOne _ = SSMOne
semSubMultTrans SSMMany SSMMany = SSMMany

-- | Soundness of 'SubMult' against every valuation into @{1, ω}@.
subMultSound ::
    foreach (rho :: Val) (p :: Mult) (q :: Mult) ->
    SubMult p q ->
    SemSubMult (evalMult rho p) (evalMult rho q)
subMultSound rho p q d = case d of
    SMRefl -> case evalMult rho p of
        SOne -> SSMOne
        SMany -> SSMMany
    SMOne -> SSMOne
    SMMany -> case evalMult rho p of
        SOne -> SSMOne
        SMany -> SSMMany
    SMTrans mid d1 d2 ->
        semSubMultTrans (subMultSound rho p mid d1) (subMultSound rho mid q d2)
    SMMulL d1 d2 -> case p of
        MMul p1 p2 -> case subMultSound rho p1 q d1 of
            SSMOne -> subMultSound rho p2 q d2
            SSMMany -> SSMMany
    SMMulRL d1 -> case q of
        MMul q1 _ -> case subMultSound rho p q1 d1 of
            SSMOne -> SSMOne
            SSMMany -> SSMMany
    SMMulRR d1 -> case q of
        MMul q1 q2 -> case subMultSound rho p q2 d1 of
            SSMOne -> SSMOne
            SSMMany -> case evalMult rho q1 of
                SOne -> SSMMany
                SMany -> SSMMany

-- | Soundness of 'SubUsage' against every valuation into @{⊥, 0, 1, ω}@.
subUsageSound ::
    foreach (rho :: Val) (u :: Usage) (v :: Usage) ->
    SubUsage u v ->
    SemSubUsage (evalUsage rho u) (evalUsage rho v)
subUsageSound rho u v d = case d of
    SUBot -> SSUBot
    SUZero -> SSUZero
    SUZeroMany dm -> case v of
        UMult q -> case subMultSound rho MMany q dm of
            SSMMany -> SSUZeroMany
    SUMult dp -> case u of
        UMult p -> case v of
            UMult q -> case subMultSound rho p q dp of
                SSMOne -> case evalMult rho q of
                    SOne -> SSUOne
                    SMany -> SSUOneMany
                SSMMany -> SSUMany

-- | Exact soundness of 'mMul'.
mMulSound ::
    foreach (rho :: Val) (p :: Mult) (q :: Mult) ->
    evalMult rho (mMul p q) :~: semMul (evalMult rho p) (evalMult rho q)
mMulSound _ MOne _ = Refl
mMulSound _ MMany MOne = Refl
mMulSound _ MMany MMany = Refl
mMulSound _ MMany (MVar _) = Refl
mMulSound _ MMany (MMul _ _) = Refl
mMulSound rho (MVar x) MOne = case lookupMultVal rho x of
    SOne -> Refl
    SMany -> Refl
mMulSound rho (MVar x) MMany = case lookupMultVal rho x of
    SOne -> Refl
    SMany -> Refl
mMulSound _ (MVar _) (MVar _) = Refl
mMulSound _ (MVar _) (MMul _ _) = Refl
mMulSound rho (MMul p1 p2) MOne = case evalMult rho (MMul p1 p2) of
    SOne -> Refl
    SMany -> Refl
mMulSound rho (MMul p1 p2) MMany = case evalMult rho (MMul p1 p2) of
    SOne -> Refl
    SMany -> Refl
mMulSound _ (MMul _ _) (MVar _) = Refl
mMulSound _ (MMul _ _) (MMul _ _) = Refl

-- | Exact soundness of 'uAdd'.
uAddSound ::
    foreach (rho :: Val) (u :: Usage) (v :: Usage) ->
    evalUsage rho (uAdd u v) :~: semAdd (evalUsage rho u) (evalUsage rho v)
uAddSound _ UBot UBot = Refl
uAddSound _ UBot UZero = Refl
uAddSound rho UBot (UMult p) = case evalMult rho p of
    SOne -> Refl
    SMany -> Refl
uAddSound _ UZero UBot = Refl
uAddSound _ UZero UZero = Refl
uAddSound rho UZero (UMult p) = case evalMult rho p of
    SOne -> Refl
    SMany -> Refl
uAddSound rho (UMult p) UBot = case evalMult rho p of
    SOne -> Refl
    SMany -> Refl
uAddSound rho (UMult p) UZero = case evalMult rho p of
    SOne -> Refl
    SMany -> Refl
uAddSound rho (UMult p) (UMult q) = case evalMult rho p of
    SOne -> case evalMult rho q of
        SOne -> Refl
        SMany -> Refl
    SMany -> case evalMult rho q of
        SOne -> Refl
        SMany -> Refl

-- | Exact soundness of 'uSup'.
uSupSound ::
    foreach (rho :: Val) (u :: Usage) (v :: Usage) ->
    evalUsage rho (uSup u v) :~: semSup (evalUsage rho u) (evalUsage rho v)
uSupSound _ UBot _ = Refl
uSupSound _ UZero UBot = Refl
uSupSound _ UZero UZero = Refl
uSupSound rho UZero (UMult q) = case evalMult rho q of
    SOne -> Refl
    SMany -> Refl
uSupSound rho (UMult p) UBot = case evalMult rho p of
    SOne -> Refl
    SMany -> Refl
uSupSound rho (UMult p) UZero = case evalMult rho p of
    SOne -> Refl
    SMany -> Refl
uSupSound rho (UMult p) (UMult q) = case mMulSound rho p q of
    Refl -> case evalMult rho p of
        SOne -> case evalMult rho q of
            SOne -> Refl
            SMany -> Refl
        SMany -> case evalMult rho q of
            SOne -> Refl
            SMany -> Refl

-- | Reflexivity of 'SemSubUsage'.
semSubUsageRefl :: foreach (u :: SemUsage) -> SemSubUsage u u
semSubUsageRefl SBot = SSUBot
semSubUsageRefl SZeroU = SSUZero
semSubUsageRefl SOneU = SSUOne
semSubUsageRefl SManyU = SSUMany

-- | Soundness of 'uScale' (upper-bounds semantic scaling for every valuation).
uScaleSound ::
    foreach (rho :: Val) (p :: Mult) (u :: Usage) ->
    SemSubUsage (semScale (evalMult rho p) (evalUsage rho u)) (evalUsage rho (uScale p u))
uScaleSound rho MOne u = semSubUsageRefl (evalUsage rho u)
uScaleSound _ MMany UBot = SSUZero
uScaleSound _ MMany UZero = SSUZero
uScaleSound rho MMany (UMult q) = case evalMult rho q of
    SOne -> SSUMany
    SMany -> SSUMany
uScaleSound rho (MVar x) UBot = case lookupMultVal rho x of
    SOne -> SSUBot
    SMany -> SSUZero
uScaleSound rho (MVar x) UZero = case lookupMultVal rho x of
    SOne -> SSUZero
    SMany -> SSUZero
uScaleSound rho (MVar x) (UMult q) = case mMulSound rho (MVar x) q of
    Refl -> case lookupMultVal rho x of
        SOne -> semSubUsageRefl (semMultToUsage (evalMult rho q))
        SMany -> case evalMult rho q of
            SOne -> SSUMany
            SMany -> SSUMany
uScaleSound rho (MMul p1 p2) UBot = case evalMult rho (MMul p1 p2) of
    SOne -> SSUBot
    SMany -> SSUZero
uScaleSound rho (MMul p1 p2) UZero = case evalMult rho (MMul p1 p2) of
    SOne -> SSUZero
    SMany -> SSUZero
uScaleSound rho (MMul p1 p2) (UMult q) = case mMulSound rho (MMul p1 p2) q of
    Refl -> case evalMult rho (MMul p1 p2) of
        SOne -> semSubUsageRefl (semMultToUsage (evalMult rho q))
        SMany -> case evalMult rho q of
            SOne -> SSUMany
            SMany -> SSUMany

-- | Soundness of 'uScaleU' (upper-bounds semantic scaling for every valuation).
uScaleUSound ::
    foreach (rho :: Val) (u :: Usage) (v :: Usage) ->
    SemSubUsage (semScaleU (evalUsage rho u) (evalUsage rho v)) (evalUsage rho (uScaleU u v))
uScaleUSound _ UBot _ = SSUBot
uScaleUSound _ UZero _ = SSUZero
uScaleUSound rho (UMult p) v = case evalMult rho p of
    SOne -> uScaleSound rho p v
    SMany -> uScaleSound rho p v

-- | Refutation: @MMany <= MOne@ is uninhabited.
notManyLeOne :: SubMult MMany MOne -> Void
notManyLeOne d = case subMultSound (VConst SOne) MMany MOne d of {}

-- | Refutation: @UZero <= UMult MOne@ is uninhabited (a linear variable cannot be dropped).
notZeroLeOne :: SubUsage UZero (UMult MOne) -> Void
notZeroLeOne (SUZeroMany d) = notManyLeOne d

-- | Refutation: @UMult MOne <= UZero@ is uninhabited (an erased variable cannot be used).
notOneLeZero :: SubUsage (UMult MOne) UZero -> Void
notOneLeZero d = case d of {}

-- | Refutation: @UMult MMany <= UZero@ is uninhabited.
notManyLeZero :: SubUsage (UMult MMany) UZero -> Void
notManyLeZero d = case d of {}

-- ---------------------------------------------------------------------------
-- Verified dependent-math algebraic instances (U7)
-- ---------------------------------------------------------------------------

semSupManyL :: foreach (x :: SemUsage) -> semSup SManyU x :~: SManyU
semSupManyL SBot = Refl
semSupManyL SZeroU = Refl
semSupManyL SOneU = Refl
semSupManyL SManyU = Refl

semSupAssoc :: foreach (x :: SemUsage) (y :: SemUsage) (z :: SemUsage) -> semSup (semSup x y) z :~: semSup x (semSup y z)
semSupAssoc SBot _ _ = Refl
semSupAssoc SZeroU SBot _ = Refl
semSupAssoc SZeroU SZeroU SBot = Refl
semSupAssoc SZeroU SZeroU SZeroU = Refl
semSupAssoc SZeroU SZeroU SOneU = Refl
semSupAssoc SZeroU SZeroU SManyU = Refl
semSupAssoc SZeroU SOneU SBot = Refl
semSupAssoc SZeroU SOneU SZeroU = Refl
semSupAssoc SZeroU SOneU SOneU = Refl
semSupAssoc SZeroU SOneU SManyU = Refl
semSupAssoc SZeroU SManyU z = case semSupManyL z of Refl -> Refl
semSupAssoc SOneU SBot _ = Refl
semSupAssoc SOneU SZeroU SBot = Refl
semSupAssoc SOneU SZeroU SZeroU = Refl
semSupAssoc SOneU SZeroU SOneU = Refl
semSupAssoc SOneU SZeroU SManyU = Refl
semSupAssoc SOneU SOneU SBot = Refl
semSupAssoc SOneU SOneU SZeroU = Refl
semSupAssoc SOneU SOneU SOneU = Refl
semSupAssoc SOneU SOneU SManyU = Refl
semSupAssoc SOneU SManyU z = case semSupManyL z of Refl -> Refl
semSupAssoc SManyU y z = case semSupManyL y of
    Refl -> case semSupManyL z of
        Refl -> case semSupManyL (semSup y z) of Refl -> Refl

semSupComm :: foreach (x :: SemUsage) (y :: SemUsage) -> semSup x y :~: semSup y x
semSupComm SBot SBot = Refl
semSupComm SBot SZeroU = Refl
semSupComm SBot SOneU = Refl
semSupComm SBot SManyU = Refl
semSupComm SZeroU SBot = Refl
semSupComm SZeroU SZeroU = Refl
semSupComm SZeroU SOneU = Refl
semSupComm SZeroU SManyU = Refl
semSupComm SOneU SBot = Refl
semSupComm SOneU SZeroU = Refl
semSupComm SOneU SOneU = Refl
semSupComm SOneU SManyU = Refl
semSupComm SManyU SBot = Refl
semSupComm SManyU SZeroU = Refl
semSupComm SManyU SOneU = Refl
semSupComm SManyU SManyU = Refl

semSupIdem :: foreach (x :: SemUsage) -> semSup x x :~: x
semSupIdem SBot = Refl
semSupIdem SZeroU = Refl
semSupIdem SOneU = Refl
semSupIdem SManyU = Refl

semSupBotR :: foreach (x :: SemUsage) -> semSup x SBot :~: x
semSupBotR SBot = Refl
semSupBotR SZeroU = Refl
semSupBotR SOneU = Refl
semSupBotR SManyU = Refl

-- | The 4-element semantic usage lattice @(SemUsage, semSup, SBot)@ is a bounded join-semilattice.
semUsageIsBoundedJoinSemilattice :: IsBoundedJoinSemilattice SemUsage semSup SBot
semUsageIsBoundedJoinSemilattice =
    MkIsBoundedJoinSemilattice
        (MkIsJoinSemilattice semSupAssoc semSupComm semSupIdem)
        (\_ -> Refl)
        semSupBotR

semAddZeroL :: foreach (x :: SemUsage) -> semAdd SZeroU x :~: x
semAddZeroL SBot = Refl
semAddZeroL SZeroU = Refl
semAddZeroL SOneU = Refl
semAddZeroL SManyU = Refl

semAddZeroR :: foreach (x :: SemUsage) -> semAdd x SZeroU :~: x
semAddZeroR SBot = Refl
semAddZeroR SZeroU = Refl
semAddZeroR SOneU = Refl
semAddZeroR SManyU = Refl

semAddAssoc :: foreach (x :: SemUsage) (y :: SemUsage) (z :: SemUsage) -> semAdd (semAdd x y) z :~: semAdd x (semAdd y z)
semAddAssoc SBot SBot SBot = Refl
semAddAssoc SBot SBot SZeroU = Refl
semAddAssoc SBot SBot SOneU = Refl
semAddAssoc SBot SBot SManyU = Refl
semAddAssoc SBot SZeroU SBot = Refl
semAddAssoc SBot SZeroU SZeroU = Refl
semAddAssoc SBot SZeroU SOneU = Refl
semAddAssoc SBot SZeroU SManyU = Refl
semAddAssoc SBot SOneU SBot = Refl
semAddAssoc SBot SOneU SZeroU = Refl
semAddAssoc SBot SOneU SOneU = Refl
semAddAssoc SBot SOneU SManyU = Refl
semAddAssoc SBot SManyU SBot = Refl
semAddAssoc SBot SManyU SZeroU = Refl
semAddAssoc SBot SManyU SOneU = Refl
semAddAssoc SBot SManyU SManyU = Refl
semAddAssoc SZeroU y z = case semAddZeroL y of
    Refl -> case semAddZeroL (semAdd y z) of Refl -> Refl
semAddAssoc SOneU SBot SBot = Refl
semAddAssoc SOneU SBot SZeroU = Refl
semAddAssoc SOneU SBot SOneU = Refl
semAddAssoc SOneU SBot SManyU = Refl
semAddAssoc SOneU SZeroU SBot = Refl
semAddAssoc SOneU SZeroU SZeroU = Refl
semAddAssoc SOneU SZeroU SOneU = Refl
semAddAssoc SOneU SZeroU SManyU = Refl
semAddAssoc SOneU SOneU SBot = Refl
semAddAssoc SOneU SOneU SZeroU = Refl
semAddAssoc SOneU SOneU SOneU = Refl
semAddAssoc SOneU SOneU SManyU = Refl
semAddAssoc SOneU SManyU SBot = Refl
semAddAssoc SOneU SManyU SZeroU = Refl
semAddAssoc SOneU SManyU SOneU = Refl
semAddAssoc SOneU SManyU SManyU = Refl
semAddAssoc SManyU SBot SBot = Refl
semAddAssoc SManyU SBot SZeroU = Refl
semAddAssoc SManyU SBot SOneU = Refl
semAddAssoc SManyU SBot SManyU = Refl
semAddAssoc SManyU SZeroU SBot = Refl
semAddAssoc SManyU SZeroU SZeroU = Refl
semAddAssoc SManyU SZeroU SOneU = Refl
semAddAssoc SManyU SZeroU SManyU = Refl
semAddAssoc SManyU SOneU SBot = Refl
semAddAssoc SManyU SOneU SZeroU = Refl
semAddAssoc SManyU SOneU SOneU = Refl
semAddAssoc SManyU SOneU SManyU = Refl
semAddAssoc SManyU SManyU SBot = Refl
semAddAssoc SManyU SManyU SZeroU = Refl
semAddAssoc SManyU SManyU SOneU = Refl
semAddAssoc SManyU SManyU SManyU = Refl

semSubUsageTrans :: SemSubUsage a b -> SemSubUsage b c -> SemSubUsage a c
semSubUsageTrans SSUBot _ = SSUBot
semSubUsageTrans SSUZero d = d
semSubUsageTrans SSUZeroMany SSUMany = SSUZeroMany
semSubUsageTrans SSUOne d = d
semSubUsageTrans SSUOneMany SSUMany = SSUOneMany
semSubUsageTrans SSUMany SSUMany = SSUMany

semAddMonoL ::
    foreach (x1 :: SemUsage) (x2 :: SemUsage) (y :: SemUsage) ->
    SemSubUsage x1 x2 ->
    SemSubUsage (semAdd x1 y) (semAdd x2 y)
semAddMonoL _ x2 y d = case d of
    SSUBot -> case y of
        SBot -> SSUBot
        SZeroU -> SSUBot
        SOneU -> case x2 of
            SBot -> SSUOne
            SZeroU -> SSUOne
            SOneU -> SSUOneMany
            SManyU -> SSUOneMany
        SManyU -> case x2 of
            SBot -> SSUMany
            SZeroU -> SSUMany
            SOneU -> SSUMany
            SManyU -> SSUMany
    SSUZero -> semSubUsageRefl (semAdd SZeroU y)
    SSUZeroMany -> case y of
        SBot -> SSUBot
        SZeroU -> SSUZeroMany
        SOneU -> SSUOneMany
        SManyU -> SSUMany
    SSUOne -> semSubUsageRefl (semAdd SOneU y)
    SSUOneMany -> case y of
        SBot -> SSUOneMany
        SZeroU -> SSUOneMany
        SOneU -> SSUMany
        SManyU -> SSUMany
    SSUMany -> semSubUsageRefl (semAdd SManyU y)

semAddMonoR ::
    foreach (x :: SemUsage) (y1 :: SemUsage) (y2 :: SemUsage) ->
    SemSubUsage y1 y2 ->
    SemSubUsage (semAdd x y1) (semAdd x y2)
semAddMonoR x _ y2 d = case d of
    SSUBot -> case x of
        SBot -> SSUBot
        SZeroU -> SSUBot
        SOneU -> case y2 of
            SBot -> SSUOne
            SZeroU -> SSUOne
            SOneU -> SSUOneMany
            SManyU -> SSUOneMany
        SManyU -> case y2 of
            SBot -> SSUMany
            SZeroU -> SSUMany
            SOneU -> SSUMany
            SManyU -> SSUMany
    SSUZero -> semSubUsageRefl (semAdd x SZeroU)
    SSUZeroMany -> case x of
        SBot -> SSUBot
        SZeroU -> SSUZeroMany
        SOneU -> SSUOneMany
        SManyU -> SSUMany
    SSUOne -> semSubUsageRefl (semAdd x SOneU)
    SSUOneMany -> case x of
        SBot -> SSUOneMany
        SZeroU -> SSUOneMany
        SOneU -> SSUMany
        SManyU -> SSUMany
    SSUMany -> semSubUsageRefl (semAdd x SManyU)

-- | The 4-element usage algebra @(SemUsage, semAdd, SZeroU, SemSubUsage)@ is an ordered monoid.
semUsageIsOrderedMonoid :: IsOrderedMonoid SemUsage semAdd SZeroU SemSubUsage
semUsageIsOrderedMonoid =
    MkIsOrderedMonoid
        (MkIsMonoid (MkIsSemigroup semAddAssoc) semAddZeroL semAddZeroR)
        semSubUsageRefl
        semSubUsageTrans
        semAddMonoL
        semAddMonoR

{- | Bottom-free 3-element semantic usage sub-semiring @{0, 1, ω}@.
Without @⊥@, right distributivity holds unconditionally and all 19 laws of
@Data.Lattice.Order.Dependent.IsPreorderedSemiring@ are satisfied.
-}
data SemBFUsage
    = SBFZero
    | SBFOne
    | SBFMany
    deriving (Eq, Show)

-- | Embed a bottom-free usage grade into 'SemUsage'.
semBFToUsage :: SemBFUsage -> SemUsage
semBFToUsage SBFZero = SZeroU
semBFToUsage SBFOne = SOneU
semBFToUsage SBFMany = SManyU

-- | Addition on @{0, 1, ω}@.
semBFAdd :: SemBFUsage -> SemBFUsage -> SemBFUsage
semBFAdd SBFZero y = y
semBFAdd x SBFZero = x
semBFAdd SBFOne _ = SBFMany
semBFAdd SBFMany _ = SBFMany

-- | Multiplication (scaling) on @{0, 1, ω}@.
semBFMul :: SemBFUsage -> SemBFUsage -> SemBFUsage
semBFMul SBFZero _ = SBFZero
semBFMul SBFOne y = y
semBFMul SBFMany SBFZero = SBFZero
semBFMul SBFMany SBFOne = SBFMany
semBFMul SBFMany SBFMany = SBFMany

-- | Directional preorder on @{0, 1, ω}@ (@0 <= ω@, @1 <= ω@, no symmetry).
type SemBFSubUsage :: SemBFUsage -> SemBFUsage -> Type
data SemBFSubUsage u v where
    SBFUZero :: SemBFSubUsage SBFZero SBFZero
    SBFUZeroMany :: SemBFSubUsage SBFZero SBFMany
    SBFUOne :: SemBFSubUsage SBFOne SBFOne
    SBFUOneMany :: SemBFSubUsage SBFOne SBFMany
    SBFUMany :: SemBFSubUsage SBFMany SBFMany

semBFSubRefl :: foreach (x :: SemBFUsage) -> SemBFSubUsage x x
semBFSubRefl SBFZero = SBFUZero
semBFSubRefl SBFOne = SBFUOne
semBFSubRefl SBFMany = SBFUMany

semBFSubTrans :: SemBFSubUsage a b -> SemBFSubUsage b c -> SemBFSubUsage a c
semBFSubTrans SBFUZero d = d
semBFSubTrans SBFUZeroMany SBFUMany = SBFUZeroMany
semBFSubTrans SBFUOne d = d
semBFSubTrans SBFUOneMany SBFUMany = SBFUOneMany
semBFSubTrans SBFUMany SBFUMany = SBFUMany

semBFAddComm :: foreach (x :: SemBFUsage) (y :: SemBFUsage) -> SemBFSubUsage (semBFAdd x y) (semBFAdd y x)
semBFAddComm SBFZero SBFZero = SBFUZero
semBFAddComm SBFZero SBFOne = SBFUOne
semBFAddComm SBFZero SBFMany = SBFUMany
semBFAddComm SBFOne SBFZero = SBFUOne
semBFAddComm SBFOne SBFOne = SBFUMany
semBFAddComm SBFOne SBFMany = SBFUMany
semBFAddComm SBFMany SBFZero = SBFUMany
semBFAddComm SBFMany SBFOne = SBFUMany
semBFAddComm SBFMany SBFMany = SBFUMany

semBFAddAssocEq :: foreach (x :: SemBFUsage) (y :: SemBFUsage) (z :: SemBFUsage) -> semBFAdd (semBFAdd x y) z :~: semBFAdd x (semBFAdd y z)
semBFAddAssocEq SBFZero _ _ = Refl
semBFAddAssocEq SBFOne SBFZero _ = Refl
semBFAddAssocEq SBFOne SBFOne SBFZero = Refl
semBFAddAssocEq SBFOne SBFOne SBFOne = Refl
semBFAddAssocEq SBFOne SBFOne SBFMany = Refl
semBFAddAssocEq SBFOne SBFMany SBFZero = Refl
semBFAddAssocEq SBFOne SBFMany SBFOne = Refl
semBFAddAssocEq SBFOne SBFMany SBFMany = Refl
semBFAddAssocEq SBFMany SBFZero _ = Refl
semBFAddAssocEq SBFMany SBFOne SBFZero = Refl
semBFAddAssocEq SBFMany SBFOne SBFOne = Refl
semBFAddAssocEq SBFMany SBFOne SBFMany = Refl
semBFAddAssocEq SBFMany SBFMany SBFZero = Refl
semBFAddAssocEq SBFMany SBFMany SBFOne = Refl
semBFAddAssocEq SBFMany SBFMany SBFMany = Refl

semBFMulAssocEq :: foreach (x :: SemBFUsage) (y :: SemBFUsage) (z :: SemBFUsage) -> semBFMul (semBFMul x y) z :~: semBFMul x (semBFMul y z)
semBFMulAssocEq SBFZero _ _ = Refl
semBFMulAssocEq SBFOne _ _ = Refl
semBFMulAssocEq SBFMany SBFZero _ = Refl
semBFMulAssocEq SBFMany SBFOne SBFZero = Refl
semBFMulAssocEq SBFMany SBFOne SBFOne = Refl
semBFMulAssocEq SBFMany SBFOne SBFMany = Refl
semBFMulAssocEq SBFMany SBFMany SBFZero = Refl
semBFMulAssocEq SBFMany SBFMany SBFOne = Refl
semBFMulAssocEq SBFMany SBFMany SBFMany = Refl

semBFMulOneR :: foreach (x :: SemBFUsage) -> semBFMul x SBFOne :~: x
semBFMulOneR SBFZero = Refl
semBFMulOneR SBFOne = Refl
semBFMulOneR SBFMany = Refl

semBFMulZeroR :: foreach (x :: SemBFUsage) -> semBFMul x SBFZero :~: SBFZero
semBFMulZeroR SBFZero = Refl
semBFMulZeroR SBFOne = Refl
semBFMulZeroR SBFMany = Refl

semBFDistL ::
    foreach (x :: SemBFUsage) (y :: SemBFUsage) (z :: SemBFUsage) ->
    SemBFSubUsage (semBFMul x (semBFAdd y z)) (semBFAdd (semBFMul x y) (semBFMul x z))
semBFDistL SBFZero _ _ = SBFUZero
semBFDistL SBFOne y z = semBFSubRefl (semBFAdd y z)
semBFDistL SBFMany SBFZero SBFZero = SBFUZero
semBFDistL SBFMany SBFZero SBFOne = SBFUMany
semBFDistL SBFMany SBFZero SBFMany = SBFUMany
semBFDistL SBFMany SBFOne SBFZero = SBFUMany
semBFDistL SBFMany SBFOne SBFOne = SBFUMany
semBFDistL SBFMany SBFOne SBFMany = SBFUMany
semBFDistL SBFMany SBFMany SBFZero = SBFUMany
semBFDistL SBFMany SBFMany SBFOne = SBFUMany
semBFDistL SBFMany SBFMany SBFMany = SBFUMany

semBFDistR ::
    foreach (x :: SemBFUsage) (y :: SemBFUsage) (z :: SemBFUsage) ->
    SemBFSubUsage (semBFMul (semBFAdd x y) z) (semBFAdd (semBFMul x z) (semBFMul y z))
semBFDistR SBFZero y z = semBFSubRefl (semBFMul y z)
semBFDistR SBFOne SBFZero SBFZero = SBFUZero
semBFDistR SBFOne SBFZero SBFOne = SBFUOne
semBFDistR SBFOne SBFZero SBFMany = SBFUMany
semBFDistR SBFOne SBFOne SBFZero = SBFUZero
semBFDistR SBFOne SBFOne SBFOne = SBFUMany
semBFDistR SBFOne SBFOne SBFMany = SBFUMany
semBFDistR SBFOne SBFMany SBFZero = SBFUZero
semBFDistR SBFOne SBFMany SBFOne = SBFUMany
semBFDistR SBFOne SBFMany SBFMany = SBFUMany
semBFDistR SBFMany SBFZero SBFZero = SBFUZero
semBFDistR SBFMany SBFZero SBFOne = SBFUMany
semBFDistR SBFMany SBFZero SBFMany = SBFUMany
semBFDistR SBFMany SBFOne SBFZero = SBFUZero
semBFDistR SBFMany SBFOne SBFOne = SBFUMany
semBFDistR SBFMany SBFOne SBFMany = SBFUMany
semBFDistR SBFMany SBFMany SBFZero = SBFUZero
semBFDistR SBFMany SBFMany SBFOne = SBFUMany
semBFDistR SBFMany SBFMany SBFMany = SBFUMany

semBFAddMono ::
    foreach (x1 :: SemBFUsage) (x2 :: SemBFUsage) (y1 :: SemBFUsage) (y2 :: SemBFUsage) ->
    SemBFSubUsage x1 x2 ->
    SemBFSubUsage y1 y2 ->
    SemBFSubUsage (semBFAdd x1 y1) (semBFAdd x2 y2)
semBFAddMono _ _ _ _ SBFUZero dy = dy
semBFAddMono _ _ _ _ SBFUZeroMany SBFUZero = SBFUZeroMany
semBFAddMono _ _ _ _ SBFUZeroMany SBFUZeroMany = SBFUZeroMany
semBFAddMono _ _ _ _ SBFUZeroMany SBFUOne = SBFUOneMany
semBFAddMono _ _ _ _ SBFUZeroMany SBFUOneMany = SBFUOneMany
semBFAddMono _ _ _ _ SBFUZeroMany SBFUMany = SBFUMany
semBFAddMono _ _ _ _ SBFUOne SBFUZero = SBFUOne
semBFAddMono _ _ _ _ SBFUOne SBFUZeroMany = SBFUOneMany
semBFAddMono _ _ _ _ SBFUOne SBFUOne = SBFUMany
semBFAddMono _ _ _ _ SBFUOne SBFUOneMany = SBFUMany
semBFAddMono _ _ _ _ SBFUOne SBFUMany = SBFUMany
semBFAddMono _ _ _ _ SBFUOneMany SBFUZero = SBFUOneMany
semBFAddMono _ _ _ _ SBFUOneMany SBFUZeroMany = SBFUOneMany
semBFAddMono _ _ _ _ SBFUOneMany SBFUOne = SBFUMany
semBFAddMono _ _ _ _ SBFUOneMany SBFUOneMany = SBFUMany
semBFAddMono _ _ _ _ SBFUOneMany SBFUMany = SBFUMany
semBFAddMono _ _ _ _ SBFUMany SBFUZero = SBFUMany
semBFAddMono _ _ _ _ SBFUMany SBFUZeroMany = SBFUMany
semBFAddMono _ _ _ _ SBFUMany SBFUOne = SBFUMany
semBFAddMono _ _ _ _ SBFUMany SBFUOneMany = SBFUMany
semBFAddMono _ _ _ _ SBFUMany SBFUMany = SBFUMany

semBFMulMono ::
    foreach (x1 :: SemBFUsage) (x2 :: SemBFUsage) (y1 :: SemBFUsage) (y2 :: SemBFUsage) ->
    SemBFSubUsage x1 x2 ->
    SemBFSubUsage y1 y2 ->
    SemBFSubUsage (semBFMul x1 y1) (semBFMul x2 y2)
semBFMulMono _ _ _ _ SBFUZero _ = SBFUZero
semBFMulMono _ _ _ _ SBFUZeroMany SBFUZero = SBFUZero
semBFMulMono _ _ _ _ SBFUZeroMany SBFUZeroMany = SBFUZeroMany
semBFMulMono _ _ _ _ SBFUZeroMany SBFUOne = SBFUZeroMany
semBFMulMono _ _ _ _ SBFUZeroMany SBFUOneMany = SBFUZeroMany
semBFMulMono _ _ _ _ SBFUZeroMany SBFUMany = SBFUZeroMany
semBFMulMono _ _ _ _ SBFUOne dy = dy
semBFMulMono _ _ _ _ SBFUOneMany SBFUZero = SBFUZero
semBFMulMono _ _ _ _ SBFUOneMany SBFUZeroMany = SBFUZeroMany
semBFMulMono _ _ _ _ SBFUOneMany SBFUOne = SBFUOneMany
semBFMulMono _ _ _ _ SBFUOneMany SBFUOneMany = SBFUOneMany
semBFMulMono _ _ _ _ SBFUOneMany SBFUMany = SBFUMany
semBFMulMono _ _ _ _ SBFUMany SBFUZero = SBFUZero
semBFMulMono _ _ _ _ SBFUMany SBFUZeroMany = SBFUZeroMany
semBFMulMono _ _ _ _ SBFUMany SBFUOne = SBFUMany
semBFMulMono _ _ _ _ SBFUMany SBFUOneMany = SBFUMany
semBFMulMono _ _ _ _ SBFUMany SBFUMany = SBFUMany

-- | The bottom-free semantic usage semiring @{0, 1, ω}@ satisfies all 19 laws of 'IsPreorderedSemiring'.
semBFIsPreorderedSemiring :: IsPreorderedSemiring SemBFUsage semBFAdd SBFZero semBFMul SBFOne SemBFSubUsage
semBFIsPreorderedSemiring =
    MkIsPreorderedSemiring
        semBFSubRefl
        semBFSubTrans
        semBFAddComm
        (\x y z -> case semBFAddAssocEq x y z of Refl -> semBFSubRefl (semBFAdd (semBFAdd x y) z))
        (\x y z -> case semBFAddAssocEq x y z of Refl -> semBFSubRefl (semBFAdd (semBFAdd x y) z))
        semBFSubRefl
        semBFSubRefl
        (\x y z -> case semBFMulAssocEq x y z of Refl -> semBFSubRefl (semBFMul (semBFMul x y) z))
        (\x y z -> case semBFMulAssocEq x y z of Refl -> semBFSubRefl (semBFMul (semBFMul x y) z))
        semBFSubRefl
        semBFSubRefl
        (\x -> case semBFMulOneR x of Refl -> semBFSubRefl x)
        (\x -> case semBFMulOneR x of Refl -> semBFSubRefl x)
        (\_ -> SBFUZero)
        (\x -> case semBFMulZeroR x of Refl -> SBFUZero)
        semBFDistL
        semBFDistR
        semBFAddMono
        semBFMulMono
