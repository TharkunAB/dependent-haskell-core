{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Replay mixed one-point applications with exact per-group lowering evidence.
module DepMixedTier (mixedTierTests) where

import DHCore.Dep.Hilbert.Substructural (
    ClosedP,
    MixedBatch (..),
    PWhnfStepsTo,
    PWhnfToLam (..),
    VarsBelowP (..),
    lowerOnePointBitsRoundTrip,
    mixedBatchProbe,
    mixedBatchWhnf,
    whnfStepsPSound,
 )
import Data.Kind (Type)
import Data.Logic.Hilbert.Dependent (PTerm (..), Tier (..), substP)
import Data.Logic.Hilbert.OnePoint.Dependent (BetaTree, Bit, basisLeaf, decodeBetaBits, expandBetaTree)
import Data.Logic.Hilbert.Substructural.Dependent (appVarsP, lowerPTermToOnePoint, lowerPTermToOnePointBits, tierBasis, whnfStepsP)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality (sym, trans, (:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | Retain a computed value with its defining equality.
reveal :: forall {a :: Type}. foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

-- | Return the expansion of exactly the tree selected by the emitted bits.
type Lowered :: PTerm -> Type
data Lowered source where
    Lowered :: foreach (decoded :: PTerm) -> MixedBatch source decoded -> Lowered source

withLowered ::
    forall out.
    foreach (tier :: Tier) (source :: PTerm) ->
    ( foreach (tree :: BetaTree) (bits :: List Bit) ->
      lowerPTermToOnePoint tier source :~: Just tree ->
      lowerPTermToOnePointBits tier source :~: Just bits ->
      out
    ) ->
    Maybe out
withLowered tier source use = case reveal (lowerPTermToOnePoint tier source) of
    Reveal Nothing _ -> Nothing
    Reveal (Just tree) lowerTree -> case reveal (lowerPTermToOnePointBits tier source) of
        Reveal Nothing _ -> Nothing
        Reveal (Just bits) lowerBits -> case reveal (decodeBetaBits bits) of
            Reveal Nothing _ -> Nothing
            Reveal (Just parsed) decoded -> case trans (sym decoded) (lowerOnePointBitsRoundTrip tier source tree bits lowerTree lowerBits) of
                Refl -> Just (use parsed bits lowerTree lowerBits)

lowerPart :: foreach (tier :: Tier) (source :: PTerm) -> ClosedP source -> Maybe (Lowered source)
lowerPart tier source closed =
    withLowered
        tier
        source
        ( \tree bits lowerTree lowerBits ->
            Lowered (expandBetaTree (basisLeaf (tierBasis tier)) tree) (MixedPart tier source tree bits closed lowerTree lowerBits)
        )

lowerLet ::
    foreach (tier :: Tier) (body :: PTerm) (previous :: PTerm) (decodedPrevious :: PTerm) ->
    ClosedP (PLam body) ->
    MixedBatch previous decodedPrevious ->
    Maybe (Lowered (substP Zero previous body))
lowerLet tier body previous decodedPrevious closed predecessor =
    withLowered
        tier
        (PLam body)
        ( \tree bits lowerTree lowerBits ->
            Lowered
                (PApp (expandBetaTree (basisLeaf (tierBasis tier)) tree) decodedPrevious)
                (MixedLet tier body tree bits previous closed lowerTree lowerBits predecessor)
        )

-- | Switch the two arguments given to the supplied function.
swap :: PTerm
swap = PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))))

closedSwap :: ClosedP swap
closedSwap =
    VBPLam
        (VBPLam (VBPLam (VBPApp (VBPApp (VBPVar (LESucc (LESucc (LESucc LEZero)))) (VBPVar (LESucc LEZero))) (VBPVar (LESucc (LESucc LEZero))))))

-- | Select the second argument. This is also the Scott encoding of True.
second :: PTerm
second = PLam (PLam (PVar Zero))

closedSecond :: ClosedP second
closedSecond = VBPLam (VBPLam (VBPVar (LESucc LEZero)))

-- | Select the first argument. This is also the Scott encoding of False.
first :: PTerm
first = PLam (PLam (PVar (Succ Zero)))

closedFirst :: ClosedP first
closedFirst = VBPLam (VBPLam (VBPVar (LESucc (LESucc LEZero))))

-- | A closed computation whose head step reproduces itself.
selfApply :: PTerm
selfApply = PLam (PApp (PVar Zero) (PVar Zero))

closedSelfApply :: ClosedP selfApply
closedSelfApply = VBPLam (VBPApp (VBPVar (LESucc LEZero)) (VBPVar (LESucc LEZero)))

-- | Demand a nonempty trace constructed by the simulation.
usedStep :: PWhnfStepsTo f a -> Bool
usedStep StarRefl = False
usedStep (StarStep _ _) = True

-- | Exact step budgets for the source before and after two probes.
five, seven :: Nat
five = Succ (Succ (Succ (Succ (Succ Zero))))
seven = Succ (Succ five)

-- | Check both the lambda endpoint and the selected observable probe.
observe ::
    foreach (source :: PTerm) (decoded :: PTerm) (expected :: Nat) ->
    MixedBatch source decoded ->
    Bool
observe source decoded expected batch = case reveal (whnfStepsP five source) of
    Reveal (PLam _) Refl ->
        case mixedBatchWhnf source decoded batch (whnfStepsPSound five source) of
            PWhnfToLam _ trace -> usedStep trace && observeProbe source decoded expected batch
    _ -> False

observeProbe ::
    foreach (source :: PTerm) (decoded :: PTerm) (expected :: Nat) ->
    MixedBatch source decoded ->
    Bool
observeProbe source decoded expected batch =
    let probes = Succ (Succ Zero)
     in case reveal (whnfStepsP seven (appVarsP source probes)) of
            Reveal (PVar tag) Refl ->
                tag == expected
                    && usedStep
                        ( mixedBatchProbe
                            source
                            decoded
                            probes
                            batch
                            (whnfStepsPSound seven (appVarsP source probes))
                        )
            _ -> False

-- | Substitute the two source callers, and preserve the lazy links on the decoded side.
observeTwoLets ::
    foreach (sndCode :: PTerm) (trueCode :: PTerm) ->
    MixedBatch second sndCode ->
    MixedBatch second trueCode ->
    Bool
observeTwoLets sndCode trueCode sndPart truePart = case reveal swap of
    Reveal (PLam body) Refl ->
        case lowerLet TierBCI body second sndCode closedSwap sndPart of
            Nothing -> False
            Just (Lowered firstLink firstBatch) ->
                case lowerLet TierBCI (PVar Zero) (substP Zero second body) firstLink (VBPLam (VBPVar (LESucc LEZero))) firstBatch of
                    Nothing -> False
                    Just (Lowered lastLink lastBatch) ->
                        case lowerPart TierBCIW (PApp selfApply selfApply) (VBPApp closedSelfApply closedSelfApply) of
                            Nothing -> False
                            Just (Lowered omegaCode omegaPart) ->
                                observe
                                    (PApp (PApp (substP Zero (substP Zero second body) (PVar Zero)) second) (PApp selfApply selfApply))
                                    (PApp (PApp lastLink trueCode) omegaCode)
                                    (Succ Zero)
                                    (MixedApply (MixedApply lastBatch truePart) omegaPart)
    _ -> False

-- | Swap a lazy projection's arguments and distinguish the resulting probe.
mixedTierTests :: List (Tuple2 String Bool)
mixedTierTests =
    case (lowerPart TierBCI swap closedSwap, lowerPart TierBCK second closedSecond, lowerPart TierSK second closedSecond) of
        (Just (Lowered swapCode swapPart), Just (Lowered sndCode sndPart), Just (Lowered trueCode truePart)) ->
            [
                ( "mixed tier: swap selects True before a divergent second operand"
                , case lowerPart TierBCIW (PApp selfApply selfApply) (VBPApp closedSelfApply closedSelfApply) of
                    Nothing -> False
                    Just (Lowered omegaCode omegaPart) ->
                        observe
                            (PApp (PApp (PApp swap second) second) (PApp selfApply selfApply))
                            (PApp (PApp (PApp swapCode sndCode) trueCode) omegaCode)
                            (Succ Zero)
                            (MixedApply (MixedApply (MixedApply swapPart sndPart) truePart) omegaPart)
                )
            ,
                ( "mixed tier: exchanging the two values changes the selected probe"
                , case lowerPart TierBCK first closedFirst of
                    Nothing -> False
                    Just (Lowered falseCode falsePart) ->
                        observe
                            (PApp (PApp (PApp swap second) first) second)
                            (PApp (PApp (PApp swapCode sndCode) falseCode) trueCode)
                            Zero
                            (MixedApply (MixedApply (MixedApply swapPart sndPart) falsePart) truePart)
                )
            , ("mixed tier: two source substitutions preserve the bound predecessor", observeTwoLets sndCode trueCode sndPart truePart)
            ]
        _ -> [("mixed tier: exact closed group lowering", False)]
