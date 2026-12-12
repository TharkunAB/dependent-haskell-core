{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Compare checked linear port ownership with the tier of the erased lambda.
module DepLinearTier (linearTierTests) where

import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Comb.Lambda (rtermToLam)
import DHCore.Dep.EraseThm.Step (eraseTerm)
import DHCore.Dep.Hilbert.Substructural (TierLe (..), classifyPTierMinimal, classifyPTierSound)
import DHCore.Dep.Hilbert.SubstructuralSyntax (classifyPTier, countFreeP, ltermToPTerm)
import DHCore.Dep.Linear.Mult (Mult (..), Usage (..))
import DHCore.Dep.Linear.Tier (checkLambdaPort, checkLambdaPortOne, checkOneLambda, oneLambdaInBCI, oneLambdaUsage)
import DHCore.Dep.Linear.TierUsage (binderUsageAllowed, binderUsageToOk, classifiedBinderUsage)
import DHCore.Dep.Linear.TypedUsage (MultOfTy (..), TypedUsageOk (..), checkTypedUsageClosed)
import DHCore.Dep.Syntax (Expr (..), TermMode (..), Ty (..), unmatchableTy)
import DHCore.Dep.Typing (Entry (..))
import Data.Logic.Hilbert.Dependent (PTerm (..), Tier (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | Require type and usage derivations before checking the BCI proof.
qualifiesBCI :: foreach (e :: Expr) -> Bool
qualifiesBCI e = case checkClosed [] e of
    Just (Checked _ _ d) -> case checkTypedUsageClosed [] e d of
        Just u -> case checkOneLambda u of
            Just fragment -> case oneLambdaUsage [] [] Zero e fragment of
                Refl -> case classifyPTierMinimal TierBCI (ltermToPTerm (rtermToLam [] (eraseTerm e))) (oneLambdaInBCI [] [] e fragment) of
                    TLRefl -> True
            Nothing -> False
        Nothing -> False
    Nothing -> False

-- | Check the first lambda's One parameter without requiring the whole body to be BCI.
ownedFirstPort :: foreach (e :: Expr) -> Bool
ownedFirstPort (ELam mode TMultOne a b) = case checkClosed [] (ELam mode TMultOne a b) of
    Just (Checked _ _ d) -> case checkTypedUsageClosed [] (ELam mode TMultOne a b) d of
        Just (TUOLam _ MOOne use bound) -> case checkLambdaPortOne [] [ETerm a] Zero b use bound of
            Just Refl -> True
            Nothing -> False
        Nothing -> False
    Nothing -> False
ownedFirstPort _ = False

-- | A syntactic single use scaled by Many cannot certify a linear port.
rejectScaledPort :: foreach (e :: Expr) -> Bool
rejectScaledPort (ELam mode TMultMany a b) = case checkClosed [] (ELam mode TMultMany a b) of
    Just (Checked _ _ d) -> case checkTypedUsageClosed [] (ELam mode TMultMany a b) d of
        Just (TUOLam _ MOMany use _) -> case checkLambdaPort [] [ETerm a] Zero b use of
            Just _ -> False
            Nothing -> True
        Nothing -> False
    Nothing -> False
rejectScaledPort _ = False

-- | Check every tier against the saturated grades and three excluded grades.
testBinderUsageMatrix :: Bool
testBinderUsageMatrix =
    let grades = [UZero, UMult MOne, UMult MMany, UBot, UMult (MVar Zero), UMult (MMul MOne MOne)]
        allowed tier = map (binderUsageAllowed tier) grades
     in map allowed [TierBCI, TierBCK, TierBCIW, TierSK]
            == [ [False, True, False, False, False, False]
               , [True, True, False, False, False, False]
               , [False, True, True, False, False, False]
               , [True, True, True, False, False, False]
               ]

-- | Reconstruct the binder witness at the computed tier of a classified lambda.
testClassifiedBinderUsage :: Bool
testClassifiedBinderUsage =
    let v = PVar Zero
        dropped = PVar (Succ Zero)
        copied = PApp v (PApp v v)
        mixed = PApp (PLam dropped) (PApp v v)
        check :: foreach (body :: PTerm) (tier :: Tier) -> Bool
        check body tier =
            classifyPTier (PLam body) == tier
                && ( binderUsageToOk (classifyPTier (PLam body)) (countFreeP Zero body)
                        (classifiedBinderUsage body (classifyPTierSound (PLam body)))
                        `seq` True
                   )
     in check v TierBCI && check dropped TierBCK && check copied TierBCIW && check mixed TierSK

-- | Scope-sensitive controls for the ordinary lambda fragment and all four tiers.
linearTierTests :: List (Tuple2 String Bool)
linearTierTests =
    let a = TMatchability
        oneTy = TArr ModeP unmatchableTy TMultOne
        manyTy = TArr ModeP unmatchableTy TMultMany
        t = oneTy a a
        h = oneTy a t
        f = manyTy a (manyTy a (oneTy a a))
        lam = ELam ModeP TMultOne
        many = ELam ModeP TMultMany
        v0 = EVar Zero
        v1 = EVar (Succ Zero)
        v2 = EVar (Succ (Succ Zero))
        v3 = EVar (Succ (Succ (Succ Zero)))
        ident = lam a v0
        compose = lam t (lam t (lam a (EApp v2 (EApp v1 v0))))
        reorder = lam h (lam a (lam a (EApp (EApp v2 v0) v1)))
        affine = lam a (many a v1)
        relevant = lam a (lam f (many a (EApp (EApp (EApp v1 v0) v0) v2)))
        unrestricted = lam a (lam f (many a (many a (EApp (EApp (EApp v2 v1) v1) v3))))
        scaled = many a (lam (manyTy a a) (EApp v0 v1))
        tier e = classifyPTier (ltermToPTerm (rtermToLam [] (eraseTerm e)))
     in [ ("tier proof: One identity, composition, and argument reordering", qualifiesBCI ident && qualifiesBCI compose && qualifiesBCI reorder)
        , ("tier proof: One port in an affine worker", ownedFirstPort affine && tier affine == TierBCK)
        , ("tier proof: One port in a relevant worker", ownedFirstPort relevant && tier relevant == TierBCIW)
        , ("tier proof: One port in an unrestricted worker", ownedFirstPort unrestricted && tier unrestricted == TierSK)
        , ("tier proof: reject a port used in an operand scaled by Many", rejectScaledPort scaled)
        , ("tier proof: allowed saturated grades and excluded bottom/symbolic grades", testBinderUsageMatrix)
        , ("tier proof: recover the binder witness from its classified saturated grade", testClassifiedBinderUsage)
        ]
