{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime and derivation-forcing tests for Slice 9f graded linearity
("DHCore.Dep.Linear").
-}
module DepLinear (linearTests) where

import DHCore.Dep.EraseThm.CallByNeed (NeedCtx (..), NeedCtxReady (..), NeedStep (..))
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (RValue (..))
import DHCore.Dep.Linear
import DHCore.Dep.Sig (Is (..), Lookup (..))
import DHCore.Dep.Step (Step (..))
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Syntax (Expr (..), MatchFlag (..), SlotTag (..), Ty (..))
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

isJust :: Maybe a -> Bool
isJust (Just _) = True
isJust Nothing = False

isNothing :: Maybe a -> Bool
isNothing Nothing = True
isNothing (Just _) = False

-- | Linear swap expression @\p -> case p of MkLPair x y -> MkLPair y x@.
swapExpr :: Expr
swapExpr = ELam pairTy (ECase (EVar Zero) pairTy [ELam natTy (ELam natTy (mkPairE (EVar Zero) (EVar (Succ Zero))))])

-- | Unrestricted payload duplication from linear @Ur@.
urDupExpr :: Expr
urDupExpr = ELam urTy (ECase (EVar Zero) pairTy [ELam natTy (mkPairE (EVar Zero) (EVar Zero))])

-- | Unrestricted payload drop from linear @Ur@.
urDropExpr :: Expr
urDropExpr = ELam urTy (ECase (EVar Zero) unitTy [ELam natTy mkUnitE])

-- | Linear @LVec@ cons expression.
lvecConsExpr :: Expr
lvecConsExpr = ELam natTy (ELam lvecTy (mkLVConsE (TPro dNat Zero [] []) (EVar (Succ Zero)) (EVar Zero)))

-- | Multiplicity-polymorphic application @\f x -> f x@.
polyAppExpr :: Expr
polyAppExpr = ELam (TArr (TTm (EMatch Unmatchable)) natTy natTy) (ELam natTy (EApp (EVar (Succ Zero)) (EVar Zero)))

-- | Linear @Region@ consumer @\r -> case r of MkRegion n -> n@.
regionUseExpr :: Expr
regionUseExpr = ELam regionTy (ECase (EVar Zero) natTy [ELam natTy (EVar Zero)])

-- | Force call-by-name usage preservation on @(\x -> x) Z --> Z@.
testCbnUsageStep :: Bool
testCbnUsageStep =
    let srcOk :: UsageOk LinTestSig [] linAppIdExpr (LCon dNat) []
        srcOk = UApp (Is MOne) linIdOk (UCon (LThere (LThere LHere)) LHere (FUsNil (Is [])))
     in case usageStep [] linAppIdExpr SBeta srcOk of
            UsageStepResult _ (UCon _ LHere (FUsNil (Is []))) SCNil -> True

-- | Force call-by-need single-use theorem: @NBeta@ then @NDeref@ lands in 'NULetSpent'.
testCallByNeedSingleUse :: Bool
testCallByNeedSingleUse = case singleUseLinearThunk of
    SingleUseTrace (NULetSpent _ (RVCon ReadyEnd) _ _ SUZero) _ -> True
    SingleUseTrace _ _ -> False

-- | Minimal single-datatype @Nat@ signature for retained 'foreach' selector tests.
natOnlySig :: LinSig
natOnlySig = (MkLinCon [] [] : MkLinCon (TagTm : []) (MkLinField MOne (LCon Zero) : []) : []) : []

-- | Closed existential @Nat@ package witness for 'testCloseFramesUsage' and 'testPlugErasureUsage'.
testPkgExpr :: Expr
testPkgExpr = EPack (TCon Zero) (TCon Zero) (ECon Zero Zero [] [] [] [] [])

-- | Force closing one suspended existential frame via 'closeFramesUsageOk'.
testCloseFramesUsage :: Bool
testCloseFramesUsage =
    let dp :: UsageOk natOnlySig [] testPkgExpr (LExists (LCon Zero)) []
        dp = UPack (UCon LHere LHere (FUsNil (Is [])))
        body :: NeedUsageOk (eraseLinSig natOnlySig) (eraseLEnv [LETerm (LCon Zero), LEIrrel]) (RVar Zero) (LCon (Succ Zero)) [UMult MOne, UZero]
        body = NUVar (Is (eraseLEnv [LETerm (LCon Zero), LEIrrel])) (Is Zero) LHere
        frames :: FramesUsageOk natOnlySig [LETerm (LCon Zero), LEIrrel] [] [testPkgExpr] [UMult MOne, UZero] []
        frames = FramesCons (Is MOne) dp (SUMult SMRefl) SUZero (FramesNil SLNil)
     in case closeFramesUsageOk natOnlySig (testPkgExpr : []) frames body (subCtxRefl (UMult MOne : UZero : [])) of
            NeedStepResult _ (NUCon _ LHere (RFUsNil (Is []))) SCNil -> True

-- | Force graded observer plugging erasure agreement via 'plugErasureUsageOk'.
testPlugErasureUsage :: Bool
testPlugErasureUsage =
    let dp :: UsageOk natOnlySig [] testPkgExpr (LExists (LCon Zero)) []
        dp = UPack (UCon LHere LHere (FUsNil (Is [])))
        de :: UsageOk natOnlySig [LETerm (LCon Zero), LEIrrel] (EVar Zero) (LCon Zero) [UMult MOne, UZero]
        de = UVar (Is [LETerm (LCon Zero), LEIrrel]) (Is Zero) LHere
        dframe :: UsageOk natOnlySig [LETerm (LCon Zero)] (ECon Zero (Succ Zero) [] [TagTm] [] [] [EVar Zero]) (LCon Zero) [UMult MOne]
        dframe = UCon LHere (LThere LHere) (FUsTm (Is MOne) (UVar (Is [LETerm (LCon Zero)]) (Is Zero) LHere) (FUsNil (Is [LETerm (LCon Zero)])))
     in case plugErasureUsageOk natOnlySig testPkgExpr (EVar Zero) (ECon Zero (Succ Zero) [] (TagTm : []) [] [] (EVar Zero : [])) MOne dp de (SUMult SMRefl) SUZero dframe of
            NeedStepResult _ (NUCon _ (LThere LHere) (RFUsTm (Is MOne) (NUCon _ LHere (RFUsNil (Is []))) (RFUsNil (Is [])))) SCNil -> True
            NeedStepResult _ _ _ -> False

-- | Force call-by-need reusable @MMany@ binding surviving 'NDeref' while staying 'NULetLive'.
testCallByNeedReusableMany :: Bool
testCallByNeedReusableMany =
    let natCon = LThere (LThere (LThere LHere))
        dIdVal :: NeedUsageOk (eraseLinSig LinTestSig) [] (RLam (RVar Zero)) (LArr MOne (LCon (Succ dNat)) (LCon (Succ dNat))) []
        dIdVal = NULam (NUVar (Is [LETerm (LCon (Succ dNat))]) (Is Zero) LHere) (SUMult SMRefl)
        dBody2 ::
            NeedUsageOk
                (eraseLinSig LinTestSig)
                [LETerm (LArr MOne (LCon (Succ dNat)) (LCon (Succ dNat)))]
                (RApp (RVar Zero) (RApp (RVar Zero) (RCon (Succ dNat) Zero [] [])))
                (LCon (Succ dNat))
                [UMult MMany]
        dBody2 =
            NUApp
                (Is MOne)
                (NUVar (Is [LETerm (LArr MOne (LCon (Succ dNat)) (LCon (Succ dNat)))]) (Is Zero) LHere)
                ( NUApp
                    (Is MOne)
                    (NUVar (Is [LETerm (LArr MOne (LCon (Succ dNat)) (LCon (Succ dNat)))]) (Is Zero) LHere)
                    (NUCon natCon LHere (RFUsNil (Is [LETerm (LArr MOne (LCon (Succ dNat)) (LCon (Succ dNat)))])))
                )
        dLet2 ::
            NeedUsageOk
                (eraseLinSig LinTestSig)
                []
                (RLet (RLam (RVar Zero)) (RApp (RVar Zero) (RApp (RVar Zero) (RCon (Succ dNat) Zero [] []))))
                (LCon (Succ dNat))
                []
        dLet2 = NULetLive (Is MMany) dIdVal dBody2 (SUMult SMRefl)
     in case needUsagePreserve
            (RLet (RLam (RVar Zero)) (RApp (RVar Zero) (RApp (RVar Zero) (RCon (Succ dNat) Zero [] []))))
            dLet2
            (NDeref (Is (NCApp NCHole (RApp (RVar Zero) (RCon (Succ dNat) Zero [] [])))) RVLam (NCRApp NCRHole)) of
            NeedStepResult _ (NULetLive (Is MMany) _ _ _) SCNil -> True
            NeedStepResult _ _ _ -> False

-- | All Slice 9f Phase 2a runtime and proof-forcing tests.
linearTests :: List (Tuple2 String Bool)
linearTests =
    [ ("linear semiring: 1 <= 1, 1 <= Many, Many <= Many", isJust (checkSubMult MOne MOne) && isJust (checkSubMult MOne MMany) && isJust (checkSubMult MMany MMany))
    , ("linear semiring: reject Many <= 1 (no symmetry)", isNothing (checkSubMult MMany MOne))
    , ("linear semiring: polymorphic m <= m and m <= m * n", isJust (checkSubMult (MVar Zero) (MVar Zero)) && isJust (checkSubMult (MVar Zero) (MMul (MVar Zero) (MVar (Succ Zero)))))
    , ("linear semiring: reject Many <= m and m <= 1", isNothing (checkSubMult MMany (MVar Zero)) && isNothing (checkSubMult (MVar Zero) MOne))
    , ("linear usage: UBot + UZero == UBot and UBot + UMany == UMany", uAdd UBot UZero == UBot && uAdd UBot uMany == uMany && uAdd uMany UBot == uMany)
    , ("linear usage: uScale Many UBot == UZero (lazy call-by-name safety)", uScale MMany UBot == UZero && uScale MOne UBot == UBot)
    , ("linear usage: reject UZero <= uOne and uOne <= UZero", isNothing (checkSubUsage UZero uOne) && isNothing (checkSubUsage uOne UZero))
    , ("linear usage: accept UZero <= uMany and UBot <= uOne", isJust (checkSubUsage UZero uMany) && isJust (checkSubUsage UBot uOne))
    , ("linear checker: accept linear id", isJust (checkUsageClosed linTestSig (ELam natTy (EVar Zero)) (LArr MOne (LCon dNat) (LCon dNat))))
    , ("linear checker: accept linear pair swap", isJust (checkUsageClosed linTestSig swapExpr (LArr MOne (LCon dPair) (LCon dPair))))
    , ("linear checker: accept Ur dup and drop under linear Ur", isJust (checkUsageClosed linTestSig urDupExpr (LArr MOne (LCon dUr) (LCon dPair))) && isJust (checkUsageClosed linTestSig urDropExpr (LArr MOne (LCon dUr) (LCon dUnit))))
    , ("linear checker: accept linear LVec cons", isJust (checkUsageClosed linTestSig lvecConsExpr (LArr MOne (LCon dNat) (LArr MOne (LCon dLVec) (LCon dLVec)))))
    , ("linear checker: accept multiplicity-polymorphic app", isJust (checkUsageClosed linTestSig polyAppExpr (LArr MOne (LArr (MVar Zero) (LCon dNat) (LCon dNat)) (LArr (MVar Zero) (LCon dNat) (LCon dNat)))))
    , ("linear checker: accept dependent foreach (n %1 :: Nat) -> Tag n %1 -> LPair", isJust (checkUsageClosed linTestSig forEachLinearExpr (LArr MOne (LCon dNat) (LArr MOne (LCon dTag) (LCon dPair)))))
    , ("linear checker: accept Region linear handle consumer", isJust (checkUsageClosed linTestSig regionUseExpr (LArr MOne (LCon dRegion) (LCon dNat))))
    , ("linear checker: reject dup at MOne, accept at MMany", isNothing (checkUsageClosed linTestSig dupExpr (LArr MOne (LCon dNat) (LCon dPair))) && isJust (checkUsageClosed linTestSig dupExpr (LArr MMany (LCon dNat) (LCon dPair))))
    , ("linear checker: reject drop at MOne, accept at MMany", isNothing (checkUsageClosed linTestSig dropExpr (LArr MOne (LCon dNat) (LCon dUnit))) && isJust (checkUsageClosed linTestSig dropExpr (LArr MMany (LCon dNat) (LCon dUnit))))
    , ("linear checker: reject branch-asymmetric drop at MOne", isNothing (checkUsageClosed linTestSig branchDropExpr (LArr MOne (LCon dBool) (LArr MOne (LCon dNat) (LCon dNat)))))
    , ("linear checker: reject lazy Many EAbsurd drop at MOne", isNothing (checkUsageClosed linTestSig lazyManyAbsurdDropExpr (LArr MOne (LCon dNat) (LCon dUnit))))
    , ("linear CORE.md 3.2: reject MOne let-bound TermVarTy, accept MMany and unused", isNothing (checkLetTermVarOk MOne linLetTermVarBody) && isJust (checkLetTermVarOk MMany linLetTermVarBody) && isJust (checkLetTermVarOk MOne (EVar Zero)))
    , ("linear preservation: CBN usageStep on linear beta", testCbnUsageStep)
    , ("linear preservation: call-by-need NBeta + NDeref transitions to NULetSpent", testCallByNeedSingleUse)
    , ("linear preservation: call-by-need MMany NDeref stays NULetLive", testCallByNeedReusableMany)
    , ("linear scoped selector: closeFramesUsageOk preserves graded usage", testCloseFramesUsage)
    , ("linear scoped selector: plugErasureUsageOk agrees with plugErasure", testPlugErasureUsage)
    ]
