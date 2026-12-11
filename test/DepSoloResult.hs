{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Coverage for retained alternatives that produce native singletons.
module DepSoloResult (soloResultTests) where

import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.EraseThm.Step (eraseTerm, evalRTerm)
import DHCore.Dep.Prim.SoloResult (delaySoloResult, forceSoloResult, soloResultThunkTy)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Sig (Con (..), Decl (..), Sig, Slot (..))
import DHCore.Dep.Syntax
import Data.Maybe (isNothing)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

sig :: Sig
sig = [MkDecl [] [MkCon [], MkCon [SField TMultMany natTy]], MkDecl [] [MkCon [], MkCon []]]

natTy, boolTy, workerTy :: Ty
natTy = TCon Zero
boolTy = TCon (Succ Zero)
workerTy = TArr ModeP unmatchableTy TMultMany natTy (TSolo boolTy)

zero, false, true :: Expr
zero = ECon Zero Zero [] [] [] [] []
false = ECon (Succ Zero) Zero [] [] [] [] []
true = ECon (Succ Zero) (Succ Zero) [] [] [] [] []

-- | The Nat input used to select the nested parity alternatives.
num :: Nat -> Expr
num Zero = zero
num (Succ n) = ECon Zero (Succ Zero) [] [TagTm] [] [] [num n]

-- | The branch binders and recursive call of the native parity worker.
parityWorker :: Bool -> Expr
parityWorker adapt =
    EFix workerTy
        $ ELam ModeP TMultMany natTy
        $ match Zero (ESolo false)
        $ match (Succ Zero) (ESolo true)
        $ EApp (EVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (EVar (Succ Zero))
  where
    match v z s =
        force $
            ECaseR
                TMultMany
                (TVar v)
                (EVar v)
                (CoRefl (TVar v))
                result
                [ ECoLam (TVar v) (TPro Zero Zero [] []) (delay z)
                , ELamR ModeP Required TMultMany natTy $
                    ECoLam (TVar (Succ v)) (TPro Zero (Succ Zero) [] [TVar Zero]) (delay s)
                ]
    delay = if adapt then delaySoloResult else id
    force = if adapt then forceSoloResult else id
    result = if adapt then soloResultThunkTy boolTy else TSolo boolTy

-- | Place two different closed producers under a retained Nat match.
choose :: Expr -> Expr -> Expr
choose z s =
    ELam ModeP TMultMany natTy
        $ forceSoloResult
        $ ECaseR
            TMultMany
            (TVar Zero)
            (EVar Zero)
            (CoRefl (TVar Zero))
            (soloResultThunkTy boolTy)
            [ ECoLam (TVar Zero) (TPro Zero Zero [] []) (delaySoloResult z)
            , ELamR ModeP Required TMultMany natTy $
                ECoLam (TVar (Succ Zero)) (TPro Zero (Succ Zero) [] [TVar Zero]) (delaySoloResult s)
            ]

-- | Observe the result while choosing whether to read its component.
observe :: Expr -> Expr -> Expr
observe producer body = ECaseSolo producer (ELam ModeP TMultMany boolTy body)

-- | A bound for the typed and erased traces in this check.
fuel :: Nat
fuel = foldr (const Succ) Zero ([1 .. 128] :: List Int)

-- | Check first, then compare the typed and erased outcomes.
agrees :: foreach (e :: Expr) -> Maybe Expr -> Bool
agrees e expected = case checkClosed sig e of
    Just (Checked ws ty d) ->
        ty == boolTy
            && evalRTerm fuel (eraseTerm e) == fmap eraseTerm expected
            && case eval sig ws fuel e d of
                Evaluated v _ _ _ -> Just v == expected
                OutOfFuel _ _ _ -> isNothing expected
    Nothing -> False

-- | The retained adapter checks the nested native shape and preserves demand.
soloResultTests :: List (Tuple2 String Bool)
soloResultTests =
    [ ("direct retained Solo result is rejected", isNothing (checkClosed sig (parityWorker False)))
    , ("adapted parity worker retains the native result type", hasWorkerTy (parityWorker True))
    , ("adapted nested retained cases compute zero through six", parityOk)
    , ("retained Solo case demands the scrutinee before the ignoring arm", agrees (observe (EApp (choose (ESolo true) (ESolo true)) bottomNat) true) Nothing)
    , ("retained Solo case does not enter the unselected producer", agrees (observe (EApp (choose (ESolo true) loopSolo) zero) true) (Just true))
    , ("retained Solo case demands the selected producer even when its field is ignored", agrees (observe (EApp (choose loopSolo (ESolo true)) zero) true) Nothing)
    , ("retained Solo case preserves laziness of an ignored component", agrees (observe withBottomField true) (Just true))
    , ("retained Solo case preserves demand for a used component", agrees (observe withBottomField (EVar Zero)) Nothing)
    , ("discarded retained Solo case leaves the entire call lazy", agrees (EApp discard (observe (EApp (choose loopSolo loopSolo) bottomNat) (EVar Zero))) (Just true))
    ]
  where
    hasWorkerTy e = case checkClosed sig e of
        Just (Checked _ ty _) -> ty == workerTy
        Nothing -> False
    parityOk = and (zipWith checkParity (take 7 (iterate Succ Zero)) (cycle [false, true]))
    checkParity n want = agrees (observe (EApp (parityWorker True) (num n)) (EVar Zero)) (Just want)
    bottomNat = EFix natTy (EVar Zero)
    bottomBool = EFix boolTy (EVar Zero)
    loopSolo = forceSoloResult (EFix (soloResultThunkTy boolTy) (EVar Zero))
    withBottomField = EApp (choose (ESolo bottomBool) loopSolo) zero
    discard = ELam ModeP TMultMany boolTy true
