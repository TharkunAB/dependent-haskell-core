{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Coverage for the fixed unboxed result and its strict callers.
module DepFixedUnitResult (fixedUnitResultTests) where

import DHCore.Dep.Check (CheckRoles (NoRoles), Checked (..), check, checkClosed, checkKind, sizeOrdSynth)
import DHCore.Dep.EraseThm.Step (eraseTerm, evalRTerm)
import DHCore.Dep.Prim.SoloResult (delaySoloResult, forceSoloResult)
import DHCore.Dep.Prim.UnitResult (consumeUnitResult, unitResultThunkTy, unitSoloCase)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Sig (Con (..), Decl (..), Sig)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Entry (..))
import Data.Maybe (isJust, isNothing)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

sig :: Sig
sig = [MkDecl [] [MkCon [], MkCon []]]

boolean, nativeUnit, orderPred, workerTy :: Ty
boolean = TCon Zero
nativeUnit = TPrim PUnit
orderPred = TSizeLe SortSize TSize0 TSize0
workerTy = TArr ModeP unmatchableTy TMultMany boolean (TArr ModeP unmatchableTy TMultMany boolean nativeUnit)

false, true, literalUnit, loopBool, loopUnit :: Expr
false = ECon Zero Zero [] [] [] [] []
true = ECon Zero (Succ Zero) [] [] [] [] []
literalUnit = ELit LUnit
loopBool = EFix boolean (EVar Zero)
loopUnit = forceSoloResult (EFix unitResultThunkTy (EVar Zero))

-- | The producer matches its first Bool and leaves its payload lazy.
producer :: Expr
producer =
    ELam ModeP TMultMany boolean
        $ ELam ModeP TMultMany boolean
        $ ECase TMultMany (EVar (Succ Zero)) (TSolo boolean) [ESolo (EVar Zero), ESolo (EVar Zero)]

-- | The independently checked worker still returns unboxed unit.
worker :: Expr
worker =
    ELam ModeP TMultMany boolean
        $ ELam ModeP TMultMany boolean
        $ unitSoloCase
            (EApp (EApp producer (EVar (Succ Zero))) (EVar Zero))
            (ELam ModeP TMultMany boolean (delaySoloResult literalUnit))

-- | The caller preserves the marked Bool force and uses the original slot.
markedCall :: Expr -> Expr -> Expr -> Expr
markedCall owner choose payload =
    ECase TMultMany choose nativeUnit [EApp (EApp owner false) payload, EApp (EApp owner true) payload]

-- | Bound traces in both evaluators, after checking the exact result type.
agrees :: Ty -> foreach (e :: Expr) -> Maybe Expr -> Bool
agrees result e expected = case checkClosed sig e of
    Just (Checked ws ty d) ->
        ty == result
            && evalRTerm fuel (eraseTerm e) == fmap eraseTerm expected
            && case eval sig ws fuel e d of
                Evaluated v _ _ _ -> Just v == expected
                OutOfFuel _ _ _ -> isNothing expected
    Nothing -> False
  where
    fuel = foldr (const Succ) Zero ([1 .. 64] :: List Int)

-- | The native result keeps its representation, demand and distinct type.
fixedUnitResultTests :: List (Tuple2 String Bool)
fixedUnitResultTests =
    [ ("native unit is the fixed zero-bit primitive literal", agrees nativeUnit literalUnit (Just literalUnit))
    , ("the adapted native worker has the exact unit-result arrow type", isJust (check sig NoRoles [] worker workerTy))
    , ("the standalone worker and strict unit client leave the singleton field lazy", readyWorker)
    , ("the marked caller demands the Bool before entering the worker", agrees nativeUnit (markedCall worker loopBool true) Nothing)
    , ("the marked caller passes the selected Bool to the original slot", sendsSelectedBool)
    , ("the unit-returning singleton case forces a divergent producer", demandsSoloProducer)
    , ("the strict unit case demands a divergent result before its ignoring branch", agrees boolean (consumeUnitResult loopUnit boolean true) Nothing)
    , ("the strict unit case preserves free variables in its arm", preservesCapture)
    , ("a unit default branch rejects nonempty literal keys", reject (ECaseLit literalUnit boolean [LUnit] [false] true))
    , ("nominal and representational reflexive unit casts preserve the value", acceptsUnitCasts)
    , ("nominal and representational casts do not identify unit with size evidence", rejectsEvidenceCasts)
    , ("the kernel does not admit a unit domain for an ordinary arrow or lambda", rejectsUnitDomain)
    , ("unit does not introduce size evidence or validate a raw size-evidence context", rejectsSizeIntro)
    , ("a kinded size arrow at unit cannot consume genuine size evidence", rejectsSizeElim)
    ]
  where
    reject e = isNothing (checkClosed sig e)
    readyWorker =
        let client = ELet TMultMany workerTy worker (consumeUnitResult (markedCall (EVar Zero) false loopBool) boolean true)
         in agrees nativeUnit (EApp (EApp worker false) loopBool) (Just literalUnit)
                && agrees boolean client (Just true)
    sendsSelectedBool =
        let probe =
                ELam ModeP TMultMany boolean
                    $ ELam ModeP TMultMany boolean
                    $ ECase TMultMany (EVar (Succ Zero)) nativeUnit [literalUnit, loopUnit]
         in agrees nativeUnit (markedCall probe false true) (Just literalUnit)
                && agrees nativeUnit (markedCall probe true false) Nothing
    demandsSoloProducer =
        let producerTy = TArr ModeP unmatchableTy TMultMany boolean (TSolo boolean)
            loopSolo = EApp (EFix producerTy (EVar Zero)) true
         in agrees nativeUnit (unitSoloCase loopSolo (ELam ModeP TMultMany boolean (delaySoloResult literalUnit))) Nothing
    preservesCapture =
        let fun = ELam ModeP TMultMany boolean (consumeUnitResult literalUnit boolean (EVar Zero))
         in agrees boolean (EApp fun true) (Just true)
    acceptsUnitCasts =
        agrees nativeUnit (ECast literalUnit (CoRefl nativeUnit)) (Just (ECastR literalUnit (RCoSub (CoRefl nativeUnit))))
            && agrees nativeUnit (ECastR literalUnit (RCoRefl nativeUnit)) (Just (ECastR literalUnit (RCoRefl nativeUnit)))
    rejectsEvidenceCasts =
        isJust (checkKind sig NoRoles [] nativeUnit (KUnboxed ZeroBitRep))
            && isJust (checkKind sig NoRoles [] orderPred (KUnboxed ZeroBitRep))
            && reject (ECast literalUnit (CoRefl orderPred))
            && reject (ECastR literalUnit (RCoRefl orderPred))
    rejectsUnitDomain =
        isNothing (checkKind sig NoRoles [] (TArr ModeP unmatchableTy TMultMany nativeUnit nativeUnit) KType)
            && reject (ELam ModeP TMultMany nativeUnit literalUnit)
    rejectsSizeIntro =
        reject (ESizeOrdLam nativeUnit true)
            && isNothing (checkKind sig NoRoles [ESizeOrd nativeUnit] boolean KType)
            && isNothing (sizeOrdSynth sig NoRoles [ESizeOrd nativeUnit] (SOrdVar Zero))
    rejectsSizeElim =
        let call = ESizeOrdApp (EVar Zero) (SOrdReflLe SortSize TSize0)
            fake = TSizeArr nativeUnit boolean
            actual = TSizeArr orderPred boolean
         in isJust (checkKind sig NoRoles [] fake KType)
                && isNothing (check sig NoRoles [ETerm fake] call boolean)
                && isJust (check sig NoRoles [ETerm actual] call boolean)
