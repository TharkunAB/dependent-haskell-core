{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Runtime proof-forcing tests for the Surface Dependent Haskell frontend ("DHCore.Dep.Surface").
module DepSurface (surfaceTests) where

import DHCore.Dep.Env (checkedDefsSize)
import DHCore.Dep.EraseThm (RTerm (..), ReflectSteps (..), eraseTerm)
import DHCore.Dep.Force (derivSize, wfSigSize)
import DHCore.Dep.Surface
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | Build a Peano 'Nat' from a nonnegative 'Int' for test fuel.
natOf :: Int -> Nat
natOf n
    | n <= 0 = Zero
    | otherwise = Succ (natOf (n - 1))

-- | Elaborate a surface program at an expected type, force derivations, evaluate, and check erasure reflection.
checkSurfaceProg :: SProgram -> STy -> (RTerm -> Bool) -> Bool
checkSurfaceProg prog expectedSty checkRes = case elaborateProgramAt prog expectedSty of
    ElabErr _ -> False
    ElabOk ep@(ElaboratedProgram _ _ _ ws ht) ->
        wfSigSize ws > 0
            && derivSize ht > 0
            && case surfaceEvalWithErasure (natOf 200) ep of
                SurfaceOutOfFuel _ _ _ _ _ _ _ _ _ -> False
                SurfaceEvaluated sig' e' v _ ws' ht' dv _ rsteps _ ->
                    derivSize dv > 0
                        && checkRes (eraseTerm v)
                        && surfaceEvalErased (natOf 200) ep == Just (eraseTerm v)
                        && case surfaceReflectSteps sig' ws' e' ht' rsteps of
                            ReflectSteps _ _ Refl -> True

{- | Check that an elaborated surface program evaluates to a specific 0-ary constructor tag @(d, i)@.
Note that 'eraseTerm' reserves @RCon Zero@ for 'EMatch' and encodes datatype @d@ as @RCon (Succ d)@.
-}
isNullaryRCon :: Int -> Int -> RTerm -> Bool
isNullaryRCon d i (RCon d' i' [] []) = d' == natOf (d + 1) && i' == natOf i
isNullaryRCon _ _ _ = False

-- | Check that @progNewtypeAge@ evaluates to @S Z@ (datatype 0 -> erased tag 1, constructor 1 wrapping 0).
isOneNatRCon :: RTerm -> Bool
isOneNatRCon (RCon (Succ Zero) (Succ Zero) _ [RCon (Succ Zero) Zero [] []]) = True
isOneNatRCon _ = False

-- | Check that @progSysFId@ evaluates to a boxed polymorphic lambda value ('RBox' wrapping 'RLam').
isLamRTerm :: RTerm -> Bool
isLamRTerm (RBox (RLam _)) = True
isLamRTerm _ = False

-- | Check that a negative control fails with an error satisfying a predicate.
expectSurfaceErr :: SProgram -> (SurfaceError -> Bool) -> Bool
expectSurfaceErr prog p = case elaborateProgram prog of
    ElabErr err -> p err
    ElabOk _ -> False

-- | Check that 'elaborateModule' rejects assumed bindings while 'elaborateModuleWithAssumptions' accepts them.
testAssumedModuleSplit :: Bool
testAssumedModuleSplit =
    let completeRejected = case elaborateModule modWithAssumed of
            ElabErr (ErrAssumedNotAllowed _) -> True
            _ -> False
        withAssumptionsOk = case elaborateModuleWithAssumptions modWithAssumed of
            ElabOk (ElaboratedAnyModule _ _ _ _ ws defs) ->
                wfSigSize ws > 0 && checkedDefsSize defs > 0
            ElabErr _ -> False
     in completeRejected && withAssumptionsOk

-- | Check that duplicate datatype declarations are rejected cleanly.
testDuplicateDeclRejected :: Bool
testDuplicateDeclRejected = case elaborateSig [declBool, declBool] of
    ElabErr (ErrDuplicateType nm) -> nm == nmBool
    _ -> False

-- | Check that 'elaborateProgramAt' rejects a closed type mismatch.
testExpectedTypeMismatch :: Bool
testExpectedTypeMismatch = case elaborateProgramAt progVecHead (STCon nmNat) of
    ElabErr ErrEntryTypeMismatch -> True
    _ -> False

-- | Check that 'acceptsSurface' agrees on positive and negative controls.
testAcceptsSurface :: Bool
testAcceptsSurface =
    acceptsSurface progBoolNot
        && acceptsSurface progVecHead
        && not (acceptsSurface progBadIllTyped)
        && not (acceptsSurface progBadUnknownVar)

-- | Runtime tests for "DHCore.Dep.Surface".
surfaceTests :: [(String, Bool)]
surfaceTests =
    [ ("Surface progBoolNot elaborates, forces derivations, evaluates to True, and reflects erasure", checkSurfaceProg progBoolNot (STCon nmBool) (isNullaryRCon 0 1))
    , ("Surface progPlusTag (transparent plus + caseR + SCoEval) elaborates and evaluates to False", checkSurfaceProg progPlusTag (STCon nmBool) (isNullaryRCon 1 0))
    , ("Surface progVecHead (GADT Vec + EAbsurd) elaborates and evaluates to True", checkSurfaceProg progVecHead (STCon nmBool) (isNullaryRCon 1 1))
    , ("Surface progVecTail (GADT Vec + SCoNth + EAbsurd) elaborates and evaluates to True", checkSurfaceProg progVecTail (STCon nmBool) (isNullaryRCon 1 1))
    , ("Surface progNewtypeAge (newtype wrap/unwrap) elaborates and evaluates to S Z", checkSurfaceProg progNewtypeAge (STCon nmNat) isOneNatRCon)
    , ("Surface progRetainedCmp (retained-field GADT Cmp) elaborates and evaluates to True", checkSurfaceProg progRetainedCmp (STCon nmBool) (isNullaryRCon 1 1))
    , ("Surface progSysFId (impredicative System F) elaborates and evaluates to lambda", checkSurfaceProg progSysFId (STAll nmId SKType (STArr (STVar nmId) (STVar nmId))) isLamRTerm)
    , ("Surface module split: complete rejects SDefAssumed, WithAssumptions accepts", testAssumedModuleSplit)
    , ("Surface negative: ill-typed program rejected with ErrEntryCheckFailed", expectSurfaceErr progBadIllTyped (== ErrEntryCheckFailed))
    , ("Surface negative: unbound variable rejected with ErrUnknownVar", expectSurfaceErr progBadUnknownVar (\e -> case e of ErrUnknownVar _ -> True; _ -> False))
    , ("Surface negative: missing case arm rejected with ErrMissingAlt", expectSurfaceErr progBadMissingAlt (== ErrMissingAlt nmTrue))
    , ("Surface negative: assumed def in complete program rejected", expectSurfaceErr progBadAssumed (\e -> case e of ErrAssumedNotAllowed _ -> True; _ -> False))
    , ("Surface negative: duplicate datatype rejected", testDuplicateDeclRejected)
    , ("Surface negative: elaborateProgramAt rejects type mismatch", testExpectedTypeMismatch)
    , ("Surface acceptsSurface agrees on positive and negative demos", testAcceptsSurface)
    ]
