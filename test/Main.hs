{- | Runtime tests for the kernel. The program prints one line for each test
and exits with a failure when a test fails.
-}
module Main (main) where

import Control.Monad (unless)
import DHCore.Check (Checked (..), SynthDec (..), checkClosed, derivSize, wfDeclsSize)
import DHCore.Eval (StepsTo (..))
import DHCore.Expr (Expr (..))
import DHCore.Run (EvalResult (..), eval)
import DHCore.Type (Ty (..))
import DHCore.Typing (Sig)
import Data.Nat.Dependent (natToInt)
import DepStatic ()
import DepTests (depTests)
import Examples
import Static ()
import System.Exit (exitFailure)

-- | Print a type with letters for its type variables.
prettyTy :: Ty -> String
prettyTy = go 0
  where
    go :: Int -> Ty -> String
    go d (TVar x) = name (d - 1 - natToInt x)
    go d (TArr a b) = "(" ++ go d a ++ " -> " ++ go d b ++ ")"
    go d (TAll b) = "(forall " ++ name d ++ ". " ++ go (d + 1) b ++ ")"
    go d (TCon c ts) = "(T" ++ show (natToInt c) ++ concatMap ((' ' :) . go d) ts ++ ")"
    name :: Int -> String
    name i
        | i < 0 = "?" ++ show i
        | i < 26 = [toEnum (fromEnum 'a' + i)]
        | otherwise = "t" ++ show i

{- | The type that the kernel gives a closed expression, if any. The result
forces the whole derivation. See Note [Forcing derivations] in
"DHCore.Check".

The signature is a parameter: an imported constant cannot be a retained
argument here (repros/TopLevelConstantIndex).
-}
kernelType :: Sig -> Expr -> Maybe Ty
kernelType sig e = case checkClosed sig e of
    IllFormedSig _ -> Nothing
    WellFormed w (Typed a d) -> wfDeclsSize w `seq` derivSize d `seq` Just a
    WellFormed _ (Untypable _) -> Nothing

-- | A test: a name, an expression and the expected result of the kernel.
data Test = Test String Expr (Maybe Ty)

tests :: [Test]
tests =
    [ Test "id" eId (Just tId)
    , Test "const" eConst (Just (TAll (TAll (TArr (TVar 1) (TArr (TVar 0) (TVar 1))))))
    , Test "zero" eZero (Just tChurch)
    , Test "succ" eSucc (Just (TArr tChurch tChurch))
    , Test "two" eTwo (Just tChurch)
    , Test "self-app" eSelfApp (Just tId)
    , Test "reject non-function application" badApp Nothing
    , Test "reject unbound variable" badVar Nothing
    , Test "reject unbound type variable" badScope Nothing
    , Test "reject type application of a monotype" badTApp Nothing
    , Test "reject argument type mismatch" badArg Nothing
    , Test "not" eNot (Just (TArr tBool tBool))
    , Test "plus" ePlus (Just (TArr tNat (TArr tNat tNat)))
    , Test "map" eMap (Just (TAll (TAll (TArr (TArr (TVar 1) (TVar 0)) (TArr (tList (TVar 1)) (tList (TVar 0)))))))
    , Test "map not" eMapNot (Just (tList tBool))
    , Test "let" eLetShadow (Just tBool)
    , Test "reject constructor arity" badConArity Nothing
    , Test "reject alternative count" badAltCount Nothing
    , Test "reject case on a function" badCaseFun Nothing
    , Test "reject unknown constructor" badUnknownCon Nothing
    , Test "reject field type" badFieldType Nothing
    ]

-- | Run one test and report whether it passed.
runTest :: Test -> IO Bool
runTest (Test name e expected) = do
    let actual = kernelType sigBase e
        ok = actual == expected
        shown = maybe "untypable" prettyTy actual
    putStrLn ((if ok then "PASS " else "FAIL ") ++ name ++ ": " ++ shown)
    pure ok

-- | An evaluation test: a name, a closed expression and its expected value.
data EvalTest = EvalTest String Expr Expr

evalTests :: [EvalTest]
evalTests =
    [ EvalTest "eval id" eId eId
    , EvalTest "eval self-app" eSelfApp eId
    , EvalTest "eval two applied" eTwoApplied eId
    , EvalTest "eval const applied" eConstApplied eId
    , EvalTest "eval under binders" eUnderBinders (ETLam (ELam (TVar 0) eId))
    , EvalTest "eval not" (EApp eNot eTrue) eFalse
    , EvalTest "eval plus 2 2" ePlusTwoTwo (eNat 4)
    , EvalTest "eval map not" eMapNot (eCons tBool eFalse (eCons tBool eTrue (eNil tBool)))
    , EvalTest "eval let" eLetShadow eTrue
    ]

-- | The number of steps in a reduction trace.
traceLength :: StepsTo e e' -> Int
traceLength StepsRefl = 0
traceLength (StepsCons _ ss) = 1 + traceLength ss

{- | Type check and evaluate a closed expression to a normal form of
constructors: evaluate to a value, then evaluate each constructor field.
Each step re-runs the checker on the new expression; see Note [Checked
preservation] in "DHCore.Eval".
-}
deepEval :: Sig -> Expr -> Either String (Expr, Int)
deepEval sig e = case checkClosed sig e of
    IllFormedSig _ -> Left "ill-formed signature"
    WellFormed _ (Untypable _) -> Left "untypable"
    WellFormed w (Typed _ d) ->
        derivSize d `seq` case eval sig w 10000 e d of
            OutOfFuel _ ss _ -> Left ("out of fuel after " ++ show (traceLength ss) ++ " steps")
            Evaluated v ss _ dv ->
                derivSize dv `seq` case v of
                    ECon c i ts es -> do
                        fields <- mapM (deepEval sig) es
                        pure (ECon c i ts (map fst fields), traceLength ss + sum (map snd fields))
                    _ -> pure (v, traceLength ss)

-- | Type check and evaluate one expression, and compare the value.
runEvalTest :: EvalTest -> IO Bool
runEvalTest (EvalTest name e expected) = do
    let (ok, shown) = case deepEval sigBase e of
            Left err -> (False, err)
            Right (v, steps) -> (v == expected, "value after " ++ show steps ++ " steps")
    putStrLn ((if ok then "PASS " else "FAIL ") ++ name ++ ": " ++ shown)
    pure ok

{- | The kernel rejects the signature of 'eHole'. See Note [Well-formed
signatures] in "DHCore.Typing".
-}
runHoleTests :: IO [Bool]
runHoleTests = do
    let rejected = kernelType sigHole eHole == Nothing
    putStrLn ((if rejected then "PASS " else "FAIL ") ++ "reject ill-formed signature")
    pure [rejected]

main :: IO ()
main = do
    typeResults <- mapM runTest tests
    evalResults <- mapM runEvalTest evalTests
    holeResults <- runHoleTests
    depResults <- depTests
    let results = typeResults ++ evalResults ++ holeResults ++ depResults
    let failures = length (filter not results)
    putStrLn (show (length results - failures) ++ "/" ++ show (length results) ++ " passed")
    unless (failures == 0) exitFailure
