{- | Runtime tests for the second kernel. The examples follow the @-O0@ Core
of the fork for a datatype with an index parameter (@Tag n@), a retained
argument, retained matches with refinement coercions, casts, and dependent
applications to variables, to constructor trees and to computed
expressions (@tag (double n)@, slice 1b).
-}
module DepTests (depTests) where

import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Step (StepsTo (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Decl (..), Sig)
import Data.Nat.Dependent (Nat (..))

-- | The natural numbers @0@, @1@ and @2@, for indices and positions.
n0, n1, n2 :: Nat
n0 = Zero
n1 = Succ n0
n2 = Succ n1

{- | The signature: @data Nat = Z | S Nat@ (0), @data Bool = True | False@
(1), and @data Tag (n :: Nat) = MkTag Bool@ (2).
-}
sigTag :: Sig
sigTag =
    [ MkDecl [] [[], [TCon n0 []]]
    , MkDecl [] [[], []]
    , MkDecl [KIdx n0] [[TCon n1 []]]
    ]

natTy, boolTy :: Ty
natTy = TCon n0 []
boolTy = TCon n1 []

-- | @Tag i@.
tagTy :: Ty -> Ty
tagTy i = TCon n2 [i]

-- | The promoted constructors @'Z@ and @'S i@.
proZ :: Ty
proZ = TPro n0 n0 []

proS :: Ty -> Ty
proS i = TPro n0 n1 [i]

zeroE, trueE, falseE :: Expr
zeroE = ECon n0 n0 [] []
trueE = ECon n1 n0 [] []
falseE = ECon n1 n1 [] []

succE :: Expr -> Expr
succE n = ECon n0 n1 [] [n]

-- | @MkTag \@i b@.
mkTag :: Ty -> Expr -> Expr
mkTag i b = ECon n2 n0 [i] [b]

{- | @tag :: foreach (n :: Nat) -> Tag n@, with @tag Z = MkTag True@ and
@tag (S _) = MkTag False@. Each alternative binds the coercion
@n ~ C fields@ and casts the result with it, as in the Core of the fork.
-}
tagE :: Expr
tagE = ELamR natTy (ECaseR (TVar n0) (EVar n0) (CoRefl (TVar n0)) (tagTy (TVar n0)) [altZ, altS])
  where
    altZ =
        ECoLam
            (TVar n0)
            proZ
            (ECast (mkTag proZ trueE) (CoCon n2 [CoSym (CoVar n0)]))
    altS =
        ELamR
            natTy
            ( ECoLam
                (TVar n1)
                (proS (TVar n0))
                (ECast (mkTag (proS (TVar n1)) falseE) (CoCon n2 [CoSym (CoVar n0)]))
            )

-- | @tagSucc :: foreach (n :: Nat) -> Tag (S n)@, @tagSucc n = tag (S n)@.
tagSuccE :: Expr
tagSuccE = ELamR natTy (EApp tagE (succE (EVar n0)))

{- | @keep :: foreach (n :: Nat) -> Tag n -> Tag n@, a retained match
whose alternatives return the argument at the refined type.
-}
keepE :: Expr
keepE = ELamR natTy (ELam (tagTy (TVar n0)) (ECaseR (TVar n1) (EVar n1) (CoRefl (TVar n1)) (tagTy (TVar n1)) [kZ, kS]))
  where
    kZ = ECoLam (TVar n1) proZ (EVar n1)
    kS = ELamR natTy (ECoLam (TVar n2) (proS (TVar n0)) (EVar n2))

-- | @twice :: foreach (n :: Nat) -> Tag n@, @twice n = keep n (tag n)@.
twiceE :: Expr
twiceE = ELamR natTy (EApp (EApp keepE (EVar n0)) (EApp tagE (EVar n0)))

{- | @double :: Nat -> Nat@, @double Z = Z@ and @double (S m) = S (S (double m))@.
In the alternative, variable 0 is @m@, 1 is the argument and 2 is @double@.
-}
doubleE :: Expr
doubleE =
    EFix
        (TArr natTy natTy)
        (ELam natTy (ECase (EVar n0) natTy [zeroE, ELam natTy (succE (succE (EApp (EVar n2) (EVar n0))))]))

{- | @tagDouble :: foreach (n :: Nat) -> Tag (double n)@, @tagDouble n = tag
(double n)@: the type of the application substitutes the expression @double
n@ (slice 1b).
-}
tagDoubleE :: Expr
tagDoubleE = ELamR natTy (EApp tagE (EApp doubleE (EVar n0)))

-- | @id :: Nat -> Nat@.
idE :: Expr
idE = ELam natTy (EVar n0)

-- | The field of a @Tag@: @case t of MkTag b -> b@.
fieldE :: Expr -> Expr
fieldE t = ECase t boolTy [ELam boolTy (EVar n0)]

-- | A type test: a name, an expression and the expected type.
data TyTest = TyTest String Expr (Maybe Ty)

tyTests :: [TyTest]
tyTests =
    [ TyTest "tag" tagE (Just (TPi natTy (tagTy (TVar n0))))
    , TyTest "tag (S Z)" (EApp tagE (succE zeroE)) (Just (tagTy (proS proZ)))
    , TyTest "tagSucc" tagSuccE (Just (TPi natTy (tagTy (proS (TVar n0)))))
    , TyTest "keep" keepE (Just (TPi natTy (TArr (tagTy (TVar n0)) (tagTy (TVar n0)))))
    , TyTest "twice" twiceE (Just (TPi natTy (tagTy (TVar n0))))
    , TyTest "double" doubleE (Just (TArr natTy natTy))
    , TyTest "tagDouble" tagDoubleE (Just (TPi natTy (tagTy (TTm (EApp doubleE (EVar n0))))))
    , TyTest "tag (id Z)" (EApp tagE (EApp idE zeroE)) (Just (tagTy (TTm (EApp idE zeroE))))
    , TyTest "field of tagDouble (S Z)" (fieldE (EApp tagDoubleE (succE zeroE))) (Just boolTy)
    , TyTest
        "reject an ordinary lambda whose body type mentions its binder"
        (ELam natTy (mkTag (TVar n0) trueE))
        Nothing
    , TyTest
        "reject a cast between different index terms"
        (ECast (mkTag proZ trueE) (CoRefl (tagTy (proS proZ))))
        Nothing
    , TyTest
        "reject an alternative without its cast"
        (ELamR natTy (ECaseR (TVar n0) (EVar n0) (CoRefl (TVar n0)) (tagTy (TVar n0)) [ECoLam (TVar n0) proZ (mkTag proZ trueE), ELamR natTy (ECoLam (TVar n1) (proS (TVar n0)) (mkTag (proS (TVar n1)) falseE))]))
        Nothing
    , TyTest
        "reject a coercion argument for other index terms"
        (ECoApp (ECoLam proZ (proS proZ) trueE) (CoRefl proZ))
        Nothing
    , TyTest
        "reject a retained lambda at a non-index type"
        (ELamR (TArr natTy natTy) trueE)
        Nothing
    , TyTest
        "a retained match on an ordinary variable"
        (ELam natTy (ECaseR (TVar n0) (EVar n0) (CoRefl (TVar n0)) boolTy [ECoLam (TVar n0) proZ trueE, ELamR natTy (ECoLam (TVar n1) (proS (TVar n0)) falseE)]))
        (Just (TArr natTy boolTy))
    , TyTest
        "reject a retained match with a coercion to another index"
        (ELamR natTy (ECaseR (TVar n0) (EVar n0) (CoRefl proZ) boolTy [ECoLam (TVar n0) proZ trueE, ELamR natTy (ECoLam (TVar n1) (proS (TVar n0)) falseE)]))
        Nothing
    , TyTest
        "reject a step coercion with a wrong result"
        (ECast (mkTag (TTm (EApp idE zeroE)) trueE) (CoCon n2 [CoStep (EApp idE zeroE) (succE zeroE)]))
        Nothing
    ]

-- | The type that the kernel gives a closed expression in a signature.
kernelType :: Sig -> Expr -> Maybe Ty
kernelType sig e = case checkClosed sig e of
    Just (Checked _ a _) -> Just a
    Nothing -> Nothing

runTyTest :: TyTest -> IO Bool
runTyTest (TyTest name e expected) = do
    let actual = kernelType sigTag e
        ok = actual == expected
    putStrLn ((if ok then "PASS " else "FAIL ") ++ "dep " ++ name ++ ": " ++ maybe "untypable" show actual)
    pure ok

{- | An evaluation test: a name, a closed expression and its expected value.
The push of a cast into a constructor leaves a cast on each field, so the
tests of a @Tag@ value evaluate its field ('fieldE'); the type of the
result gives its index.
-}
data EvalTest = EvalTest String Expr Expr

evalTests :: [EvalTest]
evalTests =
    [ EvalTest "eval the field of tag Z" (fieldE (EApp tagE zeroE)) trueE
    , EvalTest "eval the field of tag (S Z)" (fieldE (EApp tagE (succE zeroE))) falseE
    , EvalTest "eval the field of tagSucc Z" (fieldE (EApp tagSuccE zeroE)) falseE
    , EvalTest "eval the field of twice (S (S Z))" (fieldE (EApp twiceE (succE (succE zeroE)))) falseE
    , EvalTest "eval the field of twice Z" (fieldE (EApp twiceE zeroE)) trueE
    , EvalTest "eval the field of tag (id Z)" (fieldE (EApp tagE (EApp idE zeroE))) trueE
    , EvalTest "eval the field of tagDouble Z" (fieldE (EApp tagDoubleE zeroE)) trueE
    , EvalTest "eval the field of tagDouble (S Z)" (fieldE (EApp tagDoubleE (succE zeroE))) falseE
    , EvalTest "eval double (S Z)" (EApp doubleE (succE zeroE)) (succE (succE (EApp doubleE zeroE)))
    ]

-- | The number of steps in a reduction trace.
traceLength :: StepsTo sig e e' -> Int
traceLength StepsRefl = 0
traceLength (StepsCons _ ss) = 1 + traceLength ss

-- | Type check and evaluate a closed expression to a value.
evalClosed :: Sig -> Expr -> Either String (Expr, Ty, Int)
evalClosed sig e = case checkClosed sig e of
    Nothing -> Left "untypable"
    Just (Checked ws a d) -> case eval sig ws n100 e d of
        OutOfFuel _ ss _ -> Left ("out of fuel after " ++ show (traceLength ss) ++ " steps")
        Evaluated v ss _ _ -> Right (v, a, traceLength ss)
  where
    n100 = iterate Succ Zero !! 100

runEvalTest :: EvalTest -> IO Bool
runEvalTest (EvalTest name e expected) = do
    let (ok, shown) = case evalClosed sigTag e of
            Left err -> (False, err)
            Right (v, a, steps) ->
                (v == expected, show v ++ " : " ++ show a ++ " after " ++ show steps ++ " steps")
    putStrLn ((if ok then "PASS " else "FAIL ") ++ "dep " ++ name ++ ": " ++ shown)
    pure ok

-- | Run the tests of the second kernel.
depTests :: IO [Bool]
depTests = do
    ty <- mapM runTyTest tyTests
    ev <- mapM runEvalTest evalTests
    pure (ty ++ ev)
