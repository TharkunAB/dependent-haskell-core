{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check the structural recursion view of a retained proof from real Core.
module RawRetainedFix (run) where

import Control.Monad (unless)
import DHCore.Dep.Logical.FixShape (natFixPartsR)
import DHCore.Dep.Syntax (Expr (..), RCo (..), Ty (..), shiftTy)
import DHCoreHost.OHS (OhsBinding (..), OhsModule (..), readOhsFile)
import Data.Maybe (isJust)
import Data.Nat.Dependent (Nat (..))

-- | Check both retained forms and reject single changes to the first proof.
run :: FilePath -> IO ()
run artifact = do
    ohs <- readOhsFile artifact >>= either fail pure
    body <- lookupBody "plusZero" ohs
    twin <- lookupBody "plusZeroL" ohs
    unless (isJust (natFixPartsR body)) (fail "plusZero has no retained recursion shape")
    unless (isJust (natFixPartsR twin)) (fail "plusZeroL has no retained recursion shape")
    mutations <- either fail pure (retainedMutations body)
    mapM_ checkMutation mutations
  where
    checkMutation (label, mutant) =
        unless (not (isJust (natFixPartsR mutant))) (fail ("accepted retained recursion mutation: " ++ label))

-- | Find a named checked body.
lookupBody :: String -> OhsModule -> IO Expr
lookupBody name ohs = case [body | b <- ohsBindings ohs, ohbName b == name, Just body <- [ohbBody b]] of
    [body] -> pure body
    _ -> fail ("expected one retained proof body: " ++ name)

-- | Change one recursive call or the case index in the imported body.
retainedMutations :: Expr -> Either String [(String, Expr)]
retainedMutations (EFix a (ELamR tm vis mp ran (ECaseR q i x co r [z, ELamR pm pv pp pa (ECoLam lhs rhs body)]))) =
    case callSite body of
        Just (prefix, f, p) ->
            let reconstruct j step = EFix a (ELamR tm vis mp ran (ECaseR q j x co r [z, ELamR pm pv pp pa (ECoLam lhs rhs step)]))
                recCall fn arg = reconstruct i (prefix (EApp fn arg))
                shiftedFun = shiftTy Zero (shiftTy Zero (shiftTy Zero (shiftTy Zero a)))
             in Right
                    [ ("recurse on the original scrutinee", recCall f (EVar (Succ (Succ Zero))))
                    , ("mention the recursive binder in the case index", reconstruct (TVar (Succ Zero)) body)
                    , ("cast the recursive function", recCall (ECastR f (RCoRefl shiftedFun)) p)
                    , ("cast the predecessor", recCall f (ECastR p (RCoRefl ran)))
                    , ("treat the equation binder as the predecessor", recCall f (EVar Zero))
                    ]
        Nothing -> Left "expected a direct recursive call in the successor branch"
retainedMutations _ = Left "expected the retained case and its equation binders"

-- | Find the recursive call on the predecessor below the retained equation.
callSite :: Expr -> Maybe (Expr -> Expr, Expr, Expr)
callSite (ECase q (EApp f@(EVar (Succ (Succ (Succ Zero)))) p@(EVar (Succ Zero))) r as) =
    Just (\e -> ECase q e r as, f, p)
callSite (ECastR e co) = case callSite e of
    Just (prefix, f, p) -> Just (\call -> ECastR (prefix call) co, f, p)
    Nothing -> Nothing
callSite _ = Nothing
