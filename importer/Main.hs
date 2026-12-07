{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Check the simplified Core of a Haskell module with the kernel.

Usage: dhcore-import LIBDIR OUTDIR OPTLEVEL FILE [mutate]

The program compiles FILE to simplified Core with the GHC API (with Core
Lint, and with build products in OUTDIR), translates each top-level binding with "DHCore.Import", checks it
with the kernel, and compares the kernel type with the GHC type of the
binder. It then evaluates each binding of a datatype type with the kernel
evaluator. It exits with a failure when the kernel rejects a translated
binding or gives it another type.

With @mutate@, the program changes the binder type of the first lambda of
each binding to @forall a. a@ before the check, and exits with a failure
when the kernel accepts a changed binding with the GHC type. This mode
tests that the kernel finds errors in real Core.
-}
module Main (main) where

import Control.Applicative ((<|>))
import Control.Monad (foldM, unless)
import DHCore.Check (Checked (..), SynthDec (..), checkClosed, decWfSig, derivSize, synth, wfDeclsSize)
import DHCore.Expr (Expr (..))
import DHCore.Import
import DHCore.Run (EvalResult (..), eval)
import DHCore.Type (Ty (..))
import DHCore.Typing (Sig)
import Data.Decision (Dec (..))
import Data.Nat.Dependent (Nat, natToInt)
import GHC (CoreModule (..), compileToCoreSimplified, getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Driver.DynFlags (DynFlags (..), GeneralFlag (..), GhcLink (..), gopt_set, gopt_unset)
import GHC.Driver.Session (updOptLevel)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.FilePath (takeDirectory)

-- | The outcome of one binding.
data Outcome = Checked | Failed | Skipped
    deriving (Eq)

-- | Check the bindings as they are, check changed bindings, or run both passes on one compilation.
data Mode = Plain | Mutate | Both
    deriving (Eq)

-- | One pass over the bindings. 'Both' runs each pass in turn.
data Pass = PlainPass | MutatePass

main :: IO ()
main = do
    args <- getArgs
    (libdir, out, opt, file, mode) <- case args of
        [l, d, o, f] -> pure (l, d, read o, f, Plain)
        [l, d, o, f, "mutate"] -> pure (l, d, read o, f, Mutate)
        [l, d, o, f, "both"] -> pure (l, d, read o, f, Both)
        _ -> putStrLn "usage: dhcore-import LIBDIR OUTDIR OPTLEVEL FILE [mutate|both]" >> exitFailure
    -- The native backend writes its products to OUTDIR (the bytecode backend
    -- ignores -O; see NOTES.md).
    cm <- runGhc (Just libdir) $ do
        dflags <- getSessionDynFlags
        let dflags' =
                foldl
                    gopt_unset
                    ( foldl
                        gopt_set
                        (updOptLevel opt dflags{packageEnv = Just "-", ghcLink = NoLink, objectDir = Just out, hiDir = Just out, importPaths = [takeDirectory file]})
                        [Opt_NoTypeableBinds, Opt_DoCoreLinting]
                    )
                    -- Disable coercion zapping and proof erasure so Core contains no UnivCo.
                    [Opt_ZapCoercions, Opt_EraseTotalProofs]
        _ <- setSessionDynFlags dflags'
        compileToCoreSimplified file
    imp <- case importBinds (cm_binds cm) of
        Left err -> putStrLn ("importer failed: " ++ err) >> exitFailure
        Right imp -> pure imp
    let sig = importedSig imp
        names = importedConNames imp
    -- The typing rules need a well-formed signature (Note [Well-formed
    -- signatures] in "DHCore.Typing"). An ill-formed one is an importer bug.
    case decWfSig sig of
        Yes w | wfDeclsSize w > 0 -> putStrLn ("signature: " ++ show (length sig) ++ " datatypes, well formed")
        _ -> putStrLn "importer bug: the kernel rejects the signature" >> exitFailure
    let runPass m = do
            (_, _, outcomes) <- foldM (checkBinding m sig names) ([], [], []) (importedBindings imp)
            let count o = length (filter (== o) outcomes)
            putStrLn $ case m of
                MutatePass ->
                    show (count Checked)
                        ++ " changed bindings rejected, "
                        ++ show (count Failed)
                        ++ " accepted, "
                        ++ show (count Skipped)
                        ++ " not changed"
                _ ->
                    show (count Checked)
                        ++ " checked, "
                        ++ show (count Failed)
                        ++ " failed, "
                        ++ show (count Skipped)
                        ++ " outside the subset"
            unless (count Failed == 0) exitFailure
    case mode of
        Plain -> runPass PlainPass
        Mutate -> runPass MutatePass
        Both -> runPass PlainPass >> runPass MutatePass

{- | Check one binding. The state is the kernel context of the earlier
binders, the earlier bindings with their expressions (most recent first;
'Nothing' for a binding outside the subset), and the outcomes so far.
-}
checkBinding ::
    Pass ->
    Sig ->
    [[String]] ->
    ([Ty], [Maybe (Ty, Expr)], [Outcome]) ->
    Binding ->
    IO ([Ty], [Maybe (Ty, Expr)], [Outcome])
checkBinding MutatePass sig _ (g, prev, outs) (Binding name (Right ty) (Right e)) = do
    outcome <- case mutate e of
        Nothing -> pure Skipped
        Just e' -> case synth sig 0 g e' of
            Typed a d | derivSize d > 0 && a == ty -> do
                putStrLn ("MISS " ++ name ++ ": the kernel accepts the changed binding")
                pure Failed
            _ -> do
                putStrLn ("OK   " ++ name ++ ": the kernel rejects the changed binding")
                pure Checked
    pure (ty : g, Just (ty, e) : prev, outcome : outs)
checkBinding MutatePass sig _ (g, prev, outs) (Binding name tyRes _) = case tyRes of
    Right ty -> pure (ty : g, Nothing : prev, Skipped : outs)
    Left _ -> pure (g, prev, Skipped : outs)
checkBinding PlainPass sig names (g, prev, outs) (Binding name tyRes exprRes) = case (tyRes, exprRes) of
    (Left err, _) -> do
        putStrLn ("SKIP " ++ name ++ ": " ++ err)
        pure (g, prev, Skipped : outs)
    (Right ty, Left err) -> do
        putStrLn ("SKIP " ++ name ++ " (assumed :: " ++ prettyTy ty ++ "): " ++ err)
        pure (ty : g, Nothing : prev, Skipped : outs)
    (Right ty, Right e) -> do
        outcome <- case synth sig 0 g e of
            Untypable _ -> do
                putStrLn ("FAIL " ++ name ++ ": the kernel rejects the translation")
                pure Failed
            Typed a d
                | derivSize d > 0 && a == ty -> do
                    putStrLn ("OK   " ++ name ++ " :: " ++ prettyTy a)
                    evalBinding sig names name ty e prev
                    pure Checked
                | otherwise -> do
                    putStrLn ("FAIL " ++ name ++ ": kernel type " ++ prettyTy a ++ ", GHC type " ++ prettyTy ty)
                    pure Failed
        pure (ty : g, Just (ty, e) : prev, outcome : outs)

-- | Change the binder type of the first lambda to @forall a. a@.
mutate :: Expr -> Maybe Expr
mutate expr = case expr of
    EVar _ -> Nothing
    ELam _ b -> Just (ELam (TAll (TVar 0)) b)
    EApp f e -> (\f' -> EApp f' e) <$> mutate f <|> EApp f <$> mutate e
    ETLam b -> ETLam <$> mutate b
    ETApp e t -> (\e' -> ETApp e' t) <$> mutate e
    ECon d i ts es -> ECon d i ts <$> mutateList es
    ECase e r alts -> (\e' -> ECase e' r alts) <$> mutate e <|> ECase e r <$> mutateList alts
    ELet a e b -> (\e' -> ELet a e' b) <$> mutate e <|> ELet a e <$> mutate b
    EFix a e -> EFix a <$> mutate e
  where
    mutateList [] = Nothing
    mutateList (x : xs) = (: xs) <$> mutate x <|> (x :) <$> mutateList xs

{- | Evaluate a binding of a datatype type, when all earlier bindings are in
the subset. The earlier bindings become an outer chain of 'ELet'.
-}
evalBinding :: Sig -> [[String]] -> String -> Ty -> Expr -> [Maybe (Ty, Expr)] -> IO ()
evalBinding sig names name ty e prev = case (ty, sequence prev) of
    (TCon _ _, Just earlier) -> do
        let closed = foldl (\body (t, ex) -> ELet t ex body) e earlier
        putStrLn ("     " ++ name ++ " = " ++ either id (showValue names) (deepEval sig closed))
    _ -> pure ()

{- | Evaluate a closed expression to a normal form of constructors, with the
evaluator of the kernel.
-}
deepEval :: Sig -> Expr -> Either String Expr
deepEval sig e = case checkClosed sig e of
    IllFormedSig _ -> Left "<ill-formed signature>"
    WellFormed _ (Untypable _) -> Left "<untypable>"
    WellFormed w (Typed _ d) ->
        derivSize d `seq` case eval sig w 100000 e d of
            OutOfFuel _ _ _ -> Left "<out of fuel>"
            Evaluated v _ _ _ -> case v of
                ECon c i ts es -> ECon c i ts <$> mapM (deepEval sig) es
                _ -> Right v

-- | Print a constructor value with the GHC constructor names.
showValue :: [[String]] -> Expr -> String
showValue names (ECon d i _ []) = conName names d i
showValue names (ECon d i _ es) =
    "(" ++ conName names d i ++ concatMap ((' ' :) . showValue names) es ++ ")"
showValue _ _ = "<function>"

-- | The GHC name of constructor @i@ of datatype @d@.
conName :: [[String]] -> Nat -> Nat -> String
conName names d i = case drop (natToInt d) names of
    (cs : _) | (c : _) <- drop (natToInt i) cs -> c
    _ -> "?"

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
