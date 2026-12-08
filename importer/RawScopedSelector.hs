{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Evaluate the translated native selector at both Booleans on a cyclic package.
module RawScopedSelector (main) where

import Control.Monad (forM_, unless)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.EraseThm (eraseTerm)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.ScopedSelector.Call (prefixes)
import DHCore.Dep.Syntax
import DHCore.DepImport (Binding (..), Imported (..), emptyExtEnv, importBindsFor)
import Data.List (find)
import Data.Maybe (isNothing)
import Data.Nat.Dependent (Nat (..))
import DepScopedSelector (selectorTests)
import GHC (CoreModule (..), compileToCoreSimplified, getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Driver.DynFlags (GeneralFlag (..), ModRenaming (..), PackageArg (..), PackageFlag (..), gopt_set, gopt_unset)
import GHC.Driver.Session (DynFlags (..), GhcLink (NoLink), updOptLevel)
import System.Environment (getArgs)

-- | Force the value returned by the real wrapper and worker constructor forms.
main :: IO ()
main = do
    [libdir, out, file] <- getArgs
    let variable = EVar Zero
        repeated = EUnpackCase TMatchability variable TMatchability [EVar (Succ Zero)]
    unless (isNothing (prefixes variable variable repeated)) (fail "the named selector reused the suspended argument under an alternative")
    forM_ [0, 2] $ \level -> do
        (platform, groups) <- runGhc (Just libdir) $ do
            df <- getSessionDynFlags
            let dir = out ++ show level
                expose name = ExposePackage name (PackageArg name) (ModRenaming True [])
                -- Disable coercion zapping and proof erasure so Core contains no UnivCo.
                flags = foldl gopt_unset (foldl gopt_set (updOptLevel level df{objectDir = Just dir, hiDir = Just dir, ghcLink = NoLink, packageEnv = Just "-", packageFlags = map expose ["base", "ghc-experimental", "ghc-internal"] ++ packageFlags df}) ([Opt_NoTypeableBinds, Opt_DoCoreLinting] ++ [Opt_ExposeAllUnfoldings | level == 0])) [Opt_ZapCoercions, Opt_EraseTotalProofs, Opt_IgnoreInterfacePragmas, Opt_OmitInterfacePragmas]
            _ <- setSessionDynFlags flags
            cm <- compileToCoreSimplified file
            pure (targetPlatform df, cm_binds cm)
        Imported sig bindings <- either fail pure (importBindsFor platform emptyExtEnv groups)
        forM_ ["directSelector", "composedSelector"] $ \name -> do
            case find ((== name) . bindingName) bindings of
                Just (Binding _ (Right (TArr _ _ _ b@(TCon tag) (TArr _ _ _ hidden result))) (Right f) _) | b == result -> do
                    forM_ (selectorTests sig b hidden) $ \(label, passed) -> unless passed (fail label)
                    forM_ [Zero, Succ Zero] $ \i -> do
                        let input = ECon tag i [] [] [] [] []
                            apply = EApp (EApp f input) (EFix hidden (EVar Zero))
                        case checkClosed sig apply of
                            Just (Checked ws actual d) | actual == b -> case eval sig ws (iterate Succ Zero !! 12) apply d of
                                Evaluated v _ _ _ -> unless (eraseTerm v == eraseTerm input) (fail "the actual scoped selector changed the Boolean")
                                _ -> fail "the actual scoped selector demanded the cyclic package"
                            _ -> fail ("the closed " ++ name ++ " application failed to type-check at O" ++ show level)
                _ -> fail "the native scoped selector is missing its checked body"
        case find ((== "composedCyclic") . bindingName) bindings of
            Just (Binding _ (Right b@(TCon tag)) (Right result) _) -> case checkClosed sig result of
                Just (Checked ws actual d) | actual == b -> case eval sig ws (iterate Succ Zero !! 12) result d of
                    Evaluated v _ _ _ | eraseTerm v == eraseTerm (ECon tag (Succ Zero) [] [] [] [] []) -> pure ()
                    _ -> fail "the composed cyclic producer demanded its input"
                _ -> fail "the composed cyclic application did not close"
            _ -> fail "the composed cyclic binding is absent"
    putStrLn "PASS native scoped selector returns each head while the package diverges"
    putStrLn "PASS separately named selector and producer evaluate the closed cyclic call"
