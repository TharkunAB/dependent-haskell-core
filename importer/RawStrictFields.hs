{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The native boxed Int case binds the primitive through its alternative.
module RawStrictFields (main) where

import Control.Monad (unless)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Con (..), Decl (..), Slot (..))
import DHCore.DepImport (Binding (..), Imported (..), emptyExtEnv, importBindsFor)
import Data.List (find)
import GHC (CoreModule (..), compileToCoreSimplified, getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Driver.Session (DynFlags (..), GhcLink (NoLink))
import System.Environment (getArgs)

-- | Verify the actual Core binder and its use after translation.
main :: IO ()
main = do
    [libdir, out, file] <- getArgs
    (platform, groups) <- runGhc (Just libdir) $ do
        flags <- getSessionDynFlags
        _ <- setSessionDynFlags flags{objectDir = Just out, hiDir = Just out, ghcLink = NoLink}
        cm <- compileToCoreSimplified file
        pure (targetPlatform flags, cm_binds cm)
    translated <- either fail pure (importBindsFor platform emptyExtEnv groups)
    let declarations = importedSig translated
        strictBox p (MkDecl [] [MkCon [SPrimField q]]) = p == q
        strictBox _ _ = False
        strictMix (MkDecl [] [MkCon [SField _ _, SPrimField PInt, SPrimField PChar]]) = True
        strictMix _ = False
    unless (any (strictBox PInt) declarations && any (strictBox PChar) declarations && any strictMix declarations) $
        fail "missing primitive field in the imported constructor telescope"
    case find ((== "unboxInt") . bindingName) (importedBindings translated) of
        Just binding -> case bindingExpr binding of
            Right (ELam _ _ _ (ECase _ (EVar 0) (TPrim PInt) [ELam _ _ domain (EApp (EVar 0) (EMatch Matchable))]))
                | domain == TArr ModeP unmatchableTy TMultMany TMatchability (TPrim PInt) -> pure ()
            other -> fail ("unexpected unboxInt expression: " ++ show other)
        Nothing -> fail "missing unboxInt binding"
    putStrLn "PASS native primitive slot order and observed Int# case binder"
