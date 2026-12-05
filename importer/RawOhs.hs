{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | GHC-free checks for @.ohs@ serialization round-trips, transparent
'CheckedEnv' unfolding through @.ohs@, tamper generation with
@ohsKernelChecked = True@, and an assumed row whose type does not kind-check.
-}
module RawOhs (main) where

import Control.Monad (unless)
import DHCore.Dep.Sig (Con (..), Decl (..), Sig, Slot (..))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), RCo (..), SlotTag (..), Ty (..), tConApp)
import DHCoreHost.CheckedEnv (CheckOutcome (..), checkAndExtendEnv, extendAssumedInEnv, initCheckedEnv, localAssumptions)
import DHCoreHost.Mutate (mutate)
import DHCoreHost.OHS (
    OhsBinding (..),
    OhsModule (..),
    OhsStatus (..),
    decodeOhs,
    encodeOhs,
    ohsFormatVersion,
    readOhsFile,
    writeOhsFile,
 )
import Data.Nat.Dependent (Nat (..))
import qualified Data.Set as Set
import System.Environment (getArgs)

n0, n1 :: Nat
n0 = Zero
n1 = Succ Zero

transparentSample :: OhsModule
transparentSample =
    let natTy = TCon n0
        tagTy i = tConApp n1 [i]
        zeroE = ECon n0 n0 [] [] [] [] []
        proZ = TPro n0 n0 [] []
        mkTagZ = ECon n1 n0 [proZ] [] [] [] []
        sig :: Sig
        sig =
            [ MkDecl [] [MkCon [], MkCon [SField natTy]]
            , MkDecl [KTy natTy] [MkCon []]
            ]
        -- Binding 0 (transparent): zDef :: Nat = Z, exposing CoVar 0 :: TVar 1 ~ 'Z.
        b0 = OhsBinding "zDef" OhsTransparent (Just natTy) (Just zeroE) ""
        -- Binding 1: casts MkTag @Z :: Tag Z to Tag zDef using CoVar 0.
        b1 = OhsBinding "useTransparent" OhsVerified (Just (tagTy (TVar n1))) (Just (ECast mkTagZ (CoCon n1 [CoSym (CoVar n0)]))) ""
     in OhsModule
            { ohsVersion = ohsFormatVersion
            , ohsModuleName = "RawOhsTransparent"
            , ohsOptLevel = 0
            , ohsSafeMode = "None"
            , ohsImports = []
            , ohsSig = sig
            , ohsBindings = [b0, b1]
            , ohsKernelChecked = False
            }

{- | An assumed row whose type does not kind-check, and later rows. Only the row
that uses the assumed row fails with it (Note [Assumed rows whose types do not
kind-check] in "DHCoreHost.CheckedEnv").
-}
illKindedSample :: OhsModule
illKindedSample =
    let natTy = TCon n0
        zeroE = ECon n0 n0 [] [] [] [] []
        oneE = ECon n0 n1 [] [TagTm] [] [] [zeroE]
        sig :: Sig
        sig = [MkDecl [] [MkCon [], MkCon [SField natTy]]]
        -- Nat has no parameters, so Nat Nat does not kind-check.
        b0 = OhsBinding "badRow" OhsAssumed (Just (TApp natTy natTy)) Nothing "assumed"
        b1 = OhsBinding "zeroRow" OhsVerified (Just natTy) (Just zeroE) ""
        -- Uses badRow (index 1). With any type for badRow of the form
        -- forall a. a -> a, this term has the type Nat.
        b2 = OhsBinding "usesBad" OhsVerified (Just natTy) (Just (EApp (ETApp (EVar n1) natTy) zeroE)) ""
        b3 = OhsBinding "oneRow" OhsVerified (Just natTy) (Just oneE) ""
     in OhsModule
            { ohsVersion = ohsFormatVersion
            , ohsModuleName = "RawOhsIllKinded"
            , ohsOptLevel = 0
            , ohsSafeMode = "None"
            , ohsImports = []
            , ohsSig = sig
            , ohsBindings = [b0, b1, b2, b3]
            , ohsKernelChecked = False
            }

tamperFirst :: [OhsBinding] -> Maybe [OhsBinding]
tamperFirst [] = Nothing
tamperFirst (b : bs)
    | ohbStatus b == OhsVerified || ohbStatus b == OhsTransparent
    , Just e <- ohbBody b
    , Just e' <- mutate e =
        Just (b{ohbBody = Just e'} : bs)
    | otherwise = (b :) <$> tamperFirst bs

main :: IO ()
main = do
    [checkedPath, tamperedPath, transparentPath, illKindedPath] <- getArgs
    m <- readOhsFile checkedPath >>= either fail pure
    unless (ohsKernelChecked m) $ fail "expected ohsKernelChecked = True on checked input"
    case decodeOhs (encodeOhs m) of
        Left err -> fail ("round-trip decode failed: " ++ err)
        Right m2 -> unless (m2 == m) $ fail "round-trip .ohs mismatch"
    tamperedBinds <- maybe (fail "no mutable binding found to tamper") pure (tamperFirst (ohsBindings m))
    -- Keep ohsKernelChecked = True to verify dhcore-check never trusts the disk flag.
    writeOhsFile tamperedPath m{ohsBindings = tamperedBinds, ohsKernelChecked = True}
    writeOhsFile transparentPath transparentSample
    writeOhsFile illKindedPath illKindedSample
    checkTransparentAssumptions
    putStrLn "PASS .ohs round-trip, tamper generation, transparent assumptions, and sample generation"

-- | Verify single-pass free-index assumption tracking and OhsTransparent slot propagation.
checkTransparentAssumptions :: IO ()
checkTransparentAssumptions = do
    let natTy = TCon n0
        tagTy i = tConApp n1 [i]
        sig :: Sig
        sig =
            [ MkDecl [] [MkCon [], MkCon [SField natTy]]
            , MkDecl [KTy natTy] [MkCon []]
            ]
        aRoot = Set.singleton ("a", 1)
        bRoot = Set.singleton ("b", 2)
        past = [aRoot, Set.empty, bRoot]
    unless (localAssumptions (TVar n0) Nothing past == aRoot) $
        fail "localAssumptions missed TVar at index 0"
    unless (localAssumptions natTy (Just (ECast (EVar n1) (CoVar n0))) past == aRoot) $
        fail "localAssumptions missed CoVar at index 0"
    unless (localAssumptions natTy (Just (ECastR (EVar n1) (RCoVar (Succ n1)))) past == bRoot) $
        fail "localAssumptions missed RCoVar at index 2"
    unless (localAssumptions natTy (Just (ELam natTy (EVar n0))) past == Set.empty) $
        fail "localAssumptions captured bound EVar Zero"
    unless (localAssumptions natTy (Just (ELam natTy (EVar n1))) past == aRoot) $
        fail "localAssumptions missed free EVar under ELam"
    env0 <- either fail pure (initCheckedEnv False False True sig)
    env1 <- case extendAssumedInEnv env0 "assumedNat" natTy "opaque" of
        CheckPassed e (Just r) _ | r == Set.singleton ("assumedNat", 1) -> pure e
        _ -> fail "extendAssumedInEnv did not record assumedNat@1"
    env2 <- case checkAndExtendEnv env1 "transNat" OhsTransparent natTy (EVar n0) of
        CheckPassed e (Just r) _ | r == Set.singleton ("assumedNat", 1) -> pure e
        _ -> fail "checkAndExtendEnv on OhsTransparent did not report assumedNat@1"
    -- The transparent row adds index 0 (equation slot) and index 1 (value slot).
    -- CoVar n0 relates TVar n1 (transNat) to TVar 2 (assumedNat).
    let useEqBody = ECon n1 n0 [TVar n1] [] [] [] []
        castBack = ECast useEqBody (CoCon n1 [CoVar n0])
    env3 <- case checkAndExtendEnv env2 "useTransEq" OhsVerified (tagTy (TVar (Succ n1))) castBack of
        CheckPassed e (Just r) _ | r == Set.singleton ("assumedNat", 1) -> pure e
        _ -> fail "useTransEq did not propagate assumedNat@1"
    case checkAndExtendEnv env3 "cleanZero" OhsVerified natTy (ECon n0 n0 [] [] [] [] []) of
        CheckPassed _ (Just r) _ | Set.null r -> pure ()
        _ -> fail "cleanZero unexpectedly reported assumptions"
