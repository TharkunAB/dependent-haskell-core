{-# LANGUAGE GADTs #-}

{- | GHC-free checks for @.ohs@ serialization round-trips, transparent
'CheckedEnv' unfolding through @.ohs@, and tamper generation with
@ohsKernelChecked = True@.
-}
module RawOhs (main) where

import Control.Monad (unless)
import DHCore.Dep.Sig (Con (..), Decl (..), Sig, Slot (..))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), Ty (..), tConApp)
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
    [checkedPath, tamperedPath, transparentPath] <- getArgs
    m <- readOhsFile checkedPath >>= either fail pure
    unless (ohsKernelChecked m) $ fail "expected ohsKernelChecked = True on checked input"
    case decodeOhs (encodeOhs m) of
        Left err -> fail ("round-trip decode failed: " ++ err)
        Right m2 -> unless (m2 == m) $ fail "round-trip .ohs mismatch"
    tamperedBinds <- maybe (fail "no mutable binding found to tamper") pure (tamperFirst (ohsBindings m))
    -- Keep ohsKernelChecked = True to verify dhcore-check never trusts the disk flag.
    writeOhsFile tamperedPath m{ohsBindings = tamperedBinds, ohsKernelChecked = True}
    writeOhsFile transparentPath transparentSample
    putStrLn "PASS .ohs round-trip, tamper generation, and transparent sample generation"
