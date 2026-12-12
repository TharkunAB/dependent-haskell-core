{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Run the raw Core importer controls in one executable.
module RawChecks (main) where

import qualified Raw11g
import qualified RawDataFix
import qualified RawDeclaredPremises
import qualified RawDiscard
import qualified RawFamily
import qualified RawFunCoherence
import qualified RawLocalGroup
import qualified RawMatch
import qualified RawNativeSolo
import qualified RawPrimitiveCast
import qualified RawPrimitiveIndex
import qualified RawRetainedFix
import qualified RawScopedMethod
import qualified RawScopedSelector
import qualified RawStateReturn
import qualified RawStrictFields
import qualified RawUnitJoin
import qualified RawVisibility
import qualified RawWithheld
import System.Environment (getArgs, withArgs)
import qualified TestLinkedBool
import qualified TestLinkedNat
import qualified TestNativeSolo

-- | Pass each probe the same arguments as its standalone entry point.
main :: IO ()
main = do
    args <- getArgs
    case args of
        ("--native-solo" : rest) -> TestNativeSolo.run rest
        ("--native-solo-core" : rest) -> RawNativeSolo.run rest
        ("--native-state-return" : rest) -> RawStateReturn.run rest
        ("--native-echo-worker" : rest) -> RawStateReturn.runEcho rest
        ("--native-concrete-echo" : rest) -> RawStateReturn.runConcreteEcho rest
        ("--native-standalone-echo" : rest) -> RawStateReturn.runStandaloneEcho rest
        "--closed-cover" : rest -> withArgs ("--closed-cover" : rest) RawFamily.main
        "--normalized-index" : rest -> withArgs ("--normalized-index" : rest) RawFamily.main
        ["--data-fix", artifact] -> RawDataFix.run artifact
        ["--declared-premises", libdir, unit, providerIface, consumerIface, staleIface, provider, consumer] ->
            RawDeclaredPremises.run libdir unit providerIface consumerIface staleIface provider consumer
        ["--signed-bool", index, provider, transport] -> TestLinkedBool.run index provider transport
        ["--signed-nat", index, provider, transport] -> TestLinkedNat.run index provider transport
        ["--retained-fix", artifact] -> RawRetainedFix.run artifact
        ["--raw11g", libdir, raw11gOut, aliasFile, helperFile, globalFile] ->
            Raw11g.run libdir raw11gOut aliasFile helperFile globalFile
        [libdir, out, file, dictOut, dictFile, familyFile, familyOut, strictOut, strictFile, numericFile, groupsFile, selectorOut, selectorFile, withheldOut, withheldUpFile, withheldUnFile, withheldUnClientFile, raw11gOut, aliasFile, helperFile, globalFile] -> do
            withArgs [libdir, out, file, dictOut, dictFile, familyFile, familyOut, strictOut, strictFile, numericFile, groupsFile, selectorOut, selectorFile, withheldOut, withheldUpFile, withheldUnFile, withheldUnClientFile] main
            Raw11g.run libdir raw11gOut aliasFile helperFile globalFile
        [libdir, out, file, dictOut, dictFile, familyFile, familyOut, strictOut, strictFile, numericFile, groupsFile, selectorOut, selectorFile, withheldOut, withheldUpFile, withheldUnFile, withheldUnClientFile] -> do
            withArgs [libdir, out, file, dictOut, dictFile, familyFile, familyOut, strictOut, strictFile, numericFile, groupsFile, selectorOut, selectorFile] main
            RawWithheld.run libdir withheldOut withheldUpFile withheldUnFile withheldUnClientFile
        [libdir, out, file, dictOut, dictFile, familyFile, familyOut, strictOut, strictFile, numericFile, groupsFile, selectorOut, selectorFile] -> do
            withArgs [libdir, out, file, dictOut, dictFile, familyFile, familyOut, strictOut, strictFile, numericFile, groupsFile] main
            withArgs [libdir, selectorOut, selectorFile] RawScopedSelector.main
        [libdir, out, file, dictOut, dictFile, familyFile, familyOut, strictOut, strictFile, numericFile, groupsFile] -> do
            withArgs [libdir, out, file, dictOut, dictFile, familyFile, familyOut, strictOut, strictFile, numericFile] main
            RawLocalGroup.run libdir (out ++ "-local-groups") groupsFile
        [libdir, out, file, dictOut, dictFile, familyFile, familyOut, strictOut, strictFile, numericFile] -> do
            withArgs [libdir, out, file, dictOut, dictFile, familyFile, familyOut, strictOut, strictFile] main
            withArgs [libdir, dictOut, numericFile] RawScopedMethod.numeric
        [libdir, out, file, dictOut, dictFile, familyFile, familyOut, strictOut, strictFile] -> do
            withArgs [libdir, out, file, dictOut, dictFile, familyFile, familyOut] main
            withArgs [libdir, strictOut, strictFile] RawStrictFields.main
        [libdir, out, file, dictOut, dictFile, familyFile, familyOut] -> do
            withArgs [libdir, out, file, dictOut, dictFile] main
            withArgs [libdir, familyFile, familyOut] RawFamily.main
        [libdir, out, file, dictOut, dictFile] -> do
            withArgs [libdir] $ do
                RawFunCoherence.main
                RawDiscard.main
                RawMatch.main
                RawUnitJoin.main
                RawPrimitiveCast.main
                RawVisibility.main
            withArgs [libdir, out, file] RawPrimitiveIndex.main
            withArgs [libdir, dictOut, dictFile] RawScopedMethod.main
        _ -> fail "expected LIBDIR OUTPUT-DIRECTORY PRIMITIVE-INDEX-FILE DICT-OUTPUT DICT-FILE [FAMILY-FILE FAMILY-OUTPUT [FIELDS-OUTPUT FIELDS-FILE [NUMERIC-FILE [LOCAL-GROUPS-FILE [SELECTOR-OUTPUT SELECTOR-FILE [WITHHELD-OUTPUT WITHHELD-UP WITHHELD-UN WITHHELD-UN-CLIENT]]]]]]"
