{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | GHC-free test driver for named multi-module @.ohs@ linking
("DHCoreHost.Link").

Exercises:
1. Non-prefix named declaration remapping and cross-module evaluation.
2. Structural twin separation (distinct datatypes with identical 'Decl' shapes).
3. Cross-module 'OhsTransparent' unfolding through 'SlotEq' and 'CoVar'.
4. Diamond module graphs, reordered independent @--dep@ lists, bundled non-@.ohs@
   declaration deduplication, and conflicting bundled declaration rejection.
5. Per-item ABI stability:
   - reordering/swapping two upstream bindings of the same type;
   - adding/editing unrelated upstream bindings or datatypes;
   - editing an opaque ('OhsVerified') proof body of the same type;
   - editing a transparent ('OhsTransparent') body (fails 'SlotEq' consumer,
     succeeds 'SlotVal'-only consumer);
   - advisory fields outside ABI hashes;
   - 3-module chain ABI mismatch propagation.
6. Tamper rejection: disk ABI hash corruption in 'linkOhsModules' and
   kernel rejection of tampered opaque/downstream bodies with
   @ohsKernelChecked = True@.
7. Rejection of older @.ohs@ format versions (v1, v3, and v4).
8. Optional end-to-end verification of exported @DepLinkUp.ohs@ and
   @DepLinkDown.ohs@ artifacts.
-}
module TestOhsLink (main) where

import Control.Monad (foldM, unless, when)
import DHCore.Dep.AlmostDevoid (devoidDec)
import DHCore.Dep.Erase (eraseE)
import DHCore.Dep.EraseThm.Step (eraseTerm, evalRTerm)
import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Family.Pattern (FamilyMode (..), FamilyPat (..))
import DHCore.Dep.Prim (PrimLit (LUnit))
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Sig, Slot (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    IntWidth (..),
    KCo (..),
    Kind (..),
    MatchFlag (..),
    PrimTy (..),
    RArg (..),
    RCo (..),
    RetVis (..),
    SizeOrdEv (..),
    SizeOrdRel (..),
    SizeSort (..),
    SizeSubEv (..),
    SlotTag (..),
    SubMultCo (..),
    TermMode (..),
    Ty (..),
    adjustCoLamBody,
    adjustFixBody,
    adjustLamBody,
    adjustTLamBody,
    reflect,
    tConApp,
 )
import DHCore.DepStep (stepExpr)
import DHCoreHost.CheckedEnv (
    CheckOutcome (..),
    checkAndExtendEnv,
    evalInCheckedEnv,
    extendAssumedInEnv,
    inferInCheckedEnv,
    initCheckedEnv,
 )
import DHCoreHost.Link (
    LinkedModule (..),
    LinkedOhs (..),
    LinkedUpstream (..),
    bindingSlotWidth,
    bundleLinkedOhs,
    checkLinkedOhs,
    discoverOhsDeps,
    discoverOhsWith,
    linkOhsModules,
    linkUpstreamOhs,
    moduleSlotWidth,
    ohsCandidatePaths,
    packOhsModule,
    verifyLinkedUpstreams,
 )
import DHCoreHost.Mutate (mutate)
import DHCoreHost.OHS (
    DeclKey (..),
    GlobalKey (..),
    ModuleName,
    OhsBinding (..),
    OhsDeclEntry (..),
    OhsGlobalImport (..),
    OhsModule (..),
    OhsSlotRef (..),
    OhsStatus (..),
    declEntryHash,
    declEntryKey,
    decodeOhs,
    encodeOhs,
    ohsVersion,
    readOhsFile,
    stampOhsAbiHashes,
    zeroFingerprint,
 )
import DHCoreHost.Prim (intLit, wordLit)
import DHCoreHost.Surface (parseSurfaceFileBytes, surfaceFileBytesToOhs, surfaceFileToOhs)
import DHCoreHost.SurfaceDhs (renderOhsToDhs)
import DHCoreHost.SurfaceHs (emitHaskellFile)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as LBS
import Data.Functor.Identity (Identity (..))
import Data.List (find, isInfixOf)
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import Data.Nat.Dependent (Nat (..), natToInt)
import qualified Data.Set as Set
import System.Environment (getArgs)
import System.Exit (exitFailure)

n0, n1, n2 :: Nat
n0 = Zero
n1 = Succ Zero
n2 = Succ (Succ Zero)

uFlag :: Ty
uFlag = TTm (EMatch Unmatchable)

expect :: Bool -> String -> IO ()
expect True _ = pure ()
expect False msg = putStrLn ("FAIL: " ++ msg) >> exitFailure

expectLeft :: Either String a -> String -> IO ()
expectLeft (Left _) _ = pure ()
expectLeft (Right _) msg = putStrLn ("FAIL (expected Left): " ++ msg) >> exitFailure

-- | Expect a failure whose message contains @needle@.
expectLeftWith :: String -> Either String a -> String -> IO ()
expectLeftWith needle (Left err) msg =
    unless (needle `isInfixOf` err) $
        putStrLn ("FAIL (" ++ msg ++ "): expected '" ++ needle ++ "', got: " ++ err) >> exitFailure
expectLeftWith _ (Right _) msg = putStrLn ("FAIL (expected Left): " ++ msg) >> exitFailure

expectRight :: Either String a -> String -> IO a
expectRight (Right x) _ = pure x
expectRight (Left err) msg = putStrLn ("FAIL (" ++ msg ++ "): " ++ err) >> exitFailure

-- | Construct a named binding placeholder before stamping ABI hashes.
mkBind :: ModuleName -> String -> OhsStatus -> Maybe Ty -> Maybe Expr -> OhsBinding
mkBind modName name st mTy mBody =
    OhsBinding
        { ohbName = name
        , ohbKey = GKBinding modName name
        , ohbStatus = st
        , ohbType = mTy
        , ohbBody = mBody
        , ohbReason = ""
        , ohbValAbiHash = zeroFingerprint
        , ohbEqAbiHash = Nothing
        }

-- | Construct a 'DeclDef' placeholder before stamping ABI hashes.
mkDef :: DeclKey -> Decl -> OhsDeclEntry
mkDef dk d = DeclDef dk d zeroFingerprint

-- | Look up a declaration's stamped ABI hash in an upstream module.
declImportFrom :: OhsModule -> DeclKey -> IO OhsDeclEntry
declImportFrom m dk = case find (\e -> declEntryKey e == dk) (ohsDecls m) of
    Just e -> pure (DeclImport dk (declEntryHash e))
    Nothing -> putStrLn ("FAIL: decl " ++ show dk ++ " not found in " ++ ohsModuleName m) >> exitFailure

-- | Look up a binding slot's stamped ABI hash in an upstream module.
globalImportFrom :: OhsModule -> String -> OhsSlotRef -> IO OhsGlobalImport
globalImportFrom m name sr =
    let gk = GKBinding (ohsModuleName m) name
     in case find (\b -> ohbKey b == gk) (ohsBindings m) of
            Nothing -> putStrLn ("FAIL: binding " ++ name ++ " not found in " ++ ohsModuleName m) >> exitFailure
            Just b -> case sr of
                SlotVal -> pure (OhsGlobalImport gk SlotVal (ohbValAbiHash b))
                SlotEq -> case ohbEqAbiHash b of
                    Just h -> pure (OhsGlobalImport gk SlotEq h)
                    Nothing -> putStrLn ("FAIL: binding " ++ name ++ " has no eq ABI hash in " ++ ohsModuleName m) >> exitFailure

-- | Stamp a synthetic module with canonical per-item ABI hashes.
mkMod ::
    ModuleName ->
    [ModuleName] ->
    [OhsDeclEntry] ->
    [OhsGlobalImport] ->
    [OhsBinding] ->
    IO OhsModule
mkMod name imps decls globImps binds =
    expectRight
        ( stampOhsAbiHashes
            OhsModule
                { ohsFileVersion = ohsVersion
                , ohsTargetWidth = Nothing
                , ohsModuleName = name
                , ohsOptLevel = 0
                , ohsSafeMode = "None"
                , ohsImportModules = imps
                , ohsDecls = decls
                , ohsGlobalImports = globImps
                , ohsBindings = binds
                , ohsKernelChecked = False
                }
        )
        ("stamp " ++ name)

-- | Test 1: Non-prefix named declaration remapping and cross-module evaluation.
testNonPrefixRemap :: IO ()
testNonPrefixRemap = do
    let natKey = DKTyCon "UpNonPrefix" "Nat" []
        tagKey = DKTyCon "UpNonPrefix" "Tag" []
        boolKey = DKTyCon "DownNonPrefix" "Bool" []
        natDeclAt d = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon d)]]
        tagDeclAt dNat = MkDecl [KTy (TCon dNat)] [MkCon []]
        boolDecl = MkDecl [] [MkCon [], MkCon []]
        -- Up: decls = [Nat (0), Tag (1)]
        upNat = TCon n0
        upZ = ECon n0 n0 [] [] [] [] []
        upS x = ECon n0 n1 [] [TagTm] [] [] [x]
        upSuccFn = ELam ModeP TMultMany upNat (upS (EVar n0))
    upMod <-
        mkMod
            "UpNonPrefix"
            []
            [mkDef natKey (natDeclAt n0), mkDef tagKey (tagDeclAt n0)]
            []
            [ mkBind "UpNonPrefix" "zeroVal" OhsVerified (Just upNat) (Just upZ)
            , mkBind "UpNonPrefix" "succVal" OhsVerified (Just (TArr ModeP uFlag TMultMany upNat upNat)) (Just upSuccFn)
            ]
    impNat <- declImportFrom upMod natKey
    impTag <- declImportFrom upMod tagKey
    impZero <- globalImportFrom upMod "zeroVal" SlotVal
    impSucc <- globalImportFrom upMod "succVal" SlotVal
    -- Down: decls = [Bool (0), import Nat (1), import Tag (2)] (shifted relative to Up!)
    -- Global imports: level 0 = zeroVal, level 1 = succVal -> EVar 0 = succVal, EVar 1 = zeroVal.
    let downNat = TCon n1
        downOne = EApp (EVar n0) (EVar n1)
        downTrue = ECon n0 n1 [] [] [] [] []
    downMod <-
        mkMod
            "DownNonPrefix"
            ["UpNonPrefix"]
            [mkDef boolKey boolDecl, impNat, impTag]
            [impZero, impSucc]
            [ mkBind "DownNonPrefix" "oneVal" OhsVerified (Just downNat) (Just downOne)
            , mkBind "DownNonPrefix" "trueVal" OhsVerified (Just (TCon n0)) (Just downTrue)
            ]
    (linked, _) <- expectRight (checkLinkedOhs True True False [upMod] downMod) "non-prefix remap check"
    expect (length (loSig linked) == 3) "merged signature should deduplicate Nat and Tag to 3 decls"
    case lmBindings (loTarget linked) of
        oneBind : _ -> case (ohbType oneBind, ohbBody oneBind) of
            (Just ty, Just expr) -> do
                envUp <- expectRight (verifyLinkedUpstreams True True False linked) "non-prefix upstream verify"
                let val = evalInCheckedEnv envUp ty expr
                expect
                    (val == Just (show (upS upZ)))
                    ("unexpected evaluation of oneVal: " ++ show val)
            _ -> expect False "missing oneVal type/body"
        [] -> expect False "missing target bindings in non-prefix test"
    putStrLn "PASS TestOhsLink: non-prefix named declaration remapping and cross-module evaluation"

-- | Test 2: Structural twins (Bool vs Switch) stay distinct by DeclKey.
testStructuralTwins :: IO ()
testStructuralTwins = do
    let boolKey = DKTyCon "UpBool" "Bool" []
        switchKey = DKTyCon "DownSwitch" "Switch" []
        famKey = DKTyCon "DownSwitch" "F" []
        enumDecl = MkDecl [] [MkCon [], MkCon []]
    upMod <-
        mkMod
            "UpBool"
            []
            [mkDef boolKey enumDecl]
            []
            [mkBind "UpBool" "bTrue" OhsVerified (Just (TCon n0)) (Just (ECon n0 n1 [] [] [] [] []))]
    impBool <- declImportFrom upMod boolKey
    impBTrue <- globalImportFrom upMod "bTrue" SlotVal
    let famDecl =
            MkFamilyDecl
                [KType]
                OpenEquations
                [ MkFamilyRule [] [Constructor n0 []] (TCon n0)
                , MkFamilyRule [] [Constructor n1 []] (TCon n1)
                ]
    downMod <-
        mkMod
            "DownSwitch"
            ["UpBool"]
            [impBool, mkDef switchKey enumDecl, mkDef famKey famDecl]
            [impBTrue]
            [ mkBind
                "DownSwitch"
                "switchToBool"
                OhsVerified
                (Just (TArr ModeP uFlag TMultMany (TCon n1) (TCon n0)))
                (Just (ELam ModeP TMultMany (TCon n1) (EVar n1)))
            ]
    (linked, _) <- expectRight (checkLinkedOhs True False False [upMod] downMod) "structural twins check"
    expect (length (loSig linked) == 3) "Bool, Switch, and open family F must remain 3 distinct declarations"
    putStrLn "PASS TestOhsLink: structural twin datatypes remain distinct"

-- | A linked promoted pattern follows the datatype index and keeps the constructor tag.
testPromotedFamilyRemap :: IO ()
testPromotedFamilyRemap = do
    let prefixKey = DKTyCon "PromotedUp" "Prefix" []
        boolKey = DKTyCon "PromotedUp" "Bool" []
        familyKey = DKTyCon "PromotedDown" "Pick" []
        enumDecl = MkDecl [] [MkCon [], MkCon []]
        pickDecl d =
            MkFamilyDecl
                [KTy (TCon d)]
                ClosedEquations
                [ MkFamilyRule [] [Promoted d n1 []] (TCon d)
                , MkFamilyRule [] [Promoted d n0 []] (TCon d)
                ]
    up <- mkMod "PromotedUp" [] [mkDef prefixKey enumDecl, mkDef boolKey enumDecl] [] []
    impBool <- declImportFrom up boolKey
    down <- mkMod "PromotedDown" ["PromotedUp"] [impBool, mkDef familyKey (pickDecl n0)] [] []
    decoded <- expectRight (decodeOhs (encodeOhs down)) "promoted pattern round trip"
    (linked, _) <- expectRight (checkLinkedOhs True False False [up] decoded) "linked promoted family"
    expect (loSig linked == [enumDecl, enumDecl, pickDecl n1]) "promoted pattern must remap the datatype and keep both tags"
    putStrLn "PASS TestOhsLink: promoted family patterns preserve declaration and constructor identity"

-- | Test 3: Transparent upstream binding unfolds across a module boundary via SlotEq.
testTransparentCrossModule :: IO ()
testTransparentCrossModule = do
    let natKey = DKTyCon "UpTrans" "Nat" []
        tagKey = DKTyCon "UpTrans" "Tag" []
        natDecl = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
        tagDecl = MkDecl [KTy (TCon n0)] [MkCon []]
        natTy = TCon n0
        tagTy i = tConApp n1 [i]
        zeroE = ECon n0 n0 [] [] [] [] []
        proZ = TPro n0 n0 [] []
        mkTagZ = ECon n1 n0 [proZ] [] [] [] []
    upMod <-
        mkMod
            "UpTrans"
            []
            [mkDef natKey natDecl, mkDef tagKey tagDecl]
            []
            [mkBind "UpTrans" "zDef" OhsTransparent (Just natTy) (Just zeroE)]
    impNat <- declImportFrom upMod natKey
    impTag <- declImportFrom upMod tagKey
    impZVal <- globalImportFrom upMod "zDef" SlotVal
    impZEq <- globalImportFrom upMod "zDef" SlotEq
    -- Level 0 = zDef (SlotVal -> TVar 1), Level 1 = zDef (SlotEq -> CoVar 0 :: TVar 1 ~ 'Z).
    downMod <-
        mkMod
            "DownTrans"
            ["UpTrans"]
            [impNat, impTag]
            [impZVal, impZEq]
            [ mkBind
                "DownTrans"
                "useUpTransparent"
                OhsVerified
                (Just (tagTy (TVar n1)))
                (Just (ECast mkTagZ (CoCon n1 [CoSym (CoVar n0)])))
            ]
    (linked, _) <- expectRight (checkLinkedOhs True True False [upMod] downMod) "transparent cross-module check"
    envUp <- expectRight (verifyLinkedUpstreams True True False linked) "transparent upstream verify"
    case lmBindings (loTarget linked) of
        b : _ -> case (ohbType b, ohbBody b) of
            (Just ty, Just expr) -> do
                let val = evalInCheckedEnv envUp ty expr
                expect (val == Just (show mkTagZ)) ("unexpected transparent eval: " ++ show val)
                case mutate expr of
                    Just bad ->
                        case inferInCheckedEnv envUp bad of
                            Just a | a == ty -> expect False "kernel accepted mutated transparent cast"
                            _ -> pure ()
                    Nothing -> expect False "expected useUpTransparent to be mutable"
            _ -> expect False "missing transparent target binding"
        [] -> expect False "missing target bindings in transparent test"
    putStrLn "PASS TestOhsLink: transparent upstream unfolding and cross-module mutation rejection"

{- | Test 4: Diamond module graph, reordered deps, bundled non-.ohs decl
deduplication across diamond arms, and conflicting bundled decl rejection.
-}
testDiamondAndBundledDecls :: IO ()
testDiamondAndBundledDecls = do
    let natKey = DKTyCon "ModA" "Nat" []
        -- Non-.ohs bundled library declaration duplicated in ModB, ModC, and ModD.
        bundledBoolKey = DKTyCon "GHC.Internal.Types" "Bool" []
        pairKey = DKTyCon "ModD" "Pair" []
        natDecl = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
        boolDecl = MkDecl [] [MkCon [], MkCon []]
        badBoolDecl = MkDecl [] [MkCon [], MkCon [], MkCon []]
        pairDecl = MkDecl [KType, KType] [MkCon [SField TMultMany (TVar n1), SField TMultMany (TVar n1)]]
        natTy = TCon n0
        zE = ECon n0 n0 [] [] [] [] []
        sE x = ECon n0 n1 [] [TagTm] [] [] [x]
    modA <-
        mkMod
            "ModA"
            []
            [mkDef natKey natDecl]
            []
            [mkBind "ModA" "baseNat" OhsVerified (Just natTy) (Just zE)]
    impNat <- declImportFrom modA natKey
    impBase <- globalImportFrom modA "baseNat" SlotVal
    -- ModB bundles GHC.Internal.Types.Bool as DeclDef.
    modB <-
        mkMod
            "ModB"
            ["ModA"]
            [impNat, mkDef bundledBoolKey boolDecl]
            [impBase]
            [ mkBind
                "ModB"
                "flagB"
                OhsVerified
                (Just (TCon n1))
                (Just (EApp (ELam ModeP TMultMany natTy (ECon n1 n1 [] [] [] [] [])) (EVar n0)))
            ]
    -- ModC also bundles GHC.Internal.Types.Bool as an identical DeclDef.
    modC <-
        mkMod
            "ModC"
            ["ModA"]
            [impNat, mkDef bundledBoolKey boolDecl]
            [impBase]
            [mkBind "ModC" "numC" OhsVerified (Just natTy) (Just (sE (EVar n0)))]
    -- ModCConflict bundles GHC.Internal.Types.Bool with a conflicting 3-constructor body.
    modCConflict <-
        mkMod
            "ModC"
            ["ModA"]
            [impNat, mkDef bundledBoolKey badBoolDecl]
            [impBase]
            [mkBind "ModC" "numC" OhsVerified (Just natTy) (Just (sE (EVar n0)))]
    impFlagB <- globalImportFrom modB "flagB" SlotVal
    impNumC <- globalImportFrom modC "numC" SlotVal
    let pairTy = tConApp n2 [TCon n1, natTy]
    -- ModD imports [flagB (lvl 0 -> idx 1), numC (lvl 1 -> idx 0)] and also bundles Bool.
    modD <-
        mkMod
            "ModD"
            ["ModA", "ModB", "ModC"]
            [impNat, mkDef bundledBoolKey boolDecl, mkDef pairKey pairDecl]
            [impFlagB, impNumC]
            [ mkBind
                "ModD"
                "pairBC"
                OhsVerified
                (Just pairTy)
                (Just (ECon n2 n0 [TCon n1, natTy] [TagTm, TagTm] [] [] [EVar n1, EVar n0]))
            ]
    -- Order 1: [ModA, ModB, ModC] -> ModD
    (linked1, _) <- expectRight (checkLinkedOhs True True False [modA, modB, modC] modD) "diamond order A,B,C"
    expect (length (loSig linked1) == 3) "bundled GHC.Internal.Types.Bool must deduplicate to 3 total decls (Nat, Bool, Pair)"
    -- Order 2: [ModA, ModC, ModB] -> ModD (reordered independent upstreams!)
    (linked2, _) <- expectRight (checkLinkedOhs True True False [modA, modC, modB] modD) "diamond reordered A,C,B"
    expect (length (loSig linked2) == 3) "reordered diamond must still have 3 deduplicated decls"
    -- Conflicting bundled declaration must be rejected!
    expectLeftWith
        "conflicting declaration"
        (linkOhsModules [modA, modB, modCConflict] modD)
        "conflicting bundled Bool definition across diamond arms must fail"
    -- Missing dependency must fail!
    expectLeft (linkOhsModules [modA, modB] modD) "missing ModC must fail"
    -- Duplicate module name must fail!
    expectLeft (linkOhsModules [modA, modA] modB) "duplicate ModA must fail"
    putStrLn "PASS TestOhsLink: diamond re-indexing, bundled non-.ohs decl dedup, and conflict rejection"

{- | Test 5: Per-item ABI stability under reordering, unrelated additions,
opaque body edits, transparent body edits (SlotEq vs SlotVal), advisory fields,
and 3-module chain propagation.
-}
testAbiStability :: IO ()
testAbiStability = do
    let natKey = DKTyCon "UpStable" "Nat" []
        tagKey = DKTyCon "UpStable" "Tag" []
        extraKey = DKTyCon "UpStable" "Extra" []
        boolKey = DKTyCon "UpStable" "Bool" []
        natDeclAt d = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon d)]]
        tagDeclAt d = MkDecl [KTy (TCon d)] [MkCon []]
        enumDecl = MkDecl [] [MkCon [], MkCon []]
        natTy = TCon n0
        zE = ECon n0 n0 [] [] [] [] []
        sE x = ECon n0 n1 [] [TagTm] [] [] [x]
        rowA = mkBind "UpStable" "a" OhsVerified (Just natTy) (Just zE)
        rowB = mkBind "UpStable" "b" OhsVerified (Just natTy) (Just (sE zE))
        rowT = mkBind "UpStable" "tVal" OhsTransparent (Just natTy) (Just zE)
    upBase <-
        mkMod
            "UpStable"
            []
            [mkDef natKey (natDeclAt n0), mkDef tagKey (tagDeclAt n0)]
            []
            [rowA, rowB, rowT]
    impNat <- declImportFrom upBase natKey
    impTag <- declImportFrom upBase tagKey
    impBVal <- globalImportFrom upBase "b" SlotVal
    impTVal <- globalImportFrom upBase "tVal" SlotVal
    impTEq <- globalImportFrom upBase "tVal" SlotEq
    -- DownValOnly uses UpStable.b (SlotVal) and UpStable.tVal (SlotVal ONLY, no SlotEq!).
    -- Virtual base: lvl 0 = b (idx 1), lvl 1 = tVal (idx 0).
    downValOnly <-
        mkMod
            "DownValOnly"
            ["UpStable"]
            [impNat]
            [impBVal, impTVal]
            [ mkBind "DownValOnly" "c" OhsVerified (Just natTy) (Just (sE (EVar n1)))
            , mkBind "DownValOnly" "useTAsVal" OhsVerified (Just natTy) (Just (sE (EVar n1)))
            ]
    -- DownEqConsumer uses UpStable.tVal's unfolding equality (SlotVal + SlotEq).
    let proZ = TPro n0 n0 [] []
        mkTagZ = ECon n1 n0 [proZ] [] [] [] []
        tagTy i = tConApp n1 [i]
    downEqConsumer <-
        mkMod
            "DownEqConsumer"
            ["UpStable"]
            [impNat, impTag]
            [impTVal, impTEq]
            [ mkBind
                "DownEqConsumer"
                "useTEq"
                OhsVerified
                (Just (tagTy (TVar n1)))
                (Just (ECast mkTagZ (CoCon n1 [CoSym (CoVar n0)])))
            ]
    impUseTEq <- globalImportFrom downEqConsumer "useTEq" SlotVal
    topChain <-
        mkMod
            "TopChain"
            ["UpStable", "DownEqConsumer"]
            [impNat, impTag]
            [impTVal, impUseTEq]
            [mkBind "TopChain" "reexportUseTEq" OhsVerified (Just (tagTy (TVar n1))) (Just (EVar n0))]

    let evalFirst :: String -> OhsModule -> OhsModule -> IO (Maybe String)
        evalFirst label upM downM = do
            linked <- expectRight (linkOhsModules [upM] downM) (label ++ ": link")
            envUp <- expectRight (verifyLinkedUpstreams True True False linked) (label ++ ": verify upstreams")
            case lmBindings (loTarget linked) of
                b : _ | Just ty <- ohbType b, Just e <- ohbBody b -> pure (evalInCheckedEnv envUp ty e)
                _ -> expect False (label ++ ": missing first binding") >> pure Nothing

    -- Baseline: DownValOnly.c = S UpStable.b = S (S Z).
    v0 <- evalFirst "baseline" upBase downValOnly
    expect (v0 == Just (show (sE (sE zE)))) ("baseline DownValOnly.c must be S (S Z), got " ++ show v0)
    _ <- expectRight (checkLinkedOhs False False False [upBase] downEqConsumer) "baseline DownEqConsumer"
    _ <- expectRight (checkLinkedOhs False False False [upBase, downEqConsumer] topChain) "baseline TopChain"

    -- 1. Reordering/swapping two upstream bindings of the same type (a and b):
    --    DownValOnly STILL links and STILL refers to UpStable.b (S (S Z)), NOT a!
    upSwapped <-
        mkMod
            "UpStable"
            []
            [mkDef natKey (natDeclAt n0), mkDef tagKey (tagDeclAt n0)]
            []
            [rowB, rowA, rowT]
    vSwapped <- evalFirst "swapped" upSwapped downValOnly
    expect (vSwapped == Just (show (sE (sE zE)))) ("after swapping a and b, DownValOnly.c must stay S (S Z), got " ++ show vSwapped)

    -- 2. Adding an unrelated datatype (Extra at index 0, shifting Nat/Tag!) and unrelated binding:
    let shiftedNat = TCon n1
        shiftedZ = ECon n1 n0 [] [] [] [] []
        shiftedS x = ECon n1 n1 [] [TagTm] [] [] [x]
    upWithExtra <-
        mkMod
            "UpStable"
            []
            [mkDef extraKey enumDecl, mkDef natKey (natDeclAt n1), mkDef tagKey (tagDeclAt n1)]
            []
            [ mkBind "UpStable" "unrelated" OhsVerified (Just (TCon n0)) (Just (ECon n0 n0 [] [] [] [] []))
            , mkBind "UpStable" "a" OhsVerified (Just shiftedNat) (Just shiftedZ)
            , mkBind "UpStable" "b" OhsVerified (Just shiftedNat) (Just (shiftedS shiftedZ))
            , mkBind "UpStable" "tVal" OhsTransparent (Just shiftedNat) (Just shiftedZ)
            ]
    (linkedExtra, _) <- expectRight (checkLinkedOhs True True False [upWithExtra] downValOnly) "unrelated decl + binding in Up"
    envUpExtra <- expectRight (verifyLinkedUpstreams True True False linkedExtra) "verify upWithExtra"
    case lmBindings (loTarget linkedExtra) of
        b : _
            | Just ty <- ohbType b
            , Just e <- ohbBody b ->
                expect (evalInCheckedEnv envUpExtra ty e == Just (show (shiftedS (shiftedS shiftedZ)))) "DownValOnly.c after unrelated additions must be S (S Z)"
        _ -> expect False "missing binding after unrelated additions"
    _ <- expectRight (checkLinkedOhs False False False [upWithExtra] downEqConsumer) "DownEqConsumer unaffected by unrelated additions"

    -- 3. Editing an opaque (OhsVerified) body of the same type (b = S (S Z)):
    --    valAbiHash is unchanged -> DownValOnly links without re-exporting and evaluates to S (S (S Z))!
    upEditedOpaque <-
        mkMod
            "UpStable"
            []
            [mkDef natKey (natDeclAt n0), mkDef tagKey (tagDeclAt n0)]
            []
            [ rowA
            , mkBind "UpStable" "b" OhsVerified (Just natTy) (Just (sE (sE zE)))
            , rowT
            ]
    vOpaque <- evalFirst "edited opaque" upEditedOpaque downValOnly
    expect (vOpaque == Just (show (sE (sE (sE zE))))) ("after editing opaque b to 2, DownValOnly.c must be S (S (S Z)), got " ++ show vOpaque)
    -- Tampering an opaque body to an ill-typed term (with ohsKernelChecked = True) STILL fails kernel checking!
    upTamperedOpaque0 <-
        mkMod
            "UpStable"
            []
            [mkDef natKey (natDeclAt n0), mkDef tagKey (tagDeclAt n0), mkDef boolKey enumDecl]
            []
            [ rowA
            , mkBind "UpStable" "b" OhsVerified (Just natTy) (Just (ECon n2 n0 [] [] [] [] []))
            , rowT
            ]
    let upTamperedOpaque = upTamperedOpaque0{ohsKernelChecked = True}
    expectLeftWith
        "verification failed in UpStable"
        (checkLinkedOhs False False False [upTamperedOpaque] downValOnly)
        "tampered opaque body with checked=True must fail kernel check"

    -- 4. Editing a transparent (OhsTransparent) body (tVal = S Z):
    --    SlotEq consumer FAILS with ABI hash mismatch; SlotVal-only consumer SUCCEEDS!
    upEditedTrans <-
        mkMod
            "UpStable"
            []
            [mkDef natKey (natDeclAt n0), mkDef tagKey (tagDeclAt n0)]
            []
            [ rowA
            , rowB
            , mkBind "UpStable" "tVal" OhsTransparent (Just natTy) (Just (sE zE))
            ]
    expectLeftWith
        "ABI hash mismatch"
        (linkOhsModules [upEditedTrans] downEqConsumer)
        "editing transparent body must fail SlotEq consumer"
    expectLeftWith
        "ABI hash mismatch"
        (linkOhsModules [upEditedTrans, downEqConsumer] topChain)
        "editing transparent body must fail 3-module chain"
    (linkedValOnly, _) <- expectRight (checkLinkedOhs True True False [upEditedTrans] downValOnly) "editing transparent body must succeed for SlotVal-only consumer"
    envUpT <- expectRight (verifyLinkedUpstreams True True False linkedValOnly) "verify upEditedTrans"
    case lmBindings (loTarget linkedValOnly) of
        [_, useTBind]
            | Just ty <- ohbType useTBind
            , Just e <- ohbBody useTBind ->
                expect (evalInCheckedEnv envUpT ty e == Just (show (sE (sE zE)))) "SlotVal-only consumer must evaluate S (S Z)"
        _ -> expect False "missing useTAsVal binding"

    -- Advisory fields do not affect ABI hashes.
    let upAdvisory =
            upBase
                { ohsKernelChecked = True
                , ohsOptLevel = 2
                , ohsSafeMode = "Safe"
                , ohsBindings = [r{ohbReason = "advisory"} | r <- ohsBindings upBase]
                }
    _ <- expectRight (checkLinkedOhs False False False [upAdvisory] downEqConsumer) "advisory fields must not break linking"
    putStrLn "PASS TestOhsLink: per-item ABI stability (swap, unrelated add, opaque edit, transparent SlotEq vs SlotVal, chain)"

-- | Test 6: Disk ABI hash tamper rejection and kernel tamper rejection with checked=True.
testSyntheticTamper :: IO ()
testSyntheticTamper = do
    let natKey = DKTyCon "UpTamper" "Nat" []
        boolKey = DKTyCon "UpTamper" "Bool" []
        natDecl = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
        boolDecl = MkDecl [] [MkCon [], MkCon []]
        badDecl = MkDecl [] [MkCon [], MkCon [], MkCon []]
    upGood <-
        mkMod
            "UpTamper"
            []
            [mkDef natKey natDecl, mkDef boolKey boolDecl]
            []
            [ mkBind "UpTamper" "v" OhsVerified (Just (TCon n0)) (Just (ECon n0 n0 [] [] [] [] []))
            , mkBind "UpTamper" "t" OhsTransparent (Just (TCon n0)) (Just (ECon n0 n0 [] [] [] [] []))
            ]
    impNat <- declImportFrom upGood natKey
    impBool <- declImportFrom upGood boolKey
    impV <- globalImportFrom upGood "v" SlotVal
    downGood <-
        mkMod
            "DownTamper"
            ["UpTamper"]
            [impNat, impBool]
            [impV]
            [mkBind "DownTamper" "useV" OhsVerified (Just (TCon n0)) (Just (EVar n0))]
    -- Corrupt a DeclDef on disk without updating its stored ABI hash -> linkOhsModules rejects!
    let upBadDiskDecl =
            upGood
                { ohsDecls = case ohsDecls upGood of
                    [d0, DeclDef k _ h] -> [d0, DeclDef k badDecl h]
                    ds -> ds
                }
    expectLeftWith "ABI hash mismatch" (linkOhsModules [upBadDiskDecl] downGood) "corrupted DeclDef disk hash must fail"
    -- Corrupt an OhsTransparent body on disk without updating ohbEqAbiHash -> linkOhsModules rejects!
    let upBadDiskTrans =
            upGood
                { ohsBindings = case ohsBindings upGood of
                    [bv, bt] -> [bv, bt{ohbBody = Just (ECon n1 n0 [] [] [] [] [])}]
                    bs -> bs
                }
    expectLeftWith "ABI hash mismatch" (linkOhsModules [upBadDiskTrans] downGood) "corrupted transparent body disk hash must fail"
    -- Tamper downstream OhsVerified body with ohsKernelChecked = True -> kernel rejects!
    let downBad =
            downGood
                { ohsBindings = case ohsBindings downGood of
                    b : bs -> b{ohbBody = Just (ECon n1 n0 [] [] [] [] [])} : bs
                    [] -> []
                , ohsKernelChecked = True
                }
    expectLeftWith "verification failed in DownTamper" (checkLinkedOhs False False False [upGood] downBad) "tampered downstream with checked=True must fail"
    putStrLn "PASS TestOhsLink: disk ABI hash tamper rejection and kernel tamper rejection"

-- | Test 7: Reject earlier headers and round-trip representative syntax in the current format.
testOldFormat :: IO ()
testOldFormat = do
    emptyMod <- mkMod "OldFormat" [] [] [] []
    let bytes = encodeOhs emptyMod
        -- Bytes 4 to 7 hold the format version (big endian), after the magic.
        withVer w = LBS.take 4 bytes <> LBS.pack [0, 0, 0, w] <> LBS.drop 8 bytes
    expectLeftWith "re-export" (decodeOhs (withVer 1)) "format-1 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 3)) "format-3 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 4)) "format-4 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 5)) "format-5 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 6)) "format-6 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 7)) "format-7 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 8)) "format-8 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 9)) "format-9 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 10)) "format-10 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 11)) "format-11 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 12)) "format-12 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 13)) "format-13 artifact must be rejected with a re-export hint"
    let unitModName = "FixedUnit"
        unitTy = TArr ModeP uFlag TMultMany TMatchability (TPrim PUnit)
        unitExpr = ELam ModeP TMultMany TMatchability (ELit LUnit)
        unitRow = mkBind unitModName "unit" OhsVerified (Just unitTy) (Just unitExpr)
    unitMod <- mkMod unitModName [] [] [] [unitRow]
    let unitBytes = encodeOhs unitMod
        staleUnit = LBS.take 4 unitBytes <> LBS.pack [0, 0, 0, 13] <> LBS.drop 8 unitBytes
    expectLeftWith "unsupported .ohs version 13" (decodeOhs staleUnit) "reject the actual unit payload under a stale header"
    unitRt <- expectRight (decodeOhs unitBytes) "decode the fixed-unit primitive tags"
    _ <- expectRight (checkLinkedOhs True False True [] unitRt) "check the decoded fixed-unit binding"
    unitDhs <- expectRight (renderOhsToDhs Nothing unitRt) "render a fixed-unit binding"
    unitParsed <- expectRight (parseSurfaceFileBytes (BS.pack (map (fromIntegral . fromEnum) unitDhs))) "parse the fixed-unit binding"
    _ <- expectRight (surfaceFileToOhs unitModName "" unitParsed) "elaborate the printed fixed-unit binding"
    -- Roundtrip test for v9 nodes (TMultiplicity/TMultOne/TMultMany/TMultMul,
    -- EMultOne/EMultMany/EMultMul, CoMultMul/CoSelMult/CoSelMultR, SubMultCo/ESubMult),
    -- plus v8 CoLam/CoLamR/CoTLam/CoCoLam/CoFix/CoLet/CoAbsurd,
    -- v7 KCo/CoKindDom/CoAllD/RCoAllD/TCast/CoGReflFun, and v6 KCoFun/TCApp/CoCApp/CoCoArr.
    let kCo = KCoFun TMatchability TMatchability KType
        tyCApp = TAll ModeP uFlag kCo (TCApp (TVar n0) (CoRefl TMatchability))
        coCAppExpr =
            ETLam
                ModeP
                kCo
                ( ELam
                    ModeP
                    TMultMany
                    (TCApp (TVar n0) (CoRefl TMatchability))
                    (ECast (EVar n0) (CoCApp (CoRefl (TVar n1)) (CoRefl TMatchability) (CoRefl TMatchability)))
                )
        tyCoArr = TCoArr TMatchability TMatchability TMatchability
        coCoArrExpr =
            ELam
                ModeP
                TMultMany
                tyCoArr
                (ECast (EVar n0) (CoCoArr (CoRefl TMatchability) (CoRefl TMatchability) (CoRefl TMatchability)))
        kFun = KFun (TTm (EMatch Matchable)) (KTy TMatchability) KType
        kcoFun =
            KCoTrans
                (KCoFunK (CoRefl (TTm (EMatch Matchable))) (KCoTy (CoRefl TMatchability)) (KCoRefl KType))
                (KCoSym (KCoRefl kFun))
        kcoCo = KCoCoFun (CoRefl TMatchability) (CoRefl TMatchability) (KCoRefl KType)
        tyAllIdx = TAll ModeP uFlag (KTy TMatchability) TMatchability
        kcoAllDom = KCoAllDom (RCoRefl tyAllIdx)
        coAllDExpr =
            ELam
                ModeP
                TMultMany
                (TAll ModeP uFlag kFun TMatchability)
                (ECast (EVar n0) (CoAllD ModeP (CoRefl uFlag) kcoFun (CoRefl TMatchability)))
        rcoAllDExpr =
            ELam
                ModeP
                TMultMany
                (TAll ModeP uFlag kCo TMatchability)
                (ECastR (EVar n0) (RCoAllD ModeP (CoRefl uFlag) kcoCo (RCoRefl TMatchability)))
        kindDomExpr =
            ELam
                ModeP
                TMultMany
                TMatchability
                (ECast (EVar n0) (CoKindDom kcoAllDom))
        greflFunExpr =
            ETLam
                ModeP
                kFun
                ( ELam
                    ModeP
                    TMultMany
                    (TApp (TVar n0) (TTm (EMatch Matchable)))
                    (ECast (EVar n0) (CoApp (CoGReflFun (TVar n1) kcoFun) (CoRefl (TTm (EMatch Matchable)))))
                )
        tyGReflFun =
            TAll
                ModeP
                uFlag
                kFun
                ( TArr
                    ModeP
                    uFlag
                    TMultMany
                    (TApp (TVar n0) (TTm (EMatch Matchable)))
                    (TApp (TCast (TVar n0) kcoFun) (TTm (EMatch Matchable)))
                )
        -- v8 expression congruence coercions observed via CoCoArr.
        wrapCong lhsE rhsE co =
            ( TArr ModeP uFlag TMultMany (TCoArr (TTm lhsE) TMatchability TMatchability) (TCoArr (TTm rhsE) TMatchability TMatchability)
            , ELam
                ModeP
                TMultMany
                (TCoArr (TTm lhsE) TMatchability TMatchability)
                (ECast (EVar n0) (CoCoArr co (CoRefl TMatchability) (CoRefl TMatchability)))
            )
        (tyCoLam, coLamExpr) =
            wrapCong
                (ELam ModeP TMultMany TMatchability (EVar n0))
                (ELam ModeP TMultMany TMatchability (adjustLamBody (CoRefl TMatchability) (EVar n0)))
                (CoLam ModeP TMultMany (CoRefl TMatchability) (CoRefl (TVar n0)))
        (tyCoLamR, coLamRExpr) =
            wrapCong
                (ELamR ModeP Specified TMultMany TMatchability (EVar n0))
                (ELamR ModeP Inferred TMultMany TMatchability (adjustLamBody (CoRefl TMatchability) (EVar n0)))
                (CoLamR ModeP Specified Inferred TMultMany (CoRefl TMatchability) (CoRefl (TVar n0)))
        (tyCoTLam, coTLamExpr) =
            wrapCong
                (ETLam ModeP KType (ELam ModeP TMultMany (TVar n0) (EVar n0)))
                (ETLam ModeP KType (adjustTLamBody KType (KCoRefl KType) (ELam ModeP TMultMany (TVar n0) (EVar n0))))
                (CoTLam ModeP (KCoRefl KType) (CoRefl (TTm (ELam ModeP TMultMany (TVar n0) (EVar n0)))))
        (tyCoCoLam, coCoLamExpr) =
            wrapCong
                (ECoLam TMatchability (TTm (EMatch Matchable)) (EMatch Matchable))
                (ECoLam TMatchability (TTm (EMatch Matchable)) (adjustCoLamBody (CoRefl TMatchability) (CoRefl (TTm (EMatch Matchable))) (EMatch Matchable)))
                (CoCoLam (CoRefl TMatchability) (CoRefl (TTm (EMatch Matchable))) (CoRefl (TTm (EMatch Matchable))))
        (tyCoFix, coFixExpr) =
            wrapCong
                (EFix TMatchability (EVar n0))
                (EFix TMatchability (adjustFixBody (CoRefl TMatchability) (EVar n0)))
                (CoFix (CoRefl TMatchability) (CoRefl (TVar n0)))
        (tyCoLet, coLetExpr) =
            wrapCong
                (ELet TMultMany TMatchability (EMatch Matchable) (EVar n0))
                (ELet TMultMany TMatchability (EMatch Matchable) (adjustLamBody (CoRefl TMatchability) (EVar n0)))
                (CoLet TMultMany (CoRefl TMatchability) (CoRefl (TTm (EMatch Matchable))) (CoRefl (TVar n0)))
        tyCoAbsurd =
            TCoArr
                (TTm (EMatch Matchable))
                (TTm (EMatch Unmatchable))
                ( TArr
                    ModeP
                    uFlag
                    TMultMany
                    (TCoArr (TTm (EAbsurd TMatchability (CoVar n0))) TMatchability TMatchability)
                    (TCoArr (TTm (EAbsurd TMatchability (CoVar n0))) TMatchability TMatchability)
                )
        coAbsurdExpr =
            ECoLam
                (TTm (EMatch Matchable))
                (TTm (EMatch Unmatchable))
                ( ELam
                    ModeP
                    TMultMany
                    (TCoArr (TTm (EAbsurd TMatchability (CoVar n0))) TMatchability TMatchability)
                    (ECast (EVar n0) (CoCoArr (CoAbsurd (CoRefl TMatchability) (CoVar n1) (CoVar n1)) (CoRefl TMatchability) (CoRefl TMatchability)))
                )
        -- v9 graded multiplicity and directed sub-multiplicity nodes.
        mArr1 = TArr ModeP uFlag TMultOne TMatchability TMatchability
        mArrW = TArr ModeP uFlag TMultMany TMatchability TMatchability
        smOne = SMCoOne ModeP uFlag TMultMany TMatchability TMatchability
        tySubMultOne = TArr ModeP uFlag TMultMany mArr1 mArrW
        subMultOneExpr = ELam ModeP TMultMany mArr1 (ESubMult (EVar n0) (SMCoTrans (SMCoRefl mArr1) smOne))
        tySubMultArr =
            TArr
                ModeP
                uFlag
                TMultMany
                (TArr ModeP uFlag TMultOne mArrW mArr1)
                (TArr ModeP uFlag TMultOne mArr1 mArrW)
        subMultArrExpr =
            ELam
                ModeP
                TMultMany
                (TArr ModeP uFlag TMultOne mArrW mArr1)
                (ESubMult (EVar n0) (SMCoArr ModeP uFlag TMultOne smOne smOne))
        tySubMultAll =
            TArr
                ModeP
                uFlag
                TMultMany
                (TAll ModeP uFlag KType (TArr ModeP uFlag TMultOne (TVar n0) (TVar n0)))
                (TAll ModeP uFlag KType (TArr ModeP uFlag TMultMany (TVar n0) (TVar n0)))
        subMultAllExpr =
            ELam
                ModeP
                TMultMany
                (TAll ModeP uFlag KType (TArr ModeP uFlag TMultOne (TVar n0) (TVar n0)))
                (ESubMult (EVar n0) (SMCoAll ModeP uFlag KType (SMCoOne ModeP uFlag TMultMany (TVar n0) (TVar n0))))
        tySubMultPi =
            TArr
                ModeP
                uFlag
                TMultMany
                (TPi ModeP Specified TMultMany TMatchability mArr1)
                (TPi ModeP Specified TMultMany TMatchability mArrW)
        subMultPiExpr =
            ELam
                ModeP
                TMultMany
                (TPi ModeP Specified TMultMany TMatchability mArr1)
                (ESubMult (EVar n0) (SMCoPi ModeP Specified TMultMany TMatchability smOne))
        tyMultMulEq = TCoArr (TMultMul TMultOne TMultMany) (TMultMul TMultOne TMultMany) TMatchability
        tyCoMultMul = TArr ModeP uFlag TMultMany tyMultMulEq tyMultMulEq
        coMultMulExpr =
            ELam
                ModeP
                TMultMany
                tyMultMulEq
                (ECast (EVar n0) (CoCoArr (CoMultMul (CoRefl TMultOne) (CoRefl TMultMany)) (CoRefl (TMultMul TMultOne TMultMany)) (CoRefl TMatchability)))
        tyMultOneEq = TCoArr TMultOne TMultOne TMatchability
        tyCoSelMult = TCoArr mArr1 mArr1 (TArr ModeP uFlag TMultMany tyMultOneEq tyMultOneEq)
        coSelMultExpr =
            ECoLam
                mArr1
                mArr1
                ( ELam
                    ModeP
                    TMultMany
                    tyMultOneEq
                    (ECast (EVar n0) (CoCoArr (CoSelMult (CoVar n1)) (CoRefl TMultOne) (CoRefl TMatchability)))
                )
        tyCoSelMultR = TCoArrR mArr1 mArr1 (TArr ModeP uFlag TMultMany tyMultOneEq tyMultOneEq)
        coSelMultRExpr =
            ECoLamR
                mArr1
                mArr1
                ( ELam
                    ModeP
                    TMultMany
                    tyMultOneEq
                    (ECast (EVar n0) (CoCoArr (CoSelMultR (RCoVar n1)) (CoRefl TMultOne) (CoRefl TMatchability)))
                )
    v9Mod <-
        mkMod
            "V9Nodes"
            []
            []
            []
            [ mkBind "V9Nodes" "cappId" OhsVerified (Just (TAll ModeP uFlag kCo (TArr ModeP uFlag TMultMany (TCApp (TVar n0) (CoRefl TMatchability)) (TCApp (TVar n0) (CoRefl TMatchability))))) (Just coCAppExpr)
            , mkBind "V9Nodes" "coArrId" OhsVerified (Just (TArr ModeP uFlag TMultMany tyCoArr tyCoArr)) (Just coCoArrExpr)
            , mkBind "V9Nodes" "allDId" OhsVerified (Just (TArr ModeP uFlag TMultMany (TAll ModeP uFlag kFun TMatchability) (TAll ModeP uFlag kFun TMatchability))) (Just coAllDExpr)
            , mkBind "V9Nodes" "rallDId" OhsVerified (Just (TArr ModeP uFlag TMultMany (TAll ModeP uFlag kCo TMatchability) (TAll ModeP uFlag kCo TMatchability))) (Just rcoAllDExpr)
            , mkBind "V9Nodes" "kindDomId" OhsVerified (Just (TArr ModeP uFlag TMultMany TMatchability TMatchability)) (Just kindDomExpr)
            , mkBind "V9Nodes" "greflFunId" OhsVerified (Just tyGReflFun) (Just greflFunExpr)
            , mkBind "V9Nodes" "coLamId" OhsVerified (Just tyCoLam) (Just coLamExpr)
            , mkBind "V9Nodes" "coLamRId" OhsVerified (Just tyCoLamR) (Just coLamRExpr)
            , mkBind "V9Nodes" "coTLamId" OhsVerified (Just tyCoTLam) (Just coTLamExpr)
            , mkBind "V9Nodes" "coCoLamId" OhsVerified (Just tyCoCoLam) (Just coCoLamExpr)
            , mkBind "V9Nodes" "coFixId" OhsVerified (Just tyCoFix) (Just coFixExpr)
            , mkBind "V9Nodes" "coLetId" OhsVerified (Just tyCoLet) (Just coLetExpr)
            , mkBind "V9Nodes" "coAbsurdId" OhsVerified (Just tyCoAbsurd) (Just coAbsurdExpr)
            , mkBind "V9Nodes" "multOneVal" OhsVerified (Just TMultiplicity) (Just EMultOne)
            , mkBind "V9Nodes" "multManyVal" OhsVerified (Just TMultiplicity) (Just EMultMany)
            , mkBind "V9Nodes" "multMulVal" OhsVerified (Just TMultiplicity) (Just (EMultMul EMultOne EMultMany))
            , mkBind "V9Nodes" "subMultOneId" OhsVerified (Just tySubMultOne) (Just subMultOneExpr)
            , mkBind "V9Nodes" "subMultArrId" OhsVerified (Just tySubMultArr) (Just subMultArrExpr)
            , mkBind "V9Nodes" "subMultAllId" OhsVerified (Just tySubMultAll) (Just subMultAllExpr)
            , mkBind "V9Nodes" "subMultPiId" OhsVerified (Just tySubMultPi) (Just subMultPiExpr)
            , mkBind "V9Nodes" "coMultMulId" OhsVerified (Just tyCoMultMul) (Just coMultMulExpr)
            , mkBind "V9Nodes" "coSelMultId" OhsVerified (Just tyCoSelMult) (Just coSelMultExpr)
            , mkBind "V9Nodes" "coSelMultRId" OhsVerified (Just tyCoSelMultR) (Just coSelMultRExpr)
            ]
    v9Rt <- expectRight (decodeOhs (encodeOhs v9Mod)) "v9 round-trip decode"
    expect (v9Rt == v9Mod && tyCApp == tyCApp) "v9 round-trip mismatch"
    _ <- expectRight (checkLinkedOhs True True False [] v9Rt) "v9 kernel check"
    v9Dhs <- expectRight (renderOhsToDhs Nothing v9Rt) "v9 renderOhsToDhs"
    v9Parsed <- expectRight (parseSurfaceFileBytes (BS.pack (map (fromIntegral . fromEnum) v9Dhs))) "v9 parseSurfaceFileBytes"
    v9FromDhs <- expectRight (surfaceFileToOhs "V9Nodes" "" v9Parsed) "v9 surfaceFileToOhs"
    _ <- expectRight (checkLinkedOhs True True False [] v9FromDhs) "v9 lossless .ohs <-> .dhs kernel check"
    -- Roundtrip test for v10 nodes (TermMode ModeL, MkCoDecl, SSizeOrd, TSize/TExtSize,
    -- TSize0/TSizeUp/TSizeMax/TSizeFin/TSizeInfty, TSizeLt/TSizeLe/TDelayed/TSizeArr,
    -- ESizeOrdLam/EDelay/EForce/ECoerceSize/SubDelay).
    let snatDecl =
            MkDecl
                [KTy TSize]
                [ MkCon []
                , MkCon [SEx (KTy TSize), SSizeOrd SizeLt SortSize (TVar n0) (TVar n1), SField TMultMany (TApp (TCon n0) (TVar n1))]
                ]
        coboxDecl = MkCoDecl [KTy TSize, KType] [MkCon [SField TMultMany (TVar n0)]]
        tyLogId = TArr ModeL uFlag TMultMany TMatchability TMatchability
        logIdExpr = ELam ModeL TMultMany TMatchability (EVar n0)
        tySubDelay =
            TAll
                ModeP
                uFlag
                (KTy TSize)
                ( TAll
                    ModeP
                    uFlag
                    (KTy TSize)
                    ( TSizeArr
                        (TSizeLe SortSize (TVar n0) (TVar n1))
                        ( TArr
                            ModeP
                            uFlag
                            TMultMany
                            (TDelayed SortSize (TVar n1) (TCon n0))
                            (TDelayed SortSize (TVar n0) (TCon n0))
                        )
                    )
                )
        subDelayExpr =
            ETLam
                ModeP
                (KTy TSize)
                ( ETLam
                    ModeP
                    (KTy TSize)
                    ( ESizeOrdLam
                        (TSizeLe SortSize (TVar n0) (TVar n1))
                        ( ELam
                            ModeP
                            TMultMany
                            (TDelayed SortSize (TVar n2) (TCon n0))
                            ( ECoerceSize
                                (EVar n0)
                                ( SubDelay
                                    SortSize
                                    (TVar (Succ n2))
                                    (TVar n2)
                                    (TCon n0)
                                    (TCon n0)
                                    (SOrdVar n1)
                                    (SubRefl (TApp (TCon n0) (TVar n1)))
                                )
                            )
                        )
                    )
                )
    v10Mod <-
        mkMod
            "V10Nodes"
            []
            [ mkDef (DKTyCon "V10Nodes" "SNat" []) snatDecl
            , mkDef (DKTyCon "V10Nodes" "CoBox" []) coboxDecl
            ]
            []
            [ mkBind "V10Nodes" "logId" OhsVerified (Just tyLogId) (Just logIdExpr)
            , mkBind "V10Nodes" "subDelay" OhsVerified (Just tySubDelay) (Just subDelayExpr)
            ]
    v10Rt <- expectRight (decodeOhs (encodeOhs v10Mod)) "v10 round-trip decode"
    expect (v10Rt == v10Mod) "v10 round-trip mismatch"
    _ <- expectRight (checkLinkedOhs True True False [] v10Rt) "v10 kernel check"
    expectLeftWith "Merge #25b" (renderOhsToDhs Nothing v10Rt) "v10 .dhs renderer must fail closed on %L/Size"
    let modName = "V11Nodes"
        decls = [mkDef (DKTyCon modName "Equality" []) (MkDecl [] [MkCon []])]
        funTy = TArr ModeP uFlag TMultMany TMatchability TMatchability
        castBody co = ELam ModeP TMultMany TMatchability (ECast (EVar n0) co)
        node = CoFunExt n0 TMatchability (TCon n0) (EVar n0)
        binding name co = mkBind modName name OhsVerified (Just funTy) (Just (castBody co))
    ordinary <- mkMod modName [] decls [] [binding "transport" (CoRefl TMatchability)]
    _ <- expectRight (checkLinkedOhs True False False [] ordinary) "ordinary cast control"
    v11Mod <- mkMod modName [] decls [] [binding "transport" node]
    let claimedChecked = v11Mod{ohsKernelChecked = True}
    v11Rt <- expectRight (decodeOhs (encodeOhs claimedChecked)) "raw function extensionality round-trip"
    expect (v11Rt == claimedChecked) "round-trip must preserve all coercion fields"
    expectLeftWith "verification failed in V11Nodes" (checkLinkedOhs True False False [] v11Rt) "function extensionality must remain untypable after decoding"
    v11Dhs <- expectRight (renderOhsToDhs Nothing v11Rt) "render raw function extensionality"
    v11Parsed <- expectRight (parseSurfaceFileBytes (BS.pack (map (fromIntegral . fromEnum) v11Dhs))) "parse raw function extensionality"
    expectLeftWith "definition body failed kernel type check" (surfaceFileToOhs modName "" v11Parsed) "surface function extensionality must remain untypable"

    let allowed f g p = isJust (devoidDec [True] (CoFunExt n0 f g p))
        value = EMatch Unmatchable
        maskedType = TTm (ECast value (CoVar n0))
        underBinder index = ECoLam TMatchability TMatchability (ECast value (CoVar index))
    expect (not (allowed maskedType TMatchability value)) "function extensionality must inspect its left endpoint"
    expect (not (allowed TMatchability maskedType value)) "function extensionality must inspect its right endpoint"
    expect (not (allowed TMatchability TMatchability (ECastR value (RCoVar n0)))) "function extensionality must inspect representational evidence in its proof"
    expect (allowed TMatchability TMatchability (underBinder n0)) "a newly bound coercion variable is outside the mask"
    expect (not (allowed TMatchability TMatchability (underBinder n1))) "the outer masked variable stays forbidden under a binder"
    putStrLn "PASS TestOhsLink: old .ohs formats rejected and function extensionality preserved as untypable syntax"

-- | Recheck machine addition after decoding. Reject width and literal mutations.
testIntAddTarget :: IO ()
testIntAddTarget = do
    let mod64 = "Native64"
        mod32 = "Native32"
        scalar p = TArr ModeP uFlag TMultMany TMatchability (TPrim p)
        constant = ELam ModeP TMultMany TMatchability
        lit = ELit . intLit
        binding m p e = mkBind m "computed" OhsVerified (Just (scalar p)) (Just (constant e))
        at w m p e = do
            artifact <- mkMod m [] [] [] [binding m p e]
            pure artifact{ohsTargetWidth = Just w}
    native64 <- at Int64Bits mod64 PInt (EIntAdd Int64Bits (lit 1) (lit 2))
    native32 <- at Int32Bits mod32 PInt (EIntAdd Int32Bits (lit 1) (lit 2))
    let encoded = encodeOhs native64
        withWidthTag width = LBS.take 8 encoded <> LBS.singleton width <> LBS.drop 9 encoded
    decoded <- expectRight (decodeOhs encoded) "decode width-stamped addition"
    expect (decoded == native64) "round-trip retains the exact target and node width"
    _ <- expectRight (checkLinkedOhs True False False [] decoded) "check decoded addition"
    expectLeftWith "invalid .ohs target-width byte" (decodeOhs (withWidthTag 31)) "reject unknown target width"
    expectLeftWith "IntAdd width disagrees" (decodeOhs (withWidthTag 32)) "reject wrong node width in the wire decoder"
    expectLeftWith "IntAdd width disagrees" (decodeOhs (withWidthTag 0)) "reject addition in a portable artifact"
    expectLeftWith "IntAdd width disagrees" (linkOhsModules [] native64{ohsTargetWidth = Just Int32Bits}) "reject wrong node width during direct linking"
    expectLeftWith "mixed .ohs target widths" (linkOhsModules [native32] native64) "reject mixed machine targets"
    portable <- mkMod "Portable" [] [] [] []
    _ <- expectRight (linkOhsModules [portable] native64) "link portable literals alongside native arithmetic"
    largeInt <- at Int32Bits mod32 PInt (lit (2 ^ (31 :: Int)))
    largeWord <- at Int32Bits mod32 PWord (ELit (wordLit (2 ^ (32 :: Int))))
    largeKey <- at Int32Bits mod32 PInt (ECaseLit (lit 0) (TPrim PInt) [intLit (2 ^ (31 :: Int))] [lit 1] (lit 0))
    expectLeftWith "Int# literal outside .ohs target range" (decodeOhs (encodeOhs largeInt)) "reject outside-range Int# literal"
    expectLeftWith "Word# literal outside .ohs target range" (decodeOhs (encodeOhs largeWord)) "reject outside-range Word# literal"
    expectLeftWith "Int# literal outside .ohs target range" (decodeOhs (encodeOhs largeKey)) "reject outside-range literal case key"
    let fromSurface artifact = do
            dhs <- renderOhsToDhs Nothing artifact
            parsed <- parseSurfaceFileBytes (BS.pack (map (fromIntegral . fromEnum) dhs))
            surfaceFileToOhs "WideSurface" "" parsed
    wideSurface <- expectRight (fromSurface largeInt{ohsTargetWidth = Just Int64Bits}) "surface retains a valid 64-bit literal"
    expect (ohsTargetWidth wideSurface == Just Int64Bits) "surface records a required 64-bit literal range"
    _ <- expectRight (checkLinkedOhs True False False [] wideSurface) "recheck the 64-bit surface artifact"
    tooLarge <- at Int64Bits mod64 PInt (lit (2 ^ (63 :: Int)))
    expectLeftWith "Int# literal outside .ohs target range" (fromSurface tooLarge) "surface rejects a literal outside both targets"
    putStrLn "PASS TestOhsLink: machine addition, native target widths, and literal range checks"

-- | Reparse the same strict primitive-result binder used by the computed
-- Seq cache, and keep the wire target and transparent equation ABI.
testIntAddSurface :: IO ()
testIntAddSurface = do
    let mdl = "MachineCache"
        result = TPrim PInt
        fuel = iterate Succ Zero !! 24
        arrow = TArr ModeP uFlag TMultMany TMatchability result
        lit = ELit . intLit
        bytes = BS.pack . map (fromIntegral . fromEnum)
        render artifact = expectRight (renderOhsToDhs Nothing artifact) "render a target-stamped module"
        reparse text = surfaceFileBytesToOhs mdl "main" (bytes text)
        loop = EApp (EFix arrow (EVar n0)) (EMatch Matchable)
        applyClosed f = EApp f (EMatch Matchable)
        strictCache w left right =
            ELam ModeP TMultMany TMatchability (ECaseLit (EIntAdd w left right) result [] [] (EVar n0))
        opaque name ty body = mkBind mdl name OhsVerified (Just ty) (Just body)
    env <- expectRight (initCheckedEnv True True False []) "initialize the closed evaluator"
    let runWidth w digits bound = do
            let body = strictCache w (lit (bound - 1)) (lit 1)
                cache = mkBind mdl "computed" OhsTransparent (Just arrow) (Just body)
                left = opaque "leftDemand" arrow (strictCache w loop (lit 1))
                right = opaque "rightDemand" arrow (strictCache w (lit 1) loop)
                unused = ELet TMultMany arrow (strictCache w loop loop) (EMatch Matchable)
            original <- mkMod mdl [] [] [] [cache, left, right, opaque "discarded" TMatchability unused]
            let artifact = original{ohsTargetWidth = Just w}
            decoded <- expectRight (decodeOhs (encodeOhs artifact)) "read the original width-stamped kernel artifact"
            source <- render decoded
            expect (("@target " ++ digits ++ ";") `isInfixOf` source) "print the target declaration"
            surface <- expectRight (reparse source) "reparse kernel addition with its target"
            expect (ohsTargetWidth surface == Just w) "reparse retains the exact machine width"
            expect (ohsBindings surface == ohsBindings decoded) "bindings, types, bodies, and slot ABIs round trip"
            _ <- expectRight (checkLinkedOhs True False False [] surface) "GHC-free replay of the surface closure"
            case map ohbBody (ohsBindings surface) of
                [Just finite, Just demandLeft, Just demandRight, Just discarded] -> do
                    let wrapped = intLit (negate bound)
                        checkCache = ECaseLit (applyClosed finite) TMatchability [wrapped] [EMatch Matchable] (EMatch Unmatchable)
                    expect (evalInCheckedEnv env TMatchability checkCache == Just (show (EMatch Matchable))) "observed cache wraps at its target width"
                    expect (evalRTerm fuel (eraseTerm (applyClosed finite)) == Just (eraseTerm (ELit wrapped))) "erased cache wraps at the same width"
                    expect (evalRTerm fuel (eraseTerm (applyClosed demandLeft)) == Nothing) "left operand stays strict"
                    expect (evalRTerm fuel (eraseTerm (applyClosed demandRight)) == Nothing) "right operand stays strict"
                    expect (evalInCheckedEnv env TMatchability discarded == Just (show (EMatch Matchable))) "discarded cache stays lazy"
                _ -> fail "replayed binding bodies changed"
    runWidth Int32Bits "32" (2 ^ (31 :: Int))
    runWidth Int64Bits "64" (2 ^ (63 :: Int))
    let portable = "def target :: Matchability = Matchable; def intAdd :: Matchability = target;"
    portableModule <- expectRight (reparse portable) "older portable identifiers remain legal"
    expect (ohsTargetWidth portableModule == Nothing) "portable module keeps its unconstrained target"
    targetOnly <- render portableModule{ohsTargetWidth = Just Int64Bits}
    targetModule <- expectRight (reparse targetOnly) "preserve a native target on a width-independent module"
    expect (ohsTargetWidth targetModule == Just Int64Bits) "keep the explicit width even with no machine literals"
    expect (ohsBindings targetModule == ohsBindings portableModule) "target stamp preserves representative value ABI"
    targetProgram <- expectRight (reparse (targetOnly ++ "main = intAdd;")) "preserve the target on a program with an entry"
    expect (ohsTargetWidth targetProgram == Just Int64Bits) "entry-program export keeps the target"
    let sumDef width = "def computed :: Int# = @intAdd " ++ width ++ " (lit int 1) (lit int 2);"
    expectLeftWith "IntAdd width disagrees" (reparse ("@target 32;" ++ sumDef "64")) "reject an operator at another width"
    expectLeftWith "expected machine width 32 or 64" (reparse ("@target 48;" ++ portable)) "reject an unknown target width"
    expectLeftWith "expected machine width 32 or 64" (reparse (sumDef "48")) "reject an unknown operator width"
    expectLeftWith "definition body failed kernel type check"
        (reparse "@target 64; def wrong :: Int# = @intAdd 64 Matchable (lit int 2);")
        "reject an operand of the wrong kernel type"
    parsed <- expectRight (parseSurfaceFileBytes (bytes targetOnly)) "parse native metadata for Haskell emission"
    guarded <- expectRight (emitHaskellFile mdl "main" parsed) "emit a target-only native module"
    expect ("WORD_SIZE_IN_BITS != 64" `isInfixOf` guarded) "preserve the target on width-independent Haskell code"
    bare <- expectRight (parseSurfaceFileBytes (bytes (sumDef "32"))) "parse a bare width-tagged addition"
    emitted <- expectRight (emitHaskellFile mdl "main" bare) "emit native IntAdd at its stated width"
    expect ("WORD_SIZE_IN_BITS != 32" `isInfixOf` emitted && "(+#)" `isInfixOf` emitted) "a bare addition selects the target guard and primitive"
    mixed <- expectRight (parseSurfaceFileBytes (bytes ("@target 64;" ++ sumDef "32"))) "parse contradictory widths"
    expectLeftWith "requires one machine width" (emitHaskellFile mdl "main" mixed) "reject conflicting Haskell target guards"
    putStrLn "PASS TestOhsLink: surface addition, target metadata, demand, overflow, and binding ABI"

{- | Test 8: Named .ohs ABI stability and cross-module reduction for a
transparent mutually recursive group (layout L1).

Checks that:
- A SlotEq consumer reduces @evenN (S (S Z)) ~ True@ across modules using
  the transparent group row ('GKGroup') and rejects a false reduction
  @evenN (S Z) ~ True@.
- Editing the group body changes the 'GKGroup' @eqAbiHash@, rejecting the
  SlotEq consumer with @ABI hash mismatch@.
- A SlotVal-only consumer records only @(evenN, SlotVal)@ and stays
  ABI-compatible without re-exporting when the group body changes.
-}
testTransparentGroupAbi :: IO ()
testTransparentGroupAbi = do
    let ix i = iterate Succ Zero !! i
        natKey = DKTyCon "UpEven" "Nat" []
        boolKey = DKTyCon "UpEven" "Bool" []
        grpDeclKey = DKGroup "UpEven" ["evenN", "oddN"]
        isTrueKey = DKTyCon "UpEven" "IsTrue" []
        natTy = TCon (ix 0)
        boolTy = TCon (ix 1)
        grpTy = TCon (ix 2)
        isTrue b = tConApp (ix 3) [b]
        arrTy = TArr ModeP uFlag TMultMany natTy boolTy
        zeroE = ECon (ix 0) (ix 0) [] [] [] [] []
        succE e = ECon (ix 0) (ix 1) [] [TagTm] [] [] [e]
        boolE i = ECon (ix 1) (ix i) [] [] [] [] []
        trueTy = TPro (ix 1) (ix 1) [] []
        proj j t = ECase TMultMany t arrTy [ELam ModeP TMultMany arrTy (ELam ModeP TMultMany arrTy (EVar (ix (1 - j))))]
        member z other = ELam ModeP TMultMany natTy (ECase TMultMany (EVar (ix 0)) boolTy [z, ELam ModeP TMultMany natTy (EApp (proj other (EVar (ix 2))) (EVar (ix 0)))])
        fixOrig = EFix grpTy (ECon (ix 2) (ix 0) [] [TagTm, TagTm] [] [] [member (boolE 1) 1, member (boolE 0) 0])
        -- Edited group body with the same types (evenN Z = False, oddN Z = True).
        fixEdited = EFix grpTy (ECon (ix 2) (ix 0) [] [TagTm, TagTm] [] [] [member (boolE 0) 1, member (boolE 1) 0])
        sig :: Sig
        sig =
            [ MkDecl [] [MkCon [], MkCon [SField TMultMany natTy]]
            , MkDecl [] [MkCon [], MkCon []]
            , MkDecl [] [MkCon [SField TMultMany arrTy, SField TMultMany arrTy]]
            , MkDecl [KTy boolTy] [MkCon [SEq (MkEqn (TVar (ix 0)) trueTy)]]
            ]
        decls =
            [ mkDef natKey (sig !! 0)
            , mkDef boolKey (sig !! 1)
            , mkDef grpDeclKey (sig !! 2)
            , mkDef isTrueKey (sig !! 3)
            ]
        mkUp fixE =
            mkMod
                "UpEven"
                []
                decls
                []
                [ OhsBinding "evenN+oddN" (GKGroup "UpEven" ["evenN", "oddN"]) OhsTransparent (Just grpTy) (Just fixE) "" zeroFingerprint Nothing
                , mkBind "UpEven" "evenN" OhsTransparent (Just arrTy) (Just (proj 0 (EVar (ix 1))))
                , mkBind "UpEven" "oddN" OhsTransparent (Just arrTy) (Just (proj 1 (EVar (ix 3))))
                ]
    upOrig <- mkUp fixOrig
    upEdited <- mkUp fixEdited
    luOrig <- expectRight (linkUpstreamOhs [upOrig]) "link UpEven"
    let shiftArg e = case e of
            EVar i -> EVar (Succ i)
            ECon d i ts ord xs kos es -> ECon d i ts ord xs kos (map shiftArg es)
            _ -> e
        cong hTy inner outer h h' co =
            let w = ELamR ModeP Specified TMultMany hTy (inner (EVar n0))
             in [CoSym (CoStep (EApp w h) (outer h)), CoCall w [co], CoStep (EApp w h') (outer h')]
        stepsTo stop e
            | stop e = []
            | otherwise = case stepExpr (luSig luOrig) e of
                Just e' -> CoStep e e' : stepsTo stop e'
                Nothing -> error ("no step in testTransparentGroupAbi: " ++ show e)
        chainCos [] = error "empty coercion chain"
        chainCos [c] = c
        chainCos (c : cs) = CoTrans c (chainCos cs)
        -- In luOrig scope [oddN eq(0), oddN(1), evenN eq(2), evenN(3), g eq(4), g(5)]:
        unfoldEven arg stop =
            chainCos $
                cong arrTy (\x -> EApp x (shiftArg arg)) (`EApp` arg) (EVar (ix 3)) (proj 0 (EVar (ix 5))) (CoVar (ix 2))
                    ++ cong grpTy (\x -> EApp (proj 0 x) (shiftArg arg)) (\x -> EApp (proj 0 x) arg) (EVar (ix 5)) fixOrig (CoVar (ix 4))
                    ++ stepsTo stop (EApp (proj 0 fixOrig) arg)
        two = succE (succE zeroE)
        one = succE zeroE
        eqBindGood =
            mkBind
                "DownEvenEq"
                "evenTwo"
                OhsVerified
                (Just (isTrue (reflect (EApp (EVar (ix 3)) two))))
                (Just (ECon (ix 3) (ix 0) [reflect (EApp (EVar (ix 3)) two)] [TagCo] [] [RANom (unfoldEven two (== boolE 1))] []))
        eqBindBad =
            mkBind
                "DownEvenBad"
                "evenOneBad"
                OhsVerified
                (Just (isTrue (reflect (EApp (EVar (ix 3)) one))))
                (Just (ECon (ix 3) (ix 0) [reflect (EApp (EVar (ix 3)) one)] [TagCo] [] [RANom (unfoldEven one (== boolE 0))] []))
        valBind =
            mkBind
                "DownEvenVal"
                "callEven"
                OhsVerified
                (Just boolTy)
                (Just (EApp (EVar (ix 3)) zeroE))
    downEq <- expectRight (packOhsModule "DownEvenEq" 0 "None" False (Just luOrig) (luSig luOrig) (luDeclKeys luOrig) [eqBindGood]) "pack DownEvenEq"
    downBad <- expectRight (packOhsModule "DownEvenBad" 0 "None" False (Just luOrig) (luSig luOrig) (luDeclKeys luOrig) [eqBindBad]) "pack DownEvenBad"
    downVal <- expectRight (packOhsModule "DownEvenVal" 0 "None" False (Just luOrig) (luSig luOrig) (luDeclKeys luOrig) [valBind]) "pack DownEvenVal"
    -- SlotVal-only consumer prunes GKGroup and imports only (UpEven.evenN, SlotVal).
    expect
        (map (\gi -> (ogiKey gi, ogiSlot gi)) (ohsGlobalImports downVal) == [(GKBinding "UpEven" "evenN", SlotVal)])
        ("expected SlotVal-only global import for DownEvenVal, got " ++ show (ohsGlobalImports downVal))
    -- Valid cross-module reduction through transparent group checks; false reduction fails!
    (linkedEq, _) <- expectRight (checkLinkedOhs False False False [upOrig] downEq) "DownEvenEq must check against UpEven"
    grpBundle <- expectRight (bundleLinkedOhs True ["evenTwo"] linkedEq) "bundle transparent recursive group evenTwo"
    expect
        (map (\b -> (ohbName b, ohbStatus b)) (ohsBindings grpBundle) == [("UpEven.evenN+oddN", OhsTransparent), ("UpEven.evenN", OhsTransparent), ("evenTwo", OhsVerified)])
        ("unexpected transparent group bundle bindings: " ++ show (map (\b -> (ohbName b, ohbStatus b)) (ohsBindings grpBundle)))
    _ <- expectRight (checkLinkedOhs False False False [] grpBundle) "verify transparent recursive group bundle standalone"
    expectLeftWith "verification failed in DownEvenBad" (checkLinkedOhs False False False [upOrig] downBad) "false reduction evenN 1 ~ True must fail kernel check"
    -- Editing the transparent group body invalidates SlotEq consumer, keeps SlotVal-only consumer valid!
    expectLeftWith "ABI hash mismatch" (linkOhsModules [upEdited] downEq) "editing transparent group body must fail SlotEq consumer"
    (linkedVal, _) <- expectRight (checkLinkedOhs True True False [upEdited] downVal) "editing transparent group body must succeed for SlotVal-only consumer"
    envUpEd <- expectRight (verifyLinkedUpstreams True True False linkedVal) "verify edited UpEven"
    case lmBindings (loTarget linkedVal) of
        [b]
            | Just ty <- ohbType b
            , Just e <- ohbBody b ->
                expect (evalInCheckedEnv envUpEd ty e == Just (show (boolE 0))) "SlotVal-only consumer must evaluate edited evenN Z = False"
        _ -> expect False "missing DownEvenVal binding"
    putStrLn "PASS TestOhsLink: transparent recursive group (L1) cross-module reduction, false-reduction rejection, and SlotEq vs SlotVal ABI stability"

-- | Test 9: Search-path auto-discovery (-I / -i), hierarchical paths, dedup, ambiguity, cycles.
testSearchPathDiscovery :: IO ()
testSearchPathDiscovery = do
    let natKey m = DKTyCon m "Nat" []
        natDecl = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
        natTy = TCon n0
        zE = ECon n0 n0 [] [] [] [] []
        sE x = ECon n0 n1 [] [TagTm] [] [] [x]
    -- Chain A -> B -> C (with hierarchical names Foo.Bar and Baz.Qux).
    modA <-
        mkMod
            "Foo.Bar"
            []
            [mkDef (natKey "Foo.Bar") natDecl]
            []
            [mkBind "Foo.Bar" "baseA" OhsVerified (Just natTy) (Just zE)]
    impNatA <- declImportFrom modA (natKey "Foo.Bar")
    impBaseA <- globalImportFrom modA "baseA" SlotVal
    modB <-
        mkMod
            "Baz.Qux"
            ["Foo.Bar"]
            [impNatA]
            [impBaseA]
            [mkBind "Baz.Qux" "stepB" OhsVerified (Just natTy) (Just (sE (EVar n0)))]
    impStepB <- globalImportFrom modB "stepB" SlotVal
    modC <-
        mkMod
            "TopMod"
            ["Foo.Bar", "Baz.Qux"]
            [impNatA]
            [impStepB]
            [mkBind "TopMod" "topC" OhsVerified (Just natTy) (Just (sE (EVar n0)))]

    -- Candidate path helper checks both <Mod.Name>.ohs and <Mod/Name>.ohs and deduplicates dirs.
    expect
        (ohsCandidatePaths ["d1/", "d1", "d2"] "Foo.Bar" == ["d1/Foo.Bar.ohs", "d1/Foo/Bar.ohs", "d2/Foo.Bar.ohs", "d2/Foo/Bar.ohs"])
        ("unexpected candidates for Foo.Bar: " ++ show (ohsCandidatePaths ["d1/", "d1", "d2"] "Foo.Bar"))
    expect
        (ohsCandidatePaths ["d1"] "Flat" == ["d1/Flat.ohs"])
        ("flat module name must not duplicate dotted/slashed candidate: " ++ show (ohsCandidatePaths ["d1"] "Flat"))

    let runMem files dirs deps mTgt =
            runIdentity (discoverOhsWith (\p -> Identity (Right (Map.lookup p files))) dirs deps mTgt)
        encA = encodeOhs modA
        encB = encodeOhs modB
        encC = encodeOhs modC

    -- 1. Resolve A -> B -> C with dotted Foo.Bar.ohs in d1 and slashed Baz/Qux.ohs in d2!
    let fsGood =
            Map.fromList
                [ ("d1/Foo.Bar.ohs", encA)
                , ("d2/Baz/Qux.ohs", encB)
                ]
    ups1 <- expectRight (runMem fsGood ["d1", "d2"] [] (Just modC)) "discover A -> B -> C"
    expect (map ohsModuleName ups1 == ["Foo.Bar", "Baz.Qux"]) ("expected topological order [Foo.Bar, Baz.Qux], got " ++ show (map ohsModuleName ups1))
    _ <- expectRight (checkLinkedOhs True True False ups1 modC) "verify discovered A -> B -> C"

    -- 2. Discover transitive upstream roots from explicit --dep Baz/Qux.ohs alone (as in dhcore-export)!
    upsRoots <- expectRight (runMem fsGood ["d1"] ["d2/Baz/Qux.ohs"] Nothing) "discover transitive roots"
    expect (map ohsModuleName upsRoots == ["Foo.Bar", "Baz.Qux"]) ("expected roots order [Foo.Bar, Baz.Qux], got " ++ show (map ohsModuleName upsRoots))

    -- 3. Deduplicate against explicit --dep (explicit --dep takes precedence over -I copy) and sort out-of-order --dep!
    let fsWithOverride = Map.insert "explicit/Foo.Bar.ohs" encA fsGood
    upsDedup <- expectRight (runMem fsWithOverride ["d1", "d2"] ["d2/Baz/Qux.ohs", "explicit/Foo.Bar.ohs"] (Just modC)) "dedup explicit --dep"
    expect (map ohsModuleName upsDedup == ["Foo.Bar", "Baz.Qux"]) ("expected dedup topological order, got " ++ show (map ohsModuleName upsDedup))

    -- 4. Reject missing dependency.
    expectLeftWith
        "missing imported .ohs dependency: Foo.Bar"
        (runMem (Map.singleton "d2/Baz/Qux.ohs" encB) ["d1", "d2"] [] (Just modC))
        "missing Foo.Bar must fail"

    -- 5. Reject ambiguous dependency across two search dirs AND dotted+slashed in one dir.
    let fsAmbTwoDirs = Map.insert "d2/Foo/Bar.ohs" encA fsGood
        fsAmbOneDir = Map.insert "d1/Foo/Bar.ohs" encA fsGood
    expectLeftWith
        "ambiguous .ohs dependency for Foo.Bar"
        (runMem fsAmbTwoDirs ["d1", "d2"] [] (Just modC))
        "duplicate Foo.Bar across two dirs must fail"
    expectLeftWith
        "ambiguous .ohs dependency for Foo.Bar"
        (runMem fsAmbOneDir ["d1", "d2"] [] (Just modC))
        "dotted and slashed Foo.Bar in one dir must fail"

    -- 6. Reject module name mismatch inside discovered file.
    let fsWrongName = Map.fromList [("d1/Foo.Bar.ohs", encB), ("d2/Baz/Qux.ohs", encB)]
    expectLeftWith
        "module name mismatch"
        (runMem fsWrongName ["d1", "d2"] [] (Just modC))
        "mismatched module name in file must fail"

    -- 7. Reject cyclic dependencies (3-node cycle, self-cycle, and target back-edge cycle).
    cycA <- mkMod "CycA" ["CycB"] [] [] []
    cycB <- mkMod "CycB" ["CycC"] [] [] []
    cycC <- mkMod "CycC" ["CycA"] [] [] []
    cycSelf <- mkMod "CycSelf" ["CycSelf"] [] [] []
    cycTgt <- mkMod "CycTgt" ["CycMid"] [] [] []
    cycMid <- mkMod "CycMid" ["CycTgt"] [] [] []
    let fsCyc =
            Map.fromList
                [ ("d/CycA.ohs", encodeOhs cycA)
                , ("d/CycB.ohs", encodeOhs cycB)
                , ("d/CycC.ohs", encodeOhs cycC)
                , ("d/CycSelf.ohs", encodeOhs cycSelf)
                , ("d/CycMid.ohs", encodeOhs cycMid)
                , ("d/Top.ohs", encC)
                ]
    expectLeftWith
        "cyclic .ohs dependency: CycA -> CycB -> CycC -> CycA"
        (runMem fsCyc ["d"] ["d/CycA.ohs"] Nothing)
        "3-node cycle must fail"
    expectLeftWith
        "cyclic .ohs dependency: CycSelf -> CycSelf"
        (runMem fsCyc ["d"] ["d/CycSelf.ohs"] Nothing)
        "self-cycle must fail"
    expectLeftWith
        "cyclic .ohs dependency: CycTgt -> CycMid -> CycTgt"
        (runMem fsCyc ["d"] [] (Just cycTgt))
        "target back-edge cycle must fail"
    putStrLn "PASS TestOhsLink: -I/-i search-path discovery (chain, dotted/slashed, dedup, missing, ambiguous, mismatch, cycles)"

-- | Test 10: Standalone closed bundling and --entry tree-shaking (transparent SlotEq, OhsAssumed, tamper rejection).
testBundleAndTreeShake :: IO ()
testBundleAndTreeShake = do
    let ix i = iterate Succ Zero !! i
        natKey = DKTyCon "UpBundle" "Nat" []
        tagKey = DKTyCon "UpBundle" "Tag" []
        boolKey = DKTyCon "UpBundle" "Bool" []
        unusedKey = DKTyCon "UpBundle" "Unused" []
        localDeadKey = DKTyCon "DownBundle" "LocalDead" []
        natDecl = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
        tagDecl = MkDecl [KTy (TCon n0)] [MkCon []]
        boolDecl = MkDecl [] [MkCon [], MkCon []]
        unitDecl = MkDecl [] [MkCon []]
        natTy = TCon n0
        tagTy i = tConApp n1 [i]
        boolTy = TCon n2
        zeroE = ECon n0 n0 [] [] [] [] []
        succE x = ECon n0 n1 [] [TagTm] [] [] [x]
        proZ = TPro n0 n0 [] []
        mkTagZ = ECon n1 n0 [proZ] [] [] [] []
    upMod <-
        mkMod
            "UpBundle"
            []
            [mkDef natKey natDecl, mkDef tagKey tagDecl, mkDef boolKey boolDecl, mkDef unusedKey unitDecl]
            []
            [ mkBind "UpBundle" "unusedBind" OhsVerified (Just (TCon (ix 3))) (Just (ECon (ix 3) n0 [] [] [] [] []))
            , mkBind "UpBundle" "zeroVal" OhsVerified (Just natTy) (Just zeroE)
            , mkBind "UpBundle" "zDef" OhsTransparent (Just natTy) (Just zeroE)
            , (mkBind "UpBundle" "opaqueVal" OhsAssumed (Just boolTy) Nothing){ohbReason = "unsafe"}
            , (mkBind "UpBundle" "skippedUp" OhsSkipped Nothing Nothing){ohbReason = "skipped upstream"}
            ]
    impNat <- declImportFrom upMod natKey
    impTag <- declImportFrom upMod tagKey
    impBool <- declImportFrom upMod boolKey
    impZero <- globalImportFrom upMod "zeroVal" SlotVal
    impZVal <- globalImportFrom upMod "zDef" SlotVal
    impZEq <- globalImportFrom upMod "zDef" SlotEq
    impOpaque <- globalImportFrom upMod "opaqueVal" SlotVal
    -- Virtual base W = 4: lvl 0 = zeroVal, lvl 1 = zDef (Val), lvl 2 = zDef (Eq), lvl 3 = opaqueVal.
    downMod <-
        mkMod
            "DownBundle"
            ["UpBundle"]
            [impNat, impTag, impBool, mkDef localDeadKey unitDecl]
            [impZero, impZVal, impZEq, impOpaque]
            [ mkBind "DownBundle" "deadTarget" OhsVerified (Just (TCon (ix 3))) (Just (ECon (ix 3) n0 [] [] [] [] []))
            , mkBind
                "DownBundle"
                "useTrans"
                OhsVerified
                (Just (tagTy (TVar (ix 3))))
                (Just (ECast mkTagZ (CoCon n1 [CoSym (CoVar n2)])))
            , mkBind "DownBundle" "useAssumed" OhsVerified (Just boolTy) (Just (EVar n2))
            , mkBind "DownBundle" "usePlain" OhsVerified (Just natTy) (Just (succE (EVar (ix 6))))
            , (mkBind "DownBundle" "skippedTarget" OhsSkipped Nothing Nothing){ohbReason = "skipped target"}
            ]
    (linked, _) <- expectRight (checkLinkedOhs True True True [upMod] downMod) "check before bundling"

    -- 1. Full closure bundle: closed .ohs, drops OhsSkipped, keeps all 5 decls and 8 bindings.
    fullBundle <- expectRight (bundleLinkedOhs True [] linked) "full bundle"
    expect (null (ohsImportModules fullBundle)) "bundle must have empty ohsImportModules"
    expect (null (ohsGlobalImports fullBundle)) "bundle must have empty ohsGlobalImports"
    expect (all (\case DeclDef{} -> True; DeclImport{} -> False) (ohsDecls fullBundle)) "bundle must contain only DeclDef"
    expect (ohsKernelChecked fullBundle) "bundle must record ohsKernelChecked = True"
    expect (length (ohsDecls fullBundle) == 5) ("expected 5 decls in full bundle, got " ++ show (length (ohsDecls fullBundle)))
    expect (length (ohsBindings fullBundle) == 8) ("expected 8 non-skipped bindings in full bundle, got " ++ show (length (ohsBindings fullBundle)))
    fullRT <- expectRight (decodeOhs (encodeOhs fullBundle)) "full bundle round-trip"
    expect (fullRT == fullBundle) "full bundle round-trip mismatch"
    _ <- expectRight (checkLinkedOhs True True True [] fullBundle) "full bundle must verify standalone with zero deps"

    -- 2. Tree-shaken --entry useTrans: keeps ONLY Nat, Tag and UpBundle.zDef (OhsTransparent) + useTrans!
    transBundle <- expectRight (bundleLinkedOhs True ["useTrans"] linked) "tree-shake useTrans"
    transBundleQual <- expectRight (bundleLinkedOhs True ["DownBundle.useTrans"] linked) "tree-shake qualified DownBundle.useTrans"
    expect (transBundle == transBundleQual) "plain and qualified --entry must produce identical bundle"
    expect (length (ohsDecls transBundle) == 2) ("expected 2 decls for useTrans, got " ++ show (length (ohsDecls transBundle)))
    expect
        (map (\b -> (ohbName b, ohbStatus b)) (ohsBindings transBundle) == [("UpBundle.zDef", OhsTransparent), ("useTrans", OhsVerified)])
        ("unexpected bindings in useTrans bundle: " ++ show (map (\b -> (ohbName b, ohbStatus b)) (ohsBindings transBundle)))
    (linkedTB, _) <- expectRight (checkLinkedOhs True True False [] transBundle) "verify useTrans bundle standalone"
    envTB0 <- expectRight (initCheckedEnv True True False (loSig linkedTB)) "init env for useTrans bundle eval"
    case lmBindings (loTarget linkedTB) of
        [zBind, uBind]
            | Just zTy <- ohbType zBind
            , Just zE <- ohbBody zBind
            , Just uTy <- ohbType uBind
            , Just uE <- ohbBody uBind -> case checkAndExtendEnv envTB0 (ohbName zBind) OhsTransparent zTy zE of
                CheckPassed envTB1 _ _ ->
                    expect (evalInCheckedEnv envTB1 uTy uE == Just (show mkTagZ)) "useTrans bundle must evaluate to MkTag 'Z"
                _ -> expect False "failed to replay transparent binding in bundle"
        _ -> expect False "expected exactly 2 bindings in useTrans bundle"

    -- 3. Tamper rejection on standalone bundle:
    --    (a) un-stamped OhsTransparent body tamper fails disk eq ABI check;
    --    (b) re-stamped OhsTransparent body tamper (with checked=True) fails kernel check;
    --    (c) OhsVerified body tamper (with checked=True) fails kernel check!
    let tamperedTransDisk =
            transBundle
                { ohsBindings = case ohsBindings transBundle of
                    [zb, ub] -> [zb{ohbBody = Just (succE zeroE)}, ub]
                    bs -> bs
                }
    expectLeftWith "ABI hash mismatch" (linkOhsModules [] tamperedTransDisk) "un-stamped transparent bundle tamper must fail ABI check"
    tamperedTransRestamped <- expectRight (stampOhsAbiHashes tamperedTransDisk{ohsKernelChecked = True}) "restamp tampered transparent bundle"
    expectLeftWith "verification failed in DownBundle" (checkLinkedOhs False False False [] tamperedTransRestamped) "re-stamped transparent bundle tamper with checked=True must fail kernel check"
    let tamperedOpaque =
            transBundle
                { ohsBindings = case ohsBindings transBundle of
                    [zb, ub] -> [zb, ub{ohbBody = Just (ECon n0 n0 [] [] [] [] [])}]
                    bs -> bs
                , ohsKernelChecked = True
                }
    expectLeftWith "verification failed in DownBundle" (checkLinkedOhs False False False [] tamperedOpaque) "tampered opaque binding in bundle with checked=True must fail kernel check"

    -- 4. Tree-shaken --entry useAssumed preserves OhsAssumed status and [assumes: UpBundle.opaqueVal@1]!
    assumpBundle <- expectRight (bundleLinkedOhs True ["useAssumed"] linked) "tree-shake useAssumed"
    expect (length (ohsDecls assumpBundle) == 1) ("expected 1 decl (Bool) for useAssumed, got " ++ show (length (ohsDecls assumpBundle)))
    expect
        (map (\b -> (ohbName b, ohbStatus b)) (ohsBindings assumpBundle) == [("UpBundle.opaqueVal", OhsAssumed), ("useAssumed", OhsVerified)])
        ("unexpected bindings in useAssumed bundle: " ++ show (map (\b -> (ohbName b, ohbStatus b)) (ohsBindings assumpBundle)))
    (linkedAB, _) <- expectRight (checkLinkedOhs False False True [] assumpBundle) "verify useAssumed bundle standalone"
    envAB0 <- expectRight (initCheckedEnv False False True (loSig linkedAB)) "init env for useAssumed assumptions"
    case lmBindings (loTarget linkedAB) of
        [aBind, uBind]
            | Just aTy <- ohbType aBind
            , Just uTy <- ohbType uBind
            , Just uE <- ohbBody uBind -> case extendAssumedInEnv envAB0 (ohbName aBind) aTy (ohbReason aBind) of
                CheckPassed envAB1 _ _ -> case checkAndExtendEnv envAB1 (ohbName uBind) OhsVerified uTy uE of
                    CheckPassed _ (Just roots) _ ->
                        expect (roots == Set.singleton ("UpBundle.opaqueVal", 1)) ("expected assumption UpBundle.opaqueVal@1, got " ++ show roots)
                    _ -> expect False "useAssumed in bundle failed check"
                _ -> expect False "assumed binding in bundle failed kind-check"
        _ -> expect False "expected 2 bindings in useAssumed bundle"

    -- 5. Tree-shaken --entry usePlain drops OhsAssumed and evaluates standalone with zero assumptions.
    plainBundle <- expectRight (bundleLinkedOhs True ["usePlain"] linked) "tree-shake usePlain"
    expect (length (ohsDecls plainBundle) == 1) "usePlain bundle should have 1 decl (Nat)"
    expect (all ((/= OhsAssumed) . ohbStatus) (ohsBindings plainBundle)) "usePlain bundle must drop unrelated OhsAssumed"
    _ <- expectRight (checkLinkedOhs True True True [] plainBundle) "verify usePlain bundle standalone"

    -- 6. Reject unknown and skipped --entry bindings.
    expectLeftWith "unknown --entry" (bundleLinkedOhs True ["noSuch"] linked) "unknown --entry must fail"
    expectLeftWith "cannot bundle skipped --entry" (bundleLinkedOhs True ["skippedTarget"] linked) "skipped --entry must fail"
    putStrLn "PASS TestOhsLink: standalone bundling and --entry tree-shaking (SlotEq preservation, OhsAssumed soundness, tamper rejection)"

-- | Count free de Bruijn variable references in an expression above @cutoff@.
countFreeVars :: Int -> Expr -> Int
countFreeVars = goE
  where
    goK c k = case k of
        KType -> 0
        KUnboxed _ -> 0
        KTy t -> goT c t
        KFun m k1 k2 -> goT c m + goK c k1 + goK (c + 1) k2
        KCoFun t1 t2 k -> goT c t1 + goT c t2 + goK (c + 1) k
    goT c t = case t of
        TVar x -> if natToInt x >= c then 1 else 0
        TMatchability -> 0
        TMultiplicity -> 0
        TMultOne -> 0
        TMultMany -> 0
        TMultMul p q -> goT c p + goT c q
        TSize -> 0
        TExtSize -> 0
        TSize0 -> 0
        TSizeUp i -> goT c i
        TSizeMax i j -> goT c i + goT c j
        TSizeFin i -> goT c i
        TSizeInfty -> 0
        TSizeLt _ i j -> goT c i + goT c j
        TSizeLe _ i j -> goT c i + goT c j
        TSizeSub a b -> goT c a + goT c b
        TDelayed _ i fn -> goT c i + goT c fn
        TSizeArr p b -> goT c p + goT c b
        TArr _ m mp a b -> goT c m + goT c mp + goT c a + goT c b
        TAll _ m k b -> goT c m + goK c k + goT (c + 1) b
        TExists _ k b -> goK c k + goT (c + 1) b
        TPi _ _ mp a b -> goT c mp + goT c a + goT (c + 1) b
        TCoArr l r b -> goT c l + goT c r + goT (c + 1) b
        TCoArrR l r b -> goT c l + goT c r + goT (c + 1) b
        TCon _ -> 0
        TFam _ args -> sum (map (goT c) args)
        THidden e -> goE c e
        TPrim _ -> 0
        TSolo field -> goT c field
        TApp f a -> goT c f + goT c a
        TCast u _ -> goT c u
        TCApp f _ -> goT c f
        TPro _ _ ts fs -> sum (map (goT c) ts) + sum (map (goT c) fs)
        TTm e -> goE c e
    goSM c sc = case sc of
        SMCoRefl t -> goT c t
        SMCoOne _ mf w a b -> goT c mf + goT c w + goT c a + goT c b
        SMCoArr _ mf mp sc1 sc2 -> goT c mf + goT c mp + goSM c sc1 + goSM c sc2
        SMCoAll _ mf k sc0 -> goT c mf + goK c k + goSM (c + 1) sc0
        SMCoPi _ _ mp a sc0 -> goT c mp + goT c a + goSM (c + 1) sc0
        SMCoTrans sc1 sc2 -> goSM c sc1 + goSM c sc2
    goE c e = case e of
        EVar x -> if natToInt x >= c then 1 else 0
        EMatch _ -> 0
        EMultOne -> 0
        EMultMany -> 0
        EMultMul p q -> goE c p + goE c q
        ESize0 -> 0
        ESizeUp x -> goE c x
        ESizeMax x y -> goE c x + goE c y
        ESizeFin x -> goE c x
        ESizeInfty -> 0
        ELam _ mp a b -> goT c mp + goT c a + goE (c + 1) b
        ELamR _ _ mp a b -> goT c mp + goT c a + goE (c + 1) b
        EApp f a -> goE c f + goE c a
        ETLam _ k b -> goK c k + goE (c + 1) b
        ETApp f t -> goE c f + goT c t
        ECoLam l r b -> goT c l + goT c r + goE (c + 1) b
        ECoLamR l r b -> goT c l + goT c r + goE (c + 1) b
        EPack d w b -> goT c d + goT c w + goE c b
        EUnpackPack mp d w p b -> goT c mp + goT c d + goT c w + goE c p + goE (c + 2) b
        EUnpackCase sc p r arms -> goT c sc + goE c p + goT c r + sum (map (goE (c + 1)) arms)
        EUnpackNested sc p r arms -> goT c sc + goE c p + goT c r + sum (map (goE (c + 2)) arms)
        EUnpack mp sc p r b -> goT c mp + goT c sc + goE c p + goT c r + goE (c + 2) b
        EPrivateField sc o q -> goT c sc + goE c o + goE c q
        EObservedCase sc o q r arms -> goT c sc + goE c o + goE c q + goT c r + sum (map (goE (c + 2)) arms)
        EObservedField sc o q -> goT c sc + goE c o + goE c q
        ECoApp f _ -> goE c f
        ECoAppR f _ -> goE c f
        ECast x _ -> goE c x
        ECastR x _ -> goE c x
        ESubMult x sc -> goE c x + goSM c sc
        ESizeOrdLam p b -> goT c p + goE (c + 1) b
        ESizeSubLam a b body -> goT c a + goT c b + goE (c + 1) body
        ESizeOrdApp f _ -> goE c f
        ESizeSubApp f _ -> goE c f
        EDelay _ i fn x -> goT c i + goT c fn + goE c x
        EForce j _ x -> goT c j + goE c x
        ECoerceSize x _ -> goE c x
        ECon _ _ ts _ xs _ es -> sum (map (goT c) ts) + sum (map (goT c) xs) + sum (map (goE c) es)
        ECase mp s r alts -> goT c mp + goE c s + goT c r + sum (map (goE c) alts)
        ECaseMatch s r m u -> goE c s + goT c r + goE c m + goE c u
        ECaseR mp i s _ r alts -> goT c mp + goT c i + goE c s + goT c r + sum (map (goE c) alts)
        EIntAdd _ a b -> goE c a + goE c b
        ESolo field -> goE c field
        ECaseSolo p arm -> goE c p + goE c arm
        ECaseLit s r _ arms def -> goE c s + goT c r + sum (map (goE (c + 1)) arms) + goE (c + 1) def
        ELet mp a x b -> goT c mp + goT c a + goE c x + goE (c + 1) b
        EFix a x -> goT c a + goE (c + 1) x
        ELit _ -> 0
        ETy t -> goT c t
        EAbsurd r _ -> goT c r

tamperFirstWhere :: (OhsBinding -> Bool) -> [OhsBinding] -> Maybe [OhsBinding]
tamperFirstWhere _ [] = Nothing
tamperFirstWhere predB (b : bs)
    | predB b
    , Just e <- ohbBody b
    , Just e' <- mutate e =
        Just (b{ohbBody = Just e'} : bs)
    | otherwise = (b :) <$> tamperFirstWhere predB bs

-- | Test 8: End-to-end verification on real exported DepLinkUp.ohs and DepLinkDown.ohs.
testExportedPair :: FilePath -> FilePath -> IO ()
testExportedPair upPath downPath = do
    up <- readOhsFile upPath >>= flip expectRight ("read " ++ upPath)
    down <- readOhsFile downPath >>= flip expectRight ("read " ++ downPath)
    expect (ohsFileVersion up == ohsVersion && ohsFileVersion down == ohsVersion) "must use the current .ohs format"
    expect (ohsImportModules down == ["DepLinkUp"]) ("expected ohsImportModules = [\"DepLinkUp\"], got " ++ show (ohsImportModules down))
    expect (not (null (ohsGlobalImports down))) "expected non-empty ohsGlobalImports in DepLinkDown.ohs"
    expect
        (any (\gi -> ogiKey gi == GKBinding "DepLinkUp" "plus" && ogiSlot gi == SlotEq) (ohsGlobalImports down))
        "expected DepLinkDown.ohs to import (DepLinkUp.plus, SlotEq)"
    -- Round-trip encode/decode check for downstream .ohs with non-empty named tables.
    downRT <- expectRight (decodeOhs (encodeOhs down)) "downstream round-trip decode"
    expect (downRT == down) "downstream .ohs round-trip mismatch"
    -- Confirm downstream bindings genuinely reference upstream virtual base slots rather than re-inlining!
    let countUpRefs _ [] = []
        countUpRefs localDepth (b : bs) =
            let n = case ohbBody b of
                    Just e -> countFreeVars localDepth e
                    Nothing -> 0
             in (ohbName b, n) : countUpRefs (localDepth + bindingSlotWidth (ohbStatus b)) bs
        upRefCounts = countUpRefs 0 (ohsBindings down)
        totalUpRefs = sum (map snd upRefCounts)
    expect (totalUpRefs > 0) ("expected downstream .ohs bindings to reference upstream slots, got " ++ show upRefCounts)
    -- Upstream exports plus as a transparent row with an eq ABI hash.
    let plusRows = [(ohbStatus b, isJust (ohbEqAbiHash b)) | b <- ohsBindings up, ohbName b == "plus"]
    expect (plusRows == [(OhsTransparent, True)]) ("expected plus as one transparent row with eq hash in DepLinkUp.ohs, got " ++ show plusRows)
    -- Downstream has no copy of the body of plus.
    let plusCopies = case [ohbBody b | b <- ohsBindings up, ohbName b == "plus"] of
            [Just plusBody] ->
                [ ohbName b
                | b <- ohsBindings down
                , show plusBody `isInfixOf` show (ohbType b)
                    || maybe False (\e -> show (eraseE plusBody) `isInfixOf` show (eraseE e)) (ohbBody b)
                ]
            _ -> []
    expect (null plusCopies) ("expected no copy of the body of plus in DepLinkDown.ohs, got copies in " ++ show plusCopies)
    -- Missing --dep must be rejected.
    expectLeftWith "missing imported .ohs dependency: DepLinkUp" (linkOhsModules [] down) "checking DepLinkDown.ohs without --dep must fail"
    -- Link and verify both modules from scratch!
    (linked, _) <- expectRight (checkLinkedOhs True True False [up] down) "end-to-end checkLinkedOhs"
    expect (moduleSlotWidth up > 0) "upstream must contribute telescope slots"
    -- Verify mutations on DepLinkDown bindings are rejected inside the linked CheckedEnv!
    envUp <- expectRight (verifyLinkedUpstreams True True False linked) "verifyLinkedUpstreams for mutations"
    let stepMut (env, rej, acc) b = case ohbStatus b of
            OhsSkipped -> pure (env, rej, acc)
            OhsAssumed -> case ohbType b of
                Just ty -> case extendAssumedInEnv env (ohbName b) ty (ohbReason b) of
                    CheckPassed env' _ _ -> pure (env', rej, acc)
                    CheckFailed env' msg -> expect False ("extendAssumed: " ++ msg) >> pure (env', rej, acc)
                    CheckScopeError msg -> expect False ("extendAssumed: " ++ msg) >> pure (env, rej, acc)
                Nothing -> expect False "missing assumed type" >> pure (env, rej, acc)
            st -> case (ohbType b, ohbBody b) of
                (Just ty, Just expr) -> do
                    let (rej', acc') = case mutate expr of
                            Nothing -> (rej, acc)
                            Just changed -> case inferInCheckedEnv env changed of
                                Just a | a == ty -> (rej, acc + 1)
                                _ -> (rej + 1, acc)
                    case checkAndExtendEnv env (ohbName b) st ty expr of
                        CheckPassed env' _ _ -> pure (env', rej', acc')
                        CheckFailed _ msg -> expect False ("unexpected failure: " ++ msg) >> pure (env, rej', acc')
                        CheckScopeError msg -> expect False ("unexpected scope error: " ++ msg) >> pure (env, rej', acc')
                _ -> expect False "missing verified type/body" >> pure (env, rej, acc)
    (_, mutRej, mutAcc) <- foldM stepMut (envUp, 0 :: Int, 0 :: Int) (lmBindings (loTarget linked))
    expect (mutAcc == 0 && mutRej > 0) ("expected mutations rejected > 0 and accepted == 0, got " ++ show (mutRej, mutAcc))
    -- Tamper transparent plus in DepLinkUp.ohs:
    --   (a) un-stamped fails disk ABI check in linkOhsModules;
    --   (b) re-stamped fails DepLinkDown's SlotEq ABI check!
    case tamperFirstWhere ((== OhsTransparent) . ohbStatus) (ohsBindings up) of
        Just badTransBinds -> do
            let upBadDisk = up{ohsBindings = badTransBinds, ohsKernelChecked = True}
            expectLeftWith "ABI hash mismatch" (checkLinkedOhs False False False [upBadDisk] down) "un-stamped transparent tamper must fail disk ABI check"
            upRestamped <- expectRight (stampOhsAbiHashes upBadDisk) "restamp tampered transparent up"
            expectLeftWith "ABI hash mismatch" (checkLinkedOhs False False False [upRestamped] down) "re-stamped transparent tamper must fail DepLinkDown SlotEq ABI check"
        Nothing -> expect False "no mutable transparent binding found in DepLinkUp.ohs"
    -- Tamper an opaque OhsVerified binding in DepLinkUp.ohs (with ohsKernelChecked = True!):
    --   valAbiHash is unchanged, so linking succeeds and kernel verification MUST reject it!
    case tamperFirstWhere ((== OhsVerified) . ohbStatus) (ohsBindings up) of
        Just badOpaqueBinds -> do
            let upBadOpaque = up{ohsBindings = badOpaqueBinds, ohsKernelChecked = True}
            expectLeftWith
                "verification failed in DepLinkUp"
                (checkLinkedOhs False False False [upBadOpaque] down)
                "tampered opaque DepLinkUp.ohs binding with checked=True must fail kernel check"
        Nothing -> expect False "no mutable verified binding found in DepLinkUp.ohs"
    -- Tamper a verified binding in DepLinkDown.ohs (setting ohsKernelChecked = True!) -> kernel must reject!
    case tamperFirstWhere (\b -> ohbStatus b == OhsVerified || ohbStatus b == OhsTransparent) (ohsBindings down) of
        Just badDownBinds -> do
            downTampered <- expectRight (stampOhsAbiHashes down{ohsBindings = badDownBinds, ohsKernelChecked = True}) "restamp tampered down"
            expectLeftWith "verification failed in DepLinkDown" (checkLinkedOhs False False False [up] downTampered) "tampered DepLinkDown.ohs with checked=True must fail"
        Nothing -> expect False "no mutable binding found in DepLinkDown.ohs"
    -- Verify on-disk -I auto-discovery and real-Core tree-shaken bundling on DepLinkUp/DepLinkDown.
    let parentDir p = case dropWhile (/= '/') (reverse p) of
            "" -> "."
            '/' : rest -> if null rest then "/" else reverse rest
            rest -> reverse rest
    autoUps <- discoverOhsDeps [parentDir upPath] [] down >>= flip expectRight "on-disk discoverOhsDeps for DepLinkDown"
    expect (map ohsModuleName autoUps == ["DepLinkUp"]) ("expected [DepLinkUp], got " ++ show (map ohsModuleName autoUps))
    fullReal <- expectRight (bundleLinkedOhs True [] linked) "full real bundle DepLinkDown"
    shakenReal <- expectRight (bundleLinkedOhs True ["succViaId"] linked) "tree-shaken real bundle DepLinkDown.succViaId"
    expect
        (length (ohsBindings shakenReal) < length (ohsBindings fullReal) && length (ohsDecls shakenReal) < length (ohsDecls fullReal))
        ( "expected tree-shaken succViaId bundle to shrink both bindings and decls: shaken="
            ++ show (length (ohsBindings shakenReal), length (ohsDecls shakenReal))
            ++ " full="
            ++ show (length (ohsBindings fullReal), length (ohsDecls fullReal))
        )
    _ <- expectRight (checkLinkedOhs True True False [] shakenReal) "verify real tree-shaken succViaId bundle standalone"
    putStrLn
        ( "PASS TestOhsLink: exported pair verified ("
            ++ show totalUpRefs
            ++ " upstream variable references, "
            ++ show mutRej
            ++ " downstream mutations rejected, ABI + kernel tampers rejected, -I discovery + bundle verified)"
        )

main :: IO ()
main = do
    args <- getArgs
    testNonPrefixRemap
    testStructuralTwins
    testPromotedFamilyRemap
    testTransparentCrossModule
    testDiamondAndBundledDecls
    testAbiStability
    testSyntheticTamper
    testOldFormat
    testIntAddTarget
    testIntAddSurface
    testTransparentGroupAbi
    testSearchPathDiscovery
    testBundleAndTreeShake
    case args of
        [] -> pure ()
        [upPath, downPath] -> testExportedPair upPath downPath
        _ -> putStrLn "usage: test-ohs-link [UPSTREAM.ohs DOWNSTREAM.ohs]" >> exitFailure
    when (null args) $ putStrLn "PASS TestOhsLink: all synthetic linking tests passed"
