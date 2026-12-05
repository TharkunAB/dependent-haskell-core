{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
{-# LANGUAGE GADTs #-}

{- | GHC-free test driver for multi-module @.ohs@ linking ("DHCoreHost.Link").

Exercises:
1. Non-prefix signature merging and self-recursive declaration remapping.
2. Structural twin separation (distinct datatypes with identical 'Decl' shapes).
3. Cross-module 'OhsTransparent' unfolding through 'CoVar'.
4. Diamond module graphs and reordered independent @--dep@ lists.
5. Missing dependency rejection.
6. Tamper rejection on both upstream and downstream @.ohs@ artifacts with
   @ohsKernelChecked = True@.
7. Pinned imports: a stale or swapped upstream fails to link, also through an
   import chain; the advisory fields do not change the fingerprint.
   The reader rejects an artifact of an earlier format version.
8. Optional end-to-end verification of exported @DepLinkUp.ohs@ and
   @DepLinkDown.ohs@ artifacts, confirming upstream variable references,
   import pins, cross-module mutation rejection, and tamper rejection.
-}
module TestOhsLink (main) where

import Control.Monad (foldM, unless, when)
import DHCore.Dep.Erase (eraseE)
import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Family.Pattern (FamilyMode (..), FamilyPat (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Sig, Slot (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    SlotTag (..),
    Ty (..),
    tConApp,
 )
import DHCoreHost.CheckedEnv (
    CheckOutcome (..),
    checkAndExtendEnv,
    evalInCheckedEnv,
    extendAssumedInEnv,
    inferInCheckedEnv,
 )
import DHCoreHost.Link (
    LinkedModule (..),
    LinkedOhs (..),
    bindingSlotWidth,
    checkLinkedOhs,
    linkOhsModules,
    moduleSlotWidth,
    verifyLinkedUpstreams,
 )
import DHCoreHost.Mutate (mutate)
import DHCoreHost.OHS (
    OhsBinding (..),
    OhsImport (..),
    OhsModule (..),
    OhsStatus (..),
    decodeOhs,
    encodeOhs,
    ohsFingerprint,
    ohsFormatVersion,
    readOhsFile,
 )
import qualified Data.ByteString.Lazy as LBS
import Data.List (isInfixOf)
import Data.Nat.Dependent (Nat (..), natToInt)
import System.Environment (getArgs)
import System.Exit (exitFailure)

n0, n1, n2 :: Nat
n0 = Zero
n1 = Succ Zero
n2 = Succ (Succ Zero)

uFlag :: Ty
uFlag = TTm (EMatch Unmatchable)

-- | The import pins of a module that imports the given upstream modules.
pinsOf :: [OhsModule] -> [OhsImport]
pinsOf ups = [OhsImport (ohsModuleName u) (ohsFingerprint u) | u <- ups]

-- | A synthetic module that pins each of its upstream modules.
mkMod :: String -> [OhsModule] -> Sig -> [OhsBinding] -> OhsModule
mkMod name ups sig binds =
    OhsModule
        { ohsVersion = ohsFormatVersion
        , ohsModuleName = name
        , ohsOptLevel = 0
        , ohsSafeMode = "None"
        , ohsImports = pinsOf ups
        , ohsSig = sig
        , ohsBindings = binds
        , ohsKernelChecked = False
        }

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

-- | Test 1: Non-prefix signature remapping with self-recursive datatypes and cross-module call.
testNonPrefixRemap :: IO ()
testNonPrefixRemap = do
    let natDeclAt d = MkDecl [] [MkCon [], MkCon [SField (TCon d)]]
        tagDeclAt dNat = MkDecl [KTy (TCon dNat)] [MkCon []]
        boolDecl = MkDecl [] [MkCon [], MkCon []]
        -- Up: sig = [Nat (0), Tag (1)]
        upNat = TCon n0
        upZ = ECon n0 n0 [] [] [] [] []
        upS x = ECon n0 n1 [] [TagTm] [] [] [x]
        upSuccFn = ELam upNat (upS (EVar n0))
        upMod =
            mkMod
                "UpNonPrefix"
                []
                [natDeclAt n0, tagDeclAt n0]
                [ OhsBinding "zeroVal" OhsVerified (Just upNat) (Just upZ) ""
                , OhsBinding "succVal" OhsVerified (Just (TArr uFlag upNat upNat)) (Just upSuccFn) ""
                ]
        -- Down: sig = [Bool (0), Nat (1), Tag (2)] (shifted and reordered relative to Up!)
        downNat = TCon n1
        -- Binding 0 of Down calls Up.succVal (idx 0) on Up.zeroVal (idx 1).
        downOne = EApp (EVar n0) (EVar n1)
        -- Binding 1 of Down constructs a Bool (decl 0 in Down -> fresh decl 2 in merged Sig).
        downTrue = ECon n0 n1 [] [] [] [] []
        downMod =
            mkMod
                "DownNonPrefix"
                [upMod]
                [boolDecl, natDeclAt n1, tagDeclAt n1]
                [ OhsBinding "oneVal" OhsVerified (Just downNat) (Just downOne) ""
                , OhsBinding "trueVal" OhsVerified (Just (TCon n0)) (Just downTrue) ""
                ]
    (linked, envFinal) <- expectRight (checkLinkedOhs True True False [upMod] downMod) "non-prefix remap check"
    expect (length (loSig linked) == 3) "merged signature should deduplicate Nat and Tag to 3 decls"
    -- Evaluate Down.oneVal in the combined CheckedEnv: should reduce to S Z on merged decl 0.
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
    let _ = envFinal
    putStrLn "PASS TestOhsLink: non-prefix signature remapping and cross-module evaluation"

-- | Test 2: Structural twins (Bool vs Switch) stay distinct under prefix linking.
testStructuralTwins :: IO ()
testStructuralTwins = do
    let enumDecl = MkDecl [] [MkCon [], MkCon []]
        -- Up has Bool at index 0.
        upMod =
            mkMod
                "UpBool"
                []
                [enumDecl]
                [OhsBinding "bTrue" OhsVerified (Just (TCon n0)) (Just (ECon n0 n1 [] [] [] [] [])) ""]
        -- Down has prefix Bool (0), local Switch (1), and open family F distinguishing 0 and 1.
        -- If Switch collided with Bool, F's open equations would overlap and wfSig would reject!
        famDecl =
            MkFamilyDecl
                [KType]
                OpenEquations
                [ MkFamilyRule [] [Constructor n0 []] (TCon n0)
                , MkFamilyRule [] [Constructor n1 []] (TCon n1)
                ]
        downMod =
            mkMod
                "DownSwitch"
                [upMod]
                [enumDecl, enumDecl, famDecl]
                [ OhsBinding
                    "switchToBool"
                    OhsVerified
                    (Just (TArr uFlag (TCon n1) (TCon n0)))
                    (Just (ELam (TCon n1) (EVar n1)))
                    ""
                ]
    (linked, _) <- expectRight (checkLinkedOhs True False False [upMod] downMod) "structural twins check"
    expect (length (loSig linked) == 3) "Bool, Switch, and open family F must remain 3 distinct declarations"
    putStrLn "PASS TestOhsLink: structural twin datatypes remain distinct"

-- | Test 3: Transparent upstream binding unfolds across a module boundary via CoVar.
testTransparentCrossModule :: IO ()
testTransparentCrossModule = do
    let natDecl = MkDecl [] [MkCon [], MkCon [SField (TCon n0)]]
        tagDecl = MkDecl [KTy (TCon n0)] [MkCon []]
        natTy = TCon n0
        tagTy i = tConApp n1 [i]
        zeroE = ECon n0 n0 [] [] [] [] []
        proZ = TPro n0 n0 [] []
        mkTagZ = ECon n1 n0 [proZ] [] [] [] []
        upMod =
            mkMod
                "UpTrans"
                []
                [natDecl, tagDecl]
                [OhsBinding "zDef" OhsTransparent (Just natTy) (Just zeroE) ""]
        -- Down sees zDef at index 1 (ERet) and its unfolding equality at index 0 (CoVar 0 :: TVar 1 ~ 'Z).
        downMod =
            mkMod
                "DownTrans"
                [upMod]
                [natDecl, tagDecl]
                [ OhsBinding
                    "useUpTransparent"
                    OhsVerified
                    (Just (tagTy (TVar n1)))
                    (Just (ECast mkTagZ (CoCon n1 [CoSym (CoVar n0)])))
                    ""
                ]
    (linked, _) <- expectRight (checkLinkedOhs True True False [upMod] downMod) "transparent cross-module check"
    envUp <- expectRight (verifyLinkedUpstreams True True False linked) "transparent upstream verify"
    case lmBindings (loTarget linked) of
        b : _ -> case (ohbType b, ohbBody b) of
            (Just ty, Just expr) -> do
                let val = evalInCheckedEnv envUp ty expr
                expect (val == Just (show mkTagZ)) ("unexpected transparent eval: " ++ show val)
                -- Mutating the cross-module cast must be rejected!
                case mutate expr of
                    Just bad ->
                        case inferInCheckedEnv envUp bad of
                            Just a | a == ty -> expect False "kernel accepted mutated transparent cast"
                            _ -> pure ()
                    Nothing -> expect False "expected useUpTransparent to be mutable"
            _ -> expect False "missing transparent target binding"
        [] -> expect False "missing target bindings in transparent test"
    putStrLn "PASS TestOhsLink: transparent upstream unfolding and cross-module mutation rejection"

-- | Test 4: Diamond module graph (A -> B, A -> C, B+C -> D) in both upstream orders.
testDiamondAndReorder :: IO ()
testDiamondAndReorder = do
    let natDecl = MkDecl [] [MkCon [], MkCon [SField (TCon n0)]]
        natTy = TCon n0
        zE = ECon n0 n0 [] [] [] [] []
        sE x = ECon n0 n1 [] [TagTm] [] [] [x]
        -- A: baseNat = Z (slot 0)
        modA =
            mkMod
                "ModA"
                []
                [natDecl]
                [OhsBinding "baseNat" OhsVerified (Just natTy) (Just zE) ""]
        -- B imports A: incB = S ModA.baseNat (expects ModA.baseNat at idx 0)
        modB =
            mkMod
                "ModB"
                [modA]
                [natDecl]
                [OhsBinding "incB" OhsVerified (Just natTy) (Just (sE (EVar n0))) ""]
        -- C imports A: incC = S (S ModA.baseNat) (expects ModA.baseNat at idx 0)
        modC =
            mkMod
                "ModC"
                [modA]
                [natDecl]
                [OhsBinding "incC" OhsVerified (Just natTy) (Just (sE (sE (EVar n0)))) ""]
        -- D imports [ModA, ModB, ModC]: uses ModC.incC (idx 0), ModB.incB (idx 1), ModA.baseNat (idx 2).
        -- Build a binary pairing function using all three variables so order bugs fail typechecking.
        pairDecl = MkDecl [KType, KType] [MkCon [SField (TVar n1), SField (TVar n0)]]
        -- Make ModB and ModC return DIFFERENT types so swapping their indices is a guaranteed type error!
        boolDecl = MkDecl [] [MkCon [], MkCon []]
        modB' =
            mkMod
                "ModB"
                [modA]
                [natDecl, boolDecl]
                [ OhsBinding
                    "flagB"
                    OhsVerified
                    (Just (TCon n1))
                    (Just (EApp (ELam natTy (ECon n1 n1 [] [] [] [] [])) (EVar n0)))
                    ""
                ]
        modC' =
            mkMod
                "ModC"
                [modA]
                [natDecl]
                [OhsBinding "numC" OhsVerified (Just natTy) (Just (sE (EVar n0))) ""]
        pairTy = tConApp n2 [TCon n1, natTy]
        -- In D's export order [ModA, ModB, ModC]: idx 0 = numC :: Nat, idx 1 = flagB :: Bool, idx 2 = baseNat :: Nat.
        modD =
            mkMod
                "ModD"
                [modA, modB', modC']
                [natDecl, boolDecl, pairDecl]
                [ OhsBinding
                    "pairBC"
                    OhsVerified
                    (Just pairTy)
                    (Just (ECon n2 n0 [TCon n1, natTy] [TagTm, TagTm] [] [] [EVar n1, EVar n0]))
                    ""
                ]
    -- Order 1: [ModA, ModB, ModC] -> ModD
    _ <- expectRight (checkLinkedOhs True True False [modA, modB', modC'] modD) "diamond order A,B,C"
    -- Order 2: [ModA, ModC, ModB] -> ModD (reordered independent upstreams!)
    _ <- expectRight (checkLinkedOhs True True False [modA, modC', modB'] modD) "diamond reordered A,C,B"
    -- Missing dependency must fail!
    expectLeft (linkOhsModules [modA, modB'] modD) "missing ModC must fail"
    -- Duplicate module name must fail!
    expectLeft (linkOhsModules [modA, modA] modB) "duplicate ModA must fail"
    putStrLn "PASS TestOhsLink: diamond de Bruijn re-indexing, reordered deps, and missing-dep rejection"

-- | Test 5: Tamper rejection on upstream and downstream .ohs even with ohsKernelChecked = True.
testSyntheticTamper :: IO ()
testSyntheticTamper = do
    let natDecl = MkDecl [] [MkCon [], MkCon [SField (TCon n0)]]
        boolDecl = MkDecl [] [MkCon [], MkCon []]
        upGood =
            mkMod
                "UpTamper"
                []
                [natDecl, boolDecl]
                [OhsBinding "v" OhsVerified (Just (TCon n0)) (Just (ECon n0 n0 [] [] [] [] [])) ""]
        -- Tamper Up.v body to a Bool constructor while claiming ohsKernelChecked = True!
        upBad =
            upGood
                { ohsBindings = [OhsBinding "v" OhsVerified (Just (TCon n0)) (Just (ECon n1 n0 [] [] [] [] [])) ""]
                , ohsKernelChecked = True
                }
        downGood =
            mkMod
                "DownTamper"
                [upGood]
                [natDecl, boolDecl]
                [OhsBinding "useV" OhsVerified (Just (TCon n0)) (Just (EVar n0)) ""]
        downBad =
            downGood
                { ohsBindings = [OhsBinding "useV" OhsVerified (Just (TCon n0)) (Just (ECon n1 n0 [] [] [] [] [])) ""]
                , ohsKernelChecked = True
                }
    _ <- expectRight (checkLinkedOhs False False False [upGood] downGood) "valid pair"
    -- The pin of downGood rejects the tampered upstream before the kernel runs.
    expectLeftWith "fingerprint mismatch" (checkLinkedOhs False False False [upBad] downGood) "stale pin for tampered upstream"
    -- With a pin to the tampered upstream, the kernel must reject it.
    expectLeftWith
        "verification failed in UpTamper"
        (checkLinkedOhs False False False [upBad] downGood{ohsImports = pinsOf [upBad]})
        "tampered upstream with checked=True must fail"
    expectLeftWith "verification failed in DownTamper" (checkLinkedOhs False False False [upGood] downBad) "tampered downstream with checked=True must fail"
    putStrLn "PASS TestOhsLink: synthetic upstream and downstream tamper rejection"

-- | Test 6: Pinned imports reject a stale or swapped upstream, also through a chain.
testPinnedImports :: IO ()
testPinnedImports = do
    let natDecl = MkDecl [] [MkCon [], MkCon [SField (TCon n0)]]
        natTy = TCon n0
        zE = ECon n0 n0 [] [] [] [] []
        sE x = ECon n0 n1 [] [TagTm] [] [] [x]
        rowA = OhsBinding "a" OhsVerified (Just natTy) (Just zE) ""
        rowB = OhsBinding "b" OhsVerified (Just natTy) (Just (sE zE)) ""
        up = mkMod "UpPin" [] [natDecl] [rowA, rowB]
        -- The same module name with the two Nat bindings swapped.
        upSwapped = up{ohsBindings = [rowB, rowA]}
        -- Down.c = S UpPin.b: b is the newest upstream slot (index 0).
        down = mkMod "DownPin" [up] [natDecl] [OhsBinding "c" OhsVerified (Just natTy) (Just (sE (EVar n0))) ""]
        -- Top.d = DownPin.c.
        top = mkMod "TopPin" [up, down] [natDecl] [OhsBinding "d" OhsVerified (Just natTy) (Just (EVar n0)) ""]
    (linked, envUp) <-
        expectRight
            ( do
                l <- linkOhsModules [up] down
                e <- verifyLinkedUpstreams True True False l
                Right (l, e)
            )
            "pinned pair"
    case lmBindings (loTarget linked) of
        [b]
            | Just ty <- ohbType b
            , Just e <- ohbBody b ->
                expect (evalInCheckedEnv envUp ty e == Just (show (sE (sE zE)))) "DownPin.c must evaluate to S (S Z)"
        _ -> expect False "missing DownPin.c"
    -- Without pins, the swapped upstream links and DownPin.c evaluates to S Z.
    expectLeftWith "fingerprint mismatch" (linkOhsModules [upSwapped] down) "swapped upstream must fail"
    _ <- expectRight (checkLinkedOhs False False False [up, down] top) "pinned chain"
    expectLeftWith "fingerprint mismatch" (linkOhsModules [upSwapped, down] top) "swapped upstream in a chain must fail"
    -- The advisory fields are outside the fingerprint.
    let upAdvisory =
            up
                { ohsKernelChecked = True
                , ohsOptLevel = 2
                , ohsSafeMode = "Safe"
                , ohsBindings = [r{ohbReason = "advisory"} | r <- ohsBindings up]
                }
    expect (ohsFingerprint upAdvisory == ohsFingerprint up) "advisory fields must not change the fingerprint"
    _ <- expectRight (checkLinkedOhs False False False [upAdvisory] down) "upstream with other advisory fields"
    putStrLn "PASS TestOhsLink: pinned imports reject stale and swapped upstreams, also in a chain"

-- | The reader rejects a format-1 artifact and asks for a new export.
testOldFormat :: IO ()
testOldFormat = do
    let bytes = encodeOhs (mkMod "OldFormat" [] [] [])
        -- Bytes 4 to 7 hold the format version (big endian), after the magic.
        v1 = LBS.take 4 bytes <> LBS.pack [0, 0, 0, 1] <> LBS.drop 8 bytes
    expectLeftWith "re-export" (decodeOhs v1) "a format-1 artifact must be rejected with a re-export hint"
    putStrLn "PASS TestOhsLink: the reader rejects .ohs format 1 and asks for a new export"

-- | Count free de Bruijn variable references in an expression above @cutoff@.
countFreeVars :: Int -> Expr -> Int
countFreeVars = goE
  where
    goK c k = case k of
        KType -> 0
        KUnboxed _ -> 0
        KTy t -> goT c t
        KFun m k1 k2 -> goT c m + goK c k1 + goK (c + 1) k2
    goT c t = case t of
        TVar x -> if natToInt x >= c then 1 else 0
        TMatchability -> 0
        TArr m a b -> goT c m + goT c a + goT c b
        TAll m k b -> goT c m + goK c k + goT (c + 1) b
        TExists _ k b -> goK c k + goT (c + 1) b
        TPi _ a b -> goT c a + goT (c + 1) b
        TCoArr l r b -> goT c l + goT c r + goT (c + 1) b
        TCoArrR l r b -> goT c l + goT c r + goT (c + 1) b
        TCon _ -> 0
        TFam _ args -> sum (map (goT c) args)
        THidden e -> goE c e
        TPrim _ -> 0
        TApp f a -> goT c f + goT c a
        TCast u _ -> goT c u
        TCo _ -> 0
        TPro _ _ ts fs -> sum (map (goT c) ts) + sum (map (goT c) fs)
        TTm e -> goE c e
    goE c e = case e of
        EVar x -> if natToInt x >= c then 1 else 0
        EMatch _ -> 0
        ELam a b -> goT c a + goE (c + 1) b
        ELamR _ a b -> goT c a + goE (c + 1) b
        EApp f a -> goE c f + goE c a
        ETLam k b -> goK c k + goE (c + 1) b
        ETApp f t -> goE c f + goT c t
        ECoLam l r b -> goT c l + goT c r + goE (c + 1) b
        ECoLamR l r b -> goT c l + goT c r + goE (c + 1) b
        EPack d w b -> goT c d + goT c w + goE c b
        EUnpackPack d w p b -> goT c d + goT c w + goE c p + goE (c + 2) b
        EUnpackCase sc p r arms -> goT c sc + goE c p + goT c r + sum (map (goE (c + 1)) arms)
        EUnpackNested sc p r arms -> goT c sc + goE c p + goT c r + sum (map (goE (c + 2)) arms)
        EUnpack sc p r b -> goT c sc + goE c p + goT c r + goE (c + 2) b
        EPrivateField sc o q -> goT c sc + goE c o + goE c q
        EObservedCase sc o q r arms -> goT c sc + goE c o + goE c q + goT c r + sum (map (goE (c + 2)) arms)
        EObservedField sc o q -> goT c sc + goE c o + goE c q
        ECoApp f _ -> goE c f
        ECoAppR f _ -> goE c f
        ECast x _ -> goE c x
        ECastR x _ -> goE c x
        ECon _ _ ts _ xs _ es -> sum (map (goT c) ts) + sum (map (goT c) xs) + sum (map (goE c) es)
        ECase s r alts -> goE c s + goT c r + sum (map (goE c) alts)
        ECaseMatch s r m u -> goE c s + goT c r + goE c m + goE c u
        ECaseR i s _ r alts -> goT c i + goE c s + goT c r + sum (map (goE c) alts)
        ECaseLit s r _ arms def -> goE c s + goT c r + sum (map (goE (c + 1)) arms) + goE (c + 1) def
        ELet a x b -> goT c a + goE c x + goE (c + 1) b
        EFix a x -> goT c a + goE (c + 1) x
        ELit _ -> 0
        ETy t -> goT c t
        EAbsurd r _ -> goT c r

tamperFirst :: [OhsBinding] -> Maybe [OhsBinding]
tamperFirst [] = Nothing
tamperFirst (b : bs)
    | ohbStatus b == OhsVerified || ohbStatus b == OhsTransparent
    , Just e <- ohbBody b
    , Just e' <- mutate e =
        Just (b{ohbBody = Just e'} : bs)
    | otherwise = (b :) <$> tamperFirst bs

-- | Test 7: End-to-end verification on real exported DepLinkUp.ohs and DepLinkDown.ohs.
testExportedPair :: FilePath -> FilePath -> IO ()
testExportedPair upPath downPath = do
    up <- readOhsFile upPath >>= flip expectRight ("read " ++ upPath)
    down <- readOhsFile downPath >>= flip expectRight ("read " ++ downPath)
    expect (ohsVersion up == ohsFormatVersion && ohsVersion down == ohsFormatVersion) "must use the current .ohs format"
    expect (ohsImports down == pinsOf [up]) ("expected ohsImports = " ++ show (pinsOf [up]) ++ ", got " ++ show (ohsImports down))
    -- Round-trip encode/decode check for downstream .ohs with non-empty ohsImports.
    downRT <- expectRight (decodeOhs (encodeOhs down)) "downstream round-trip decode"
    expect (downRT == down) "downstream .ohs round-trip mismatch"
    -- Confirm downstream bindings genuinely reference upstream telescope slots rather than re-inlining!
    let countUpRefs _ [] = []
        countUpRefs localDepth (b : bs) =
            let n = case ohbBody b of
                    Just e -> countFreeVars localDepth e
                    Nothing -> 0
             in (ohbName b, n) : countUpRefs (localDepth + bindingSlotWidth (ohbStatus b)) bs
        upRefCounts = countUpRefs 0 (ohsBindings down)
        totalUpRefs = sum (map snd upRefCounts)
    expect (totalUpRefs > 0) ("expected downstream .ohs bindings to reference upstream telescope slots, got " ++ show upRefCounts)
    -- The upstream exports the source-table function plus as a transparent
    -- row (Note [Transparent source-table rows] in "DHCore.DepImport").
    let plusRows = [ohbStatus b | b <- ohsBindings up, ohbName b == "plus"]
    expect (plusRows == [OhsTransparent]) ("expected plus as one transparent row in DepLinkUp.ohs, got " ++ show plusRows)
    -- The downstream refers to the slots of plus. A type has no copy of its
    -- body, and a term has a copy only in a coercion: the coercion of a
    -- reduction step names the body of the equation.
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
    expectLeft (linkOhsModules [] down) "checking DepLinkDown.ohs without --dep must fail"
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
    -- Tamper with DepLinkUp.ohs (setting ohsKernelChecked = True!) -> must be rejected!
    case tamperFirst (ohsBindings up) of
        Just badUpBinds -> do
            let upTampered = up{ohsBindings = badUpBinds, ohsKernelChecked = True}
            expectLeftWith "fingerprint mismatch" (checkLinkedOhs False False False [upTampered] down) "stale pin for tampered DepLinkUp.ohs"
            expectLeftWith
                "verification failed in"
                (checkLinkedOhs False False False [upTampered] down{ohsImports = pinsOf [upTampered]})
                "tampered DepLinkUp.ohs with checked=True must fail"
        Nothing -> expect False "no mutable binding found in DepLinkUp.ohs"
    -- Tamper with DepLinkDown.ohs (setting ohsKernelChecked = True!) -> must be rejected!
    case tamperFirst (ohsBindings down) of
        Just badDownBinds -> do
            let downTampered = down{ohsBindings = badDownBinds, ohsKernelChecked = True}
            expectLeftWith "verification failed in" (checkLinkedOhs False False False [up] downTampered) "tampered DepLinkDown.ohs with checked=True must fail"
        Nothing -> expect False "no mutable binding found in DepLinkDown.ohs"
    putStrLn
        ( "PASS TestOhsLink: exported pair verified ("
            ++ show totalUpRefs
            ++ " upstream variable references, "
            ++ show mutRej
            ++ " downstream mutations rejected, upstream+downstream tampers rejected)"
        )

main :: IO ()
main = do
    args <- getArgs
    testNonPrefixRemap
    testStructuralTwins
    testTransparentCrossModule
    testDiamondAndReorder
    testSyntheticTamper
    testPinnedImports
    testOldFormat
    case args of
        [] -> pure ()
        [upPath, downPath] -> testExportedPair upPath downPath
        _ -> putStrLn "usage: test-ohs-link [UPSTREAM.ohs DOWNSTREAM.ohs]" >> exitFailure
    when (null args) $ putStrLn "PASS TestOhsLink: all synthetic linking tests passed"
