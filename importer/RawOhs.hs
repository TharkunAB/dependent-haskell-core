{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | GHC-free checks for @.ohs@ serialization round-trips, transparent
'CheckedEnv' unfolding through @.ohs@, tamper generation with
@ohsKernelChecked = True@, an assumed row whose type does not kind-check, and
a transparent recursive group (layout L1). With @--even-control@, it writes
two named @.ohs@ downstream modules over the real artifact of a transparent
group.
-}
module RawOhs (main) where

import Control.Monad (unless)
import DHCore.Dep.Erase (eraseE)
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Sig, Slot (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    RArg (..),
    RCo (..),
    RetVis (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    reflect,
    shiftEN,
    tConApp,
    unmatchableTy,
 )
import DHCore.DepStep (stepExpr)
import DHCoreHost.CheckedEnv (CheckOutcome (..), checkAndExtendEnv, extendAssumedInEnv, initCheckedEnv, localAssumptions)
import DHCoreHost.Link (LinkedModule (..), LinkedUpstream (..), bindingSlotWidth, linkUpstreamOhs, packOhsModule)
import DHCoreHost.Mutate (mutate)
import DHCoreHost.OHS (
    DeclKey (..),
    GlobalKey (..),
    OhsBinding (..),
    OhsDeclEntry (..),
    OhsGlobalImport (..),
    OhsModule (..),
    OhsSlotRef (..),
    OhsStatus (..),
    decodeOhs,
    encodeOhs,
    ohsVersion,
    readOhsFile,
    stampOhsAbiHashes,
    writeOhsFile,
    zeroFingerprint,
 )
import Data.List (isInfixOf)
import Data.Nat.Dependent (Nat (..))
import qualified Data.Set as Set
import System.Environment (getArgs)

n0, n1 :: Nat
n0 = Zero
n1 = Succ Zero

-- | The de Bruijn index @i@.
ix :: Int -> Nat
ix i = iterate Succ Zero !! i

-- | The kernel steps from an expression until a test holds.
stepsTo :: Sig -> (Expr -> Bool) -> Expr -> [Co]
stepsTo sig stop e
    | stop e = []
    | otherwise = case stepExpr sig e of
        Just e' -> CoStep e e' : stepsTo sig stop e'
        Nothing -> error ("no step: " ++ show e)

-- | Join a non-empty coercion list with 'CoTrans'.
chainCos :: [Co] -> Co
chainCos [] = error "RawOhs.chainCos: empty coercion chain"
chainCos [c] = c
chainCos (c : cs) = CoTrans c (chainCos cs)

-- | Shift an argument by one binder. The arguments here are closed or variables.
shiftArg :: Expr -> Expr
shiftArg e = case e of
    EVar i -> EVar (Succ i)
    ECon d i ts ord xs kos es -> ECon d i ts ord xs kos (map shiftArg es)
    _ -> e

{- | Rewrite @h@ to @h'@ in a context, with @co : h ~ h'@. @inner@ gives the
context under a binder of type @hTy@, and @outer@ gives it in the scope.
-}
cong :: Ty -> (Expr -> Expr) -> (Expr -> Expr) -> Expr -> Expr -> Co -> [Co]
cong hTy inner outer h h' co =
    let w = ELamR ModeP Specified TMultMany hTy (inner (EVar n0))
     in [CoSym (CoStep (EApp w h) (outer h)), CoCall w [co], CoStep (EApp w h') (outer h')]

{- | The chain from @f arg@ to its reduct, for a member @f@ of a transparent
group: the member equation @cF : f ~ projT g@, the group equation @cG : g ~
fixE@, then kernel steps until @stop@ holds. @fTy@ and @grpTy@ are the types
of @f@ and @g@.
-}
unfoldMember :: Sig -> Ty -> Ty -> (Expr -> Expr) -> (Expr, Co) -> (Expr, Co) -> Expr -> Expr -> (Expr -> Bool) -> [Co]
unfoldMember sig fTy grpTy projT (f, cF) (g, cG) fixE arg stop =
    cong fTy (\x -> EApp x (shiftArg arg)) (`EApp` arg) f (projT g) cF
        ++ cong grpTy (\x -> EApp (projT x) (shiftArg arg)) (\x -> EApp (projT x) arg) g fixE cG
        ++ stepsTo sig stop (EApp (projT fixE) arg)

{- | A mutually recursive group of two source-table functions in the layout of
a transparent group (L1): the group row @g ~ EFix Grp (MkGrp evenN' oddN')@,
then the member rows @evenN ~ proj_0 g@ and @oddN ~ proj_1 g@. Each member row
is a transparent row (two entries). Three later rows need reductions of @evenN@:
@evenTwo :: IsTrue (evenN 2)@, @stepTwo :: IsTrue (evenN n) -> IsTrue (evenN
(S (S n)))@, whose chain folds back to the slot @evenN@, and @evenOneBad ::
IsTrue (evenN 1)@, which the kernel must reject.
-}
transparentGroupSample :: Either String OhsModule
transparentGroupSample =
    let modName = "RawOhsTransparentGroup"
        natTy = TCon (ix 0)
        boolTy = TCon (ix 1)
        grpTy = TCon (ix 2)
        isTrue b = tConApp (ix 3) [b]
        arrTy = TArr ModeP unmatchableTy TMultMany natTy boolTy
        zeroE = ECon (ix 0) (ix 0) [] [] [] [] []
        succE e = ECon (ix 0) (ix 1) [] [TagTm] [] [] [e]
        boolE i = ECon (ix 1) (ix i) [] [] [] [] []
        trueTy = TPro (ix 1) (ix 1) [] []
        -- Member j of the group value t (a case with one alternative).
        proj j t = ECase TMultMany t arrTy [ELam ModeP TMultMany arrTy (ELam ModeP TMultMany arrTy (EVar (ix (1 - j))))]
        -- The members inside the fixed point; index 0 is the group.
        member z other = ELam ModeP TMultMany natTy (ECase TMultMany (EVar (ix 0)) boolTy [z, ELam ModeP TMultMany natTy (EApp (proj other (EVar (ix 2))) (EVar (ix 0)))])
        fixE = EFix grpTy (ECon (ix 2) (ix 0) [] [TagTm, TagTm] [] [] [member (boolE 1) 1, member (boolE 0) 0])
        sig :: Sig
        sig =
            [ MkDecl [] [MkCon [], MkCon [SField TMultMany natTy]]
            , MkDecl [] [MkCon [], MkCon []]
            , MkDecl [] [MkCon [SField TMultMany arrTy, SField TMultMany arrTy]]
            , MkDecl [KTy boolTy] [MkCon [SEq (MkEqn (TVar (ix 0)) trueTy)]]
            ]
        decls =
            [ DeclDef (DKTyCon modName "Nat" []) (sig !! 0) zeroFingerprint
            , DeclDef (DKTyCon modName "Bool" []) (sig !! 1) zeroFingerprint
            , DeclDef (DKGroup modName ["evenN", "oddN"]) (sig !! 2) zeroFingerprint
            , DeclDef (DKTyCon modName "IsTrue" []) (sig !! 3) zeroFingerprint
            ]
        -- evenN arg ~ the reduct, from the scope where evenN is EVar e,
        -- its equation CoVar e - 1, the group g EVar e + 2, and its equation
        -- CoVar e + 1.
        unfoldEven e arg stop =
            unfoldMember sig arrTy grpTy (proj 0) (EVar (ix e), CoVar (ix (e - 1))) (EVar (ix (e + 2)), CoVar (ix (e + 1))) fixE arg stop
        two = succE (succE zeroE)
        one = succE zeroE
        -- Rows 0 to 2: the group and its members.
        g = OhsBinding "evenN+oddN" (GKGroup modName ["evenN", "oddN"]) OhsTransparent (Just grpTy) (Just fixE) "" zeroFingerprint Nothing
        evenRow = OhsBinding "evenN" (GKBinding modName "evenN") OhsTransparent (Just arrTy) (Just (proj 0 (EVar (ix 1)))) "" zeroFingerprint Nothing
        oddRow = OhsBinding "oddN" (GKBinding modName "oddN") OhsTransparent (Just arrTy) (Just (proj 1 (EVar (ix 3)))) "" zeroFingerprint Nothing
        -- Row 3: scope [oddN eq, oddN, evenN eq, evenN, g eq, g].
        isValue = (== boolE 1)
        evenTwo =
            OhsBinding
                "evenTwo"
                (GKBinding modName "evenTwo")
                OhsVerified
                (Just (isTrue (reflect (EApp (EVar (ix 3)) two))))
                (Just (ECon (ix 3) (ix 0) [reflect (EApp (EVar (ix 3)) two)] [TagCo] [] [RANom (chainCos (unfoldEven 3 two isValue))] []))
                ""
                zeroFingerprint
                Nothing
        -- Row 4: scope [evenTwo, oddN eq, oddN, ...]; under n and x, evenN is
        -- EVar 6. The chain folds proj_0 fixE back to the slot evenN.
        n = EVar (ix 1)
        evenAt t = isTrue (reflect (EApp (EVar (ix 5)) t))
        back =
            cong grpTy (\x -> EApp (proj 0 x) (shiftArg n)) (\x -> EApp (proj 0 x) n) fixE (EVar (ix 8)) (CoSym (CoVar (ix 7)))
                ++ cong arrTy (\x -> EApp x (shiftArg n)) (`EApp` n) (proj 0 (EVar (ix 8))) (EVar (ix 6)) (CoSym (CoVar (ix 5)))
        kStep = chainCos (unfoldEven 6 (succE (succE n)) (== EApp (proj 0 fixE) n) ++ back)
        stepTwo =
            OhsBinding
                "stepTwo"
                (GKBinding modName "stepTwo")
                OhsVerified
                (Just (TPi ModeP Required TMultMany natTy (TArr ModeP unmatchableTy TMultMany (evenAt (EVar (ix 0))) (evenAt (succE (succE (EVar (ix 0))))))))
                (Just (ELamR ModeP Required TMultMany natTy (ELam ModeP TMultMany (isTrue (reflect (EApp (EVar (ix 5)) (EVar (ix 0))))) (ECast (EVar (ix 0)) (CoCon (ix 3) [CoSym kStep])))))
                ""
                zeroFingerprint
                Nothing
        -- Row 5: scope [stepTwo, evenTwo, oddN eq, oddN, evenN eq, evenN, ...].
        -- evenN 1 reduces to False, so the equation slot of IsTrue fails.
        evenOneBad =
            OhsBinding
                "evenOneBad"
                (GKBinding modName "evenOneBad")
                OhsVerified
                (Just (isTrue (reflect (EApp (EVar (ix 5)) one))))
                (Just (ECon (ix 3) (ix 0) [reflect (EApp (EVar (ix 5)) one)] [TagCo] [] [RANom (chainCos (unfoldEven 5 one (== boolE 0)))] []))
                ""
                zeroFingerprint
                Nothing
     in stampOhsAbiHashes
            OhsModule
                { ohsFileVersion = ohsVersion
                , ohsTargetWidth = Nothing
                , ohsModuleName = modName
                , ohsOptLevel = 0
                , ohsSafeMode = "None"
                , ohsImportModules = []
                , ohsDecls = decls
                , ohsGlobalImports = []
                , ohsBindings = [g, evenRow, oddRow, evenTwo, stepTwo, evenOneBad]
                , ohsKernelChecked = False
                }

{- | Two named @.ohs@ downstream modules over the real artifact of the
upstream group @evenN@ and @oddN@ in the layout of a transparent group (L1).
Both build the chain of @evenN@ with 'unfoldMember': @evenTwoRaw :: IsTrue
(evenN 2)@ holds, and @evenOneBad :: IsTrue (evenN 1)@ does not, so the kernel
must reject it. The check also verifies that @down@ imports the group's
'SlotEq' and that no non-group row of the two artifacts copies the group body
outside a coercion.
-}
evenControl :: OhsModule -> OhsModule -> Either String (OhsModule, OhsModule)
evenControl up down = do
    lu <- linkUpstreamOhs [up]
    lmUp <- case luModules lu of
        [lm] -> Right lm
        _ -> Left "expected one linked upstream module"
    let upMod = ohsModuleName up
        grpKey = GKGroup upMod ["evenN", "oddN"]
        evenKey = GKBinding upMod "evenN"
        rows = lmBindings lmUp
        rowWhere what p = case [(k, b) | (k, b) <- zip [0 :: Int ..] rows, p b] of
            [r] -> Right r
            _ -> Left ("expected one row " ++ what ++ " in " ++ upMod)
        width = sum . map (bindingSlotWidth . ohbStatus)
        -- The index of the value of row k, in the scope after all rows.
        valueIx k = width rows - 1 - width (take k rows)
    (kg, g) <- rowWhere "for the group evenN+oddN" ((== grpKey) . ohbKey)
    (ke, ev) <- rowWhere "evenN" ((== evenKey) . ohbKey)
    (_, four) <- rowWhere "evenFour" ((== "evenFour") . ohbName)
    unless (all ((== OhsTransparent) . ohbStatus) [g, ev]) $
        Left "expected the group row and evenN as transparent rows (layout L1)"
    -- Confirm DepLinkEvenDown genuinely imports the transparent group slots.
    let downImports = [(ogiKey gi, ogiSlot gi) | gi <- ohsGlobalImports down]
    unless ((grpKey, SlotVal) `elem` downImports && (grpKey, SlotEq) `elem` downImports) $
        Left ("expected downstream to import SlotVal and SlotEq of " ++ show grpKey ++ ", got " ++ show downImports)
    unless ((evenKey, SlotVal) `elem` downImports && (evenKey, SlotEq) `elem` downImports) $
        Left ("expected downstream to import SlotVal and SlotEq of " ++ show evenKey ++ ", got " ++ show downImports)
    (grpTy, fixBody, fTy, evBody, fourTy, fourBody) <- case (ohbType g, ohbBody g, ohbType ev, ohbBody ev, ohbType four, ohbBody four) of
        (Just a, Just b, Just c, Just d, Just e, Just f) -> Right (a, b, c, d, e, f)
        _ -> Left "expected a type and a body for the group row, evenN and evenFour"
    let gV = valueIx kg
        eV = valueIx ke
        -- A stored body is in the scope below its value.
        fixE = shiftEN (ix (gV + 1)) fixBody
    projT <- case shiftEN (ix (eV + 1)) evBody of
        ECase mp (EVar gi) ty alts | gi == ix gV -> Right (\t -> ECase mp t ty alts)
        other -> Left ("evenN is not a projection of the group row: " ++ show other)
    (natD, boolD) <- case fTy of
        TArr _ _ _ (TCon a) (TCon b) -> Right (a, b)
        _ -> Left ("unexpected type of evenN: " ++ show fTy)
    isTrueD <- case fourTy of
        TApp (TCon d) _ -> Right d
        _ -> Left ("unexpected type of evenFour: " ++ show fourTy)
    yes <- case fourBody of
        ECastR value@ECon{} (RCoSub (CoCon d [_])) | d == isTrueD -> Right value
        _ -> Left ("unexpected body of evenFour: " ++ show fourBody)
    let copies =
            [ ohsModuleName m ++ "." ++ ohbName b
            | m <- [up, down]
            , b <- ohsBindings m
            , ohbKey b /= grpKey
            , maybe False ((show fixBody `isInfixOf`) . show) (ohbType b)
                || maybe False ((show (eraseE fixBody) `isInfixOf`) . show . eraseE) (ohbBody b)
            ]
    unless (null copies) $ Left ("a copy of the group body outside a coercion in " ++ unwords copies)
    let sig = luSig lu
        zeroE = ECon natD n0 [] [] [] [] []
        succE e = ECon natD n1 [] [TagTm] [] [] [e]
        boolE i = ECon boolD i [] [] [] [] []
        trueTy = TPro boolD n1 [] []
        evenV = EVar (ix eV)
        mkMod nm bName arg stop =
            let chain = chainCos (unfoldMember sig fTy grpTy projT (evenV, CoVar (ix (eV - 1))) (EVar (ix gV), CoVar (ix (gV - 1))) fixE arg stop)
                bind =
                    OhsBinding
                        bName
                        (GKBinding nm bName)
                        OhsVerified
                        (Just (tConApp isTrueD [reflect (EApp evenV arg)]))
                        (Just (ECastR yes (RCoSub (CoCon isTrueD [CoSym chain]))))
                        ""
                        zeroFingerprint
                        Nothing
             in packOhsModule nm 0 "None" False (Just lu) sig (luDeclKeys lu) [bind]
    unless (yes == ECon isTrueD n0 [trueTy] [TagCo] [] [RANom (CoRefl trueTy)] []) $
        Left ("unexpected value of evenFour: " ++ show yes)
    goodMod <- mkMod "EvenControlGood" "evenTwoRaw" (succE (succE zeroE)) (== boolE n1)
    badMod <- mkMod "EvenControlBad" "evenOneBad" (succE zeroE) (== boolE n0)
    Right (goodMod, badMod)

transparentSample :: Either String OhsModule
transparentSample =
    let modName = "RawOhsTransparent"
        natTy = TCon n0
        tagTy i = tConApp n1 [i]
        zeroE = ECon n0 n0 [] [] [] [] []
        proZ = TPro n0 n0 [] []
        mkTagZ = ECon n1 n0 [proZ] [] [] [] []
        decls =
            [ DeclDef (DKTyCon modName "Nat" []) (MkDecl [] [MkCon [], MkCon [SField TMultMany natTy]]) zeroFingerprint
            , DeclDef (DKTyCon modName "Tag" []) (MkDecl [KTy natTy] [MkCon []]) zeroFingerprint
            ]
        -- Binding 0 (transparent): zDef :: Nat = Z, exposing CoVar 0 :: TVar 1 ~ 'Z.
        b0 = OhsBinding "zDef" (GKBinding modName "zDef") OhsTransparent (Just natTy) (Just zeroE) "" zeroFingerprint Nothing
        -- Binding 1: casts MkTag @Z :: Tag Z to Tag zDef using CoVar 0.
        b1 =
            OhsBinding
                "useTransparent"
                (GKBinding modName "useTransparent")
                OhsVerified
                (Just (tagTy (TVar n1)))
                (Just (ECast mkTagZ (CoCon n1 [CoSym (CoVar n0)])))
                ""
                zeroFingerprint
                Nothing
     in stampOhsAbiHashes
            OhsModule
                { ohsFileVersion = ohsVersion
                , ohsTargetWidth = Nothing
                , ohsModuleName = modName
                , ohsOptLevel = 0
                , ohsSafeMode = "None"
                , ohsImportModules = []
                , ohsDecls = decls
                , ohsGlobalImports = []
                , ohsBindings = [b0, b1]
                , ohsKernelChecked = False
                }

{- | An assumed row whose type does not kind-check, and later rows. Only the row
that uses the assumed row fails with it (Note [Assumed rows whose types do not
kind-check] in "DHCoreHost.CheckedEnv").
-}
illKindedSample :: Either String OhsModule
illKindedSample =
    let modName = "RawOhsIllKinded"
        natTy = TCon n0
        zeroE = ECon n0 n0 [] [] [] [] []
        oneE = ECon n0 n1 [] [TagTm] [] [] [zeroE]
        decls = [DeclDef (DKTyCon modName "Nat" []) (MkDecl [] [MkCon [], MkCon [SField TMultMany natTy]]) zeroFingerprint]
        -- Nat has no parameters, so Nat Nat does not kind-check.
        b0 = OhsBinding "badRow" (GKBinding modName "badRow") OhsAssumed (Just (TApp natTy natTy)) Nothing "assumed" zeroFingerprint Nothing
        b1 = OhsBinding "zeroRow" (GKBinding modName "zeroRow") OhsVerified (Just natTy) (Just zeroE) "" zeroFingerprint Nothing
        -- Uses badRow (index 1). With any type for badRow of the form
        -- forall a. a -> a, this term has the type Nat.
        b2 = OhsBinding "usesBad" (GKBinding modName "usesBad") OhsVerified (Just natTy) (Just (EApp (ETApp (EVar n1) natTy) zeroE)) "" zeroFingerprint Nothing
        b3 = OhsBinding "oneRow" (GKBinding modName "oneRow") OhsVerified (Just natTy) (Just oneE) "" zeroFingerprint Nothing
     in stampOhsAbiHashes
            OhsModule
                { ohsFileVersion = ohsVersion
                , ohsTargetWidth = Nothing
                , ohsModuleName = modName
                , ohsOptLevel = 0
                , ohsSafeMode = "None"
                , ohsImportModules = []
                , ohsDecls = decls
                , ohsGlobalImports = []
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
main =
    getArgs >>= \case
        ["--even-control", upPath, downPath, goodPath, badPath] -> do
            up <- readOhsFile upPath >>= either fail pure
            down <- readOhsFile downPath >>= either fail pure
            (good, bad) <- either fail pure (evenControl up down)
            writeOhsFile goodPath good
            writeOhsFile badPath bad
            putStrLn "PASS no copy of the group body outside a coercion, and the two control modules written"
        args -> samples args

-- | Write the samples and check the round trip of a checked module.
samples :: [FilePath] -> IO ()
samples args = do
    [checkedPath, tamperedPath, transparentPath, illKindedPath, groupPath] <- pure args
    m <- readOhsFile checkedPath >>= either fail pure
    unless (ohsKernelChecked m) $ fail "expected ohsKernelChecked = True on checked input"
    case decodeOhs (encodeOhs m) of
        Left err -> fail ("round-trip decode failed: " ++ err)
        Right m2 -> unless (m2 == m) $ fail "round-trip .ohs mismatch"
    tamperedBinds <- maybe (fail "no mutable binding found to tamper") pure (tamperFirst (ohsBindings m))
    -- Re-stamp ABI hashes and keep ohsKernelChecked = True so dhcore-check and
    -- dhcore-comb must reject the bad body in the kernel rather than by disk hash.
    tamperedMod <-
        either fail pure (stampOhsAbiHashes m{ohsBindings = tamperedBinds, ohsKernelChecked = True})
    transMod <- either fail pure transparentSample
    illMod <- either fail pure illKindedSample
    grpMod <- either fail pure transparentGroupSample
    writeOhsFile tamperedPath tamperedMod
    writeOhsFile transparentPath transMod
    writeOhsFile illKindedPath illMod
    writeOhsFile groupPath grpMod
    checkTransparentAssumptions
    putStrLn "PASS .ohs round-trip, tamper generation, transparent assumptions, and sample generation"

-- | Verify single-pass free-index assumption tracking and OhsTransparent slot propagation.
checkTransparentAssumptions :: IO ()
checkTransparentAssumptions = do
    let natTy = TCon n0
        tagTy i = tConApp n1 [i]
        sig :: Sig
        sig =
            [ MkDecl [] [MkCon [], MkCon [SField TMultMany natTy]]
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
    unless (localAssumptions natTy (Just (ELam ModeP TMultMany natTy (EVar n0))) past == Set.empty) $
        fail "localAssumptions captured bound EVar Zero"
    unless (localAssumptions natTy (Just (ELam ModeP TMultMany natTy (EVar n1))) past == aRoot) $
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
