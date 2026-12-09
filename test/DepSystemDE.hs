{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime and proof-forcing tests for Slice 10b (System DE @%L@/@%P@ mode
separation, Variant A @L0@/@L1@ universe stratification, scoped equality
reflection, branching tree induction, progress, erasure simulation,
call-by-need adequacy, and fail-closed Variant A @-XLogicalTypes@ checking).
-}
module DepSystemDE (systemDETests) where

import DHCore.Dep.EraseThm.CallByNeed.Adequacy (NeedCompleteResult (..))
import DHCore.Dep.EraseThm.Step (RValue (..))
import DHCore.Dep.SystemDE (
    CheckError (..),
    CheckResult (..),
    ClosedProof (..),
    DCHasType (..),
    DCanonicalAllL0 (..),
    DCanonicalEq (..),
    DCanonicalPi (..),
    DCoValue (..),
    DCtxEntry (..),
    DCtxOk (..),
    DDefEq (..),
    DELCon (..),
    DESteps,
    DHasType (..),
    DIsPolyBody (..),
    DIsTypeAt (..),
    DNeedNormalizes (..),
    DNormalizes (..),
    DProgress (..),
    DReds (..),
    DTm (..),
    DTmWrap (..),
    Delta (..),
    LDecl (..),
    LEqConstraint (..),
    LFlag (..),
    LSig,
    LTyExpr (..),
    LookupDCtx (..),
    Mode (..),
    ModeLe (..),
    ModeSepWitness (..),
    ReflectedMirrorSize (..),
    Rel (..),
    SNatComp (..),
    SNatVal (..),
    STreeComp (..),
    STreeVal (..),
    StarR (..),
    addCommProof,
    addSuccRProof,
    addZeroRProof,
    bypass1Rejected,
    bypass2Rejected,
    bypass3Rejected,
    bypass4aRejected,
    bypass4bRejected,
    canonicalAllL0L,
    canonicalEqL,
    canonicalNatL,
    canonicalPiL,
    canonicalTreeL,
    checkLogicalSigDE,
    checkLogicalTy,
    constL0Tm (..),
    constL0Typed,
    copyTreeNeedNorm,
    copyTreeTm (..),
    copyTreeTyped,
    directNegRejected,
    idL0AtNatTyped,
    idL0AtTreeTyped,
    idL0Tm (..),
    idL0Typed,
    logicalWeakNorm,
    mirrorSizeProof,
    modeSubsumptionClosed,
    natAddTm (..),
    natAddTyped,
    progReflLogicTyped,
    progressClosed,
    redsErasureSim,
    reflectEqMirrorSize,
    sigBypass1OpBad,
    sigBypass2BadTheta,
    sigBypass3ImpredTheta,
    sigBypass4BadOpenFam,
    sigDirectNegMu,
    sigNatTreeListVec,
    sigNatTreeListVecOk,
    sigOpenFOnly,
    sigTerminatingBypass,
    sigTrustedBypass,
    systemDENeedNorm,
    terminatingBypassRejected,
    treeMirrorTm (..),
    treeMirrorTyped,
    treeSizeTm (..),
    treeSizeTyped,
    trustedBypassRejected,
    typeInTypeAllowedP,
    typeInTypeModeSeparation,
 )
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | Small Peano numerals for runtime checker controls.
n0, n1, n2, n3, n4, n5, n6, n7, n8, n9 :: Nat
n0 = Zero
n1 = Succ n0
n2 = Succ n1
n3 = Succ n2
n4 = Succ n3
n5 = Succ n4
n6 = Succ n5
n7 = Succ n6
n8 = Succ n7
n9 = Succ n8

-- | Count the canonical natural number witnessed by 'SNatComp'.
snatToInt :: SNatComp e -> Int
snatToInt (SNC_Run _ _ _ _ _ SNV_Zero) = 0
snatToInt (SNC_Run _ _ _ _ _ (SNV_Succ inner)) = 1 + snatToInt inner

-- | Count the number of constructors in a canonical binary tree witnessed by 'STreeComp'.
streeToShape :: STreeComp e -> String
streeToShape (STC_Run _ _ _ _ _ STV_Leaf) = "L"
streeToShape (STC_Run _ _ _ _ _ (STV_Fork l r)) = "(" ++ streeToShape l ++ "," ++ streeToShape r ++ ")"

-- | Count the number of head steps in a 'DReds' trace.
dredsLen :: DReds g m a b -> Int
dredsLen Rs_Refl = 0
dredsLen (Rs_Step _ _ rest) = 1 + dredsLen rest

-- | Count the number of erased reduction steps in a 'DESteps' trace.
desLen :: DESteps a b -> Int
desLen StarRRefl = 0
desLen (StarRStep _ _ rest) = 1 + desLen rest

-- | Check that a 'DNeedNormalizes' pack evaluates to an 'RValue' and a 'NeedCompleteResult'.
checkNeedPack :: DNeedNormalizes e -> Bool
checkNeedPack (MkDNeedNormalizes _ Refl reds cv _ rval needRes) =
    dredsLen reds >= 0 && checkCoVal cv && checkRVal rval && checkNeedRes needRes
  where
    checkCoVal :: DCoValue v -> Bool
    checkCoVal (CV_Val _) = True
    checkCoVal (CV_Cast c) = checkCoVal c

    checkRVal :: RValue r -> Bool
    checkRVal RVLam = True
    checkRVal RVBox = True
    checkRVal RVCoLam = True
    checkRVal (RVCon _) = True
    checkRVal RVLit = True

    checkNeedRes :: NeedCompleteResult a b -> Bool
    checkNeedRes (NeedCompleteResult _ _ _ _) = True

{- | Positive rose-tree signature testing positive recursive wrapper traversal:
@data List a = Nil | Cons a (List a); data Rose a = Node a (List (Rose a))@.
-}
sigPositiveRose :: LSig
sigPositiveRose =
    [ MkLDecl n5 FNormal n1 [MkLCon n1 Zero [] [] [], MkLCon n1 Zero [] [] [LTVar Zero, LTCon n5 [LTVar Zero]]]
    , MkLDecl n9 FNormal n1 [MkLCon n1 Zero [] [] [LTVar Zero, LTCon n5 [LTCon n9 [LTVar Zero]]]]
    ]

-- | Positive newtype wrapper signature: @data Nat = Z | S Nat; newtype Age = MkAge Nat@.
sigPositiveNewtype :: LSig
sigPositiveNewtype =
    [ MkLDecl n3 FNormal Zero [MkLCon Zero Zero [] [] [], MkLCon Zero Zero [] [] [LTCon n3 []]]
    , MkLDecl n7 FNewtype Zero [MkLCon Zero Zero [] [] [LTCon n3 []]]
    ]

-- | Negative control: double negation @data D = MkD ((D -> Void) -> Void)@.
sigDoubleNeg :: LSig
sigDoubleNeg =
    [ MkLDecl n0 FNormal Zero []
    , MkLDecl n7 FNormal Zero [MkLCon Zero Zero [] [] [LTFun (LTFun (LTCon n7 []) (LTCon n0 [])) (LTCon n0 [])]]
    ]

{- | Negative control: two-hop contravariant wrapper chain
@data Op1 a = Op1 (a -> Void); data Wrap a = Wrap (Op1 a); data BadW = BadW (Wrap BadW)@.
-}
sigTwoHopNegWrapper :: LSig
sigTwoHopNegWrapper =
    [ MkLDecl n0 FNormal Zero []
    , MkLDecl n7 FNormal n1 [MkLCon n1 Zero [] [] [LTFun (LTVar Zero) (LTCon n0 [])]]
    , MkLDecl n8 FNormal n1 [MkLCon n1 Zero [] [] [LTCon n7 [LTVar Zero]]]
    , MkLDecl n9 FNormal Zero [MkLCon Zero Zero [] [] [LTCon n8 [LTCon n9 []]]]
    ]

-- | Negative control: GADT equality spec containing an impredicative @forall (a : L0). a -> a@.
sigImpredEqSpec :: LSig
sigImpredEqSpec =
    [ MkLDecl
        n7
        FNormal
        n1
        [MkLCon n1 Zero [MkLEqConstraint (LTVar Zero) (LTForallL0 (LTFun (LTVar Zero) (LTVar Zero)))] [] [LTVar Zero]]
    ]

-- | Negative control: GADT equality spec mentioning the recursive datatype itself.
sigRecEqSpec :: LSig
sigRecEqSpec =
    [ MkLDecl n0 FNormal Zero []
    , MkLDecl
        n7
        FNormal
        n1
        [MkLCon n1 Zero [MkLEqConstraint (LTVar Zero) (LTFun (LTCon n7 [LTVar Zero]) (LTCon n0 []))] [] [LTVar Zero]]
    ]

-- | Negative control: GADT equality spec mentioning an open type family.
sigOpenFamEqSpec :: LSig
sigOpenFamEqSpec =
    [ MkLDecl n7 FOpenFamily n1 []
    , MkLDecl
        n8
        FNormal
        n1
        [MkLCon n1 Zero [MkLEqConstraint (LTVar Zero) (LTCon n7 [LTVar Zero])] [] [LTVar Zero]]
    ]

-- | All Slice 10b runtime and proof-forcing tests.
systemDETests :: List (Tuple2 String Bool)
systemDETests =
    case T_Zero CtxNil of
        d0 -> case T_Succ d0 of
            d1 -> case T_Succ d1 of
                d2 -> case T_Succ d2 of
                    d3 -> case T_App RRel ModeL (DSucc (DSucc (DSucc DZero))) DNat (T_App RRel ModeL (DSucc (DSucc DZero)) (DPi (MkDelta RRel ModeL) DNat DNat) natAddTyped (CT_Rel d2)) (CT_Rel d3) of
                        dAdd23 -> case T_App RRel ModeL (DSucc (DSucc DZero)) DNat (T_App RRel ModeL DZero (DPi (MkDelta RRel ModeL) DNat DNat) natAddTyped (CT_Rel d0)) (CT_Rel d2) of
                            dAdd02 -> case T_App RRel ModeL DZero DNat (T_App RRel ModeL (DSucc (DSucc DZero)) (DPi (MkDelta RRel ModeL) DNat DNat) natAddTyped (CT_Rel d2)) (CT_Rel d0) of
                                dAdd20 -> case T_Fork (T_Leaf CtxNil) (T_Fork (T_Leaf CtxNil) (T_Leaf CtxNil)) of
                                    dSample -> case T_App RRel ModeL (DFork DLeaf (DFork DLeaf DLeaf)) DNat treeSizeTyped (CT_Rel dSample) of
                                        dSizeSample -> case T_App RRel ModeL (DFork DLeaf (DFork DLeaf DLeaf)) DTree treeMirrorTyped (CT_Rel dSample) of
                                            dMirrorSample -> case T_App RRel ModeL (DApp treeMirrorTm (MkDelta RRel ModeL) (DFork DLeaf (DFork DLeaf DLeaf))) DNat treeSizeTyped (CT_Rel dMirrorSample) of
                                                dSizeMirrorSample -> case T_App RRel ModeL (DSucc DZero) DNat idL0AtNatTyped (CT_Rel d1) of
                                                    dIdNat1 -> case T_App RRel ModeL (DFork DLeaf (DFork DLeaf DLeaf)) DTree idL0AtTreeTyped (CT_Rel dSample) of
                                                        dIdTreeSample -> case T_TAppL0 DNat (DAllL0 (DPi (MkDelta RRel ModeL) (DVar (Succ Zero)) (DPi (MkDelta RRel ModeL) (DVar (Succ Zero)) (DVar (Succ (Succ (Succ Zero))))))) constL0Typed (T_Nat CtxNil) of
                                                            dConstAtNat -> case T_TAppL0 DTree (DPi (MkDelta RRel ModeL) DNat (DPi (MkDelta RRel ModeL) (DVar (Succ Zero)) DNat)) dConstAtNat (T_Tree CtxNil) of
                                                                dConstAtNatTree -> case T_App RRel ModeL DLeaf DNat (T_App RRel ModeL (DSucc (DSucc DZero)) (DPi (MkDelta RRel ModeL) DTree DNat) dConstAtNatTree (CT_Rel d2)) (CT_Rel (T_Leaf CtxNil)) of
                                                                    dConst2Leaf ->
                                                                        let tMirrorSizeInst = case mirrorSizeProof of
                                                                                MkClosedProof _ dMS ->
                                                                                    case canonicalPiL dMS of
                                                                                        MkDCanonicalPi _ _ _ reds _ _ ->
                                                                                            case T_App
                                                                                                RRel
                                                                                                ModeL
                                                                                                (DFork DLeaf (DFork DLeaf DLeaf))
                                                                                                (DEq ModeL (DApp treeSizeTm (MkDelta RRel ModeL) (DApp treeMirrorTm (MkDelta RRel ModeL) (DVar Zero))) (DApp treeSizeTm (MkDelta RRel ModeL) (DVar Zero)))
                                                                                                dMS
                                                                                                (CT_Rel dSample) of
                                                                                                dInst -> case canonicalEqL dInst of
                                                                                                    MkDCanonicalEq _ redsEq _ _ -> dredsLen reds >= 0 && dredsLen redsEq > 0

                                                                            tAddZeroRInst = case addZeroRProof of
                                                                                MkClosedProof _ dAZ ->
                                                                                    case canonicalPiL dAZ of
                                                                                        MkDCanonicalPi _ _ _ _ _ _ ->
                                                                                            case T_App
                                                                                                RRel
                                                                                                ModeL
                                                                                                (DSucc DZero)
                                                                                                (DEq ModeL (DApp (DApp natAddTm (MkDelta RRel ModeL) (DVar Zero)) (MkDelta RRel ModeL) DZero) (DVar Zero))
                                                                                                dAZ
                                                                                                (CT_Rel d1) of
                                                                                                dInst -> case canonicalEqL dInst of
                                                                                                    MkDCanonicalEq _ redsEq _ _ -> dredsLen redsEq > 0

                                                                            tAddSuccRInst = case addSuccRProof of
                                                                                MkClosedProof _ dAS ->
                                                                                    case canonicalPiL dAS of
                                                                                        MkDCanonicalPi _ _ _ _ _ _ ->
                                                                                            case T_App
                                                                                                RRel
                                                                                                ModeL
                                                                                                (DSucc DZero)
                                                                                                (DEq ModeL (DApp (DApp natAddTm (MkDelta RRel ModeL) (DSucc DZero)) (MkDelta RRel ModeL) (DSucc (DVar Zero))) (DSucc (DApp (DApp natAddTm (MkDelta RRel ModeL) (DSucc DZero)) (MkDelta RRel ModeL) (DVar Zero))))
                                                                                                ( T_App
                                                                                                    RRel
                                                                                                    ModeL
                                                                                                    (DSucc DZero)
                                                                                                    (DPi (MkDelta RRel ModeL) DNat (DEq ModeL (DApp (DApp natAddTm (MkDelta RRel ModeL) (DVar (Succ Zero))) (MkDelta RRel ModeL) (DSucc (DVar Zero))) (DSucc (DApp (DApp natAddTm (MkDelta RRel ModeL) (DVar (Succ Zero))) (MkDelta RRel ModeL) (DVar Zero)))))
                                                                                                    dAS
                                                                                                    (CT_Rel d1)
                                                                                                )
                                                                                                (CT_Rel d1) of
                                                                                                dInst -> case canonicalEqL dInst of
                                                                                                    MkDCanonicalEq _ redsEq _ _ -> dredsLen redsEq > 0

                                                                            tAddCommInst = case addCommProof of
                                                                                MkClosedProof _ dAC ->
                                                                                    case canonicalPiL dAC of
                                                                                        MkDCanonicalPi _ _ _ _ _ _ ->
                                                                                            case T_App
                                                                                                RRel
                                                                                                ModeL
                                                                                                (DSucc DZero)
                                                                                                (DEq ModeL (DApp (DApp natAddTm (MkDelta RRel ModeL) (DSucc (DSucc DZero))) (MkDelta RRel ModeL) (DVar Zero)) (DApp (DApp natAddTm (MkDelta RRel ModeL) (DVar Zero)) (MkDelta RRel ModeL) (DSucc (DSucc DZero))))
                                                                                                ( T_App
                                                                                                    RRel
                                                                                                    ModeL
                                                                                                    (DSucc (DSucc DZero))
                                                                                                    (DPi (MkDelta RRel ModeL) DNat (DEq ModeL (DApp (DApp natAddTm (MkDelta RRel ModeL) (DVar (Succ Zero))) (MkDelta RRel ModeL) (DVar Zero)) (DApp (DApp natAddTm (MkDelta RRel ModeL) (DVar Zero)) (MkDelta RRel ModeL) (DVar (Succ Zero)))))
                                                                                                    dAC
                                                                                                    (CT_Rel d2)
                                                                                                )
                                                                                                (CT_Rel d1) of
                                                                                                dInst -> case canonicalEqL dInst of
                                                                                                    MkDCanonicalEq _ redsEq _ _ -> dredsLen redsEq > 0

                                                                            tReflectZeroCost =
                                                                                case CtxCons CtxNil (IsTyPoly (PolyBase (T_Nat CtxNil))) of
                                                                                    ok1 -> case T_Eq ModeL (T_Var Zero ModeLeRefl ok1 (LDHere DNat)) (T_Var Zero ModeLeRefl ok1 (LDHere DNat)) of
                                                                                        dMot -> case T_Reify ModeL (IsTyPoly (PolyBase (T_Eq ModeL dSizeMirrorSample dSizeMirrorSample))) (E_Refl dSizeMirrorSample) of
                                                                                            dReflX -> case reflectEqMirrorSize
                                                                                                (DFork DLeaf (DFork DLeaf DLeaf))
                                                                                                (DEq ModeL (DVar Zero) (DVar Zero))
                                                                                                Refl
                                                                                                Refl
                                                                                                dSample
                                                                                                dMot
                                                                                                dReflX of
                                                                                                MkReflectedMirrorSize dConv eqDE eqRT ->
                                                                                                    case eqDE of
                                                                                                        Refl -> case eqRT of
                                                                                                            Refl -> case logicalWeakNorm dConv of
                                                                                                                MkDNormalizes _ _ _ -> True

                                                                            tProgReflLogic = case canonicalPiL progReflLogicTyped of
                                                                                MkDCanonicalPi _ _ _ _ _ _ -> True

                                                                            tIdL0Canonical = case canonicalAllL0L idL0Typed of
                                                                                MkDCanonicalAllL0 _ _ _ _ _ -> True

                                                                            tProgressLVal = case progressClosed ModeL natAddTyped of
                                                                                ProgVal _ -> True
                                                                                ProgStep _ _ -> False

                                                                            tProgressLStep = case progressClosed ModeL dSizeSample of
                                                                                ProgVal _ -> False
                                                                                ProgStep (MkDTmWrap _) _ -> True

                                                                            tProgressLTAppStep = case progressClosed ModeL idL0AtNatTyped of
                                                                                ProgVal _ -> False
                                                                                ProgStep (MkDTmWrap _) _ -> True

                                                                            tProgressPVal = case progressClosed ModeP typeInTypeAllowedP of
                                                                                ProgVal _ -> True
                                                                                ProgStep _ _ -> False

                                                                            tProgressPStep = case progressClosed ModeP (modeSubsumptionClosed dSizeSample) of
                                                                                ProgVal _ -> False
                                                                                ProgStep (MkDTmWrap _) _ -> True

                                                                            tErasureSimAdd = case logicalWeakNorm dAdd23 of
                                                                                MkDNormalizes _ reds _ -> desLen (redsErasureSim [] dAdd23 reds) > 0

                                                                            tErasureSimMirror = case logicalWeakNorm dMirrorSample of
                                                                                MkDNormalizes _ reds _ -> desLen (redsErasureSim [] dMirrorSample reds) > 0

                                                                            tModeSep = case typeInTypeModeSeparation of
                                                                                MkModeSepWitness _ _ _ _ -> True

                                                                            tCertifiedRefls =
                                                                                case ( sigNatTreeListVecOk
                                                                                     , bypass1Rejected
                                                                                     , bypass2Rejected
                                                                                     , bypass3Rejected
                                                                                     , bypass4aRejected
                                                                                     , bypass4bRejected
                                                                                     , trustedBypassRejected
                                                                                     , terminatingBypassRejected
                                                                                     , directNegRejected
                                                                                     ) of
                                                                                    (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) -> True
                                                                         in [ ("SystemDE mode separation witness (Type:Type in ModeP, stratified in ModeL)", tModeSep)
                                                                            , ("SystemDE natAdd 2 3 normalizes to canonical 5", snatToInt (canonicalNatL dAdd23) == 5)
                                                                            , ("SystemDE natAdd 0 2 normalizes to canonical 2", snatToInt (canonicalNatL dAdd02) == 2)
                                                                            , ("SystemDE natAdd 2 0 normalizes to canonical 2", snatToInt (canonicalNatL dAdd20) == 2)
                                                                            , ("SystemDE treeSize (Fork Leaf (Fork Leaf Leaf)) normalizes to 5", snatToInt (canonicalNatL dSizeSample) == 5)
                                                                            , ("SystemDE treeMirror flips Fork Leaf (Fork Leaf Leaf) to Fork (Fork Leaf Leaf) Leaf", streeToShape (canonicalTreeL dMirrorSample) == "((L,L),L)")
                                                                            , ("SystemDE treeSize (treeMirror t) normalizes to 5", snatToInt (canonicalNatL dSizeMirrorSample) == 5)
                                                                            , ("SystemDE Rank-1 idL0 canonical AllL0", tIdL0Canonical)
                                                                            , ("SystemDE Rank-1 idL0 @Nat 1 normalizes to 1", snatToInt (canonicalNatL dIdNat1) == 1)
                                                                            , ("SystemDE Rank-1 idL0 @Tree sample preserves tree shape", streeToShape (canonicalTreeL dIdTreeSample) == "(L,(L,L))")
                                                                            , ("SystemDE Rank-1 constL0 @Nat @Tree 2 Leaf normalizes to 2", snatToInt (canonicalNatL dConst2Leaf) == 2)
                                                                            , ("SystemDE addZeroRProof canonical Pi and instantiated equality", tAddZeroRInst)
                                                                            , ("SystemDE addSuccRProof canonical Pi and instantiated equality", tAddSuccRInst)
                                                                            , ("SystemDE addCommProof canonical Pi and instantiated equality", tAddCommInst)
                                                                            , ("SystemDE mirrorSizeProof branching DTreeInd + E_Reflect equality", tMirrorSizeInst)
                                                                            , ("SystemDE reflectEqMirrorSize transports with zero-cost DErased and RTerm erasure", tReflectZeroCost)
                                                                            , ("SystemDE progReflLogicTyped reflects ModeP equality from ModeL witness", tProgReflLogic)
                                                                            , ("SystemDE progressClosed ModeL value (natAdd)", tProgressLVal)
                                                                            , ("SystemDE progressClosed ModeL step (treeSize sample)", tProgressLStep)
                                                                            , ("SystemDE progressClosed ModeL step (DTAppL0 idL0 Nat)", tProgressLTAppStep)
                                                                            , ("SystemDE progressClosed ModeP value (Type:Type)", tProgressPVal)
                                                                            , ("SystemDE progressClosed ModeP step (subsumed treeSize sample)", tProgressPStep)
                                                                            , ("SystemDE Lemma 3.9 erasure simulation on natAdd 2 3", tErasureSimAdd)
                                                                            , ("SystemDE Lemma 3.9 erasure simulation on treeMirror sample", tErasureSimMirror)
                                                                            , ("SystemDE call-by-need adequacy on natAdd 2 3", checkNeedPack (systemDENeedNorm dAdd23))
                                                                            , ("SystemDE call-by-need adequacy on treeSize sample", checkNeedPack (systemDENeedNorm dSizeSample))
                                                                            , ("SystemDE call-by-need adequacy on copyTree sample (copyTreeNeedNorm)", checkNeedPack copyTreeNeedNorm)
                                                                            , ("SystemDE copyTreeTyped normalizes under weak norm", case logicalWeakNorm copyTreeTyped of MkDNormalizes _ _ _ -> True)
                                                                            , ("SystemDE all 9 cross-module certified Refl Variant A checker proofs", tCertifiedRefls)
                                                                            , ("SystemDE checkLogicalSig accepts sigNatTreeListVec", checkLogicalSigDE sigNatTreeListVec == CheckOk)
                                                                            , ("SystemDE checkLogicalSig accepts positive rose-tree wrapper (visited guard)", checkLogicalSigDE sigPositiveRose == CheckOk)
                                                                            , ("SystemDE checkLogicalSig accepts positive FNewtype wrapper", checkLogicalSigDE sigPositiveNewtype == CheckOk)
                                                                            , ("SystemDE checkLogicalSig rejects Bypass 1 (contravariant Op + Bad)", checkLogicalSigDE sigBypass1OpBad == CheckFail ErrNonPositiveWrapper)
                                                                            , ("SystemDE checkLogicalSig rejects Bypass 2 (non-positive GADT theta)", checkLogicalSigDE sigBypass2BadTheta == CheckFail ErrNonPositiveTheta)
                                                                            , ("SystemDE checkLogicalSig rejects Bypass 3 (impredicative GADT theta)", checkLogicalSigDE sigBypass3ImpredTheta == CheckFail ErrImpredicativeTheta)
                                                                            , ("SystemDE checkLogicalSig rejects Bypass 4a (open type family in datatype)", checkLogicalSigDE sigBypass4BadOpenFam == CheckFail ErrOpenTypeFamily)
                                                                            , ("SystemDE checkLogicalTy rejects Bypass 4b (standalone OpenF ())", checkLogicalTy sigOpenFOnly (LTCon n7 [LTCon n1 []]) == CheckFail ErrOpenTypeFamily)
                                                                            , ("SystemDE checkLogicalSig rejects TRUSTED datatype", checkLogicalSigDE sigTrustedBypass == CheckFail ErrTrustedOrTerminating)
                                                                            , ("SystemDE checkLogicalSig rejects TERMINATING datatype", checkLogicalSigDE sigTerminatingBypass == CheckFail ErrTrustedOrTerminating)
                                                                            , ("SystemDE checkLogicalSig rejects direct negative Mu", checkLogicalSigDE sigDirectNegMu == CheckFail ErrNonPositiveDirect)
                                                                            , ("SystemDE checkLogicalSig rejects double negation D = MkD ((D -> Void) -> Void)", checkLogicalSigDE sigDoubleNeg == CheckFail ErrNonPositiveDirect)
                                                                            , ("SystemDE checkLogicalSig rejects two-hop contravariant wrapper", checkLogicalSigDE sigTwoHopNegWrapper == CheckFail ErrNonPositiveWrapper)
                                                                            , ("SystemDE checkLogicalSig rejects impredicative GADT eqSpec", checkLogicalSigDE sigImpredEqSpec == CheckFail ErrImpredicativeTheta)
                                                                            , ("SystemDE checkLogicalSig rejects recursive GADT eqSpec", checkLogicalSigDE sigRecEqSpec == CheckFail ErrNonPositiveTheta)
                                                                            , ("SystemDE checkLogicalSig rejects open-family GADT eqSpec", checkLogicalSigDE sigOpenFamEqSpec == CheckFail ErrOpenTypeFamily)
                                                                            , ("SystemDE checkLogicalTy rejects unknown TyCon (fail-closed)", checkLogicalTy sigNatTreeListVec (LTCon n9 []) == CheckFail ErrUnknownCon)
                                                                            , ("SystemDE checkLogicalTy rejects Type0 in L0", checkLogicalTy sigNatTreeListVec LTType0 == CheckFail ErrTypeInType)
                                                                            , ("SystemDE checkLogicalTy rejects Type1 in L0", checkLogicalTy sigNatTreeListVec LTType1 == CheckFail ErrTypeInType)
                                                                            , ("SystemDE checkLogicalTy rejects impredicative ForallL0 in L0", checkLogicalTy sigNatTreeListVec (LTForallL0 (LTVar Zero)) == CheckFail ErrImpredicativeArg)
                                                                            ]
